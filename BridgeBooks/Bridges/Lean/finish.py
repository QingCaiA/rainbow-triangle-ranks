"""Verify an unchanged local prefix, compile the remaining files and replay in Lean."""
import argparse,sys,os,json,re,subprocess
from collections import Counter,defaultdict
from pathlib import Path
from compile import root,read,H,check,dump,files,locked,check_src,command,environment,setup

def data():
    f=files()
    base=json.loads(read(root/'base.json'))
    pref=['Rainbow.'+n for n in base]
    order=[];seen=set()
    def visit(name):
        if name in seen:return
        seen.add(name)
        for dep in check_src(f[name]):visit(dep)
        order.append(name)
    visit('Rainbow')
    check(set(f)==seen,('unreachable files',set(f)-seen))
    order=pref+[n for n in order if n not in pref]
    for i,n in enumerate(order):
        check(set(check_src(f[n]))<=set(order[:i]),('order',n))
    named=[]
    for n in order[len(pref):]:
        src=read(f[n])
        check(re.findall(r'^namespace (\S+)',src,re.M)==['Rainbow.Dual'],('scope',n))
        named+=['Rainbow.Dual.'+v for v in re.findall(r'^(?:theorem|lemma) (\S+)',src,re.M)]
    a=read(root/'Audit.lean')
    check(sorted(named)==sorted(re.findall(r'^#print axioms (\S+)',a,re.M))==
        sorted(re.findall(r'^#check (\S+)',a,re.M)), 'public theorem audit')
    fix=locked()|{n:H(root/n) for n in ['finish.py','Audit.lean','origins.json']}
    inp={n:H(f[n]) for n in order}
    for n in pref:check(inp[n]==base[n.split('.')[1]],n)
    return f,pref,order,named,fix,inp

def extract(audit,graph,replay,order,named,driver):
    def matches(pattern,s):
        return re.findall(pattern,s,re.M)
    d=matches(r'^PROJECT_DECL (\S+) (\S+)$',audit)
    ax=matches(r'^PROJECT_AX (\S+) (\S+) \[(.*)\]$',audit)
    thm=matches(r'^PROJECT_THM (\S+) (\S+)$',audit)
    nodes={n for m,n in d}
    ts={n for m,n in thm}
    freq=Counter(m for m,n in d)
    check(set(freq)==set(order),('modules',set(order)^set(freq)))
    check(len(d)==len(set(d)) and set(thm)<=set(d) and set(named)<=ts,'theorems')
    check(sorted(d)==sorted((m,n) for m,n,a in ax),'coverage')
    check(matches(r'PASS transitive axiom audit for (\d+) declarations',audit)==[str(len(nodes))],'total')
    check(all("'"+n+"'" in audit for n in named),'public axioms')
    table={};union=set()
    for m,n,x in ax:
        a=set(x.replace(',',' ').split())
        union.update(a)
        check(a<={'propext','Classical.choice','Quot.sound'},('axioms',n,a))
        table[m,n]=','.join(sorted(a))
    check(set(matches(r'^NODE\t(\S+)$',graph))==nodes,'trace coverage')
    arcs=matches(r'^EDGE\t(\S+)\t(\S+)$',graph)
    adj=defaultdict(set)
    for u,v in arcs:
        check(u in nodes and v in nodes,('edge',u,v))
        adj[u].add(v)
    def reach(u):
        q=[u];found=set()
        while q:
            v=q.pop()
            if v in found:continue
            found.add(v);q.extend(adj[v])
        return found
    targets=['Rainbow.Dual.'+x for x in ['exact_order','numbered','plain','law','force_seed','draw','all_colours']]
    closures={n:sorted(reach(n)) for n in targets}
    used=['Dual.inside','Dual.column','Dual.root_bound','Dual.root_rows','Dual.outside','Dual.force_seed',
          'Dual.draw','Dual.stock_at','Dual.robust_interval','Dual.repeated_stock','Dual.repeated_top',
          'Crown.compare','no_roots','ChainRate.parameters','ChainRate.distribute_two','Crown.Eight.counterexample',
          'Crown.necessary_realization','Damage.packB','Damage.held','Overlay.twin','Overlay.overlay','Overlay.splice',
          'Overlay.finish','Book.bookGrid','Dual.Together.bad','Dual.law']
    check(set('Rainbow.'+n for n in used)<=set(closures[targets[0]]),
          ('unexpected dependencies',set('Rainbow.'+n for n in used)-set(closures[targets[0]])))
    check('Rainbow.Dual.exact_order' in closures[targets[1]],'numbered')
    check('Rainbow.Dual.adjacency' in closures[targets[-1]],'semantics')
    repeats=len(d)-len(nodes)
    if driver=='Replay':
        check(f'PASS kernel replay, {len(order)} modules, {len(nodes)} declarations, {len(ts)} theorem declarations' in replay,'replay count')
        check(f'{len(d)} entries, {repeats} identical repeats' in replay,'duplicate count')
        check(dict(matches(r'^(\S+)  (\d+) declarations$',replay))=={m:str(n) for m,n in freq.items()},'replay modules')
    else:
        check(sorted(matches(r'^SLOT (\S+) (\S+)$',replay))==sorted(d),'replay slots')
        check(sorted(matches(r'^CHECKED (\S+)$',replay))==sorted(nodes),'replayed names')
        check(set(matches(r'^AXIOM (\S+)$',replay))==union,'replayed axiom union')
        check(f'PASS modules={len(order)} physical={len(d)} unique={len(nodes)} thms={len(ts)} base=' in replay,'Independent')
        check(len(set(matches(r'^BASE (\S+)$',replay)))==int(re.search(r'thms=\d+ base=(\d+)',replay)[1]),'base modules')
    check(audit.count('MAIN BEGIN')==audit.count('MAIN END')==1,'statements')
    statements=audit.split('MAIN BEGIN')[1].split('MAIN END')[0].strip()
    inventory='module\tname\ttheorem\taxioms\n'+'\n'.join('\t'.join([m,n,str(int(n in ts)),table[m,n]]) for m,n in sorted(d))
    summary=dict(modules=len(order),slots=len(d),unique=len(nodes),theorems=len(ts),duplicates=repeats,
        public_checked=len(named),axioms=sorted(union),arcs=len(set(arcs)),closures={k:len(v) for k,v in closures.items()})
    return summary,statements,inventory,closures

def finish(args):
    dest=args.directory.resolve()
    out=args.record.resolve() if args.record else dest/'report'
    out.mkdir(parents=True,exist_ok=False)
    def log(s,t): (out/s).write_bytes((t.rstrip()+'\n').encode('utf8'))
    f,pref,order,named,fix,inp=data()
    build=dest/'objects'
    exe,env,pkgs=environment(args,build,dest/'tmp')
    rec=json.loads(read(dest/'prefix.json'))
    check(locked()==rec['lock'] and H(exe)==rec['lean'],'prefix drift')
    check(list(rec['modules'])==pref,'prefix modules')
    check(len(rec['commands'])==1+2*len(pkgs)+len(pref),'prefix commands')
    def verify_objects():
        known=rec['modules']
        check({b.relative_to(build).as_posix() for b in build.rglob('*.olean')}==
              {v.replace('.','/')+'.olean' for v in known},'unexpected objects')
        for n,(src,obj) in known.items():
            check(src==inp[n] and H(build/(n.replace('.','/')+'.olean'))==obj,n)
    verify_objects()
    cmd=rec['commands']
    for i,n in enumerate(pref):
        s=cmd[1+2*len(pkgs)+i]
        check(s['cmd'][-1]==str(f[n].relative_to(root)) and s['exit']==0 and
              s['out']==s['stderr']=='',('compiled prefix',n))
    print('PASS pinned fresh prefix',len(pref),flush=True)
    for path,p in pkgs:
        check(command(['git','rev-parse','HEAD'],env,cmd,path)==p['rev'],p['name'])
        check(command(['git','status','--porcelain','--untracked-files=no'],env,cmd,path)=='',path)
    flags=[exe,'-j1','-DwarningAsError=true']
    for n in order[len(pref):]:
        rel=f[n].relative_to(root)
        obj=build/rel.with_suffix('.olean')
        check(not obj.exists(),n)
        print('COMPILING',n,flush=True)
        command([*flags,'-o',obj,rel],env,cmd,quiet=True)
        rec['modules'][n]=[inp[n],H(obj)]
    verify_objects()
    outputs=[]
    for step in ['Trace','Audit',args.driver]:
        print('CHECKING',step,flush=True)
        c=flags+([] if step=='Audit' else ['--run'])+[step+'.lean']
        y=command(c,env,cmd)
        name=step+('.tsv' if step=='Trace' else '.txt')
        log(name,y)
        cmd[-1]['out']='@'+name
        outputs.append(y)
    graph,audit,replay=outputs
    summary,statements,inventory,closures=extract(audit,graph,replay,order,named,args.driver)
    log('statements.txt',statements);log('inventory.tsv',inventory)
    dump(out/'closures.json',closures)
    check((fix,inp)==data()[-2:] and rec['lean']==H(exe),'source drift')
    verify_objects()
    check(all(t['exit']==0 and not t['stderr'] for t in cmd),'exit status')
    rec.update({'lock':fix,'driver':args.driver,'build':str(build),'searchpath':env['LEAN_PATH'],
        'prefix':len(pref),'named':named,'summary':summary})
    dump(out/'check.json',rec)
    print('PASS',json.dumps(summary),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    setup(p)
    p.add_argument('directory',type=Path)
    p.add_argument('--record',type=Path)
    p.add_argument('--driver',choices=['Replay','Independent'],default='Replay')
    finish(p.parse_args())

