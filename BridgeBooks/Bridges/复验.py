"""Offline receipts and independent finite checks. --rebuild additionally runs two clean builds."""
from pathlib import Path
from collections import Counter
import argparse,sys,hashlib,json,re,subprocess,tempfile,os
home=Path(__file__).resolve().parent
sys.path.insert(0,str(home/'Lean'))
from compile import H,read,setup,root,check
from finish import data,extract

def manifest():
    paths=set()
    for line in read(home/'SHA256SUMS.txt').splitlines():
        digest,file=line.split('  ',1)
        q=(home/file).resolve()
        check(q.is_relative_to(home) and q not in paths and q.is_file() and digest==H(q),file)
        paths.add(q)
    extra=[f.relative_to(home).as_posix() for f in home.rglob('*.lean')
           if f not in paths and '.lake' not in f.parts and '.tmp' not in f.parts]
    check(not extra,('extra Lean files',extra))
    print('PASS SHA-256',len(paths),'files',flush=True)

def review(d,driver):
    files,pref,order,named,fix,inp=data()
    r=json.loads(read(d/'check.json'))
    check(r['driver']==driver and r['prefix']==len(pref) and r['lock']==fix,'driver or input lock')
    check(r['named']==named and order==list(r['modules']),'module order')
    pkgs=json.loads(read(root/'lake-manifest.json'))['packages']
    entries=r['commands']
    check(len(entries)==len(order)+4+4*len(pkgs),'exit count')
    check(all(z['exit']==0 and not z['stderr'] for z in entries),'process status')
    ver=entries[0]['out']
    check('version 4.19.0,' in ver and '6caaee842e94' in ver,'release')
    for i in [1,1+2*len(pkgs)+len(pref)]:
        for j,p in enumerate(pkgs):
            a,b=entries[i+2*j:i+2*j+2]
            check(a['cmd']==['git','rev-parse','HEAD'] and a['out']==p['rev'],p['name'])
            check(b['cmd']==['git','status','--porcelain','--untracked-files=no'] and not b['out'],p['name'])
    calls=entries[1+2*len(pkgs):1+2*len(pkgs)+len(pref)]+entries[1+4*len(pkgs)+len(pref):-3]
    def norm(s):return s.replace('\\','/')
    check(len(calls)==len(order),'module count')
    for command,name in zip(calls,order):
        cmd=command['cmd']
        src,olean=r['modules'][name]
        check(src==inp[name] and re.fullmatch('[0-9a-f]{64}',olean),'digest '+name)
        check(len(cmd)==6 and cmd[1:4]==['-j1','-DwarningAsError=true','-o'] and not command['out'],'flags '+name)
        check(norm(cmd[-1])==files[name].relative_to(root).as_posix() and
              norm(cmd[-2])==norm(r['build'])+'/'+name.replace('.','/')+'.olean','object '+name)
    texts=[]
    for rec,suffix in zip(entries[-3:],['Trace.tsv','Audit.txt',driver+'.txt']):
        check(rec['out']=='@'+suffix and rec['cmd'][-1]==suffix.split('.')[0]+'.lean','driver commands')
        t=read(d/suffix)
        check(not any(word in t for word in ['PANIC','error:','warning:','uncaught exception','sorryAx','Lean.ofReduceBool']),'unexpected messages')
        texts.append(t)
    graph,audit,replay=texts
    summary,stmt,inv,closures=extract(audit,graph,replay,order,named,driver)
    names=Counter(re.findall(r'^PROJECT_DECL \S+ (\S+)$',audit,re.M))
    norm_names={re.sub(r'^_private\.Rainbow(?:\.\w+)?\.\d+\.','',s) for s in names}
    check(len(norm_names)==len(names),'collision after removing private namespace')
    repeated=names-Counter(names.keys())
    pat=r'^  identical theorem (\S+)$' if driver=='Replay' else r'^DUP (\S+)$'
    check(repeated==Counter(re.findall(pat,replay,re.M)),'duplicate names and proof equality')
    check(not any('_cstage' in n or 'lcProof' in n for n in names),'compiler-only constants')
    if driver=='Independent':
        base=set(re.findall(r'^BASE (\S+)$',replay,re.M))
        direct=set(re.findall(r'^DIRECT (\S+)$',replay,re.M))
        check(direct and direct<=base and not any(x=='Rainbow' or x.startswith('Rainbow.') for x in base),'replay environment')
    check(read(d/'statements.txt').strip()==stmt and read(d/'inventory.tsv').strip()==inv,'record tables')
    check(json.loads(read(d/'closures.json'))==closures and summary==r['summary'],'dependencies')
    print('PASS',driver,len(entries),'exit codes,',summary['unique'],'distinct declarations,',len(closures['Rainbow.Dual.exact_order']),'nodes for exact_order',flush=True)
    return r

def compare(d1,d2):
    a=review(d1,'Replay');b=review(d2,'Independent')
    check(a['build']!=b['build'] and a['searchpath']!=b['searchpath'],'same output path')
    check(a['summary']==b['summary'] and a['lean']==b['lean'],'versions')
    for f in ['statements.txt','inventory.tsv','closures.json']:
        check(H(d1/f)==H(d2/f),f)
    check(sorted(read(d1/'Trace.tsv').splitlines())==sorted(read(d2/'Trace.tsv').splitlines()),'dependency graph')
    edges={tuple(s.split('\t')[1:]) for s in read(d1/'Trace.tsv').splitlines() if s.startswith('EDGE\t')}
    paths=read(home/'核验/依赖路径.tsv').splitlines()[1:]
    check(len(paths)==24,'reference paths')
    for row in paths:
        x,y,n,sequence=row.split('\t')
        seq=sequence.split(' -> ')
        check(len(seq)==int(n)+1 and x==seq[0] and y==seq[-1] and set(zip(seq,seq[1:]))<=edges,y)
    mismatch=[n for n,v in a['modules'].items() if v!=b['modules'][n]]
    check(not mismatch,('object difference',mismatch))
    print('PASS two object sets:',len(a['modules']),'identical pairs',flush=True)
    check(all(H(root/'Rainbow'/(n+'.lean'))==local and
              (local==original or n=='Parameters') for n,(_,original,local) in
              json.loads(read(root/'origins.json')).items()),'source provenance')
    return a

def run(*args):
    print('+',*args,flush=True)
    proc=subprocess.run([sys.executable,'-B','-u','-X','utf8',*args],cwd=home)
    check(proc.returncode==0,'failed command')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    setup(p);p.add_argument('--rebuild',action='store_true')
    p.add_argument('--work',type=Path,help='parent for the two fresh temporary directories')
    args=p.parse_args()
    manifest()
    ref=compare(home/'核验/first',home/'核验/second')
    compiled=read(home/'核验/对象对照.tsv').splitlines()[1:]
    check(len(compiled)==len(ref['modules']),'object list')
    for row,(n,digests) in zip(compiled,ref['modules'].items()):
        check(row.split('\t')==[n,*digests,digests[1]],n)
    x=subprocess.run([sys.executable,'-B','-X','utf8','check_cases.py'],cwd=home,capture_output=True,encoding='utf8')
    check(x.returncode==0 and not x.stderr and x.stdout.strip()==read(home/'核验/复算.txt').strip(),x.stderr or 'finite output changed')
    print(x.stdout.strip(),flush=True)
    if args.rebuild:
        opts=['--bin',args.bin.resolve(),'--packages',args.packages.resolve()]
        if args.work:args.work.mkdir(parents=True,exist_ok=True)
        with tempfile.TemporaryDirectory(prefix='d8-verify-',dir=args.work) as work:
            ds=[]
            for driver in ['Replay','Independent']:
                d=Path(work).resolve()/driver
                run(root/'compile.py',d,*opts)
                run(root/'finish.py',d,'--driver',driver,*opts)
                ds.append(d/'report')
            rebuilt=compare(*ds)
            check(rebuilt['summary']==ref['summary'],'coverage changed')
            check(H(ds[0]/'inventory.tsv')==H(home/'核验/first/inventory.tsv'),'inventory changed')
            print('Bit-for-bit match of archived objects:',ref['modules']==rebuilt['modules'],flush=True)
    print('PASS all requested checks',flush=True)
if __name__=='__main__':main()
