"""B2 source, logs, certificate and optional clean replays. Python >=3.11."""
from pathlib import Path
from collections import Counter
from collections.abc import Iterable
import hashlib, json, os, re, shutil, subprocess, sys, tempfile, argparse

ROOT=Path(__file__).resolve().parent
old=Path.home()/"lean-dependencies"
def check(cond,msg):
    if not cond:
        raise ValueError(str(msg))
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):
    return p.read_text("utf-8-sig")
def run(cmd,**opt):
    subprocess.run(cmd,check=True,**opt)

def seal():
    table={}
    for line in read(ROOT/'SHA256SUMS.txt').splitlines():
        h,p=line.split('  ',1)
        check(p not in table,p)
        table[p]=h
    for name,h in table.items():
        p=(ROOT/name).resolve()
        check(p.is_relative_to(ROOT) and p.is_file() and sha(p)==h,p)
    print("PASS sealed files",len(table))

def named(files:Iterable[Path]):
    for f in files:
        ns=[]
        for ln in read(f).splitlines():
            if ln.startswith("namespace "):ns.append(ln.split()[1])
            elif ln.startswith("end ") and ns:ns.pop()
            v=re.match(r'^(?:@\[simp\] )?(?:theorem|lemma) (\S+)',ln)
            if v:yield '.'.join(ns+[v[1]])

def inspect(root,delta=False):
    log=read(root/'verification'/'check.txt')
    check(log.rstrip().endswith('PASS all checks'),'incomplete log')
    for word in ('error:','warning:','uncaught exception','PANIC'):
        check(word not in log,word)
    locks=re.findall(r'^([0-9a-f]{64})  (.+)$',log,re.M)
    check(locks,'no input digests')
    for h,p in locks:
        check(sha(root/p)==h,p)
    versions=json.loads(read(root/'lake-manifest.json'))['packages']
    check(len(versions)==9 and all(p['name']+'\n'+p['rev'] in log for p in versions),'package check')
    check('version 4.19.0,' in log and '6caaee842e94' in log,'Lean')
    files={p.stem:p for p in (root/'Rainbow').glob('*.lean')}
    check(len(files)>0,'empty')
    pins=json.loads(read(root/'base.json'))
    check(all(sha(files[n])==h for n,h in pins.items()),'base')
    extra={n for n in files if n not in pins}
    check(all(n.endswith('B2') for n in extra),extra)
    sources={'Rainbow':root/'Rainbow.lean'}|{'Rainbow.'+n:p for n,p in files.items()}
    check(set(sources.values())<={root/p for h,p in locks},'source locks')
    built=re.findall(r'^\$ lean -j1 -DwarningAsError=true -o \$BUILD/(\S+)\.olean ',log,re.M)
    order=[s.replace('/','.') for s in built]
    check(len(order)==len(sources) and set(order)==set(sources),'module set')
    visited=set()
    def visit(n):
        if n in visited:return
        visited.add(n)
        text=read(sources[n])
        check(not re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide|partial|unsafe|ofReduce\w*|implemented_by|extern|run_cmd|run_tac|debug_skipKernelTC|implementedBy|trustCompiler|proof_wanted)\b',text),n)
        for dep in re.findall(r'^import (Rainbow\.\w+)',text,re.M):
            check(dep in sources and order.index(dep)<order.index(n),dep)
            visit(dep)
    visit("Rainbow")
    check(visited==set(sources),'reachability')
    ds=re.findall(r'^PROJECT_DECL (\S+) (\S+)$',log,re.M)
    ts=re.findall(r'^PROJECT_THM (\S+) (\S+)$',log,re.M)
    axs=re.findall(r'^PROJECT_AX (\S+) (\S+) \[(.*)\]$',log,re.M)
    check(Counter(ds)==Counter((m,d) for m,d,_ in axs),'audit coverage')
    allow={'propext','Classical.choice','Quot.sound'}
    used=set()
    for m,d,a in axs:
        used.update(a.replace(',',' ').split())
        check(used<=allow,(d,a))
    total=len({d for _,d in ds})
    thms={d for _,d in ts}
    check(f'PASS transitive axiom audit for {total} declarations' in log,'audit')
    check(f'PASS kernel replay, {len(order)} modules, {total} declarations, {len(thms)} theorem declarations' in log,'replay')
    check(f'{len(ds)} entries, {len(ds)-total} identical repeats' in log,'duplicate count')
    for m in order:
        check(f'\n{m}  {sum(a==m for a,b in ds)} declarations' in log,m)
    decls=list(named(sources.values()))
    a=read(root/'Audit.lean')
    check(sorted(decls)==sorted(re.findall(r'^#print axioms (\S+)',a,re.M)),'public list')
    check(set(decls)<=thms,'named theorems')
    check(set(decls)<=set(re.findall(r'^#check (\S+)',a,re.M)),'public signatures')
    check(all("'"+d+"'" in log for d in decls),'public axiom outputs')
    check(log.split('MAIN BEGIN',1)[1].split('MAIN END',1)[0].strip()==read(root/'verification'/'statements.txt').strip(),'main statements')
    only=[(m,d,z) for m,d,z in axs if m.split('.')[-1] in extra]
    pub=list(named(files[n] for n in sorted(extra)))
    print("PASS",root.name,dict(modules=len(order),historical=len(pins),added=len(extra),public=len(decls),added_public=len(pub),
        records=len(ds),declarations=total,theorems=len(thms),added_records=len(only),input_hashes=len(locks)),sorted(used))
    if delta:
        text='module\tname\tkind\taxioms\n'+''.join(f"{m}\t{d}\t{'thm' if d in thms else 'other'}\t{z}\n" for m,d,z in sorted(only))
        check(read(root/'verification'/'delta.tsv')==text,'delta')
    return sorted(ds),sorted(ts),sorted(axs)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--rebuild',action='store_true',help='sequential clean replays in scratch copies')
    ap.add_argument('--bin',type=Path,default=old/'github-4/work/lean-4.19.0-windows/bin')
    ap.add_argument('--packages',type=Path,default=old/'github-2/work/lean/.lake/packages')
    args=ap.parse_args()
    seal()
    for n in ('Lean','Bridge'):inspect(ROOT/n,True)
    run([sys.executable,'-B','-X','utf8',ROOT/'实验/检查.py'])
    if args.rebuild:
        check((args.bin/'lean.exe').is_file() or (args.bin/'lean').is_file(),'set --bin')
        check(args.packages.is_dir(),'set --packages')
        env=dict(os.environ,PATH=str(args.bin.resolve())+os.pathsep+os.environ['PATH'],PYTHONUTF8='1',LEAN_NUM_THREADS='1')
        work=ROOT.parent/'work'
        work.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=work,prefix='b2-verify-') as tmp:
            for n in ('Lean','Bridge'):
                src,dst=ROOT/n,Path(tmp)/n
                shutil.copytree(src,dst,ignore=shutil.ignore_patterns('verification','.lake','__pycache__'))
                cmd=[sys.executable,'-B','-X','utf8']
                if os.name=='nt':cmd.append(str(dst/'windows_limit.py'))
                cmd.extend([str(dst/'verify.py'),'--record','--packages',str(args.packages.resolve())])
                print('Rebuilding',n,flush=True)
                env2=dict(env,TMP=tmp,TEMP=tmp,TMPDIR=tmp)
                with (Path(tmp)/(n+'.log')).open('wb') as out:
                    z=subprocess.run(cmd,env=env2,stdout=out,stderr=subprocess.STDOUT)
                if z.returncode:
                    print(read(Path(tmp)/(n+'.log'))[-4000:])
                    raise SystemExit(z.returncode)
                check(inspect(src)==inspect(dst),'rebuild mismatch')
    print('PASS B2')
if __name__=='__main__':main()

