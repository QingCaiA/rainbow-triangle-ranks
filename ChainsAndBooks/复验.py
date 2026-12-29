"""Offline evidence check, optional independent rebuild. Tested with Python 3.11."""
from pathlib import Path
from collections import Counter
import argparse,hashlib,json,os,re,shutil,subprocess,sys,tempfile
root=Path(__file__).resolve().parent

allowed={'propext','Classical.choice','Quot.sound'}
def check(ok,why):
    if not ok: raise ValueError(why)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return p.read_text("utf-8-sig")
def manifest():
    names=set()
    for line in read(root/'SHA256SUMS.txt').splitlines():
        h,f=line.split('  ',1)
        p=(root/f).resolve()
        check(p.is_relative_to(root) and f not in names and p.is_file() and sha(p)==h,f)
        names.add(f)
    print("PASS SHA-256",len(names),"files")
def inspect(d):
    log=read(d/'verification/check.txt')
    check(log.rstrip().endswith('PASS all checks'),'log incomplete')
    for bad in ('error:','warning:','PANIC','uncaught exception','lcProof','sorryAx','Command failed'):
        check(bad not in log,bad)
    check("version 4.19.0," in log and "6caaee842e94" in log,'Lean version')
    pkg=json.loads(read(d/'lake-manifest.json'))['packages']
    check(len(pkg)==9 and all(p['name']+'\nexit 0 stderr=empty\n'+p['rev']+'\nexit 0 stderr=empty' in log for p in pkg),'revisions')
    files={'Rainbow':d/'Rainbow.lean'}|{'Rainbow.'+p.stem:p for p in (d/'Rainbow').glob('*.lean')}
    pinned=json.loads(read(d/'base.json'))
    for n,h in pinned.items():
        check(sha(files['Rainbow.'+n])==h,n)
    locked=re.findall(r'^([0-9a-f]{64})  (.+)$',log,re.M)
    check(locked and all(sha(d/f)==h for h,f in locked),'input hashes')
    check(set(files.values())<={d/f for h,f in locked},'project input list')
    order=[n.replace('/','.') for n in re.findall(r'^\$ lean -j1 -DwarningAsError=true -o \$BUILD/(\S+)\.olean ',log,re.M)]
    check(len(order)==len(files) and set(order)==set(files),'compile coverage')
    check(log.count('exit 0 stderr=empty')==1+2*len(pkg)+len(files)+2,'complete exit codes')
    seen=set()
    def visit(n):
        if n in seen:return
        seen.add(n)
        s=read(files[n])
        check(not re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|partial|ofReduce\w*|implemented_by|extern|run_cmd|run_tac|debug_skipKernelTC|implementedBy|trustCompiler|proof_wanted)\b',s),n)
        for name in re.findall(r'^import (Rainbow\.\w+)',s,re.M):
            check(order.index(name)<order.index(n),(name,n))
            visit(name)
    visit('Rainbow')
    check(seen==set(files),'unreachable modules')
    dec=re.findall(r'^PROJECT_DECL (\S+) (\S+)$',log,re.M)
    thm=re.findall(r'^PROJECT_THM (\S+) (\S+)$',log,re.M)
    ax=re.findall(r'^PROJECT_AX (\S+) (\S+) \[(.*)\]$',log,re.M)
    check(Counter(dec)==Counter((m,n) for m,n,_ in ax),'unpaired audit rows')
    used=set()
    for m,n,cs in ax:
        used.update(cs.replace(',',' ').split())
        check(used<=allowed,(m,n,cs))
    names={n for m,n in dec}
    proofs={n for m,n in thm}
    checks=re.findall(r'^#print axioms (\S+)',read(d/'Audit.lean'),re.M)
    check(checks and set(checks)<=proofs and all("'"+n+"'" in log for n in checks),'public list')
    need=['requested_witness','t5_b3','t5_b3_threshold','growth','chain_books','t5_many_b3',
          'after_damage','common','at_width','combine','matches_iff','last_at','between']
    check(all('Rainbow.Shared.'+x in checks for x in need),'main statement coverage')
    check('PASS transitive axiom audit for '+str(len(names))+' declarations' in log,'audit')
    check(f'{len(dec)} entries, {len(dec)-len(names)} identical repeats' in log,'duplicates')
    check(f'PASS kernel replay, {len(order)} modules, {len(names)} declarations, {len(proofs)} theorem declarations' in log,'replay totals')
    check({m for m,n in dec}==set(files),'inventory modules')
    for m in files:
        check(f'\n{m}  {sum(x==m for x,y in dec)} declarations' in log,'replay '+m)
    statements=log.split('MAIN BEGIN',1)[1].split('MAIN END',1)[0].strip()
    check(statements==read(d/'verification/statements.txt').strip(),'statement export')
    print('PASS modules',len(files),'names',len(names),'theorems',len(proofs),'rows',len(dec),'public',len(checks),'axioms',sorted(used))
    return (sorted(dec),sorted(thm),sorted(ax),statements)
def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--rebuild',action='store_true')
    a.add_argument('--bin',type=Path,default=os.getenv('LEAN_BIN','bin'))
    a.add_argument('--packages',type=Path,default=os.getenv('LEAN_PACKAGES','packages'))
    args=a.parse_args()
    manifest()
    ref=inspect(root/'Lean')
    run=[sys.executable,'-B','-X','utf8']
    test=subprocess.run([*run,root/'check_cases.py'],capture_output=True,encoding="utf8")
    check(test.returncode==0 and not test.stderr,test.stderr)
    check(test.stdout.strip()==read(root/'复算结果.txt').strip(),'independent results differ')
    print(test.stdout.rstrip())
    demo=json.loads(read(root/'示例配额.json'))
    regenerated=subprocess.run([*run,root/'check_cases.py','--k',demo['k']],capture_output=True,encoding='utf8')
    check(not regenerated.stderr and regenerated.returncode==0 and json.loads(regenerated.stdout)==demo,'example JSON')
    slots=[(int(i),int(v)) for i,v in demo['blocks_count_and_quota']]
    n=int(demo['n'])
    check(sum(i for i,v in slots)==int(demo['k']) and 2*sum(i*v for i,v in slots)==n*(n-1),'sample counts')
    print("PASS exact 6-block example JSON")
    if args.rebuild:
        exe=args.bin.resolve()/('lean.exe' if os.name=='nt' else 'lean')
        pk=args.packages.resolve()
        check(exe.is_file() and pk.is_dir(),'set --bin and --packages')
        here=root.parent/'work'
        here.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=here,prefix='repeat-r49-') as temp:
            d=Path(temp)/'Lean'
            shutil.copytree(root/'Lean',d,ignore=shutil.ignore_patterns('.lake','verification','__pycache__','*.olean'))
            env=dict(os.environ,PATH=str(exe.parent)+os.pathsep+os.environ['PATH'],LEAN_NUM_THREADS='1',
                     PYTHONUTF8='1',TMP=temp,TEMP=temp,TMPDIR=temp)
            if os.name=='nt':run.append(d/'windows_limit.py')
            print("Rebuilding sequentially, with a fresh object directory and a separate replay process.",flush=True)
            result=subprocess.run([*run,d/'verify.py','--packages',pk,'--record'],env=env,
                                  capture_output=True,encoding='utf8')
            check(result.returncode==0 and not result.stderr,(result.returncode,result.stderr,result.stdout[-2000:]))
            check(inspect(d)==ref,'rebuild inventory differs')
            print("PASS comparison against recorded inventory")
    print("PASS R49-T5B3")
if __name__=='__main__':main()
