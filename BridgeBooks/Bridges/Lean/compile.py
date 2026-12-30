"""Offline, serial. Each start compiles the pinned prefix into a new directory.
For a staged build, finish checks every prefix receipt before compiling the rest."""
from pathlib import Path
import sys,os,hashlib,re,subprocess,json,time,argparse
root=Path(__file__).resolve().parent
old=Path.home()/'Documents/Codex/2026-12-12'
def read(p):return p.read_text('utf-8-sig')
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def dump(p,d):p.write_bytes((json.dumps(d,ensure_ascii=False,indent=1)+'\n').encode())
def check(v,d):
    if not v:raise ValueError(d)
def locked():
    return {f:H(root/f) for f in ['lean-toolchain','lake-manifest.json','lakefile.toml','base.json','compile.py','Replay.lean','Trace.lean','Independent.lean']}
def files():
    return {'Rainbow.'+p.stem:p for p in sorted((root/'Rainbow').glob('*.lean'))}|{'Rainbow':root/'Rainbow.lean'}
def check_src(p):
    s=read(p)
    check(not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|native_decide|ofReduce\w*|implemented_by|extern|run_cmd|run_tac|proof_wanted|trustCompiler|implementedBy|debug_skipKernelTC)\b',s),p)
    deps=[]
    for d in re.findall(r'^import (\S+)',s,re.M):
        if d.startswith('Rainbow.'):deps.append(d)
        else:check(d.split('.')[0] in ['Mathlib','Lean','Init','Std','Batteries','Qq','Aesop'],d)
    return deps
def setup(parser):
    parser.add_argument('--bin',type=Path,default=old/'github-4/work/lean-4.19.0-windows/bin')
    parser.add_argument('--packages',type=Path,default=old/'github-2/work/lean/.lake/packages')
def environment(args,build,tmp):
    exe=args.bin.resolve()/('lean.exe' if os.name=='nt' else 'lean')
    pkgs=json.loads(read(root/'lake-manifest.json'))['packages']
    dirs=[(args.packages/p['name']).resolve() for p in pkgs]
    check(len(dirs)==9 and exe.is_file(),(dirs,exe))
    paths=[build]+[p/'.lake/build/lib/lean' for p in dirs]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS="1",GIT_OPTIONAL_LOCKS='0',TEMP=str(tmp),TMP=str(tmp),TMPDIR=str(tmp))
    return exe,env,list(zip(dirs,pkgs))
def command(cmd,env,log,cwd=root,quiet=False):
    r=subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,encoding='utf-8')
    text=r.stdout.rstrip()
    log.append({'cmd':list(map(str,cmd)),'cwd':str(cwd),'exit':r.returncode,'stderr':r.stderr,'out':text})
    check(r.returncode==0 and not r.stderr and not (quiet and text) and
          not any(t in text for t in ('warning:','error:','PANIC','uncaught exception')),log[-1])
    return text
def initial(args):
    dest=args.directory.resolve()
    dest.mkdir(parents=True,exist_ok=False)
    tmp=dest/'tmp'
    tmp.mkdir()
    build=dest/'objects'
    (build/'Rainbow').mkdir(parents=True)
    exe,env,dirs=environment(args,build,tmp)
    pin=json.loads(read(root/'base.json'))
    f=files()
    rec={'lock':locked(),'lean':H(exe),'commands':[],'modules':{}}
    logs=rec['commands']
    ver=command([exe,'--version'],env,logs)
    check('version 4.19.0,' in ver and '6caaee842e94' in ver,ver)
    for d,p in dirs:
        check(command(['git','rev-parse','HEAD'],env,logs,d)==p['rev'],d)
        check(command(['git','status','--porcelain','--untracked-files=no'],env,logs,d)=='',d)
    print(ver, 'PINNED',len(dirs),flush=True)
    for i,(stem,digest) in enumerate(pin.items(),1):
        name='Rainbow.'+stem
        src=f[name]
        deps=check_src(src)
        check(H(src)==digest and set(deps)<=rec['modules'].keys(),(name,digest,deps))
        rel=src.relative_to(root)
        obj=build/rel.with_suffix('.olean')
        check(not obj.exists(),name)
        command([exe,'-j1','-DwarningAsError=true','-o',obj,rel],env,logs,quiet=True)
        check(H(src)==digest,name)
        rec['modules'][name]=[digest,H(obj)]
        print(i,name,flush=True)
        if i%10==0:dump(dest/'partial.json',rec)
    check(rec['lock']==locked(),'lock drift')
    dump(dest/'prefix.json',rec)
    print('PASS prefix',len(rec['modules']),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    setup(p)
    p.add_argument('directory',type=Path)
    initial(p.parse_args())

