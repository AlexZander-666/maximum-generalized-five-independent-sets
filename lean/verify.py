"""Cold build and kernel replay of the local modules using an existing dependency cache."""
from pathlib import Path
import re, os, json, hashlib, subprocess, sys
os.chdir(Path(__file__).resolve().parent)
P=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path('.lake/packages').resolve()
os.environ.update(LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_OPTIONAL_LOCKS='0')
def run(*args):
 r=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 if r.returncode: print(r.stdout,flush=True)
 r.check_returncode()
 return r.stdout
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def snap():return {str(f):digest(f) for f in sorted(Path('.').iterdir()) if f.is_file()}
initial=snap()
version=run('lean','--version')
if not version.startswith('Lean (version 4.33.1,'):raise ValueError(version)
print(version,flush=True)
build=Path('.lake/build/lib/lean')
build.mkdir(exist_ok=False,parents=True)
deps=[]
for x in json.loads(Path('lake-manifest.json').read_bytes())['packages']:
 d=P/x['name']
 if run('git','-C',d,'rev-parse','HEAD').strip()!=x['rev'] or run('git','-C',d,'status','--porcelain','--untracked-files=no').strip():raise ValueError(x['name'])
 print(x['name'],x['rev'])
 deps.append(str(d/'.lake/build/lib/lean'))
os.environ['LEAN_PATH']=os.pathsep.join([str(build.resolve())]+deps)
mods=[]
def check(m):
 if m in mods:return
 src=Path(m+'.lean')
 for dep in re.findall(r'^import (\w+)$',src.read_text(),re.M):
  if Path(dep+'.lean').exists():check(dep)
 print('Checking',src,initial[str(src)],flush=True)
 out=run('lean','-j1','-DwarningAsError=true','-o',build/(m+'.olean'),src)
 print(out,end='',flush=True)
 if m=='Audit':
  expected=re.findall('^#print axioms (\\S+)$',src.read_text(),re.M)
  got=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",out,re.M)
  if [n for n,a in got]!=expected or not expected or len(set(expected))!=len(expected):raise ValueError('missing or duplicate declaration')
  for n,a in got:
   if {s.strip() for s in a.split(',') if s.strip()}-{'propext','Classical.choice','Quot.sound'}:raise ValueError(n)
  print('Audited',len(got),'declarations',flush=True)
 mods.append(m)
check('Audit')
if set(mods)!={p.stem for p in Path('.').glob('*.lean')}:raise ValueError('orphan module')
for m in mods:
 out=run('leanchecker','--verbose',m)
 if out.strip()!='replaying '+m:raise ValueError(out)
 print(out.strip(),'exit=0',flush=True)
if initial!=snap():raise ValueError('sources changed')
print('PASS',len(mods),'modules')
