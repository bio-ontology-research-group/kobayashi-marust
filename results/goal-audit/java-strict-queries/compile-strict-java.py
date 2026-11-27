from pathlib import Path
import subprocess
root=Path.cwd(); out=Path('/mnt/data2/leechuck/km-work/strict-reasoner-java-classes');out.mkdir(exist_ok=True)
repo=Path.home()/'.m2/repository'
jars=[]
for p in repo.rglob('*.jar'):
 s=str(p.relative_to(repo))
 if '/net/sourceforge/owlapi/' in str(p):
  if p.parent.name in ['5.5.1','5.0.1','5.0.0','1.4.5.519']:continue
 if 'edu/stanford/protege/' in s and p.parent.name.startswith('6.'):continue
 if 'slf4j' in s and p.parent.name not in ['1.7.36']:continue
 if '/guava/10.0.1/' in str(p):continue
 jars.append(p)
cp=':'.join(map(str,jars));(out/'classpath.txt').write_text(cp)
sources=list((root/'protege/src/main/java').rglob('*.java'))
raise SystemExit(subprocess.run(['javac','-J-Xmx1g','--release','11','-cp',cp,'-d',str(out)]+list(map(str,sources))).returncode)
