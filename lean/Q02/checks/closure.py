import sys,re,os
roots={'EthLib':sys.argv[1],'PolyFun':sys.argv[2]}
seen=[];vis=set()
def path(m):
    r=m.split('.')[0]
    return os.path.join(roots[r],m.replace('.','/')+'.lean') if r in roots else None
def dfs(m):
    if m in vis: return
    vis.add(m); p=path(m)
    if not p: return
    for l in open(p):
        mm=re.match(r'\s*(?:public\s+)?import\s+(?:all\s+)?(\S+)',l)
        if mm: dfs(mm.group(1))
    seen.append(m)
for m in sys.argv[3:]: dfs(m)
print('\n'.join(seen))
