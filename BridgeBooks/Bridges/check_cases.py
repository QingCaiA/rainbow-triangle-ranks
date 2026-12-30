"""Finite cross-checks only. No Lean theorem imports or assumes the output."""
from pathlib import Path
from itertools import combinations,product,permutations
from collections import Counter
import json,re
from quota import make,entry,counts,samples,coarse,require

home=Path(__file__).resolve().parent
def norm(a,b):return min(a,b),max(a,b)
def graph():
    triangles=[(0,1,2),(0,3,4),(5,6,7)]
    d={norm(a,b) for t in triangles for a,b in combinations(t,2)}|{(0,5)}
    blocks=[d,{(a+8,b+8) for a,b in d},{(16,17)}|{(a,b) for a in (16,17) for b in (18,19,20)}]
    edges=set.union(*blocks)
    text=(home/'Lean'/'Rainbow.lean').read_text('utf8').split('def edges21',1)[1].split('def G21',1)[0]
    literal=[(int(a),int(b)) for a,b in re.findall(r'\((\d+),(\d+)\)',text)]
    require(len(literal)==len(edges)==27 and set(literal)==edges,'edge list')
    require([len(b) for b in blocks]==[10,10,7],'block counts')
    require(sorted(set(x for e in edges for x in e))==list(range(21)),'vertices')
    sets=[]
    for m in range(256):
        q={i for i in range(8) if (m>>i)&1}
        adj={i:{j for j in range(8) if norm(i,j) in d} for i in range(8)}
        if any(len(q&row)>1 for row in adj.values()):continue
        left=set(range(8))-q
        while left:
            leaf=next((x for x in left if len(adj[x]&left)<=1),None)
            if leaf is None:break
            left.remove(leaf)
        if not left:sets.append(sorted(q))
    require(sets==[[0,5]],'open forest transversal')
    # An actual colouring (not a forcing vector) where the two displayed copies
    # collide in exactly one colour and the displayed book is disjoint.
    Y={0,5,8,13,16}; outside=sorted(set(range(21))-Y)
    def c(x,y):
        if {x,y}<=Y:return 0
        if x in Y or y in Y:return 1+outside.index(x if y in Y else y)
        return 17+outside.index(max(x,y))
    labels=[{c(*e) for e in block} for block in blocks]
    require([len(l) for l in labels]==[10,10,7] and labels[0]&labels[1]=={0},'shared colour')
    require(labels[2].isdisjoint(labels[0]|labels[1]),'book collision')
    require(all(len({c(v,y) for y in Y})==1 for v in outside),'row constancy')
    require(all(c(u,v)==c(u,w) for u in outside for v in outside for w in outside if max(v,w)<u),'largest external vertex')
    quota=Counter(c(x,y) for x,y in combinations(range(21),2))
    require(sum(quota.values())==210 and quota[17]==0,'exact count')
    def other(x,y):
        if norm(x,y)==(1,3):return c(8,13)
        if norm(x,y)==(8,13):return c(1,3)
        return c(x,y)
    require(Counter(other(x,y) for x,y in combinations(range(21),2))==quota,'swap must preserve counts')
    require((1,3) not in edges and (8,13) in edges and len({other(*e) for e in edges})==27,'swapped drawing')
    print('PASS 21 vertices / 27 edges. Open forest transversals of D8:',sets)
    print('PASS local example. K21, labels 0..32, exact quotas:',[quota[i] for i in range(33)])
    print('Displayed component palettes:',[sorted(l) for l in labels])
    print('PASS fixed drawing, same exact quotas. Swap (1,3) and (8,13): 26 to 27 distinct colours.')
    return blocks

def blocking():
    fails=[None]*4
    locked=0;total=0
    rows={}
    for n in (4,5):
        for x,b,d,e in product(range(n),repeat=4):
            # colours of v-y,v-z,y-z,w-y. Exclude colour zero.
            miss=not (len({x,b,d,e})==4 and 0 not in {x,b,d,e})
            a=(miss,x!=0,0 not in (b,d) and b!=d and x not in (b,d),e not in (b,d))
            goal=e in (0,x)
            rows.setdefault(tuple(map(int,(*a,goal))),[n,x,b,d,e])
            if all(a):
                require(goal,'bad column')
                locked+=1
            total+=1
            for j in range(4):
                if not goal and all(a[:j]+a[j+1:]) and fails[j] is None:fails[j]=[x,b,d,e]
    require(all(fails),'missing one-factor failures')
    trial=json.loads((home/'核验'/'条件试算.json').read_text('utf8'))
    require(rows=={tuple(u['facts']):u['test'] for u in trial['rows']},'trial mismatch')
    for k in ['MathAtlas','AgentAtlas','MathModules']:
        require([z['needs'] for z in trial['guards'][k]['candidates']]==[trial['guards']['scope']['names'][:4]],'guards')
        require(trial['independent'][k]['joint_bindings']==[],'independent')
        require(trial['joint'][k]['joint_bindings']==[{'向量':'合'}],'shared')
        require({'terms':{'k':1,'lnk':-1,'X':-3},'equals':0} in trial['balance'][k]['candidates'],'scale relation')
    print('PASS local cases',total,'antecedent',locked,'one-factor failures',fails)

def refine():
    # Verify the interval-start formula on all positive coarse pairs with 1..4 slots,
    # then use every permutation of the 6 edge units to test the marginal claims.
    tables=[]
    for m in range(1,5):
        for split in combinations(range(1,6),m-1):
            breaks=(0,*split,6)
            weights=tuple(b-a for a,b in zip(breaks,breaks[1:]))
            tables.append([(1,w) for w in weights])
    pairs=realizations=0
    for L,R in product(tables,repeat=2):
        p,q=len(L),len(R);k=p+q
        w=[entry(L,R,k,i) for i in range(k)]
        require(sum(u for u,i,j in w)==6 and w[p][0]==0,'fine total or tie')
        require(sum(1 for n,i,j in w if n)>0,'empty refinement')
        for side,runs in [(1,L),(2,R)]:
            require([sum(t[0] for t in w if t[side]==i) for i in range(len(runs))]==[z for _,z in runs],'projection')
        tags=tuple(i for i,t in enumerate(w) for _ in range(t[0]))
        for perm in set(permutations(tags)):
            for side,runs in [(1,L),(2,R)]:
                actual=Counter(w[t][side] for t in perm)
                require(all(actual[i]==z for i,(_,z) in enumerate(runs)),'realization')
            realizations+=1
        pairs+=1
    print('PASS refinement on all positive compositions of 6 of length at most 4:',pairs,'pairs,',realizations,'realizations')
def large():
    for k in [2**2048,2**2048+1]:
        h=make(k);p=h['p']
        require(counts(h['left'])==counts(h['right'])==(p,h['edges']),'mass')
        require(all(h['checks'].values()),'scale')
        for i,w,l,r in samples(h):
            require(0<=i<k and 0<=l<p and 0<=r<p and 0<=w<=h['A'],'sample')
        require(entry(h['left'],h['right'],k,p)[0]==0,'boundary zero')
        if k%2:require(entry(h['left'],h['right'],k,k-1)[0]==0,'padding zero')
        print('PASS integer certificate, k=2^2048 +',k%2,'digits(n)=',len(str(h['n'])),'ranges',len(h['left']),len(h['right']))
    h=make(2**2048)
    ref=(home/'核验'/'配额样例.json')
    require(json.loads(ref.read_text('utf-8-sig'))==json.loads(json.dumps(h|{'samples':samples(h)})),'archived example')

if __name__=='__main__':
    graph()
    blocking()
    refine()
    large()
