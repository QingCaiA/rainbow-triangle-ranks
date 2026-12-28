"""独立读取 JSONL，用每层需求人数和精确整数幂交叉检查。
不导入生成器。不推断未枚举实例的真实性。"""
from pathlib import Path
from math import comb
from collections import Counter
import json,sys

def insist(flag, text):
    if not flag:
        raise ValueError(text)

def price_by_level(L,f,x):
    h=max(L)
    solo=x**(h+1 if h%2==0 else h)
    costs=[solo]
    for j in range(2,7):
        used=sum(l>=2*j-1 for l in L)
        if used and used+f>=2:
            costs.append((f+used)*x**(2*j+1))
    return max(costs)

def run(path):
    seen=set()
    sizes=Counter()
    checks=0
    for z,line in enumerate(path.read_text("utf8").splitlines(),1):
        L,f,r,b,terms=json.loads(line)
        insist(1<=len(L)<=5 and L==sorted(L,reverse=True) and 3<=min(L)<=max(L)<=11,z)
        insist(0<=f<=3 and (max(L)>=4 or len(L)+f>=2),z)
        key=(tuple(L),f)
        insist(key not in seen,z)
        seen.add(key)
        sizes[len(L)]+=1
        # Test rank via existence of a length 2j or the multiplicity rule.
        levels=[j for j in range(2,7) if max(L)>=2*j or
                 (max(L)>=2*j-1 and sum(l>=2*j-1 for l in L)+f>=2)]
        insist(r==max(levels) and 2*b-1<=max(L)<=2*b,z)
        expected=[[1,2*r+1]]
        for j in range(r,1,-1):
            count=sum(2*j-1<=l<=2*j for l in L)
            before=sum(l>2*j for l in L)
            expected.extend([[v+f,2*j+1] for v in range(before+1,before+1+count)])
        insist(terms==expected,z)
        for x in (1,2,3,5,17,257):
            lhs=max(p*x**a for p,a in terms)
            rhs=price_by_level(L,f,x)
            insist(lhs==rhs,z)
            for t in (0,1,7,1000000):
                values=[(t+1)*x**b]+[p*x**a for p,a in terms]
                cap=max(rhs,(t+1)*x**b)
                insist(all(v<=cap for v in values) and any(v>cap-1 for v in values),z)
                checks+=1
        if min(L)==max(L):
            j=L[0]//2 if len(L)+f==1 else b
            insist((len(L)+f,2*j+1)==tuple(terms[-1]),z)
    for m in range(1,6):
        insist(sizes[m]==4*comb(m+8,m)-int(m==1),m)
    print("PASS",len(seen),"profiles",checks,"integer boundary tests",dict(sizes))
    for q in range(2,65):
        k=q**12
        s=q**3
        insist((q**16)**3==k**4 and (q**16)**2*s<=k**3,"bridge plateau")
        insist((q**15)**3*s==k**4 and q**16>q**15,"forbidden cap")
        k=q**35
        m=q**7
        for kind,x,j in (("A",q**5,5),("B",q**4,7)):
            def weight(y):
                return max(y**7,m*y**j,y**4)
            insist(weight(x)==k<weight(x+1),kind)
        for r in range(2,11):
            for d,b,pure in ((2*r+1,r,False),(2*r+1,r+1,True),(2*r+3,r+1,False)):
                # x=q at the boundary. The exceptional single odd row has S=1.
                k=q**(d if pure else 2*d)
                S=k//q**d
                T=k//q**b
                insist(S*q**d==T*q**b==k and (T-1)**d<S**b*k**(d-b)<(T+1)**d,"phase")
    print("PASS q=2..64, bridge gap, two distinct mixed profiles, 1701 phase identities")
    print("Only arithmetic and finite schedule encodings checked. No host threshold was enumerated.")
if __name__=="__main__":
    run(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("前缀证书.jsonl"))

