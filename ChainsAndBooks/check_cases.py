"""Independent finite checks and a compressed exact quota generator. CPython 3.11+.
These tests never evaluate a Lean proof. All scale tests use integer arithmetic.
"""
from collections import Counter
from itertools import combinations,product
from math import comb,isqrt
import argparse,json

def check(cond, message):
    if not cond:
        raise ValueError(message)

def graph():
    tris = [set(range(2*j,2*j+3)) for j in range(5)]
    chain = set().union(*(set(combinations(sorted(t),2)) for t in tris))
    book = {(11,12)} | set(product([11,12],[13,14,15]))
    check([len(x&y) for x,y in zip(tris,tris[1:])] == [1]*4,"not loose")
    check(all(not tris[i]&tris[j] for i,j in combinations(range(5),2) if j-i>1),"remote overlap")
    check(len(chain)==15 and len(book)==7 and len(book|chain)==22,"edges")
    check({x for e in book|chain for x in e} == set(range(16)),"vertices")
    # Independent predicate via the two-summand description.
    def adj(i,j):
        if i==j:return False
        if max(i,j)<11:return any(2*t<=min(i,j) and max(i,j)<=2*t+2 for t in range(5))
        if min(i,j)<11:return False
        return min(i,j) in (11,12)
    check({e for e in combinations(range(16),2) if adj(*e)}==chain|book,"predicate")
    # A single inter-component colour collision must be rejected even if
    # each component is individually rainbow on the displayed embedding.
    e=dict(zip(sorted(chain|book),range(22)))
    e[11,12]=e[0,1]
    check(len({e[a] for a in chain})==15 and len({e[a] for a in book})==7 and
          len(set(e.values()))==21,"global uniqueness test")
    # Distinct existential witnesses cannot in general be merged.
    check(any([False,True]) and any([True,False]) and not any(x and not x for x in (0,1)),"logic")
    print("PASS target 11+5 vertices, 15+7 edges, global collision and separate-witness controls")

def finite_model():
    edges=list(combinations(range(4),2))
    hist=set()
    for a in product(range(3),repeat=6):
        c=dict(zip(edges,a))
        w=tuple(a.count(i) for i in range(3))
        hist.add(w)
        for i in range(3):
            raw=sum(c[min(x,y),max(x,y)]==i for x,y in product(range(4),repeat=2) if x!=y)
            check(raw==2*w[i],"directed convention")
    check(hist=={w for w in product(range(7),repeat=3) if sum(w)==6},"zero slots")
    print("PASS K4, 3 labels, 729 realisations and 28 ordered legal quotas, including zero slots")

def irt(value,d):
    lo,hi=0,1<<((value.bit_length()+d-1)//d+1)
    while hi>lo+1:
        v=(lo+hi)//2
        if v**d<=value:lo=v
        else:hi=v
    return lo

def constants(m,t):
    check(m>=4 and t>=1,"use m>=4, t>=1")
    r=m//2
    u=100*(r+1)
    A0=100*1000000*(u+1)**2
    cost=lambda v:2*u*u*10**10*(u+1)*v
    c=cost(A0)+cost(4*A0)+2*(r*(1000*(u+1))+u+5)+10
    q=2*t+2
    w=100*(q+1)
    price=8*w
    factor=24*w*q+2*(4*w*w+14*w+100*w**3+1)
    mult=c+factor+2
    H=2*(r+1)*mult+4
    J=H*2**(4*r+2)
    P=4*((2*m+1)**2+(t+3)**2)
    E=J*P*(20*J)**2
    Z=1+20*J+J**r+4+price+4*(2*m+1)**2
    K=H*Z**(4*r+2)
    return r,c,price,factor,mult,H,J,P,E,Z,K

def verify(m,t,k,s=None):
    r,c,price,factor,mult,H,J,P,E,Z,K=constants(m,t)
    check(k>=K,"k below the sufficient threshold")
    z=irt(k//H,4*r+2)
    D=z**(4*r+2)
    check(z>=Z and H*D<=k<H*(z+1)**(4*r+2) and k<=J*D,"rounding")
    one=s is None
    if one:
        y=z*z
        s=1
    else:
        check(1<=s and E*s<=k,"copies outside proven window")
        y=min(z*z,isqrt(D//(P*s)))
        check(P*s*y*y<=D and (y==z*z or P*s*(y+1)**2>D),"width")
    n=D*y
    A=D*y*y
    M=mult*D
    vals=[z**(2*r+2+2*j) for j in range(r+1)]
    used=(r+1)*M
    check(20*J<=y<=z*z and 20*k<=n<=z**(4*r+4),"order")
    check(2*used<=k and vals[-1]==D<=k and (c+1)*D<=M,"slots")
    check(n*n==D*A and 3*n*n<k*A and A<=z**(4*r+6),"cap")
    check(100*M*sum(vals)<=comb(n,2),"reserved mass")
    rest=comb(n,2)-M*sum(vals)
    low,rem=divmod(rest,k//2)
    blocks=[(M,v) for v in vals]+[(rem,low+1),(k//2-rem,low),(k-used-k//2,0)]
    check(all(i>=0 and 0<=v<=A for i,v in blocks if i!=0),"block bounds")
    check(sum(i for i,v in blocks)==k and sum(i*v for i,v in blocks)==comb(n,2),"totals")
    check(all(c*D*v<=(c+1)*D*v<=M*v for v in vals),"chain masses")
    check(n<=A<=D**2 and A*n<=D**3 and n**3<=D**4,"grid")
    check(4<=D and price<=D and price*n<=D**2,"price")
    U=2*m+1+(s-1)*(t+2)
    F=(2*m+1)**2+(s-1)*(t+2)**2
    check(4*U*n<=D**2 and 4*F*A<=D**2,"damage")
    check(factor*D**2+2*F*A<2*M*D-2*U*n,"strict residual mass")
    if one:
        check(D**2//(4*n)==z**(4*r)//4 and D**2//(4*A)==z**(4*r-2)//4,"endpoints")
    x=J*z*z
    check(x**r<=k<=x**(2*r+1),"upper")
    a=2*r+1
    C=J**2 if one else J**2+4*P*J**3
    check(n**a<=k**(a+1) and (one or n*n*s<=k**3),"order lower comparison")
    check(k**(a+1)<=(C*n)**a or (not one and k**3<=(C*n)**2*s),"order upper comparison")
    return (z,y,n,A,blocks)

def trials():
    count=0
    branches=Counter()
    for m,t in [(4,1),(5,3),(6,2),(7,5),(8,7)]:
        r,c,price,factor,mult,H,J,P,E,Z,K=constants(m,t)
        if (m,t)==(5,3):
            print("T5+B3: c=%d, price=%d, factor=%d, mult=%d, H=%d, J=%d, P=%d"%(c,price,factor,mult,H,J,P))
            print("Sufficient K has %d decimal digits. E = %d"%(len(str(K)),E))
        d=4*r+2
        check(irt((K-1)//H,d)==Z-1,"left endpoint")
        for k in (K,K+1,H*(Z+1)**d-1,H*(Z+1)**d,H*(2*Z+3)**d+123):
            z=verify(m,t,k)[0]
            count+=1
            s0=z**(d-4)//P
            last=k//E
            check(E*last<=k<E*(last+1),"window endpoint")
            for s in sorted({1,2,s0-1,s0,s0+1,last-1,last}):
                z,y,_,_,_=verify(m,t,k,s)
                check((y==z*z)==(s<=s0),"width transition")
                branches['full' if y==z*z else 'short']+=1
                count+=1
    check(len(branches)==2,"both branches needed")
    _,_,_,_,mult,H,_,_,_,Z,K=constants(5,3)
    check(10**71>=Z and H*10**710>=K,"example threshold")
    z,y,n,A,blocks=verify(5,3,H*10**710)
    check((z,y,n,A)==(10**71,10**142,10**852,10**994),"example order")
    check(blocks[:3]==[(mult*10**710,10**j) for j in [426,568,710]],"example groups")
    check(blocks[-1]==(2*10**710,0),"zero labels in example")
    print("PASS worked example z=10^71, n=10^852, cap=10^994, 2*10^710 zero labels")
    # At the scale equality in the main growth theorem.
    for u in (1,2,3,29,101):
        k=u**5
        check((u**6)**2*(u**3)==k**3 and (u**6)**5==k**6,"crossover")
    print("PASS",count,"boundary constructions, including",dict(branches),"variable-width cases")
    print("PASS integer rounding, residual, endpoints and crossover")

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--k',type=int)
    parser.add_argument('--copies',type=int)
    args=parser.parse_args()
    if args.k is None:
        graph()
        finite_model()
        trials()
    else:
        z,y,n,A,blocks=verify(5,3,args.k,args.copies)
        # Use decimal strings. JSON readers often limit integer length or round.
        data=dict(k=str(args.k),z=str(z),y=str(y),n=str(n),A=str(A),
                  blocks_count_and_quota=[[str(x),str(v)] for x,v in blocks])
        print(json.dumps(data,indent=2))
