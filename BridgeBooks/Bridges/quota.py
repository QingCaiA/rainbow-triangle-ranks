"""Random access to an explicit forcing histogram, using only integer arithmetic.

This supplement uses a conservative integer order. The formal theorem in
Rainbow/ExactTarget.lean uses the exact logarithmic floor instead.
Runs are (number of consecutive colours, required number of undirected edges).
The fine palette uses both lists of left boundaries, with coincident starts
charged only on the first side. Inspect the mathematics before reusing the code.
"""
import argparse
from math import isqrt
import json
def require(condition,reason):
    if not condition:raise ValueError(reason)

def cube_root(n):
    low=0;high=1 << ((n.bit_length()+2)//3+1)
    while high-low>1:
        m=(low+high)//2
        if m**3<=n:low=m
        else:high=m
    return low

def cost():
    # Two D8 copies. The auxiliary pack routine allows 8+8^2 losses.
    s=72;h=s+10
    sp=5*h**2+2*(h+2)
    rad=50*h**2+3*h+7
    loss=1+2*((h+1)+(h+1)*sp)+2*(3*h+1)
    q=12+(2*h+1)+sp+rad+4*h*loss
    base=2*q+q*(1+2*(2*q)**2)+2*(2*q)*(2*q)+2*q*(2*q)
    row=2*q+2*(100*q)**2+(13*q+17)*(2*q)
    both=2*(row+2*q*(2*q))
    residual=16*both+16*(2*q+6*q*(2*q)**2)
    discard=(100*q)**2*2*4*(10*q*q+1)
    prune=4*q+2*((100*q)**2*(100*q**2)*(2*q)+200*q**3)
    Q=prune+2*(2*base+1)
    T=10*(residual+discard)
    bill=4*Q+T+8*(4*h+32*(h+1)*(2*h+1))+5
    H=bill+10*s
    P=8*(H+1)
    L=16*P**2
    # Three-page book. B2 width, price, range_budget and Bridge.cost.
    q=8
    width=100*(q+1)
    R=24*width*q+2*(4*width**2+14*width+100*width**3+1)+3
    z=8*width
    D=(16*R)**2
    J=6*L+27*4*D*(1+16**2)*(5+1)**2+27*2*D*16+5*D+1
    return dict(h=h,Q=Q,T=T,bill=bill,H=H,P=P,L=L,R=R,z=z,D=D,J=J)

def counts(runs):
    return sum(m for m,_ in runs),sum(m*w for m,w in runs)
def coarse(p,total,start):
    used,cost=counts(start)
    require(used<p and cost<=total,'coarse budget')
    q,r=divmod(total-cost,p-used)
    result=[(m,w) for m,w in [*start,(r,q+1),(p-used-r,q)] if m]
    require(counts(result)==(p,total) and all(m>0 and w>0 for m,w in result),'positive runs')
    return result
def by_label(runs,i):
    edge=0
    for m,w in runs:
        if 0<=i<m:return edge+i*w,w
        i-=m;edge+=m*w
    raise IndexError(i)
def locate(runs,edge):
    # returns label, offset and remaining length in this coarse interval
    label=0
    for m,w in runs:
        if 0<=edge<m*w:
            i,r=divmod(edge,w)
            return label+i,r,w-r
        label+=m;edge-=m*w
    raise IndexError(edge)
def entry(left,right,k,i):
    """Return (quota, projection to D8 label, projection to book label)."""
    require(0<=i<k,'fine label outside [0,k)')
    p=counts(left)[0];q=counts(right)[0]
    require(p+q<=k,'insufficient fine palette')
    if i<p:
        a,b=by_label(left,i)
        j,_,w=locate(right,a)
        return min(b,w),i,j
    if i<p+q:
        a,b=by_label(right,i-p)
        j,r,w=locate(left,a)
        return (min(b,w) if r else 0),j,i-p
    return 0,0,0

def make(k):
    """Uses the finite Sizes and book inequalities, not an eventual threshold oracle."""
    c=cost()
    require(k>=4,'k is too small')
    p=k//2
    m=k.bit_length()
    x=cube_root(k//m)
    y=cube_root(p//p.bit_length())
    n=k*x//c['J']
    require(n>=2*k and y>=1,'outside this sufficient range: increase k')
    total=n*(n-1)//2
    a=(p+y-1)//y
    b=p//c['P']
    d=isqrt(b*a)+1
    A=n*n//p+1
    checks={
        'slots':1<=a<=b<=p and a<=d and c['H']*b<p//4,
        'caps':max(b,d,n)<=A<=min(b*b,d*d),
        'medium':n*n*b<=b**4,'tiny':n*n*a<=d**4,
        'width':a*n<=b*b and d*d<=4*b*a,
        'logarithmic':A*(1+n.bit_length())<=b*a,
    }
    R,D,z=c['R'],c['D'],c['z']
    g=p//(4*R)
    checks.update({
        'grid':4*R*(4+z+z**3)<=p and n**3*D**3<=p**4,
        'book_caps':A<=g*g and A*n<=g**3 and n**3<=g**4,
        'book_mass':R*g**2<(p//2)*g,
        'book_cost':4*D*(1+16**2)*6**2*n**2<=p**3 and 2*D*16*n<=p*p,
    })
    for name,ok in checks.items():require(ok,'failed numeric hypothesis: '+name)
    left=coarse(p,total,[(p//4,a),(p//2-p//4,b)])
    right=coarse(p,total,[(p//2,g)])
    require(all(w<=A for _,w in left+right),'quota cap')
    return dict(k=k,p=p,n=n,edges=total,a=a,b=b,d=d,A=A,book_cap=g,
                constants=c,checks=checks,left=left,right=right)
def samples(hist):
    k,p=hist['k'],hist['p']
    ids={0,1,p-1,p,p+1,2*p-1,k-1}
    for init,runs in [(0,hist['left']),(p,hist['right'])]:
        pos=init
        for m,w in runs:
            ids.update([pos,pos+m-1])
            pos+=m
    return [[i,*entry(hist['left'],hist['right'],k,i)] for i in sorted(ids)]
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    g=parser.add_mutually_exclusive_group()
    g.add_argument('--k',type=int)
    g.add_argument('--power',type=int,default=2048,help='use k = 2^power (default 2048)')
    parser.add_argument('--label',type=int)
    parser.add_argument('--json',action='store_true')
    args=parser.parse_args()
    h=make(args.k if args.k is not None else 2**args.power)
    if args.label is not None:
        print(entry(h['left'],h['right'],h['k'],args.label))
    elif args.json:
        print(json.dumps(h|{'samples':samples(h)},indent=1))
    else:
        print('digits of k, n and J:',len(str(h['k'])),len(str(h['n'])),len(str(h['constants']['J'])))
        print('all numeric checks passed:',', '.join(h['checks']))
        print('coarse runs:',len(h['left']),len(h['right']))
        print('Use --json for the compact description, --label i for an individual quota and both maps.')

