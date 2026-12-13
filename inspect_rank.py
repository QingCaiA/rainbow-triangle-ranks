"""Graph diagnostics only. No result from this program is used by Lean.
graph, edges, ladder and samples are adapted from QingCaiA/rainbow-coherent-cores,
556e2bab3cccbe0bee821fff1ee0ef7c1fad3c63, inspect_graph.py (MIT).
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import argparse
import json
import random

def graph(n, edges):
    adj = [set() for _ in range(n)]
    for x,y in edges:
        if not (0 <= x < n and 0 <= y < n and x != y):
            raise ValueError("Expected a simple graph on 0,...,n-1")
        adj[x].add(y)
        adj[y].add(x)
    return adj


def edges(A):
    return [(x,y) for x,s in enumerate(A) for y in sorted(s) if x<y]


def ladder(n):
    kept=[x for x in range(14*(n+1)+1) if not x or (x-1)%7<=3 or
          ((x-1)//7)%2 or (x-1)//7 in (0,2*n)]
    lab={x:i for i,x in enumerate(kept)}
    E=[]
    for x in kept[1:]:
        i,d=divmod(x-1,7)
        p=1+7*max(0,i+i%2-2) if not d else 1+7*i+(0 if d in (1,4) else 1 if d<4 else 4)
        if p<x:
            E.append((lab[p],lab[x]))
        if d:
            E.append((0,lab[x]))
    return graph(len(kept),E)


def samples():
    def tri(*args):
        return [e for t in args for e in combinations(t,2)]
    def diamond(x):
        return tri((x,x+1,x+2),(x,x+1,x+3))
    def D(x):
        return tri((x,x+1,x+2),(x,x+3,x+4),(x+5,x+6,x+7))+[(x,x+5)]
    yield "square of P6",graph(6,[(x,y) for x,y in combinations(range(6),2) if y-x<=2])
    for m in [6,5,4,3]:
        yield f"loose {m}",graph(2*m+1,tri(*[(2*i,2*i+1,2*i+2) for i in range(m)]))
    yield "cone over P7",graph(8,tri(*[(0,i,i+1) for i in range(1,7)]))
    yield "three-page book",graph(5,tri((0,1,2),(0,1,3),(0,1,4)))
    yield "diamond",graph(4,diamond(0))
    yield "two D8",graph(16,D(0)+D(8))
    yield "three diamonds",graph(12,diamond(0)+diamond(4)+diamond(8)+[(2,4),(3,8)])
    yield "three linked books",graph(11,[(0,i) for i in range(2,11)]+
        [(1,i) for i in (2,3,4)]+[(2+i//2,5+i) for i in range(6)])
    yield "triangle with three attached triangles",graph(9,tri((0,1,2),(0,3,4),(1,5,6),(2,7,8)))
    yield "three poles with extra pages",graph(8,[(i,j) for i in range(3) for j in range(3,8) if j!=5+i])




def strip(edges):
    current = set(edges)
    counts = []
    while True:
        counts.append(len(current))
        deg = {}
        for x, y in current:
            deg[x] = deg.get(x, 0) + 1
            deg[y] = deg.get(y, 0) + 1
        following = {(x,y) for x,y in current if min(deg[x],deg[y]) >= 2}
        if current == following:
            return counts, sorted(current)
        current = following


def inspect(A):
    hubs = set()
    for x,N in enumerate(A):
        pairs = [{y,z} for y,z in combinations(N,2) if y in A[z]]
        if pairs and not set.intersection(*pairs):
            hubs.add(x)
    induced = [(x,y) for x,y in edges(A) if x in hubs and y in hubs]
    sizes, remaining = strip([(x,y) for x,y in induced if A[x] & A[y]])
    _, core = strip(induced)
    ranks = [i+2 for i,n in enumerate(sizes) if n>=2]
    depth = 'persistent' if remaining else max(ranks,default=None)
    if core:
        result = 'linear'
    elif depth is None:
        result = 'no conclusion'
    else:
        result = 'upper exponent ' + str(1 + Fraction(1,2*depth+1))
    return dict(n=len(A), edges=len(edges(A)), hubs=sorted(hubs), toll_counts=sizes,
                hub_core_edges=core, rank=depth, certificate=result)


def chains(lengths):
    offset = 0
    E = []
    for m in lengths:
        for j in range(m):
            b = offset + 2*j
            E.extend(combinations((b,b+1,b+2),2))
        offset += 2*m+1
    return graph(offset,E)


def collision(m):
    first,second = sorted([*m,0,0], reverse=True)[:2]
    r = max(first//2,(second+1)//2)
    return r if r >= 2 else None


def regression():
    yield from samples()
    common = [(6,i) for i in (0,1,2,8)] + [(0,1),(2,8),(7,8)] + [
        (i,j) for i in (7,8) for j in (3,4,5)]
    yield "81-C", graph(9,common + [(1,2)])
    yield "81-D", graph(9,common + [(1,8)])
    base = [(0,j) for j in (1,2,3,4,6,7,8,9,10,11)] + [(1,i) for i in (2,3,4,5)]
    yield "84-seven-added-to-book", graph(12,base+[(5,6),(5,9),(6,7),(6,8),(9,10),(9,11)])
    yield "88-relay-2",ladder(2)
    for m in (4,5,12):
        E = [(5*i,5*((i+1)%m)) for i in range(m)]
        for x in range(0,5*m,5):
            E.extend(combinations((x,x+1,x+2),2))
            E.extend(combinations((x,x+3,x+4),2))
        yield f"92-cycle-{m}", graph(5*m,E)


def batch():
    data = {name:inspect(A) for name,A in regression()}
    ex = [[m] for m in range(3,14)] + [[3,3],[5,5],[7,7],[9,9],[8,9,3],[11,11,11]]
    for lengths in ex:
        data['+'.join('T'+str(i) for i in lengths)] = inspect(chains(lengths))
    n = 0
    rng = random.Random(920)
    for q in range(1,5):
        for lengths in combinations_with_replacement(range(12),q):
            A = chains(lengths)
            order = list(range(len(A)))
            rng.shuffle(order)
            B = graph(len(A),((order[i],order[j]) for i,j in edges(A)))
            for adj in (A,B):
                out = inspect(adj)
                if out["rank"] != collision(lengths) or out["hub_core_edges"]:
                    raise ValueError(lengths)
                n += 1
    return dict(tests=n, examples=data)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    arg = cli.add_mutually_exclusive_group()
    arg.add_argument("--graph", type=Path, help='JSON with "n" and "edges", vertices numbered from zero')
    arg.add_argument("--check", action="store_true")
    arg.add_argument("--chains", type=int, nargs="+")
    args = cli.parse_args()
    if args.graph:
        data = json.loads(args.graph.read_text(encoding="utf-8"))
        obj = inspect(graph(data["n"],data["edges"]))
    elif args.chains:
        if min(args.chains)<0:
            cli.error("Lengths must be nonnegative")
        obj = inspect(chains(args.chains))
        obj['exact_rank_if_certified'] = collision(args.chains)
    else:
        obj = batch()
    txt = json.dumps(obj, indent=2, sort_keys=True)
    if args.check:
        if txt != (Path(__file__).parent/"verification/examples.json").read_text(encoding="utf-8").strip():
            raise SystemExit("Mismatch")
        print("PASS",obj["tests"],"chain forest diagnostics, including relabellings")
    else:
        print(txt)
