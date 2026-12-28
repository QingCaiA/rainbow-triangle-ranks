"""只生成尺度与前缀的整数证书。不计算真阈值。"""
import itertools,json
from pathlib import Path

def data():
    for m in range(1,6):
        for a in itertools.combinations_with_replacement(range(3,12),m):
            L=a[::-1]
            for f in range(4):
                if L[0]==3 and f+m==1:
                    continue
                d=[(l+1)//2 for l in L]
                r=d[0] if f else max(L[0]//2,d[1] if m>1 else 0)
                # One entry per prefix. Preserve the uncharged initial odd row.
                terms=[(1,2*r+1)]
                terms += [(f+i+1,2*b+1) for i,b in enumerate(d) if b<=r]
                yield [list(L),f,r,d[0],terms]

def main():
    out=Path(__file__).with_name("前缀证书.jsonl")
    entries=list(data())
    out.write_bytes((''.join(json.dumps(e,separators=(',',':'))+'\n' for e in entries)).encode())
    print(len(entries),'profiles')
if __name__=='__main__': main()

