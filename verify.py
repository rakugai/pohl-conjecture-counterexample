"""Independent verification. Standard Python 3.10+. No input or external data.
Generate all ordered factor pairs by trial division, then retain ALL paths.
This check intentionally does not reuse the prime-factor sieve of the Lean proof.
"""
from math import isqrt
from itertools import product

N = 126_936_978_565
EIGHT = ((290903,436355), (429710,590803), (436355,872709), (581806,872710),
         (590803,1074275), (644565,1181606), (668815,1328557), (698168,1454515))
THREE = ((443,286539455), (485,523451458), (591,644350145))
TABLE = [(591,644350145,787,788), (985,386610087,1313,1772),
         (42971,8862045,57294,59980), (128913,2954015,171883,171884),
         (214855,1772409,286473,290903), (436355,872709,581805,581806),
         (590803,644565,787734,859420)]

def check(ok, msg):
    if not ok:
        raise ValueError(msg)

def pairs(m):
    for x in range(1,isqrt(m)+1):
        if m%x==0:
            y=m//x
            yield x,y
            if x!=y:
                yield y,x

def enumerate_chains(k, witness):
    paths=[((0,0),)]
    counts=[]
    for j in range(1,len(witness)+2):
        candidates=list(pairs(j*N))
        paths=[p+(xy,) for p,xy in product(paths,candidates)
               if xy[0]>=p[-1][0]+2 and xy[1]>=p[-1][1]+k]
        ends=set(p[-1] for p in paths)
        counts.append(len(ends))
        print(f'k={k}  step={j}  ordered factors={len(candidates)}  paths={len(paths)}  endpoints={len(ends)}')
        if k==2 and j<=3:
            print('  smaller coordinates:',sorted(x for x,y in ends if x<=y))
        if k==2 and j==3:
            fs=sorted(d for d,_ in pairs(4*N))
            rows=sorted((a,b,4*N//(b+2),next(d for d in fs if d>=a+2))
                        for a,b in ends if a<=b)
            check(rows==TABLE and all(u<v for a,b,u,v in rows),'divisor intervals')
        if j==len(witness):
            check(((0,0),)+witness in paths,'explicit witness')
    check(not paths,'chain continues')
    return counts

if __name__=='__main__':
    check(N==5*97*197*443*2999==872709*872710//6,'factorization')
    check(enumerate_chains(1,EIGHT)==[31,22,14,1,1,1,1,1,0],'one-sided endpoints')
    check(enumerate_chains(2,THREE)==[30,22,14,0],'two-sided endpoints')
    check(len(EIGHT)>2*len(THREE)+1,'inequality')
    print('PASS: A400007(126936978565) = 8 > 2 * 3 + 1 = 7, A400943(126936978565) = 3.')
