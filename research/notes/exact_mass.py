"""Exact integer comparison of the Rosser loss distribution for N = 6 * 2**k."""
from math import isqrt,prod
from decimal import Decimal,localcontext
import sys,csv

def level(z):
    # D = floor(exp((24999999/10000000)*ln z)). ln and exp are
    # correctly rounded to nearest in decimal. Enclose every rounded step.
    with localcontext() as ctx:
        ctx.prec=55
        t=Decimal(z).ln()
        s=Decimal('2.4999999')
        lo=(t.next_minus()*s).next_minus().exp().next_minus()
        hi=(t.next_plus()*s).next_plus().exp().next_plus()
        assert int(lo)==int(hi)
        return int(lo)

def run(k,wide=False):
    n=6<<k
    z=int(n**.2)+1
    assert (z-1)**5<=n<z**5
    D=level(z)
    P=[p for p in range(5,z) if all(p%i for i in range(2,isqrt(p)+1))]
    K=prod(p-2 for p in P)
    H=prod(p-1 for p in P)
    # Sum lambda(e)*H/phi(e) exactly by visiting admissible decreasing chains.
    def main(i,limit,weight,odd):
        total=weight
        for j in range(i):
            p=P[j]
            if (p**3 if odd else p)>limit:break
            total-=main(j,limit//p,weight//(p-1),not odd)
        return total
    B=K-main(len(P),D-1,H,False)
    assert B>0
    # Independent pointwise sum over every nonempty d <= cutoff.
    # States are (prefix product, Moebius sign). Insert smaller primes last.
    def visit(i,limit,weight,states):
        total=0
        for j in range(i):
            p=P[j]
            if p>limit:break
            nxt=states+[(e*p,-s) for e,s in states if e*(p if s>0 else p**3)<D]
            cost=-sum(s for e,s in nxt)
            assert cost>=0
            w=weight//(p-2)
            total+=cost*w+visit(j,limit//p,w,nxt)
        return total
    limit=int(n**.6) if wide else isqrt(n)
    if wide: assert limit**5<=n**3<(limit+1)**5
    U=visit(len(P),limit,K,[(1,1)])
    assert 0<=U<=B
    return k,n,z,D,len(P),U,B,format(U/B,'.10f'),10*U>=9*B,100*U>=83*B
if __name__=='__main__':
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow('k,N,z,D,primes,U_scaled,B_scaled,ratio,ge90,ge83'.split(','))
    wide='--wide' in sys.argv
    args=[a for a in sys.argv[1:] if a!='--wide']
    for k in map(int,args or ((24,32,40,44) if wide else (24,32,40,44,46,48,50))):
        row=run(k,wide)
        w.writerow(row);sys.stdout.flush()
