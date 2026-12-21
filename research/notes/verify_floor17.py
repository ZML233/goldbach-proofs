"""Exact rational regression for the aggregate cap/floor problem."""
from fractions import Fraction as F
from itertools import product

def check():
    cases=0
    for u,v in product(range(9), repeat=2):
        for low in range(u+v+1):
            opt=max(x-y for x in range(u+1) for y in range(v+1) if x+y>=low)
            assert opt==u-max(0,low-u)
            cases+=1
    g0,g1=F('0.0449047'),F('0.04634')
    for t in ['0.00736699','0.01203679']:
        print(t, g0-F(t),g1-F(t))
    for u,v in product(map(F,['0.03069','0.03076']),map(F,['0.075664712','0.077029430'])):
        g=v-u
        assert g0<g<g1
        cap=F('1.05')*u
        low=F('0.961')*(u+v)
        assert g+cap-max(0,low-cap)==F('.10')*u+F('.039')*(u+v)<F('.00736699')
    print(cases,'grid cases and 4 model corners passed')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
