"""Rational lower certificates for fixed sieve parameters, not asymptotic tests."""
from fractions import Fraction as F
from math import factorial


def log_lower(x):
    assert x > 1
    y=(x-1)/(x+1)
    return 2*sum(y**i/i for i in range(1,32,2))


def check(t,z,a,c):
    u=t/z
    assert 2<u<3 and log_lower(u-1)>a
    b=2*(a*F('.044787')-(1-a)*F('.0308'))/t
    assert b>c
    print('level',t,'cut',z,'signed bound >',c,'slack',b-c)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check(F('.399'),F(1,7),F('.58389'),F('.0668'))
    check(F('.499'),F(1,6),F('.69014'),F('.08560'))
    z=F('.192')
    check(F('.499'),z,F('.46935'),F('.01874'))
    cost=220*(1-5*z)**4/(factorial(4)*factorial(5)*z**5*F('.06')*F('2.8'))
    assert cost<F('.00447')
    assert F('.01874')-F('.00447')==F('.01427')
    assert F('.04634')-F('.08560')+F('.04661')+F('.00001')<F('.00736699')
    assert F('1.0011')*F('.03076')<F('.0308')
    assert F('.9989')*F('.075664712')-F('1.0011')*F('.03076')>F('.044787')
    print('five-factor cost',cost,'and prime gate checked')
