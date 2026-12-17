"""Integer certificates for the two maps in the moving-level argument.
For a homogeneous identity of degree d, d+1 distinct values at b=1
test the full polynomial by interpolation. No floating point is used.
"""
from math import gcd

F = (1, 25, 40, -65, -275, -305, -125, -20, -5)
G = (1, -17, -107, -164, -155, -164, -107, -17, 1)
ALPHA = (40075,130550,909675,1783525,984275,-23400,-221825,-50215)
BETA = (8015,194425,177210,-629875,-1720895,-1242630,-265225,-73928)


def check(b, name):
    if not b:
        raise ArithmeticError(name)


def form(coefficients, a, b):
    value = 0
    power = 1
    for c in coefficients:
        value = value*a + c*power
        power *= b
    return value


def factors(n, a, b):
    if n == 2:
        return a+2*b, -(2*a+b), a-b
    return form(F,a,b), form(F,b,a), form(G,a,b)


def step(n,a,b):
    u,v,w = factors(n,a,b)
    return a*u**3,b*v**3,(a+b)*w**3


def algebra():
    for n in (2,5):
        for x in range(n*n+1):
            a,b,c = step(n,x,1)
            check(a+b == c,'sum')
        for x in range(2*n*n+1):
            a,b,c = step(n,x,1)
            d,_,f = step(n,1,x)
            check(d*c == b*f,'reflection')
            d,_,f = step(n,x+1,-1)
            check(d*a == c*f,'reciprocal')
        u,v,w=factors(n,0,1)
        check(u*w % 3 != 0 and (u**3 + n**3*w**3) == 0,'derivative')
    for x in range(16):
        check(form(ALPHA,x,1)*form(F,x,1)+form(BETA,x,1)*form(F,1,x)==3**11,
              'Bezout identity')
    for x in (1,-1,5,-5):
        check(form(F,x,1) != 0,'no rational zero of F')
    for x in (1,-1):
        check(form(G,x,1) != 0,'no rational zero of G')
    check(form(F,1,-1)==1 and form(G,1,-1)==-5,'third cusp')
    print('Both sum identities, both symmetries, derivatives, Bezout and rational-root tests passed.')


def finite():
    for n in (2,5):
        seen=set()
        for c in range(3,501):
            for a in range(c//2+1,c):
                b=c-a
                if gcd(a,b)!=1 or a*b*c % 3:
                    continue
                u,v,w=factors(n,a,b)
                A,B,C=sorted(map(abs,step(n,a,b)))
                check(A>0 and A+B==C and gcd(A,B)==1,'primitive image')
                check(A*B*C==a*b*c*abs(u*v*w)**3,'product')
                check(a*b*c % n or (u*v*w)%n==0,'divisibility')
                check((A,B,C) not in seen,'collision')
                seen.add((A,B,C))
        print('Degree',n*n,'distinct images from admissible unordered triples through c=500:',len(seen))
    for m in range(4,101):
        for v in range(2*m):
            for t in range(2*m):
                check((-(v+3*t))%m <= (-v)%m+(m-3)*t,'residue')
                if m%3==0:
                    check(m-gcd(v+3*t,m)<=m-gcd(v,m)+(m-3)*t,'gcd')
    print('Cubic cost inequalities passed for 4 <= m <= 100, 0 <= v,t < 2m.')


if __name__=="__main__":
    algebra()
    finite()
