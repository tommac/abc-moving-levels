"""Check the local inputs for the simultaneous denominator example.
Only B_30 and the finite groups are computed, not huge B_(30*n).
All arithmetic is exact and uses the Python standard library.
"""
from fractions import Fraction as Q
from math import isqrt, prod

def check(ok, name):
    if not ok:
        raise ArithmeticError(name)

def add(a,b,P,R):
    if P is None:
        return R
    if R is None:
        return P
    x,y=P
    t,u=R
    if x==t and y==-u:
        return None
    h=(3*x*x+a)/(2*y) if x==t else (y-u)/(x-t)
    X=h*h-x-t
    Y=h*(x-X)-y
    check(Y*Y==X**3+a*X+b,'sum')
    return X,Y

def mult(a,b,P,n):
    R=None
    while n:
        if n%2:
            R=add(a,b,P,R)
        n//=2
        if n:
            P=add(a,b,P,P)
    return R

def order(a,b,p):
    counts=[0]*p
    for y in range(p):
        counts[y*y%p]+=1
    return 1+sum(counts[(x**3+a*x+b)%p] for x in range(p))

def val(n,p):
    check(n>0,'positive integer')
    e=0
    while n%p==0:
        n//=p
        e+=1
    return e

small=(2,3,5)
large=(11,23,59)
n=120*prod(large)
check(prod(p**val(n,p) for p in small+large)==n,'factorization')
for a,b,x,y in [(-25,0,-4,6),(0,8,1,3)]:
    P=Q(x),Q(y)
    check(y*y==x**3+a*x+b,'input')
    check(mult(a,b,P,2)[0].denominator>1,'Nagell-Lutz test')
    den=mult(a,b,P,30)[0].denominator
    B=isqrt(den)
    check(B**2==den and B%30==0,'small prime kernels')
    print('Curve',a,b,'valuations of B_30 at 2, 3 and 5:',[val(B,p) for p in small])
    for p in large:
        check((4*a**3+27*b*b)%p!=0,'good reduction')
        check(order(a,b,p)==p+1 and 120%(p+1)==0,'large primes')
    print('Group orders at 11, 23 and 59:',[order(a,b,p) for p in large])
print('Local inputs verified for n =',n,'and n rad(n) =',n*prod(small+large))
