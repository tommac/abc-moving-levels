"""Exact checks for the elliptic multiplication and local gain arguments.
All curves have equation y^2 - K*y = x^3 with K = -a*b*(a+b).
The quotient map to the line is y/K. Uses no external libraries.
"""
from fractions import Fraction as Q
from math import gcd, isqrt, lcm

def require(flag, name):
    if not flag:
        raise ArithmeticError(name)

def add(K,P,R):
    if P is None:
        return R
    if R is None:
        return P
    x,y = P
    u,v = R
    if x==u and y+v==K:
        return None
    h = (v-y)/(u-x) if x!=u else (3*x*x)/(2*y-K)
    X = h*h-x-u
    Y = K-y-h*(X-x)
    require(Y*(Y-K)==X**3,'elliptic sum')
    return X,Y

def val(a,p):
    if a==0:
        raise ArithmeticError('unexpected zero')
    v=0
    while a%p==0:
        v+=1
        a//=p
    return v

def cuberoot(n):
    b=1<<((n.bit_length()+2)//3)
    while True:
        c=(2*b+n//(b*b))//3
        if c>=b:
            return b
        b=c

def primes(n):
    return [i for i in range(2,n+1) if all(i%j for j in range(2,isqrt(i)+1))]

def images():
    count=0
    for c in range(10,81):
        for a in range(9,c,9):
            b=c-a
            if gcd(a,b)!=1:
                continue
            K=-a*b*c
            P=(Q(-a*b),Q(-a*a*b))
            R=None
            seen=set()
            for d in range(1,13):
                R=add(K,P,R)
                y=R[1]/K
                n,f=y.numerator,y.denominator
                A,B,C=sorted((abs(n),abs(f),abs(f-n)))
                require(A>0 and A+B==C and gcd(A,B)==1,'primitive')
                require((A,B,C) not in seen,'repeated output')
                seen.add((A,B,C))
                V=A*B*C
                t=cuberoot(V//(-K))
                require(-K*t**3==V,'cubic quotient')
                for p in primes(c):
                    if K%p==0:
                        require(val(t,p)>=val(d,p),'old prime')
                        if val(K,p)>=2:
                            require(val(t,p)==val(d,p),'old prime equality')
                for p in (2,5,11):
                    if K%p and d%(p+1)==0:
                        require(val(t,p)>=1+val(d,p),'inert prime')
                count+=1
    print('Cubic quotient, old valuations, inert reductions and distinct multiples:',count)

def orders():
    cases=0
    for p in primes(500):
        if p==3:
            continue
        # For p = 1 mod 3 use representatives of all three cube classes.
        cubes={i**3%p for i in range(1,p)}
        reps=[]
        unseen=set(range(1,p))
        while unseen:
            u=min(unseen)
            reps.append(u)
            unseen.difference_update(u*i%p for i in cubes)
        for k in reps:
            # Count the point at infinity and all affine solutions y^2-y=k*x^3.
            roots=[0]*p
            for x in range(p):
                roots[k*x**3%p]+=1
            N=1+sum(roots[(y*y-y)%p] for y in range(p))
            require(N%3==0 and N//3<p and N%p!=0,'group order bound')
            if p%3==2:
                require(N==p+1,'inert group order')
            cases+=1
    print('Group orders for all cubic twist classes at primes through 500 except 3:',cases)

def costs():
    cases=0
    for m in range(6,81):
        for e in range(m):
            for t in range(e+1,e+2*m+1):
                g=(m-3)*t-((-3*t)%m)
                require(g>=(m-3)*e-2,'residue floor')
                if e==1:
                    require(g>=m,'unit residue gain')
                if m%3==0:
                    require((m-3)*t-(m-gcd(m,3*t))>=(m-3)*e,'gcd floor')
                cases+=1
    print('Local gains at levels 6 through 80:',cases)

def pool():
    z=120
    D=3*lcm(*range(1,z+1))
    good=[p for p in primes(2*z*z) if p>z*z and p%3==2 and D%(p+1)==0]
    require(good and all(D%p!=0 for p in good),'shifted prime sample')
    print('Inert primes in (14400,28800] with p+1 dividing 3 lcm(1,...,120):',len(good))
    print('First five:',good[:5])

if __name__=='__main__':
    images()
    orders()
    costs()
    pool()
