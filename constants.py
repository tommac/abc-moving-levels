"""Exact rational checks for the four bounds on F and the example."""
from fractions import Fraction as F
from math import gcd

def check(test, description):
    if not test:
        raise ValueError(description)

def log_bounds(x):
    """Atanh expansion, with a geometric tail. Input is rational, x >= 1."""
    x = F(x)
    check(x >= 1, "logarithm range")
    e = 0
    while x > 2:
        x /= 2
        e += 1
    def core(t):
        z = (t - 1)/(t + 1)
        s = 2*sum(z**(2*k+1)/(2*k+1) for k in range(20))
        return s, s + 2*z**41/(41*(1-z*z))
    a, b = core(x)
    c, d = core(F(2))
    return a + e*c, b + e*d

# All numbers used in inequalities are rational, including the logarithm bounds.
def dyadic_roundup(u):
    """Least b in {0, 10^-7, ..., 1/2} with b(1-b) >= u."""
    scale = 10**7
    left, right = 0, scale // 2
    check(0 < u <= F(1, 4), "binary entropy domain")
    while right - left > 1:
        mid = (left + right) // 2
        b = F(mid, scale)
        if b * (1 - b) >= u:
            right = mid
        else:
            left = mid
    b, prev = F(right, scale), F(left, scale)
    check(prev * (1 - prev) < u <= b * (1 - b), "upward rounding")
    return b

def binary_entropy_upper(q):
    return q * log_bounds(1/q)[1] + (1-q) * log_bounds(1/(1-q))[1]

def diagonal_upper(Q):
    check(Q > 8, "halving dispersion range")
    bounds = [dyadic_roundup(F(2, 2**j)/Q) for j in range(7)]
    b = bounds[-1]
    return (sum(binary_entropy_upper(q) for q in bounds[:-1])
            + 2*b*(1 + log_bounds(2/b)[1]) - 1/Q**2)

for C, alpha, cap, gamma, saving in (
        (F("3.88"), F(3,4), F("1.28671"), F("0.0003"), F("0.0018")),
        (F("3.9"),  F(3,4), F("1.27671"), F("0.004"),  F("0.024")),
        (F(4),      F(3,4), F("1.22849"), F("0.022"),  F("0.132")),
        (F(7),      F(1),   F("0.40585"), F("0.297"),  F("1.782"))):
    result = diagonal_upper(alpha*C*C)
    check(result < cap, "diagonal F upper bound")
    check(0 < 2*gamma < alpha*(1 + log_bounds(1/alpha)[0] - cap),
          "diagonal multiplicity")
    check(saving == 6*gamma, "diagonal saving")
    print(f"C={C}, alpha={alpha}. F < {cap}, gamma={gamma}, saving={saving}.")

b, c = 3**11*5**7, 7**12
a = c - b
check((a,b,c) == (1677826,13839609375,13841287201), "example arithmetic")
check(gcd(a,b) == 1, "primitivity")
check(log_bounds(F(c,b))[1] < F(1,8192), "log bin")
check(log_bounds(c)[0] > 4, "height for exponent check")
lower = 6*(log_bounds(F(8192,105))[0]-(log_bounds(8192)[1]+F(1,8192))/12)-log_bounds(256)[1]
check(lower > 16, "example bound")
print(f'Example {a} + {b} = {c}. Uniform lower bound > 16. Decimal approximation {float(lower):.9f}.')

def factors(n):
    result = {}
    p = 2
    while p*p <= n:
        if n % p == 0:
            result[p]=0
        while n % p == 0:
            n //= p
            result[p]+=1
        p += 1
    if n>1:
        result[n]=1
    return result

n = a*b*c
j_num, j_den = 256*(a*a+a*b+b*b)**3, n*n
height_lower = log_bounds(max(j_num,j_den)//gcd(j_num,j_den))[0]
fac = factors(n)
for m in range(12,1001):
    cost_upper = sum(F((-v) % m,m)*log_bounds(p)[1] for p,v in fac.items() if (2*m)%p != 0)
    check(height_lower - F(6*m,m-3)*cost_upper > 16, "direct residue comparison")
print("Direct residue comparisons passed at all 989 levels from 12 through 1000.")
