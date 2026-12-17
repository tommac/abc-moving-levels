# Moving levels in weighted abc inequalities

These files prove finite components of the manuscript, with Lean and mathlib
v4.35.0. They include an extension of the residue charge to arbitrary levels.
The project contains 53 named theorems and 17 definitions.

## The strongest arithmetic statement

Let a and b be coprime positive integers, c = a + b and m ≥ 4. Suppose
log(c/b) ≤ exp(−T). Put β = 1 − 3/m, let H denote the reduced Frey j-height,
and write R for the residue sum restricted by any predicate on the primes.
Then `MovingABC.errorR_uncapped` proves

    H − (6/β) R(abc)
      ≥ (6/β) [T − log rad(bc) − (T + exp(−T))/m − Ωₘ(bc)] − log 256,

where Ωₘ(N) = ∑_{p|N} floor((vₚ(N)−1)/m) log p. The exact identity for
the full sum is R⁺(N) = log rad(N) − log(N)/m + Ωₘ(N). A large exponent
only incurs one additional log p for each additional block of m. The
nonnegative extra cost vanishes under the manuscript's exponent cap.
This does not on its own improve any asymptotic constant.

## What is checked

- `MovingABC/Height.lean` contains the earlier height and factorization proofs
  extracted from the author's Height/Frey.lean in a fresh namespace.
- `MovingABC/Arithmetic.lean` treats prime valuations, coprime products,
  arbitrary prime omissions and the capped residue identity.
- `MovingABC/Charge.lean` proves the two charge bounds from the closeness
  of a primitive pair and its prime support. It also proves the conversion
  to a bound for the actual logarithmic height.
- `MovingABC/Overrun.lean` gives the exact extra term above the exponent cap.
- `MovingABC/Counting.lean` proves the finite conditional variance identity,
  the uniform crossing constant, their combination under a prescribed mean,
  and a bound on maximum cell mass given a partition sum and moment bound.
- `MovingABC/Transfer.lean` proves the finite inequality behind Proposition
  4.3, including arbitrary omissions and a lower bound valid for every
  level m ≥ M. It checks the polynomial identity for the limiting coefficient.
- `MovingABC/Propagation.lean` verifies the degree-four polynomial identities and the two prime-by-prime cost estimates for multiplication by a cube, with the divisibility hypothesis on the gcd level.
- `MovingABC/Injection.lean` proves a p-adic isometry for integral polynomial quotients on the zero residue disc and injectivity for the two explicit examples at 3.
- `MovingABC/Gains.lean` gives scaled local gains for new primes and a bound for primes already charged at the linear rate.

The general elliptic maps, the degree-25 polynomial identity, the global multiplicity bound, height targeting, the construction of many primitive pairs, identification of the conditional
model, entropy estimates, conditional sampling, multiscale covering, infinite sums, prime number
asymptotics and limiting arguments are outside these proofs. Neither the
main asymptotic theorem nor the abc conjecture is formalized.

## Reproduction

Install elan, enter this directory, run `lake exe cache get` to provision
the mathlib cache if necessary, then run `./verify.sh`. The script builds
the library, prints the axiom dependencies of every named declaration in
`Audit.lean`, and invokes Lean's own kernel replay on the MovingABC prefix.
This is replay from imports and does not furnish an independent kernel.
The local build shared an existing pinned mathlib dependency cache. The
machine-specific hidden .lake directory is unnecessary for distribution.
