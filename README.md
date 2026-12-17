# Moving levels in weighted abc inequalities

**[Published in certXiv.org](https://certxiv.org/abs/certxiv:2612.00122v1)** · certxiv:2612.00122v1 · 2026-12-17

Tom Maciejewski · [Linked PDF](article.pdf) · [LaTeX source](article.tex) · [Original verification snapshot](https://github.com/tommac/abc-moving-levels/tree/8c16bafad8813600951a94177b014acfdabf1fec)

certXiv reports TCB-2 for the article. The Python replay passed at TCB-2 and the separate Lean kernel replay passed at TCB-0. The edition lists 15 verified declarations. The Lean proofs cover supporting results. The main theorems also rely on written arguments.

The same coprime triples give large errors in weighted prime estimates at every level above a threshold that grows with the triple. The argument bounds the constants that such estimates would require and leaves the abc conjecture open.

## What was verified

The Lean project contains 53 supporting theorems. Its local build, axiom report and kernel replay are recorded in [verified.log](lean/verified.log). The main theorems use additional written arguments. The finite checks below cover selected computations. See the article for current journal checks and the scope of individual claims.

Run with Python 3.9 or later using only the standard library.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -I -B constants.py
python3 -I -B cubic.py
python3 -I -B multiplier.py
python3 -I -B indices.py
~~~

To reproduce the Lean checks, install elan and use the pinned Lean 4.35.0 toolchain and mathlib revision. The initial dependency download needs a network connection.

~~~sh
cd lean
lake exe cache get
./verify.sh
~~~

## Arithmetic replay

```sh
python3 constants.py
```

The script uses rational inequalities for the logarithms, the four bounds in the table, and all 989 direct residue comparisons from m = 12 through 1,000 on the example in §2. Only the printed approximation uses floating point. See arithmetic.log.

The script `cubic.py` certifies both polynomial transformations and symmetries by exact interpolation, verifies the integral Bézout identity and tests 28,521 unordered triples for each transformation. The script checks the two cost estimates at levels 4 through 100. Its output is in [cubic.log](cubic.log).

The script `multiplier.py` checks 1,932 multiples on cubic twists with exact rational arithmetic, all 184 twist classes at primes through 500 other than 3, and 347,650 local gain cases. It also lists a sample of shifted primes. See [multiplier.log](multiplier.log). It tests finite examples of the general construction.

The script `indices.py` checks the local data for a common denominator divisor on two elliptic curves with complex multiplication. It verifies the small-index denominators and finite group orders used in the example, without constructing the large final coordinates. See [indices.log](indices.log).

## Proof map and checks

The Lean modules check height inequalities, the residue and gcd costs, uncapped arithmetic, finite probability identities and the finite transfer inequality in Proposition 4.3. The entropy and conditional sampling, the halving inequality of Lemma 3.1, the asymptotic calculations and the joint limit in Theorem 1.5 are written. The new propagation module proves the degree-four identities and both local cost inequalities. Lean also checks injectivity of the two example maps on the zero residue disc at 3 and local savings for a prime entering the product. The general multiplication maps, the sieve and the asymptotic counts at prescribed heights are written arguments. See the [module guide](lean/README.md).

The direct argument gives 4√e for ordinary excess and 3e for the normalized gcd cost. The paper builds on [the earlier endpoint article](https://certxiv.org/abs/certxiv:2612.00105v1) and [the rank and Wieferich article](https://certxiv.org/abs/certxiv:2612.00116v1).

The height module adapts Tom Maciejewski’s earlier [Height/Frey.lean](https://github.com/tommac/abc-height-thresholds) under CC BY 4.0. It uses a new namespace and extracts the height calculation.

## Suggested citation

Tom Maciejewski. “[Moving levels in weighted abc inequalities](https://certxiv.org/abs/certxiv:2612.00122v1).” *certXiv*, 2026, certxiv:2612.00122v1. [BibTeX](citation.bib)

The distribution PDF adds a clickable edition link on page one. The archived edition at certXiv preserves the original submission. The mathematical text is identical.
