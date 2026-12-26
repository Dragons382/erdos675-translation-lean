# Erdős Problem 675(ii): Universal Sparse Prime Extensions

A Lean 4 formalization giving an affirmative answer
to the prime-partition question in Erdős Problem 675(ii),
together with a quantitative universal extension theorem.

## Main results

### 1. The original Erdős question

`Erdos675Exact.erdos_675`

There exists a partition of the primes into P and Q
such that both counting functions are bounded below
by a positive constant times x/log(x).

Let A_P be the positive integers whose prime divisors
all lie in P. Then for every positive integer n there
is a positive shift t satisfying

    a ∈ A_P  iff  a+t ∈ A_P

for every integer a between 1 and n.

The theorem uses the same statement and underlying
definitions as the upstream Formal Conjectures
theorem `Erdos675.erdos_675.parts.ii`,
with a different namespace and declaration name.

### 2. Universal sparse prime extension

`Erdos675Exact.universal_sparse_extension`

There exists a single set D of primes such that:

- For every natural number x, the number of elements
  of D not exceeding x is at most x^(3/4).
- For every set P of natural numbers containing D,
  the positive integers whose prime divisors lie
  in P have the translation property.

In particular, the same exceptional set can be
adjoined to any initial prime set. If the initial
partition has positive relative prime densities,
the exceptional set is sparse enough to preserve
those densities.

## Proof method

1. Construct shifts using factorial multiples.
2. Preserve divisibility by small primes.
3. Prove uniqueness of large-prime residues.
4. Use finite pigeonhole averaging to control
   medium-sized prime factors.
5. Bound the total number of large prime factors.
6. Assemble weighted sparse finite stages.
7. Apply Chebyshev's prime-counting estimate.

No almost-prime sieve theorem is assumed.

## Local verification

The maintainer reported that the original V002
formalization compiled successfully with ten clean
axiom audits in three seconds.

The repository adds an explicit existential wrapper
for the universal sparse extension theorem.

The permitted standard Lean axioms are:

- propext
- Classical.choice
- Quot.sound

Independent Palomar verification is requested.

## Relationship to earlier work

Paul Erdős posed the translation-property questions
in Some Unconventional Problems in Number Theory
(1979), section 5.

Earlier affirmative proof claims for part (ii)
include Liam Price (July 2026) and Yi Yu
(December 2026). Yu's reported averaging and cofactor
construction is particularly relevant to this result.

The present formalization establishes an affirmative
answer and a quantitative universal exceptional-set
bound. Research priority, novelty of the extension,
and superiority over previous proofs have not been
established.

The earlier claims and their proof details have not
been independently verified by the maintainer.

## Scope

This repository does not solve parts (i) or (iii)
of Erdős Problem 675.

It does not prove an arbitrarily slowly growing
exceptional-set bound or simultaneous multiple
translations. Those stronger research directions
are outside the current certified target.

In particular, the x^(3/4) counting bound is not
claimed to be optimal.

## References

- https://www.erdosproblems.com/675
- https://combinatorica.hu/~p_erdos/1979-22.pdf
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/675.lean
- https://erdosproblems.ai/wiki/problems/integer_sequences/E0675/claims/2026_07_27_price
- https://erdosproblems.ai/wiki/problems/integer_sequences/E0675/claims/2026_12_02_yu

## Reproduction

    lake exe cache get
    lake build
    lake env lean Solution.lean

Challenge.lean contains the deliberate placeholder
proofs required for statement comparison. The
Solution module contains the substantive proofs.

## Authorship and production

Humza Anwar — human-directed, AI-assisted mathematical
research and formal proof development.

ChatGPT contributed mathematical construction and
Lean proof development. The maintainer executed
local Lean checks and axiom audits.

License: Apache-2.0.
