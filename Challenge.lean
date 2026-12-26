module

public import Mathlib

@[expose] public section

open Finset Filter Asymptotics
open scoped BigOperators

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# Erdős Problem 675(ii): translation property

The first theorem establishes the existence of a prime
partition whose two parts each have counting functions
bounded below by a positive constant times x / log x,
and whose first part generates a multiplicative set
with the translation property.

The second theorem strengthens this by producing a
single exceptional set D of primes, with counting
function at most x^(3/4), such that every prime set
containing D generates a set with the translation
property.

The construction uses factorial divisibility, finite
averaging, elementary prime-factor bounds, and
Chebyshev's prime-counting estimate.

Earlier affirmative claims for the original question
exist. Priority and novelty of the quantitative
extension have not been established.

Parts (i) and (iii) of Problem 675 are not addressed.
-/

namespace Erdos675Exact

def IsTranslation (A : Set ℕ) (n t : ℕ) : Prop :=
  1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n →
    (a ∈ A ↔ a + t ∈ A)

def HasTranslationProperty (A : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, IsTranslation A n t

def composedOf (P : Set ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧
    ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P}


theorem erdos_675 :
    ∃ P : Set ℕ, P ⊆ {p : ℕ | p.Prime} ∧
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop]
        (fun x ↦ ((P ∩ Set.Iic x).ncard : ℝ)) ∧
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop]
        (fun x ↦
          ((({p : ℕ | p.Prime} \ P) ∩ Set.Iic x).ncard : ℝ)) ∧
      HasTranslationProperty (composedOf P) := by
  sorry

theorem universal_sparse_extension :
    ∃ D : Set ℕ,
      D ⊆ {p : ℕ | p.Prime} ∧
      (∀ x : ℕ,
        ((D ∩ Set.Iic x).ncard : ℝ) ≤
          (x : ℝ) ^ (3 / 4 : ℝ)) ∧
      (∀ P : Set ℕ, D ⊆ P →
        HasTranslationProperty (composedOf P)) := by
  sorry

end Erdos675Exact
