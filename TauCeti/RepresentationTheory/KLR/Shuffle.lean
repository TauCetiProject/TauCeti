/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.QuantumShuffle
public import TauCeti.RepresentationTheory.KLR.CrossingDegree

/-!
# The quantum shuffle algebra of quiver Hecke characters

For a symmetrizable Cartan datum, the characters of graded modules over quiver Hecke algebras take
values in the quantum shuffle algebra over `ℤ[q, q⁻¹]` on the colours. The twist of a crossing of
colours `i` and `j` is `q^{-(αᵢ, αⱼ)}`, the degree of that crossing. So the product of two words
is `𝐢 ∘ 𝐣 = Σ_w q^{-Σ (α_(i_a), α_(j_b))} w(𝐢𝐣)`. The sum is over the shuffles `w`, and the
inner sum is over the pairs in which the letter `i_a` of the first word is placed after the
letter `j_b` of the second.
When a letter `b` of the second word passes a whole word `u` of the first, the twist is
`q^{-(wt u, α_b)}`.

By Khovanov–Lauda, the character of an induction product of modules is the quantum shuffle
product of their characters. For example, `i ∘ j = ij + q^{-(αᵢ, αⱼ)} ji` is the character of the
module induced from the one-dimensional modules of colours `i` and `j`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Lemma 2.20, for the shuffle formula for characters.
* B. Leclerc, *Dual canonical bases, quantum shuffles and q-characters*, Math. Z. 246 (2004),
  691–732.
-/

public section

noncomputable section

namespace TauCeti.KLR

open LaurentPolynomial QuantumShuffle QuantumShuffleAlgebra

variable {I : Type*} (A : SymmetrizableDatum I)

/-- The twist `q^{-(αᵢ, αⱼ)}` of the quantum shuffle product of quiver Hecke characters, where
`q = T 1`: the Laurent monomial in the degree of a crossing of colours `i` and `j`. -/
def shuffleTwist (i j : I) : ℤ[T;T⁻¹] :=
  T (A.crossingDegree i j)

theorem shuffleTwist_def (i j : I) :
    shuffleTwist A i j = T (-A.symmetrizedMatrix i j) := by
  rw [shuffleTwist, A.crossingDegree_def]

/-- The twist is symmetric in the two colours. -/
theorem shuffleTwist_comm (i j : I) : shuffleTwist A i j = shuffleTwist A j i := by
  rw [shuffleTwist, shuffleTwist, A.crossingDegree_comm]

/-- On equal colours the twist is `q^{-2dᵢ}`. -/
@[simp]
theorem shuffleTwist_self (i : I) : shuffleTwist A i i = T (-2 * A.symmetrizer i) := by
  simp [shuffleTwist]

/-- A letter `b` passing a word `u` acquires the twist `q^{-(wt u, α_b)}`. -/
theorem twistFactor_shuffleTwist (u : List I) (b : I) :
    twistFactor (shuffleTwist A) u b = T (u.map (A.crossingDegree · b)).sum := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [twistFactor_cons, ih, List.map_cons, List.sum_cons, T_add, shuffleTwist]

/-- The quantum shuffle algebra `Sh` over `ℤ[q, q⁻¹]` on the colours, with the twist
`q^{-(αᵢ, αⱼ)}`, in which the characters of quiver Hecke modules take values. -/
abbrev ShuffleAlgebra : Type _ :=
  QuantumShuffleAlgebra (shuffleTwist A)

/-- **Check.** `i ∘ j = ij + q^{-(αᵢ, αⱼ)} ji` in the quantum shuffle algebra of characters. -/
theorem shuffleAlgebra_word_singleton_mul_word_singleton (i j : I) :
    (word (shuffleTwist A) [i] : ShuffleAlgebra A) * word (shuffleTwist A) [j] =
      word (shuffleTwist A) [i, j] +
        (T (-A.symmetrizedMatrix i j) : ℤ[T;T⁻¹]) • word (shuffleTwist A) [j, i] := by
  rw [QuantumShuffleAlgebra.word_singleton_mul_word_singleton, shuffleTwist_def]

/-- **Check.** `i ∘ i = (1 + q^{-2dᵢ}) ii`: a letter shuffled with itself. -/
theorem word_singleton_mul_self (i : I) :
    (word (shuffleTwist A) [i] : ShuffleAlgebra A) * word (shuffleTwist A) [i] =
      (1 + T (-2 * A.symmetrizer i) : ℤ[T;T⁻¹]) • word (shuffleTwist A) [i, i] := by
  rw [QuantumShuffleAlgebra.word_singleton_mul_word_singleton, shuffleTwist_self, add_smul,
    one_smul]

end TauCeti.KLR
