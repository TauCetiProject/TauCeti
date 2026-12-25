/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.GraverBasis
public import TauCeti.Combinatorics.VectorPartition.MarkovBasis
import TauCeti.Data.Finsupp.MonomialOrder.Basic
import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Graver.Basic
import TauCeti.RingTheory.MvPolynomial.ToricIdeal.MarkovBasis
import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Reduced

/-!
# The Graver basis is a Markov basis

The Graver basis of an integer matrix `A` with finitely many columns is a finite Markov basis: over
`ℤ` its binomials contain a reduced Gröbner basis of the toric ideal, so they generate this ideal.

## Main statements

* `Matrix.isMarkovBasis_graverBasis`: the Graver basis is a Markov basis.
* `Matrix.exists_finite_isMarkovBasis`: `A` has a finite Markov basis consisting of moves.
* `Matrix.isMarkovBasis_singleton`: `{m}` is a Markov basis if all moves are multiples of `m`.

## References

* M. Drton, B. Sturmfels and S. Sullivant, *Lectures on Algebraic Statistics*, Oberwolfach
  Seminars **39**, Birkhäuser, 2009, Section 1.3: Graver basis (p. 30), Theorem 1.3.6 (p. 31). Pages
  are those of the version of September 27, 2008 (`math.berkeley.edu/~bernd/owl.pdf`).
-/

public section

open MvPolynomial TauCeti

namespace Matrix

variable {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}

/-- **The Graver basis is a Markov basis.** Any two points of a fibre of `A` are joined inside the
fibre by steps `± g` with `g` in the Graver basis of `A`. -/
theorem isMarkovBasis_graverBasis (A : Matrix κ ι ℤ) : A.IsMarkovBasis A.graverBasis := by
  obtain ⟨o⟩ : Nonempty (MonomialOrder.{_, 0} ι) := MonomialOrder.nonempty_of_small
  obtain ⟨G, hG⟩ := o.exists_isReducedGroebnerBasis_toricIdeal ℤ fun j i => A i j
  refine isMarkovBasis_of_span_eq_toricIdeal (R := ℤ) (le_antisymm (Ideal.span_le.2 ?_) ?_)
  · rintro _ ⟨g, hg, rfl⟩
    exact SetLike.mem_coe.2 (moveBinomial_mem_toricIdeal (mulVec_eq_zero_of_mem_graverBasis hg))
  · rw [hG.isGroebnerBasis.ideal_eq_span]
    refine Ideal.span_mono fun g hg ↦ ?_
    obtain ⟨v, hv, rfl, -⟩ := hG.exists_mem_graverBasis_eq_moveBinomial hg
    exact Set.mem_image_of_mem _ hv

/-- **Finite Markov bases exist.** Every integer matrix with finitely many columns has a finite
Markov basis consisting of vectors in its kernel. -/
theorem exists_finite_isMarkovBasis (A : Matrix κ ι ℤ) :
    ∃ M : Set (ι → ℤ), M.Finite ∧ (∀ m ∈ M, A *ᵥ m = 0) ∧ A.IsMarkovBasis M :=
  ⟨_, A.graverBasis_finite, fun _ ↦ mulVec_eq_zero_of_mem_graverBasis, A.isMarkovBasis_graverBasis⟩

/-- If `A x = 0` implies `x = t • m` for some integer `t`, then `{m}` is a Markov basis of `A`. -/
theorem isMarkovBasis_singleton {m : ι → ℤ} (h : ∀ x, A *ᵥ x = 0 → ∃ t : ℤ, x = t • m) :
    A.IsMarkovBasis {m} := by
  refine A.isMarkovBasis_graverBasis.of_forall_mem_or_neg_mem fun g hg ↦ ?_
  obtain ⟨t, rfl⟩ := h g (mulVec_eq_zero_of_mem_graverBasis hg)
  rcases Int.isUnit_iff.1 (isUnit_of_smul_mem_graverBasis hg) with rfl | rfl <;> simp

end Matrix
