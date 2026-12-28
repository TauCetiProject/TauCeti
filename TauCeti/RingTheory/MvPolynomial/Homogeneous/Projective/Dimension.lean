/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Growth
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Projective.ZeroLocus
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Finiteness

/-!
# Projective zero sets, Hilbert polynomials and dimension

For a homogeneous ideal `I` of `k[X_i : i ∈ σ]`, in finitely many variables, this file relates the
zero set of `I` to its Hilbert polynomial `P`, any polynomial whose values are those of
`Ideal.hilbertFunction I` in all large degrees.

The common zeros of a homogeneous ideal, over any field extension, form a cone
(`Ideal.IsHomogeneous.smul_mem_zeroLocus`). Over an algebraically closed extension a nonzero
common zero therefore gives infinitely many, so the finiteness theorem
`Ideal.moduleFinite_quotient_iff_finite_zeroLocus` says that `k[X] ⧸ I` is finite-dimensional
exactly when `0` is the only common zero.

Over an algebraically closed field `k`, the projective weak Nullstellensatz
`TauCeti.projectiveZeroLocus_eq_empty_iff` and the criterion `Ideal.hilbertPolynomial_eq_zero_iff`
characterize the same ideals, those containing a power of the ideal of the variables, so the
projective zero set is empty exactly when `P = 0`.

For any field `k` and algebraically closed extension `K`, let `V(I) ⊆ K^σ` be the affine cone of
common zeros and `I(V(I))` the ideal of polynomials over `k` vanishing on it. If the cone contains
a nonzero point, its coordinate ring `k[X] ⧸ I(V(I))` has Krull dimension `deg P + 1`. A projective
zero over `k` suffices. By the Nullstellensatz, `I(V(I))` is the radical of `I`, whose quotient
has the Krull dimension of `k[X] ⧸ I`, computed by
`Ideal.IsHomogeneous.ringKrullDim_quotient_eq_natDegree_hilbertPolynomial_add_one`.

## Main statements

* `Ideal.IsHomogeneous.moduleFinite_quotient_iff_zeroLocus_subset_singleton_zero`: over an
  algebraically closed extension, `k[X] ⧸ I` is finite-dimensional exactly when `0` is the only
  common zero of `I`.
* `TauCeti.projectiveZeroLocus_eq_empty_iff_hilbertPolynomial_eq_zero`: over an algebraically
  closed field, the projective zero set is empty exactly when the Hilbert polynomial is zero.
* `ringKrullDim_quotient_vanishingIdeal_eq_natDegree_hilbertPolynomial_add_one_of_exists_ne_zero`
  in `Ideal.IsHomogeneous`: the dimension formula requires only a nonzero common zero over `K`.
* `Ideal.IsHomogeneous.ringKrullDim_quotient_vanishingIdeal_eq_natDegree_hilbertPolynomial_add_one`:
  a projective zero over `k` gives `dim k[X] ⧸ I(V(I)) = deg P + 1` for every such extension `K`.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., §8.3, Theorem 8,
  and §9.3, Theorem 11 and Exercise 15.
* B. Braams, `lean-POLY`, `POLY/Groebner/HilbertPolynomial.lean`
  (<https://github.com/bjbraams/lean-POLY>), `IsHilbertPolynomial.ringKrullDim_eq`, the same
  statement for `Fin (n + 1)` and `K = k`, with a direct proof through standard monomials.
-/

public section

open MvPolynomial Filter

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Ideal.IsHomogeneous

variable {σ k : Type*} [Field k] {I : Ideal (MvPolynomial σ k)}

/-- **The affine cone.** In finitely many variables, the quotient of `k[X]` by a homogeneous ideal
`I` is finite-dimensional exactly when `0` is the only common zero of `I` over an algebraically
closed field `K` containing `k`. Algebraic closedness is needed: `(x ^ 2 + y ^ 2)` in `ℝ[x, y]`
has the single real zero `0` and an infinite-dimensional quotient. -/
theorem moduleFinite_quotient_iff_zeroLocus_subset_singleton_zero [Finite σ] (K : Type*)
    [Field K] [IsAlgClosed K] [Algebra k K] (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) :
    Module.Finite k (MvPolynomial σ k ⧸ I) ↔ zeroLocus K I ⊆ {0} := by
  rw [I.moduleFinite_quotient_iff_finite_zeroLocus K]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ (Set.finite_singleton 0).subset h⟩
  by_contra hv0
  -- The line through a nonzero common zero consists of common zeros, and is infinite.
  refine Set.infinite_range_of_injective (smul_left_injective K hv0) (h.subset ?_)
  exact Set.range_subset_iff.mpr (hI.smul_mem_zeroLocus hv)

end Ideal.IsHomogeneous

namespace TauCeti

variable {σ k : Type*} [Field k] [IsAlgClosed k] [Finite σ] {I : Ideal (MvPolynomial σ k)}
  {P : Polynomial ℚ}

/-- Over an algebraically closed field and in finitely many variables, a homogeneous ideal has
empty projective zero set exactly when its Hilbert polynomial `P` is zero. Algebraic closedness is
needed: `(x ^ 2 + y ^ 2)` in `ℝ[x, y]` has no real projective zero and Hilbert polynomial `2`. -/
theorem projectiveZeroLocus_eq_empty_iff_hilbertPolynomial_eq_zero
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (hP : ∀ᶠ s in atTop, (I.hilbertFunction s : ℚ) = P.eval (s : ℚ)) :
    projectiveZeroLocus I = ∅ ↔ P = 0 := by
  rw [projectiveZeroLocus_eq_empty_iff hI, Ideal.hilbertPolynomial_eq_zero_iff hP]

end TauCeti

namespace Ideal.IsHomogeneous

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K] [Finite σ]
  {I : Ideal (MvPolynomial σ k)} {P : Polynomial ℚ}

/-- Let `I` be a homogeneous ideal of `k[X_i : i ∈ σ]` in finitely many variables, and let `P`
agree with its Hilbert function in all large degrees. If the affine cone `V(I) ⊆ K^σ` of common
zeros over an algebraically closed extension `K` contains a nonzero point, then the coordinate
ring `k[X] ⧸ I(V(I))` has Krull dimension `deg P + 1`, even if there is no projective zero over
`k`. -/
theorem
    ringKrullDim_quotient_vanishingIdeal_eq_natDegree_hilbertPolynomial_add_one_of_exists_ne_zero
    [IsAlgClosed K] (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (hP : ∀ᶠ s in atTop, (I.hilbertFunction s : ℚ) = P.eval (s : ℚ))
    (hV : ∃ v ∈ zeroLocus K I, v ≠ 0) :
    ringKrullDim (MvPolynomial σ k ⧸ vanishingIdeal k (zeroLocus K I)) =
      (P.natDegree + 1 : ℕ) := by
  obtain ⟨v, hv, hv0⟩ := hV
  -- If the Hilbert polynomial vanishes, a power of each coordinate vanishes at v.
  have hP0 : P ≠ 0 := fun h ↦ by
    obtain ⟨r, hr⟩ := (hilbertPolynomial_eq_zero_iff hP).mp h
    exact hv0 (TauCeti.zeroLocus_subset_singleton_zero_of_pow_idealOfVars_le hr hv)
  rw [vanishingIdeal_zeroLocus_eq_radical, TauCeti.ringKrullDim_quotient_radical,
    hI.ringKrullDim_quotient_eq_natDegree_hilbertPolynomial_add_one hP hP0]

/-- **The dimension theorem for projective zero sets.** Let `I` be a homogeneous ideal of
`k[X_i : i ∈ σ]` in finitely many variables with a projective zero over `k`, and let `P` agree
with the Hilbert function of `I` in all large degrees. For every algebraically closed extension
`K` of `k`, the ideal `I(V(I))` of polynomials vanishing on the zero set `V(I) ⊆ K^σ` has
`ringKrullDim (k[X] ⧸ I(V(I))) = deg P + 1`. -/
theorem ringKrullDim_quotient_vanishingIdeal_eq_natDegree_hilbertPolynomial_add_one
    [IsAlgClosed K] (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (hP : ∀ᶠ s in atTop, (I.hilbertFunction s : ℚ) = P.eval (s : ℚ))
    (hV : (TauCeti.projectiveZeroLocus I).Nonempty) :
    ringKrullDim (MvPolynomial σ k ⧸ vanishingIdeal k (zeroLocus K I)) =
      (P.natDegree + 1 : ℕ) := by
  obtain ⟨p, hp⟩ := hV
  apply
    hI.ringKrullDim_quotient_vanishingIdeal_eq_natDegree_hilbertPolynomial_add_one_of_exists_ne_zero
      hP
  refine ⟨algebraMap k K ∘ p.rep, ?_, ?_⟩
  · refine mem_zeroLocus_iff.mpr fun f hf ↦ ?_
    have h := TauCeti.mem_projectiveZeroLocus_iff.mp hp f hf p.rep
      (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)
    rw [aeval_algebraMap_apply, aeval_eq_eval, h, map_zero]
  · intro h
    apply p.rep_ne_zero
    funext i
    apply (algebraMap k K).injective
    rw [Pi.zero_apply, map_zero]
    exact congrFun h i

end Ideal.IsHomogeneous
