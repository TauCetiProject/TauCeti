/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.LocalSlice
public import TauCeti.RingTheory.ExponentialMap.MakarLimanov
public import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Exponential maps on domains of transcendence degree one

Let `A` be a domain over a field `k` with `Algebra.trdeg k A = 1`, and let `L` be the algebraic
closure of `k` in `A` (`Subalgebra.algebraicClosure k A`). The ring of invariants of an exponential
map on `A` is algebraically closed in `A`, so it contains `L`; for a nontrivial exponential map it
has transcendence degree zero, so it is equal to `L`. The leading coefficient of a local slice is
then a nonzero element algebraic over `k`, hence a unit, and the slice theorem shows that `A` is a
polynomial ring in one variable over `L`. Geometrically, an affine curve with a nontrivial action
of the additive group is the affine line over the algebraic closure of the base field in its ring
of functions.

Consequently an algebra of transcendence degree one over `k` is either rigid or a polynomial ring
in one variable over `L`, and in the second case its Makar-Limanov invariant is `L`. If `k` is
algebraically closed in `A`, the Makar-Limanov invariant therefore tells whether `A` is
isomorphic to `k[x]`. These are the facts about curves that the cancellation theorems for curves
and surfaces are built on.

## Main results

* `TauCeti.ExponentialMap.invariants_eq_algebraicClosure_of_trdeg_one`: if `A` has transcendence
  degree one over `R`, the ring of invariants of every nontrivial exponential map is the algebraic
  closure of `R` in `A`.
* `TauCeti.ExponentialMap.IsLocalSlice.isUnit_leadingCoeff_of_trdeg_one`,
  `TauCeti.ExponentialMap.IsLocalSlice.isSlice_ringInverse_mul_of_trdeg_one`: over a field, the
  leading coefficient of a local slice is a unit, so every local slice is a slice up to a unit.
* `TauCeti.ExponentialMap.IsLocalSlice.bijective_aeval_of_trdeg_one`,
  `TauCeti.ExponentialMap.exists_bijective_aeval_of_trdeg_one`: over a field, `A` is a polynomial
  ring in every local slice over the ring of invariants, so in one variable whenever the
  exponential map is nontrivial.
* `TauCeti.makarLimanov_eq_algebraicClosure_of_trdeg_one`: a non-rigid algebra of transcendence
  degree one has Makar-Limanov invariant equal to the algebraic closure of the scalars in it.
* `TauCeti.not_isRigid_iff_exists_bijective_aeval_of_trdeg_one`: a domain of transcendence degree
  one over a field `k` is not rigid exactly when it is a polynomial ring in one variable over the
  algebraic closure of `k` in it.
* `TauCeti.not_isRigid_iff_nonempty_algEquiv_polynomial_of_trdeg_one`,
  `TauCeti.makarLimanov_eq_bot_iff_nonempty_algEquiv_polynomial_of_trdeg_one`: if moreover `k` is
  algebraically closed in `A`, then `A` is not rigid, equivalently `ML(A) = k`, exactly when
  `A ≅ k[x]`.

## References

* A. J. Crachiola and L. G. Makar-Limanov, *On the rigidity of small domains*, J. Algebra 284
  (2005), 1–12, Lemma 2.3.
* P. M. S. Sai Krishna, *An algebraic characterization of the affine three space in arbitrary
  characteristic*, arXiv:2308.05424, Lemma 2.7.
-/

public section

open Polynomial nonZeroDivisors

namespace TauCeti

namespace ExponentialMap

section AlgebraicClosure

variable {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra R A]
  {φ : ExponentialMap R A}

/-- **The invariants on a domain of transcendence degree one.** If a domain `A` has transcendence
degree one over a domain `R`, the ring of invariants of every nontrivial exponential map on `A` over
`R` is the algebraic closure of `R` in `A`. -/
theorem invariants_eq_algebraicClosure_of_trdeg_one (h : Algebra.trdeg R A = 1)
    (hφ : φ ≠ trivial R A) : φ.invariants = Subalgebra.algebraicClosure R A := by
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 <| by
    by_contra hinj
    simp [trdeg_eq_zero_of_not_injective hinj] at h
  refine le_antisymm (fun a ha ↦ ?_) φ.algebraicClosure_le_invariants
  -- The invariants have transcendence degree zero, so they are algebraic over `R`.
  have h0 : Algebra.trdeg R φ.invariants = 0 := by
    rw [← Cardinal.add_one_inj, zero_add, trdeg_invariants_add_one hφ, h]
  have := (trdeg_eq_zero_iff.1 h0).isAlgebraic (⟨a, ha⟩ : φ.invariants)
  exact (isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective φ.invariants A)).2 this

end AlgebraicClosure

section Field

variable {k A : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A] {φ : ExponentialMap k A}
  {s : A}

/-- On a domain of transcendence degree one over a field, the leading coefficient of a local slice
is a unit. -/
theorem IsLocalSlice.isUnit_leadingCoeff_of_trdeg_one (h : Algebra.trdeg k A = 1)
    (hs : φ.IsLocalSlice s) : IsUnit (φ.leadingCoeff s) := by
  have hc : φ.leadingCoeff s ∈ Subalgebra.algebraicClosure k A :=
    invariants_eq_algebraicClosure_of_trdeg_one h hs.ne_trivial ▸ φ.leadingCoeff_mem_invariants s
  exact ((Subalgebra.mem_algebraicClosure k A).1 hc).isIntegral.isUnit hs.leadingCoeff_ne_zero

/-- On a domain of transcendence degree one over a field, every local slice `s` is a slice up to a
unit: dividing `s` by its leading coefficient gives a slice. -/
theorem IsLocalSlice.isSlice_ringInverse_mul_of_trdeg_one (h : Algebra.trdeg k A = 1)
    (hs : φ.IsLocalSlice s) : φ.IsSlice (Ring.inverse (φ.leadingCoeff s) * s) :=
  hs.isSlice_ringInverse_mul (hs.isUnit_leadingCoeff_of_trdeg_one h)

/-- **A domain of transcendence degree one with a nontrivial exponential map is a polynomial ring
in one variable** over the ring of invariants, which is the algebraic closure of the field `k` in
it by `TauCeti.ExponentialMap.invariants_eq_algebraicClosure_of_trdeg_one`. Every local slice is a
variable. -/
theorem IsLocalSlice.bijective_aeval_of_trdeg_one (h : Algebra.trdeg k A = 1)
    (hs : φ.IsLocalSlice s) :
    Function.Bijective (aeval s : φ.invariants[X] →ₐ[φ.invariants] A) :=
  hs.bijective_aeval (hs.isUnit_leadingCoeff_of_trdeg_one h)

/-- **A domain of transcendence degree one over a field with a nontrivial exponential map is a
polynomial ring in one variable over the ring of invariants**, which is the algebraic closure of `k`
in it by `TauCeti.ExponentialMap.invariants_eq_algebraicClosure_of_trdeg_one`. -/
theorem exists_bijective_aeval_of_trdeg_one (h : Algebra.trdeg k A = 1) (hφ : φ ≠ trivial k A) :
    ∃ s : A, Function.Bijective (aeval s : φ.invariants[X] →ₐ[φ.invariants] A) :=
  let ⟨s, hs⟩ := exists_isLocalSlice hφ
  ⟨s, hs.bijective_aeval_of_trdeg_one h⟩

end Field

end ExponentialMap

open ExponentialMap

/-! ### The Makar-Limanov invariant -/

section MakarLimanov

variable {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra R A]

/-- **The Makar-Limanov invariant of a domain of transcendence degree one** that is not rigid is the
algebraic closure of the scalars in it. -/
theorem makarLimanov_eq_algebraicClosure_of_trdeg_one (h : Algebra.trdeg R A = 1)
    (hA : ¬ IsRigid R A) : makarLimanov R A = Subalgebra.algebraicClosure R A := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ExponentialMap R A, φ ≠ trivial R A := by
    simpa [isRigid_iff] using hA
  refine le_antisymm ((makarLimanov_le_invariants φ).trans
    (invariants_eq_algebraicClosure_of_trdeg_one h hφ).le) (le_makarLimanov_iff.2 fun ψ ↦ ?_)
  by_cases hψ : ψ = trivial R A
  · rw [invariants_eq_top_iff.2 hψ]
    exact le_top
  · exact (invariants_eq_algebraicClosure_of_trdeg_one h hψ).ge

end MakarLimanov

section Field

variable {k A : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A]

/-- **A domain of transcendence degree one over a field `k` is either rigid or a polynomial ring in
one variable over the algebraic closure of `k` in it.** -/
theorem not_isRigid_iff_exists_bijective_aeval_of_trdeg_one (h : Algebra.trdeg k A = 1) :
    ¬ IsRigid k A ↔ ∃ s : A, Function.Bijective
      (aeval s : (Subalgebra.algebraicClosure k A)[X] →ₐ[Subalgebra.algebraicClosure k A] A) := by
  constructor
  · intro hA
    obtain ⟨φ, hφ⟩ : ∃ φ : ExponentialMap k A, φ ≠ trivial k A := by
      simpa [isRigid_iff] using hA
    -- Restate the slice theorem over a subalgebra equal to the invariants.
    have key (B : Subalgebra k A) (hB : φ.invariants = B) :
        ∃ s : A, Function.Bijective (aeval s : B[X] →ₐ[B] A) := by
      subst hB
      exact exists_bijective_aeval_of_trdeg_one h hφ
    exact key _ (invariants_eq_algebraicClosure_of_trdeg_one h hφ)
  · rintro ⟨s, hs⟩
    exact (isRigid_congr ((AlgEquiv.ofBijective _ hs).restrictScalars k)).not.1
      (not_isRigid_polynomial _ _)

variable (hk : Subalgebra.algebraicClosure k A = ⊥)
include hk

/-- If `k` is algebraically closed in a domain `A` of transcendence degree one over `k`, then `A` is
not rigid exactly when it is isomorphic to `k[x]`. -/
theorem not_isRigid_iff_nonempty_algEquiv_polynomial_of_trdeg_one (h : Algebra.trdeg k A = 1) :
    ¬ IsRigid k A ↔ Nonempty (A ≃ₐ[k] k[X]) := by
  rw [not_isRigid_iff_exists_bijective_aeval_of_trdeg_one h, hk]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨((AlgEquiv.ofBijective _ hs).restrictScalars k).symm.trans
      (mapAlgEquiv (Algebra.botEquiv k A))⟩
  · rintro ⟨e⟩
    have := (isRigid_congr e).not.2 (not_isRigid_polynomial _ _)
    rwa [not_isRigid_iff_exists_bijective_aeval_of_trdeg_one h, hk] at this

/-- **The Makar-Limanov invariant recognises the affine line among curves.** If `k` is
algebraically closed in a domain `A` of transcendence degree one over `k`, then `ML(A) = k` exactly
when `A` is isomorphic to `k[x]`. If `A` is not isomorphic to `k[x]`, then it is rigid, that is,
`ML(A) = A`, by
`TauCeti.not_isRigid_iff_nonempty_algEquiv_polynomial_of_trdeg_one`. -/
theorem makarLimanov_eq_bot_iff_nonempty_algEquiv_polynomial_of_trdeg_one
    (h : Algebra.trdeg k A = 1) : makarLimanov k A = ⊥ ↔ Nonempty (A ≃ₐ[k] k[X]) := by
  rw [← not_isRigid_iff_nonempty_algEquiv_polynomial_of_trdeg_one hk h]
  refine ⟨fun hML hA ↦ ?_, fun hA ↦ hk ▸ makarLimanov_eq_algebraicClosure_of_trdeg_one h hA⟩
  -- A rigid algebra with `ML(A) = k` would be algebraic over `k`.
  rw [isRigid_iff_makarLimanov_eq_top.1 hA, ← hk] at hML
  have : Algebra.IsAlgebraic k A :=
    ⟨fun a ↦ (Subalgebra.mem_algebraicClosure k A).1 (hML ▸ Algebra.mem_top)⟩
  simp [trdeg_eq_zero] at h

end Field

end TauCeti
