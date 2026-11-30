/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
public import TauCeti.RingTheory.RamificationInertia.TamelyRamifiedAlong
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.ReducedDivisor
import TauCeti.RingTheory.DiscreteValuationRing.MinimalPrime
import TauCeti.RingTheory.Ideal.GoingDown
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Ramification of standard covers along their divisor

Let `A` be a Noetherian ring, `f ∈ A` a nonzerodivisor with `A ⧸ (f)` reduced and `e ≠ 0`. The
standard cover `C = A[x]/(x^e − f)` is tamely ramified along `f` iff `e` is invertible in the
residue field of every prime minimal over `f`; in particular it is when `e` is invertible in `A`.
If `f` is not a unit, `C` is unramified along `f` only for `e = 1`.

Let `Q` be a prime of `C` minimal over `fC` and `P = Q ∩ A`. Since `C` is free over `A`, going
down shows that `P` is minimal over `f`, so `A_P` is a discrete valuation ring with uniformizer
`f`. Since `C ⧸ (x) ≅ A ⧸ (f)` is reduced, `C_Q` is a discrete valuation ring with uniformizer `x`.
Then `P C_Q = f C_Q = x^e C_Q`, so the ramification index of `Q` over `A` is `e`. Every element of
`C` is congruent modulo `x` to an element of `A`, so the residue field extension `κ(Q) / κ(P)` is
trivial, in particular separable.

## Main results

* `TauCeti.standardTameCover_ramificationIdx_eq`: a prime of `C` minimal over `fC` has
  ramification index `e` over `A`.
* `TauCeti.standardTameCover_algebraMap_residueField_surjective` and
  `TauCeti.standardTameCover_isSeparable_residueField`: at a prime of `C` containing `f`, the
  residue field extension is trivial, in particular separable.
* `TauCeti.standardTameCover_isTamelyRamifiedAlong_iff` and
  `TauCeti.standardTameCover_isTamelyRamifiedAlong`: `C` is tamely ramified along `f` iff `e` is
  invertible at the primes minimal over `f`, in particular when `e` is invertible in `A`.
* `TauCeti.standardTameCover_isUnramifiedAlong_iff`: for `f` not a unit, `C` is unramified along
  `f` iff `e = 1`.

## References

* [Stacks Project, Example 58.31.4](https://stacks.math.columbia.edu/tag/0EYF).
-/

public section

open Polynomial

namespace TauCeti

variable {A : Type*} [CommRing A] {f : A} {e : ℕ}

/-- **The residue fields of a standard cover over its divisor.** At a prime `Q` of
`A[x]/(x^e − f)` containing `f`, for `e ≠ 0`, the residue field extension `κ(Q) / κ(Q ∩ A)` is
trivial. -/
theorem standardTameCover_algebraMap_residueField_surjective (he : e ≠ 0)
    (Q : Ideal (standardTameCover A f e)) [Q.IsPrime]
    (hfQ : algebraMap A (standardTameCover A f e) f ∈ Q)
    [Algebra (Localization.AtPrime (Q.under A)) (Localization.AtPrime Q)]
    [IsScalarTower A (Localization.AtPrime (Q.under A)) (Localization.AtPrime Q)] :
    Function.Surjective (algebraMap (Q.under A).ResidueField Q.ResidueField) := by
  have hxQ : AdjoinRoot.root (X ^ e - C f) ∈ Q := by
    refine Ideal.IsPrime.mem_of_pow_mem ‹_› e ?_
    rwa [AdjoinRoot.root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq]
  -- Every element of the cover is congruent modulo the root `x ∈ Q` to an element of `A`.
  have hA (c : standardTameCover A f e) :
      ∃ a : A, algebraMap _ Q.ResidueField c = algebraMap A Q.ResidueField a := by
    let φ := standardTameCoverQuotientSpanRootAlgEquiv f he
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk _ c))
    have hmk : Ideal.Quotient.mk (Ideal.span {AdjoinRoot.root (X ^ e - C f)}) c =
        Ideal.Quotient.mk _ (AdjoinRoot.of _ a) := by
      rw [← standardTameCoverQuotientSpanRootAlgEquiv_symm_mk f he, ha, AlgEquiv.symm_apply_apply]
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton] at hmk
    refine ⟨a, ?_⟩
    rw [IsScalarTower.algebraMap_apply A (standardTameCover A f e) Q.ResidueField,
      AdjoinRoot.algebraMap_eq, ← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
    obtain ⟨d, hd⟩ := hmk
    exact hd ▸ Ideal.mul_mem_right d Q hxQ
  intro z
  obtain ⟨c, d, -, rfl⟩ := IsFractionRing.div_surjective (A := standardTameCover A f e ⧸ Q) z
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
  obtain ⟨a, ha⟩ := hA c
  obtain ⟨b, hb⟩ := hA d
  refine ⟨algebraMap A _ a / algebraMap A _ b, ?_⟩
  rw [map_div₀, Ideal.algebraMap_quotient_residueField_mk,
    Ideal.algebraMap_quotient_residueField_mk, ha, hb, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

/-- At a prime `Q` of `A[x]/(x^e − f)` containing `f`, for `e ≠ 0`, the residue field extension
`κ(Q) / κ(Q ∩ A)` is separable. -/
theorem standardTameCover_isSeparable_residueField (he : e ≠ 0)
    (Q : Ideal (standardTameCover A f e)) [Q.IsPrime]
    (hfQ : algebraMap A (standardTameCover A f e) f ∈ Q)
    [Algebra (Localization.AtPrime (Q.under A)) (Localization.AtPrime Q)]
    [IsScalarTower A (Localization.AtPrime (Q.under A)) (Localization.AtPrime Q)] :
    Algebra.IsSeparable (Q.under A).ResidueField Q.ResidueField := by
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := standardTameCover_algebraMap_residueField_surjective he Q hfQ z
  exact isSeparable_algebraMap y

/-- **The ramification index of a standard cover along its divisor.** Let `A` be Noetherian, `f` a
nonzerodivisor with `A ⧸ (f)` reduced and `e ≠ 0`. Every prime of `A[x]/(x^e − f)` minimal over
`f` has ramification index `e` over `A`. -/
theorem standardTameCover_ramificationIdx_eq [IsNoetherianRing A] (hf : f ∈ nonZeroDivisors A)
    [IsReduced (A ⧸ Ideal.span {f})] (he : e ≠ 0) (Q : Ideal (standardTameCover A f e)) [Q.IsPrime]
    (hQ : Q ∈ (Ideal.span {algebraMap A (standardTameCover A f e) f}).minimalPrimes) :
    Q.ramificationIdx A = e := by
  have : NeZero e := ⟨he⟩
  have := (monic_X_pow_sub_C f he).free_adjoinRoot
  have := IsNoetherianRing.of_finite A (standardTameCover A f e)
  let x := AdjoinRoot.root (X ^ e - C f)
  let P := Q.under A
  let AP := Localization.AtPrime P
  let CQ := Localization.AtPrime Q
  let := Localization.AtPrime.algebraOfLiesOver P Q
  -- `C_Q` is a discrete valuation ring with uniformizer `x`.
  have hx : x ∈ nonZeroDivisors (standardTameCover A f e) :=
    (standardTameCover_root_mem_nonZeroDivisors_iff he).mpr hf
  have : IsReduced (standardTameCover A f e ⧸ Ideal.span {x}) :=
    isReduced_of_injective (standardTameCoverQuotientSpanRootAlgEquiv f he)
      (standardTameCoverQuotientSpanRootAlgEquiv f he).injective
  have hQx : Q ∈ (Ideal.span {x}).minimalPrimes := by
    rwa [← standardTameCover_radical_span f he, Ideal.radical_minimalPrimes]
  have : IsRegularLocalRing CQ := isRegularLocalRing_of_mem_minimalPrimes CQ hx hQx
  have : IsDiscreteValuationRing CQ := isDiscreteValuationRing_of_mem_minimalPrimes CQ hx hQx
  have hirr := irreducible_algebraMap_of_mem_minimalPrimes CQ hx hQx
  -- By going down along the free extension, `P` is minimal over `f`, so `P A_P = f A_P`.
  have hP : P ∈ (Ideal.span {f}).minimalPrimes :=
    Ideal.under_mem_minimalPrimes_of_mem_minimalPrimes_map
      (by rwa [Ideal.map_span, Set.image_singleton])
  have hAP := maximalIdeal_eq_span_algebraMap_of_mem_minimalPrimes AP hP
  -- Hence `P C_Q = f C_Q`.
  have hPCQ : P.map (algebraMap A CQ) = Ideal.span {algebraMap A CQ f} := by
    rw [IsScalarTower.algebraMap_eq A AP CQ, ← Ideal.map_map,
      Localization.AtPrime.map_eq_maximalIdeal, hAP, Ideal.map_span, Set.image_singleton,
      RingHom.comp_apply]
  -- In `C_Q`, `f = x ^ e`.
  have hfx : algebraMap A CQ f = algebraMap _ CQ x ^ e := by
    rw [IsScalarTower.algebraMap_apply A (standardTameCover A f e) CQ, AdjoinRoot.algebraMap_eq,
      ← AdjoinRoot.root_X_pow_sub_C_pow e f, map_pow]
  refine Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow P Q e ?_
  rw [hPCQ, hfx, hirr.maximalIdeal_eq, Ideal.span_singleton_pow]

/-- For `e ≠ 0`, every prime of `A` minimal over `f` lies under a prime of `A[x]/(x^e − f)`
minimal over `f`. -/
private theorem exists_mem_minimalPrimes_under_eq (he : e ≠ 0) {P : Ideal A} [P.IsPrime]
    (hP : P ∈ (Ideal.span {f}).minimalPrimes) :
    ∃ (Q : Ideal (standardTameCover A f e)) (_ : Q.IsPrime),
      Q ∈ (Ideal.span {algebraMap A (standardTameCover A f e) f}).minimalPrimes ∧
        Q.under A = P := by
  have : NeZero e := ⟨he⟩
  have hmonic := monic_X_pow_sub_C f he
  have : Nontrivial A := (Ideal.Quotient.mk P).domain_nontrivial
  have : FaithfulSMul A (standardTameCover A f e) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (AdjoinRoot.of.injective_of_monic_of_degree_pos hmonic
        (by rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero he)]; exact_mod_cast Nat.pos_of_ne_zero he))
  obtain ⟨Q, hQ, hQP⟩ := (inferInstance : Nonempty (P.primesOver (standardTameCover A f e)))
  have := Ideal.mem_minimalPrimes_map_of_liesOver hP Q
  rw [Ideal.map_span, Set.image_singleton] at this
  exact ⟨Q, hQ, this, (Q.over_def P).symm⟩

/-- **Tame ramification of standard covers along their divisor.** Let `A` be Noetherian, `f` a
nonzerodivisor with `A ⧸ (f)` reduced and `e ≠ 0`. The standard cover `A[x]/(x^e − f)` is tamely
ramified along `f` iff `e` is invertible in the residue field of every prime minimal over `f`. -/
theorem standardTameCover_isTamelyRamifiedAlong_iff [IsNoetherianRing A]
    (hf : f ∈ nonZeroDivisors A) [IsReduced (A ⧸ Ideal.span {f})] (he : e ≠ 0) :
    Algebra.IsTamelyRamifiedAlong A (standardTameCover A f e) f ↔
      ∀ (P : Ideal A) [P.IsPrime], P ∈ (Ideal.span {f}).minimalPrimes →
        IsUnit ((e : ℕ) : P.ResidueField) := by
  refine ⟨fun h P _ hP ↦ ?_, fun h ↦ Algebra.isTamelyRamifiedAlong_def.mpr fun Q _ hQ hP ↦ ?_⟩
  · obtain ⟨Q, _, hQ, rfl⟩ := exists_mem_minimalPrimes_under_eq he hP
    simpa only [standardTameCover_ramificationIdx_eq hf he Q hQ] using
      h.isUnit_ramificationIdx Q hQ hP
  · let := Localization.AtPrime.algebraOfLiesOver (Q.under A) Q
    exact ⟨standardTameCover_isSeparable_residueField he Q
      (hQ.1.2 (Ideal.mem_span_singleton_self _)),
      by rw [standardTameCover_ramificationIdx_eq hf he Q hQ]; exact h _ hP⟩

/-- **Standard covers are tamely ramified along their divisor.** If `A` is Noetherian, `f` is a
nonzerodivisor with `A ⧸ (f)` reduced and `e` is invertible in `A`, the standard cover
`A[x]/(x^e − f)` is tamely ramified along `f`. -/
@[stacks 0EYF "tamely ramified along f"]
theorem standardTameCover_isTamelyRamifiedAlong [IsNoetherianRing A]
    (hf : f ∈ nonZeroDivisors A) [IsReduced (A ⧸ Ideal.span {f})] (he : IsUnit (e : A)) :
    Algebra.IsTamelyRamifiedAlong A (standardTameCover A f e) f := by
  refine Algebra.isTamelyRamifiedAlong_def.mpr fun Q _ hQ hP ↦ ?_
  -- A prime of the cover makes `A` nontrivial, so the unit `e` is nonzero.
  have : Nontrivial (standardTameCover A f e) := (Ideal.Quotient.mk Q).domain_nontrivial
  have : Nontrivial A := (algebraMap A (standardTameCover A f e)).domain_nontrivial
  have he0 : e ≠ 0 := fun h0 ↦ by simp [h0] at he
  refine Algebra.isTamelyRamifiedAlong_def.mp
    ((standardTameCover_isTamelyRamifiedAlong_iff hf he0).mpr fun P _ _ ↦ ?_) Q hQ hP
  simpa only [map_natCast] using he.map (algebraMap A P.ResidueField)

/-- **A standard cover is unramified along its divisor only for `e = 1`.** Let `A` be Noetherian,
`f` a nonunit nonzerodivisor with `A ⧸ (f)` reduced, and `e ≠ 0`. The standard cover
`A[x]/(x^e − f)` is unramified along `f` iff `e = 1`. -/
theorem standardTameCover_isUnramifiedAlong_iff [IsNoetherianRing A]
    (hf : f ∈ nonZeroDivisors A) (hfu : ¬IsUnit f) [IsReduced (A ⧸ Ideal.span {f})] (he : e ≠ 0) :
    Algebra.IsUnramifiedAlong A (standardTameCover A f e) f ↔ e = 1 := by
  refine ⟨fun h ↦ ?_, fun he1 ↦ Algebra.isUnramifiedAlong_def.mpr fun Q _ hQ _ ↦ ?_⟩
  · obtain ⟨P, hP⟩ := (Ideal.span {f}).nonempty_minimalPrimes
      (by rwa [ne_eq, Ideal.span_singleton_eq_top])
    have : P.IsPrime := hP.1.1
    obtain ⟨Q, _, hQ, rfl⟩ := exists_mem_minimalPrimes_under_eq he hP
    rw [← standardTameCover_ramificationIdx_eq hf he Q hQ, h.ramificationIdx_eq_one Q hQ hP]
  · let := Localization.AtPrime.algebraOfLiesOver (Q.under A) Q
    exact ⟨(standardTameCover_ramificationIdx_eq hf he Q hQ).trans he1,
      standardTameCover_isSeparable_residueField he Q (hQ.1.2 (Ideal.mem_span_singleton_self _))⟩

end TauCeti
