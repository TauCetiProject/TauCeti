/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import Mathlib.RingTheory.Polynomial.Quotient
public import TauCeti.RingTheory.Polynomial.Distinguished
public import TauCeti.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.PowerSeries.Weierstrass.AlgHom.Basic
import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly
import TauCeti.Topology.Algebra.Module.AutomaticContinuity
import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# Evaluating power series at a root of a distinguished polynomial

Let `A` be a commutative ring, complete for an ideal `I`, and `g ∈ A[X]` a polynomial
distinguished at `I`. Weierstrass division identifies `A⟦X⟧ ⧸ (g)` with `A[X] ⧸ (g)`
(`Polynomial.IsDistinguishedAt.algEquivQuotient`). Consequently a root `s` of `g` in any
commutative `A`-algebra `B` determines an `A`-algebra homomorphism
`Polynomial.IsDistinguishedAt.aevalRoot : A⟦X⟧ →ₐ[A] B` sending `X` to `s`: a power series is
evaluated through its Weierstrass remainder modulo `g`. The construction uses no topology on `B`.
If `A` is a compact Hausdorff topological ring, this evaluation is continuous for the
coefficient topology and any topology on `B` with continuous addition and scalar action.

This is how power series over the integers `O` of a local field are evaluated at the torsion
points of a Lubin–Tate formal group: such a point is a root of an iterate of a Lubin–Tate
polynomial, which is distinguished at the maximal ideal of `O`.

## Main definitions

* `Polynomial.IsDistinguishedAt.aevalRoot`: evaluation of power series at a root of `g`.
* `TauCeti.PowerSeries.quotientSpanXSubCAlgEquiv`: for `a ∈ I`, the isomorphism
  `A⟦X⟧ ⧸ (X - a) ≃ₐ[A] A` sending `X` to `a`, the power series analogue of Mathlib's
  `Polynomial.quotientSpanXSubCAlgEquiv`.

## Main results

* `Polynomial.IsDistinguishedAt.algEquivQuotient_mk`: the identification of `A[X] ⧸ (g)` with
  `A⟦X⟧ ⧸ (g)` on classes of polynomials.
* `Polynomial.IsDistinguishedAt.continuous_aevalRoot`: if `A` is a compact Hausdorff
  topological ring, evaluation is continuous for any topology on `B` with continuous
  addition and scalar action.
* `Polynomial.IsDistinguishedAt.hasEval`: under the same hypotheses, every root of `g` is
  topologically nilpotent.
* `PowerSeries.hasEval_sub_one_of_pow_prime_pow_eq_one` applies this to prime-power
  roots of unity minus one when the prime belongs to `I`.
* `Polynomial.IsDistinguishedAt.aevalRoot_coe`: on polynomials it is `Polynomial.aeval s`.
* `Polynomial.IsDistinguishedAt.eq_aevalRoot`: it is the only `A`-algebra homomorphism
  `A⟦X⟧ →ₐ[A] B` sending `X` to the specified root `s`.
* `Polynomial.IsDistinguishedAt.map_aevalRoot`: algebra homomorphisms commute with it.
* `Polynomial.IsDistinguishedAt.aevalRoot_subst`: evaluating `φ(ψ)` at `s` is evaluating `φ` at
  the value of `ψ` at `s`, when that value is again a root of `g`.
* `Polynomial.IsDistinguishedAt.exists_aevalRoot_eq_aeval`: every value is a polynomial in `s`.
* `TauCeti.PowerSeries.quotientSpanXSubCAlgEquiv_mk`: `A⟦X⟧ ⧸ (X - a) ≃ A` is the evaluation
  `Polynomial.IsDistinguishedAt.aevalRoot` at `a`.
-/

public section

noncomputable section

open PowerSeries

namespace Polynomial.IsDistinguishedAt

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {g : A[X]} {I : Ideal A}
  (H : g.IsDistinguishedAt I) [IsAdicComplete I A] {s : B} (hs : aeval s g = 0)

/-- Weierstrass division's identification `A[X] ⧸ (g) ≃ A⟦X⟧ ⧸ (g)` sends the class of a
polynomial to the class of the same polynomial, viewed as a power series. -/
theorem algEquivQuotient_mk (p : A[X]) :
    H.algEquivQuotient (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (p : A⟦X⟧) := by
  simp only [algEquivQuotient_apply, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
    coeToPowerSeries.algHom_apply, Algebra.algebraMap_self, PowerSeries.map_id, id_eq]

/-- Evaluation of power series at a root `s` of a distinguished polynomial `g`, through the
identification of `A⟦X⟧ ⧸ (g)` with `A[X] ⧸ (g)` given by Weierstrass division. -/
def aevalRoot : A⟦X⟧ →ₐ[A] B :=
  ((AdjoinRoot.liftAlgHom g (Algebra.ofId A B) s
    (by rwa [Algebra.toRingHom_ofId, ← aeval_def])).comp H.algEquivQuotient.symm.toAlgHom).comp
      (Ideal.Quotient.mkₐ A _)

open scoped PowerSeries.WithPiTopology in
/-- Let `A` be an `I`-adically complete compact Hausdorff topological ring and `g`
distinguished at `I`. Evaluation at a root of `g` in a commutative `A`-algebra with
continuous addition and scalar action is continuous for the coefficient topology. -/
theorem continuous_aevalRoot [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A]
    [T2Space A] [TopologicalSpace B] [ContinuousAdd B] [ContinuousSMul A B] :
    Continuous (H.aevalRoot hs) := by
  let J : Ideal A⟦X⟧ := Ideal.span {(g : A⟦X⟧)}
  have : IsClosed (J : Set A⟦X⟧) := Ideal.isClosed_span_singleton_of_compactSpace _
  have := H.isWeierstrassFactorizationAt.finite_quotient
  have : ContinuousSMul A (A⟦X⟧ ⧸ J) := IsScalarTower.continuousSMul A⟦X⟧
  rw [aevalRoot, AlgHom.coe_comp, ← AlgHom.coe_toLinearMap, Ideal.Quotient.mkₐ_eq_mk]
  exact (LinearMap.continuous_of_finite_of_compactSpace _).comp
    (QuotientRing.isOpenQuotientMap_mk J).continuous

private theorem aevalRoot_apply (φ : A⟦X⟧) :
    H.aevalRoot hs φ = AdjoinRoot.liftAlgHom g (Algebra.ofId A B) s
      (by rwa [Algebra.toRingHom_ofId, ← aeval_def])
      (H.algEquivQuotient.symm (Ideal.Quotient.mk _ φ)) :=
  (rfl)

/-- On a polynomial, evaluation at a root of `g` is the polynomial evaluation. -/
@[simp]
theorem aevalRoot_coe (p : A[X]) : H.aevalRoot hs (p : A⟦X⟧) = aeval s p := by
  have h : H.algEquivQuotient.symm (Ideal.Quotient.mk _ (p : A⟦X⟧)) = AdjoinRoot.mk g p :=
    H.algEquivQuotient.symm_apply_eq.mpr (H.algEquivQuotient_mk p).symm
  rw [aevalRoot_apply, h, AdjoinRoot.liftAlgHom_mk, Algebra.toRingHom_ofId, aeval_def]

@[simp]
theorem aevalRoot_X : H.aevalRoot hs PowerSeries.X = s := by
  simpa using H.aevalRoot_coe hs Polynomial.X

open scoped PowerSeries.WithPiTopology in
include H hs in
/-- Let `A` be an `I`-adically complete compact Hausdorff topological ring and `g`
distinguished at `I`. Every root of `g` in a commutative `A`-algebra with continuous
addition and scalar action is topologically nilpotent. -/
theorem hasEval [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A]
    [T2Space A] [TopologicalSpace B] [ContinuousAdd B] [ContinuousSMul A B] :
    PowerSeries.HasEval s := by
  rw [← H.aevalRoot_X hs]
  exact PowerSeries.HasEval.X.map (H.continuous_aevalRoot hs)

/-- For prime `p` over a compact Hausdorff commutative topological ring complete at an
ideal containing `p`, if `ζ ^ (p ^ n) = 1` in a commutative algebra with continuous addition
and scalar action, then `ζ - 1` is topologically nilpotent. -/
theorem _root_.PowerSeries.hasEval_sub_one_of_pow_prime_pow_eq_one {p n : ℕ} [Fact p.Prime]
    {R Ω : Type*} [CommRing R] [CommRing Ω] [Algebra R Ω] {I : Ideal R}
    [IsAdicComplete I R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
    [T2Space R] [TopologicalSpace Ω] [ContinuousAdd Ω] [ContinuousSMul R Ω]
    (hpI : (p : R) ∈ I) {ζ : Ω} (h : ζ ^ p ^ n = 1) : HasEval (ζ - 1) :=
  (TauCeti.Polynomial.isDistinguishedAt_one_add_X_pow_sub_one Fact.out hpI n).hasEval
    (by simp [h])

/-- Equal roots give the same value of every power series. -/
theorem aevalRoot_congr {s' : B} (hs' : aeval s' g = 0) (h : s = s') (φ : A⟦X⟧) :
    H.aevalRoot hs φ = H.aevalRoot hs' φ := by
  subst h
  rfl

/-- Evaluation at a root of `g` kills every multiple of `g`. -/
theorem aevalRoot_eq_zero_of_mem {φ : A⟦X⟧} (hφ : φ ∈ Ideal.span {(g : A⟦X⟧)}) :
    H.aevalRoot hs φ = 0 := by
  rw [aevalRoot, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr hφ, map_zero]

/-- A power series without constant term evaluates to a multiple of `s`. -/
theorem dvd_aevalRoot {φ : A⟦X⟧} (hφ : PowerSeries.constantCoeff φ = 0) : s ∣ H.aevalRoot hs φ := by
  obtain ⟨ψ, rfl⟩ := PowerSeries.X_dvd_iff.mpr hφ
  rw [map_mul, aevalRoot_X]
  exact dvd_mul_right s _

/-- At the root `0`, a power series without constant term evaluates to `0`. -/
theorem aevalRoot_eq_zero (h0 : s = 0) {φ : A⟦X⟧} (hφ : PowerSeries.constantCoeff φ = 0) :
    H.aevalRoot hs φ = 0 := by
  subst h0
  exact zero_dvd_iff.mp (H.dvd_aevalRoot hs hφ)

/-- Every value of the evaluation at `s` is a polynomial in `s`. -/
theorem exists_aevalRoot_eq_aeval (φ : A⟦X⟧) : ∃ p : A[X], H.aevalRoot hs φ = aeval s p := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (H.algEquivQuotient.symm (Ideal.Quotient.mk _ φ))
  exact ⟨p, by rw [aevalRoot_apply, ← hp, AdjoinRoot.liftAlgHom_mk, Algebra.toRingHom_ofId,
    aeval_def]⟩

/-- An `A`-algebra homomorphism `A⟦X⟧ →ₐ[A] B` sending `X` to a root of `g` is the evaluation at
that root. -/
theorem eq_aevalRoot {φ : A⟦X⟧ →ₐ[A] B} (hφX : φ PowerSeries.X = s) : φ = H.aevalRoot hs :=
  H.algHom_ext (by rw [PowerSeries.algHom_coe_eq_aeval, hφX, hs]) (by rw [hφX, aevalRoot_X])

/-- An `A`-algebra homomorphism `ψ : B →ₐ[A] C` commutes with evaluation at a root of `g`: the
image of the value of `φ` at `s` is the value of `φ` at the root `ψ s`. -/
theorem map_aevalRoot {C : Type*} [CommRing C] [Algebra A C] (ψ : B →ₐ[A] C)
    (φ : A⟦X⟧) : ψ (H.aevalRoot hs φ) =
      H.aevalRoot (s := ψ s) (by rw [aeval_algHom_apply ψ, hs, map_zero]) φ := by
  have h := H.eq_aevalRoot (by rw [aeval_algHom_apply ψ, hs, map_zero])
    (φ := ψ.comp (H.aevalRoot hs))
    (by rw [AlgHom.comp_apply, aevalRoot_X])
  exact DFunLike.congr_fun h φ

/-- Polynomial evaluation at a value of `aevalRoot` is the value of the substituted series. -/
theorem aeval_aevalRoot (p : A[X]) {ψ : A⟦X⟧} (hψ : HasSubst ψ) :
    aeval (H.aevalRoot hs ψ) p = H.aevalRoot hs ((p : A⟦X⟧).subst ψ) := by
  rw [subst_coe hψ, Polynomial.aeval_algHom_apply]

/-- Evaluating `φ(ψ)` at `s` is evaluating `φ` at the value `ψ(s)`, provided it is again a root
of `g`. -/
theorem aevalRoot_subst {ψ : A⟦X⟧} (hψ : HasSubst ψ) (hs' : aeval (H.aevalRoot hs ψ) g = 0)
    (φ : A⟦X⟧) : H.aevalRoot hs (φ.subst ψ) = H.aevalRoot hs' φ := by
  have h := H.eq_aevalRoot hs' (φ := (H.aevalRoot hs).comp (substAlgHom hψ))
    (by rw [AlgHom.comp_apply, substAlgHom_X])
  simpa [coe_substAlgHom] using DFunLike.congr_fun h φ

end Polynomial.IsDistinguishedAt

namespace TauCeti

open _root_.Polynomial

variable {A : Type*} [CommRing A] {I : Ideal A} {a : A}

variable [IsAdicComplete I A]

/-- **`A⟦X⟧ ⧸ (X - a) ≃ A` via `X ↦ a`**, for `A` complete at an ideal containing `a`: Weierstrass
division identifies the quotient with `A[X] ⧸ (X - a)`, which is `A` by Mathlib's
`Polynomial.quotientSpanXSubCAlgEquiv`. -/
noncomputable def PowerSeries.quotientSpanXSubCAlgEquiv (ha : a ∈ I) :
    (A⟦X⟧ ⧸ Ideal.span {PowerSeries.X - PowerSeries.C a}) ≃ₐ[A] A :=
  (Ideal.quotientEquivAlgOfEq A (by simp)).trans <|
    (Polynomial.isDistinguishedAt_X_sub_C ha).algEquivQuotient.symm.trans
      (_root_.Polynomial.quotientSpanXSubCAlgEquiv a)

/-- The isomorphism `A⟦X⟧ ⧸ (X - a) ≃ A` evaluates a power series at the root `a` of `X - a`,
in the sense of `Polynomial.IsDistinguishedAt.aevalRoot`. -/
@[simp]
theorem PowerSeries.quotientSpanXSubCAlgEquiv_mk (ha : a ∈ I) (f : A⟦X⟧) :
    PowerSeries.quotientSpanXSubCAlgEquiv ha (Ideal.Quotient.mk _ f) =
      (Polynomial.isDistinguishedAt_X_sub_C ha).aevalRoot (s := a) (by simp) f := by
  have hX : PowerSeries.quotientSpanXSubCAlgEquiv ha
      (Ideal.Quotient.mk _ ((Polynomial.X : A[X]) : A⟦X⟧)) = a := by
    rw [quotientSpanXSubCAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
      AlgEquiv.trans_apply, ← (Polynomial.isDistinguishedAt_X_sub_C ha).algEquivQuotient_mk,
      AlgEquiv.symm_apply_apply, _root_.Polynomial.quotientSpanXSubCAlgEquiv_mk, eval_X]
  have h := (Polynomial.isDistinguishedAt_X_sub_C ha).eq_aevalRoot (s := a) (by simp)
    (φ := (PowerSeries.quotientSpanXSubCAlgEquiv ha).toAlgHom.comp (Ideal.Quotient.mkₐ A _))
    (by simpa using hX)
  exact DFunLike.congr_fun h f

/-- The inverse of `A⟦X⟧ ⧸ (X - a) ≃ A` is the algebra map. -/
@[simp]
theorem PowerSeries.quotientSpanXSubCAlgEquiv_symm_apply (ha : a ∈ I) (b : A) :
    (PowerSeries.quotientSpanXSubCAlgEquiv ha).symm b = algebraMap A _ b := by
  simpa using (PowerSeries.quotientSpanXSubCAlgEquiv ha).symm.commutes b

end TauCeti
