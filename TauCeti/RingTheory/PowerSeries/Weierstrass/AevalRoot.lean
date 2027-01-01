/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import Mathlib.RingTheory.Polynomial.Quotient
public import TauCeti.RingTheory.Polynomial.Distinguished
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Weierstrass.AlgHom.Basic

/-!
# Evaluating power series at a root of a distinguished polynomial

Let `A` be a commutative ring, complete for an ideal `I`, and `g ∈ A[X]` a polynomial
distinguished at `I`. Weierstrass division identifies `A⟦X⟧ ⧸ (g)` with `A[X] ⧸ (g)`
(`Polynomial.IsDistinguishedAt.algEquivQuotient`). Consequently a root `s` of `g` in any
commutative `A`-algebra `B` determines an `A`-algebra homomorphism
`Polynomial.IsDistinguishedAt.aevalRoot : A⟦X⟧ →ₐ[A] B` sending `X` to `s`: a power series is
evaluated through its Weierstrass remainder modulo `g`. No topology on `B` is involved.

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
* `Polynomial.IsDistinguishedAt.aevalRoot_coe`: on polynomials it is `Polynomial.aeval s`.
* `Polynomial.IsDistinguishedAt.eq_aevalRoot`: it is the only `A`-algebra homomorphism
  `A⟦X⟧ →ₐ[A] B` sending `X` to a root of `g`.
* `Polynomial.IsDistinguishedAt.map_aevalRoot_of_comp_eq` and
  `Polynomial.IsDistinguishedAt.map_aevalRoot`: homomorphisms of algebras commute with it. So do
  homomorphisms `σ` which are semilinear along a map `A → A'` of coefficient rings, when `σ s` is a
  root of a polynomial distinguished at an ideal for which `A'` is complete.
* `Polynomial.IsDistinguishedAt.aevalRoot_map_algebraMap`: it does not change when the coefficients
  are extended to an `A`-algebra `A'` under `B`, when `s` is also a root of a polynomial over `A'`
  distinguished at an ideal for which `A'` is complete.
* `Polynomial.IsDistinguishedAt.associated_aevalRoot`: a series without constant term whose linear
  coefficient is a unit takes at `s` a value which is a unit multiple of `s`.
* `Polynomial.IsDistinguishedAt.aevalRoot_subst`: evaluating `φ(ψ)` at `s` is evaluating `φ` at
  the value of `ψ` at `s`, when that value is again a root of a distinguished polynomial.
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

/-- A power series without constant term whose linear coefficient is a unit evaluates to a unit
multiple of `s`. -/
theorem associated_aevalRoot {φ : A⟦X⟧} (hφ : PowerSeries.constantCoeff φ = 0)
    (hφ₁ : IsUnit (PowerSeries.coeff 1 φ)) : Associated s (H.aevalRoot hs φ) := by
  simpa only [aevalRoot_X] using
    (PowerSeries.associated_X_iff.mpr ⟨hφ, hφ₁⟩).map (H.aevalRoot hs)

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

/-- The value of a power series at `s` depends only on `s`, and not on the distinguished polynomial
of which `s` is a root. -/
theorem aevalRoot_congr {g' : A[X]} (H' : g'.IsDistinguishedAt I) {s' : B} (hs' : aeval s' g' = 0)
    (h : s = s') (φ : A⟦X⟧) : H.aevalRoot hs φ = H'.aevalRoot hs' φ :=
  DFunLike.congr_fun (H'.eq_aevalRoot hs' ((H.aevalRoot_X hs).trans h)) φ

/-- **Semilinear functoriality.** Let `σ : B →+* B'` lie over `φ : A →+* A'`. Then `σ` sends the
value of `ψ` at a root `s` of `g` to the value at `σ s` of the series `ψ^φ` obtained by applying `φ`
to the coefficients. The evaluation at `σ s` needs a polynomial `g'` over `A'` which is
distinguished at an ideal `I'` for which `A'` is complete, and which has `σ s` as a root. If
`φ(I) ⊆ I'`, one may take for `g'` the image of `g` under `φ`. -/
theorem map_aevalRoot_of_comp_eq {A' B' : Type*} [CommRing A'] [CommRing B'] [Algebra A' B']
    {φ : A →+* A'} {σ : B →+* B'} (hσ : σ.comp (algebraMap A B) = (algebraMap A' B').comp φ)
    {g' : A'[X]} {I' : Ideal A'} (H' : g'.IsDistinguishedAt I') [IsAdicComplete I' A']
    (hs' : aeval (σ s) g' = 0) (ψ : A⟦X⟧) :
    σ (H.aevalRoot hs ψ) = H'.aevalRoot hs' (ψ.map φ) := by
  -- Both sides are homomorphisms of `A`-algebras in `ψ`, for the `A`-algebra `B'` given by `φ`.
  let _ : Algebra A B' := (σ.comp (algebraMap A B)).toAlgebra
  let σA : B →ₐ[A] B' := { σ with commutes' := fun _ ↦ rfl }
  let ε : A⟦X⟧ →ₐ[A] B' :=
    { (H'.aevalRoot hs' : A'⟦X⟧ →+* B').comp (PowerSeries.map φ) with
      commutes' a := by
        have h : PowerSeries.map φ (algebraMap A A⟦X⟧ a) = algebraMap A' A'⟦X⟧ (φ a) := by simp
        rw [RingHom.algebraMap_toAlgebra, hσ]
        exact (congrArg _ h).trans ((H'.aevalRoot hs').commutes _) }
  have h : σA.comp (H.aevalRoot hs) = ε := H.algHom_ext
    (by simp [PowerSeries.algHom_coe_eq_aeval, hs, aeval_algHom_apply])
    (by simp [σA, ε])
  simpa [σA, ε] using DFunLike.congr_fun h ψ

/-- An `A`-algebra homomorphism `ψ : B →ₐ[A] C` commutes with evaluation at a root of `g`: the
image of the value of `φ` at `s` is the value of `φ` at the root `ψ s`. -/
theorem map_aevalRoot {C : Type*} [CommRing C] [Algebra A C] (ψ : B →ₐ[A] C)
    (φ : A⟦X⟧) : ψ (H.aevalRoot hs φ) =
      H.aevalRoot (s := ψ s) (by rw [aeval_algHom_apply ψ, hs, map_zero]) φ := by
  simpa using H.map_aevalRoot_of_comp_eq hs (φ := RingHom.id A) (σ := (ψ : B →+* C))
    (by simp) H (by simp [aeval_algHom_apply, hs]) φ

/-- **Change of coefficients.** For a tower `A → A' → B`, evaluating a series over `A` at `s ∈ B` is
evaluating its image over `A'` at `s`. The second evaluation needs a polynomial `g'` over `A'` which
is distinguished at an ideal `I'` for which `A'` is complete, and which has `s` as a root. -/
theorem aevalRoot_map_algebraMap {A' : Type*} [CommRing A'] [Algebra A A'] [Algebra A' B]
    [IsScalarTower A A' B] {g' : A'[X]} {I' : Ideal A'} (H' : g'.IsDistinguishedAt I')
    [IsAdicComplete I' A'] (hs' : aeval s g' = 0) (ψ : A⟦X⟧) :
    H'.aevalRoot hs' (ψ.map (algebraMap A A')) = H.aevalRoot hs ψ :=
  (H.map_aevalRoot_of_comp_eq hs (σ := RingHom.id B)
    (by rw [RingHom.id_comp, IsScalarTower.algebraMap_eq A A' B]) H' hs' ψ).symm

/-- Polynomial evaluation at a value of `aevalRoot` is the value of the substituted series. -/
theorem aeval_aevalRoot (p : A[X]) {ψ : A⟦X⟧} (hψ : HasSubst ψ) :
    aeval (H.aevalRoot hs ψ) p = H.aevalRoot hs ((p : A⟦X⟧).subst ψ) := by
  rw [subst_coe hψ, Polynomial.aeval_algHom_apply]

/-- Evaluating `φ(ψ)` at a root `s` of `g` is evaluating `φ` at the value `ψ(s)`, provided that
value is a root of a distinguished polynomial `g'`, which may be `g` itself. -/
theorem aevalRoot_subst {g' : A[X]} (H' : g'.IsDistinguishedAt I) {ψ : A⟦X⟧} (hψ : HasSubst ψ)
    (hs' : aeval (H.aevalRoot hs ψ) g' = 0) (φ : A⟦X⟧) :
    H.aevalRoot hs (φ.subst ψ) = H'.aevalRoot hs' φ := by
  have h := H'.eq_aevalRoot hs' (φ := (H.aevalRoot hs).comp (substAlgHom hψ))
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
