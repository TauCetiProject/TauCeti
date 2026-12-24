/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Coordinates
public import TauCeti.RingTheory.Kaehler.DualDerivation
public import TauCeti.RingTheory.QCalculus.Framing.Rational
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Framings of power series rings with étale coordinates

Let `R` be an algebra over a commutative ring `A` with elements `T_i` such that `A[T_i] → R` is
formally étale, and let `q = 1 + h` in `A⟦h⟧`. A framed `q`-de Rham complex of `R` is the Koszul
complex of the `q`-derivatives of a `q`-framing of `R⟦h⟧` with coordinates `T_i`. This file shows
that such a `q`-framing is unique, already if `A[T_i] → R` is formally unramified, and that it is
compatible with every map from `R` to another framed algebra
(`TauCeti.QFraming.map_qDeriv_of_formallyUnramified`): the automorphisms are the identity modulo
`h`, so they are determined by their values on the coordinates.

Over a `ℚ`-algebra `S` with formally étale coordinates, the `q`-framing exists, and its
`q`-derivatives are `∇_i = u_i ∂_i` for the partial derivatives `∂_i` in the coordinates and
explicit invertible operators `u_i` (`TauCeti.QFraming.ofFormallyEtale`). Hence, for any `q`-framing
of `R⟦h⟧` and any map `R → S` such as `R → R ⊗ ℚ`, the `q`-derivatives of `R⟦h⟧` become `u_i ∂_i` in
`S⟦h⟧` (`TauCeti.QFraming.map_qDeriv_ofFormallyEtale`).

## Main definitions

* `TauCeti.QFraming.ofFormallyEtale`: the `q`-framing of `S⟦X⟧` attached to formally étale
  coordinates of a `ℚ`-algebra `S`.

## Main results

* `TauCeti.QFraming.map_gamma_of_formallyUnramified`,
  `TauCeti.QFraming.map_qDeriv_of_formallyUnramified`: naturality of the automorphisms and of the
  `q`-derivatives.
* `TauCeti.QFraming.eq_of_formallyUnramified`: uniqueness of the `q`-framing.
* `TauCeti.QFraming.map_qDeriv_ofFormallyEtale`: the `q`-derivatives after mapping to a `ℚ`-algebra.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Paragraph A.8 and
  Lemma A.9.
* P. Scholze, *Canonical q-deformations in arithmetic geometry*, Ann. Fac. Sci. Toulouse Math.
  (6) 26 (2017), no. 5, §3 and Lemma 4.1.
-/

public section

open PowerSeries

open scoped nonZeroDivisors

namespace TauCeti

namespace QFraming

variable {ι A R S : Type*} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
  {x : ι → R}

section Unique

variable (F : QFraming ι R⟦X⟧ (1 + X : A⟦X⟧)) (G : QFraming ι S⟦X⟧ (1 + X : A⟦X⟧))

/-- The automorphisms of a `q`-framing for `q = 1 + X` are the identity modulo `X`. -/
@[simp]
theorem constantCoeff_gamma (i : ι) (f : R⟦X⟧) :
    constantCoeff (F.gamma i f) = constantCoeff f := by
  rw [F.gamma_eq_add, add_sub_cancel_left, X_smul_eq_X_mul]
  simp

/-- The map `R⟦X⟧ → S⟦X⟧` induced by `φ`, as an `A⟦X⟧`-linear map. -/
private noncomputable def mapLinear (φ : R →ₐ[A] S) : R⟦X⟧ →ₗ[A⟦X⟧] S⟦X⟧ where
  toFun := PowerSeries.map (φ : R →+* S)
  map_add' := map_add _
  map_smul' a f := by
    simp only [Algebra.smul_def, algebraMap_apply'', map_mul, RingHom.id_apply]
    congr 1
    ext n
    simp

private theorem mapLinear_apply (φ : R →ₐ[A] S) (f : R⟦X⟧) :
    mapLinear φ f = PowerSeries.map (φ : R →+* S) f := (rfl)

private theorem mapLinear_C (φ : R →ₐ[A] S) (r : R) : mapLinear φ (C r) = C (φ r) :=
  PowerSeries.map_C _ _

/-- The inclusion of the constant series. -/
private noncomputable def constAlgHom : S →ₐ[A] S⟦X⟧ :=
  { (C : S →+* S⟦X⟧) with commutes' _ := algebraMap_apply.symm }

private theorem constAlgHom_apply (s : S) : constAlgHom (A := A) s = C s := (rfl)

private theorem isScalarTower_powerSeries : IsScalarTower A A⟦X⟧ S⟦X⟧ :=
  .of_algebraMap_eq fun a ↦ by
    rw [algebraMap_apply, algebraMap_apply, algebraMap_apply'', map_C,
      Algebra.algebraMap_self_apply]

/-- **Naturality of the automorphisms.** Let `R` be formally unramified over `A[T_i]`, and let
`φ : R → S` be a map of `A`-algebras. For any `q`-framings of `R⟦X⟧` and `S⟦X⟧` with `q = 1 + X`
and with coordinates `T_i` and `φ T_i`, the map `R⟦X⟧ → S⟦X⟧` commutes with the automorphisms. -/
theorem map_gamma_of_formallyUnramified
    (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyUnramified) (φ : R →ₐ[A] S)
    (hF : ∀ i, F.coord i = C (x i)) (hG : ∀ i, G.coord i = C (φ (x i))) (i : ι) (f : R⟦X⟧) :
    PowerSeries.map (φ : R →+* S) (F.gamma i f) = G.gamma i (PowerSeries.map (φ : R →+* S) f) := by
  -- Both sides are `A⟦X⟧`-linear in `f`, so they need only be compared on constants, where they are
  -- `A`-algebra homomorphisms `R → S⟦X⟧` that agree modulo `X` and on the coordinates.
  have := isScalarTower_powerSeries (A := A) (S := R)
  have := isScalarTower_powerSeries (A := A) (S := S)
  let s : R →ₐ[A] S⟦X⟧ := (mapAlgHom φ).comp
    (((F.gamma i).toAlgHom.restrictScalars A).comp constAlgHom)
  let t : R →ₐ[A] S⟦X⟧ := ((G.gamma i).toAlgHom.restrictScalars A).comp (constAlgHom.comp φ)
  have hs (r : R) : s r = mapLinear φ (F.gamma i (C r)) := (rfl)
  have ht (r : R) : t r = G.gamma i (mapLinear φ (C r)) := by
    rw [mapLinear_C, ← constAlgHom_apply (A := A)]
    rfl
  have hst : s = t := by
    refine hx.algHom_ext_aeval_of_iInf (I := Ideal.span {X})
      (by simpa only [Ideal.span_singleton_pow] using iInf_span_X_pow_eq_bot) (fun r ↦ ?_)
      fun j ↦ ?_
    · rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero, hs, ht]
      simp [mapLinear_apply, constantCoeff_gamma]
    · rw [hs, ht, mapLinear_C, ← hF, ← hG]
      obtain rfl | hij := eq_or_ne j i
      · rw [F.gamma_coord_self, G.gamma_coord_self, map_smul, hF, hG, mapLinear_C]
      · rw [F.gamma_coord_of_ne hij, G.gamma_coord_of_ne hij, hF, hG, mapLinear_C]
  exact LinearMap.congr_fun (f := mapLinear φ ∘ₗ (F.gamma i).toLinearMap)
    (g := (G.gamma i).toLinearMap ∘ₗ mapLinear φ)
    (linearMap_ext_C fun r ↦ (hs r).symm.trans ((AlgHom.congr_fun hst r).trans (ht r))) f

/-- **Naturality of the `q`-derivatives.** In the situation of
`TauCeti.QFraming.map_gamma_of_formallyUnramified`, the map `R⟦X⟧ → S⟦X⟧` commutes with the
`q`-derivatives. -/
theorem map_qDeriv_of_formallyUnramified
    (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyUnramified) (φ : R →ₐ[A] S)
    (hF : ∀ i, F.coord i = C (x i)) (hG : ∀ i, G.coord i = C (φ (x i))) (i : ι) (f : R⟦X⟧) :
    PowerSeries.map (φ : R →+* S) (F.qDeriv i f) =
      G.qDeriv i (PowerSeries.map (φ : R →+* S) f) :=
  F.map_qDeriv G (mapLinear φ) (fun f ↦ by simp [mapLinear_apply, hF, hG])
    (F.map_gamma_of_formallyUnramified G hx φ hF hG i) f

/-- **Uniqueness of framings.** If `R` is formally unramified over `A[T_i]`, there is at most one
`q`-framing of `R⟦X⟧` with `q = 1 + X` and coordinates `T_i`. -/
theorem eq_of_formallyUnramified
    (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyUnramified)
    {F F' : QFraming ι R⟦X⟧ (1 + X : A⟦X⟧)} (hF : ∀ i, F.coord i = C (x i))
    (hF' : ∀ i, F'.coord i = C (x i)) : F = F' :=
  QFraming.ext (funext fun i ↦ (hF i).trans (hF' i).symm) <| funext fun i ↦ AlgEquiv.ext fun f ↦ by
    simpa using F.map_gamma_of_formallyUnramified F' hx (.id A R) hF hF' i f

end Unique

section Rational

variable [Algebra ℚ S] {y : ι → S}
  (hy : (MvPolynomial.aeval (R := A) y).toRingHom.FormallyEtale) (hy₀ : ∀ i, y i ∈ S⁰)

/-- The `q`-framing of `S⟦X⟧`, for `q = 1 + X`, attached to elements `y i` of a `ℚ`-algebra `S` that
are nonzerodivisors and over which `S` is formally étale: `TauCeti.QFraming.ofDerivations` for the
partial derivatives in the coordinates `y i`. If `A[T_i] → S` is flat, for instance étale, the
`y i` are nonzerodivisors by `RingHom.Flat.map_mem_nonZeroDivisors`. -/
noncomputable abbrev ofFormallyEtale : QFraming ι S⟦X⟧ (1 + X : A⟦X⟧) :=
  ofDerivations y hy.kaehlerBasis.dualDerivation
    (Module.Basis.pairwise_commute_dualDerivation fun i ↦ (hy.kaehlerBasis_apply i).symm)
    (fun i ↦ by
      classical exact (Module.Basis.dualDerivation_apply_of_kaehlerD_eq
        (fun i ↦ (hy.kaehlerBasis_apply i).symm) i i).trans (ite_eq_left rfl))
    (fun i j h ↦ by
      classical exact (Module.Basis.dualDerivation_apply_of_kaehlerD_eq
        (fun i ↦ (hy.kaehlerBasis_apply i).symm) i j).trans (ite_eq_right h.symm))
    hy₀

/-- **The framed `q`-derivatives after rationalisation.** Let `F` be a `q`-framing of `R⟦X⟧`, where
`q = 1 + X`, with coordinates `T_i` over which `R` is formally unramified. Let `φ : R → S` be a map
to a `ℚ`-algebra that is formally étale over the `φ T_i`, which are nonzerodivisors. Then `φ`
carries the `q`-derivatives of `F` to those of `TauCeti.QFraming.ofFormallyEtale`. By
`TauCeti.QFraming.ofDerivations_qDeriv_apply` the latter are `u_i ∂_i`, where `∂_i` is the partial
derivative of `S` in the coordinate `φ T_i` and `u_i` is the invertible operator
`Derivation.qDerivUnit`. -/
theorem map_qDeriv_ofFormallyEtale (F : QFraming ι R⟦X⟧ (1 + X : A⟦X⟧))
    (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyUnramified)
    (hF : ∀ i, F.coord i = C (x i)) (φ : R →ₐ[A] S)
    (hφ : (MvPolynomial.aeval (R := A) (φ ∘ x)).toRingHom.FormallyEtale)
    (hφ₀ : ∀ i, φ (x i) ∈ S⁰) (i : ι) (f : R⟦X⟧) :
    PowerSeries.map (φ : R →+* S) (F.qDeriv i f) =
      (ofFormallyEtale hφ hφ₀).qDeriv i (PowerSeries.map (φ : R →+* S) f) :=
  F.map_qDeriv_of_formallyUnramified _ hx φ hF (fun _ ↦ ofDerivations_coord ..) i f

end Rational

end QFraming

end TauCeti
