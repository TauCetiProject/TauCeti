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
import TauCeti.RingTheory.QCalculus.Framing.Reduction

/-!
# Framings of power series rings with étale coordinates

Let `R` be an algebra over a commutative ring `A` with elements `T_i` such that `A[T_i] → R` is
formally étale, and let `q = 1 + h` in `A⟦h⟧`. A framed `q`-de Rham complex of `R` is the Koszul
complex of the `q`-derivatives of a `q`-framing of `R⟦h⟧` with coordinates `T_i`. This file shows
that there is at most one such `q`-framing, already if `A[T_i] → R` is formally unramified, and that
it is compatible with every `A`-algebra map `φ : R → S` and every `q`-framing of `S⟦h⟧` with
coordinates `φ T_i` (`TauCeti.QFraming.map_qDeriv_of_formallyUnramified`): the automorphisms are the
identity modulo `h`, so they are determined by their values on the coordinates. Modulo `h` the
`q`-derivatives of such a framing are the partial derivatives in the coordinates `T_i`
(`TauCeti.QFraming.constantCoeff_qDeriv`), as soon as the differentials `d T_i` form a basis of
`Ω[R⁄A]`.

Over a `ℚ`-algebra `S` with formally étale coordinates that are nonzerodivisors, the `q`-framing
exists (`TauCeti.QFraming.ofFormallyEtale`), and its `q`-derivatives are `∇_i = u_i ∂_i` for the
partial derivatives `∂_i` in the coordinates and explicit invertible operators `u_i`
(`TauCeti.QFraming.ofFormallyEtale_qDeriv_apply`). Hence, let `R` be formally unramified over
`A[T_i]`, and let `φ : R → S` be a map to a `ℚ`-algebra that is formally étale over the images
`φ T_i`, which are nonzerodivisors; for instance `R → R ⊗ ℚ` if `R` is étale over `A[T_i]`. Then the
`q`-derivatives of any `q`-framing of `R⟦h⟧` with coordinates `T_i` become `u_i ∂_i` in `S⟦h⟧`
(`TauCeti.QFraming.map_qDeriv_ofFormallyEtale`).

## Main definitions

* `TauCeti.QFraming.ofFormallyEtale`: the `q`-framing of `S⟦X⟧` attached to formally étale
  coordinates of a `ℚ`-algebra `S`.

## Main results

* `TauCeti.QFraming.map_gamma_of_formallyUnramified`,
  `TauCeti.QFraming.map_qDeriv_of_formallyUnramified`: naturality of the automorphisms and of the
  `q`-derivatives.
* `TauCeti.QFraming.eq_of_formallyUnramified`: uniqueness of the `q`-framing.
* `TauCeti.QFraming.constantCoeff_qDeriv`: modulo `h`, `∇_i` is the partial derivative `∂_i`.
* `TauCeti.QFraming.ofFormallyEtale_qDeriv_apply`: `∇_i = u_i ∂_i`.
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

/-- **Naturality of the automorphisms.** Let `R` be formally unramified over `A[T_i]`, and let
`φ : R → S` be a map of `A`-algebras. For any `q`-framings of `R⟦X⟧` and `S⟦X⟧` with `q = 1 + X`
and with coordinates `T_i` and `φ T_i`, the map `R⟦X⟧ → S⟦X⟧` commutes with the automorphisms. -/
theorem map_gamma_of_formallyUnramified
    (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyUnramified) (φ : R →ₐ[A] S)
    (hF : ∀ i, F.coord i = C (x i)) (hG : ∀ i, G.coord i = C (φ (x i))) (i : ι) (f : R⟦X⟧) :
    PowerSeries.map (φ : R →+* S) (F.gamma i f) = G.gamma i (PowerSeries.map (φ : R →+* S) f) := by
  -- Both sides are homomorphisms of `A⟦X⟧`-algebras, so they need only be compared on constants.
  -- There they are `A`-algebra homomorphisms `R → S⟦X⟧` that agree modulo `X` and on the
  -- coordinates.
  let s : R⟦X⟧ →ₐ[A⟦X⟧] S⟦X⟧ := φ.mapPowerSeries.comp (F.gamma i : R⟦X⟧ →ₐ[A⟦X⟧] R⟦X⟧)
  let t : R⟦X⟧ →ₐ[A⟦X⟧] S⟦X⟧ := (G.gamma i : S⟦X⟧ →ₐ[A⟦X⟧] S⟦X⟧).comp φ.mapPowerSeries
  have hs (f : R⟦X⟧) : s f = PowerSeries.map (φ : R →+* S) (F.gamma i f) := by simp [s]
  have ht (f : R⟦X⟧) : t f = G.gamma i (PowerSeries.map (φ : R →+* S) f) := by simp [t]
  have hst : (s.restrictScalars A).comp (IsScalarTower.toAlgHom A R R⟦X⟧) =
      (t.restrictScalars A).comp (IsScalarTower.toAlgHom A R R⟦X⟧) := by
    refine hx.algHom_ext_aeval_of_iInf (I := Ideal.span {X})
      (by simpa only [Ideal.span_singleton_pow] using iInf_span_X_pow_eq_bot) (fun r ↦ ?_)
      fun j ↦ ?_
    · rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero]
      simp [hs, ht]
    · suffices s (C (x j)) = t (C (x j)) by simpa [algebraMap_apply] using this
      rw [hs, ht, map_C, RingHom.coe_coe, ← hF, ← hG]
      obtain rfl | hij := eq_or_ne j i
      · rw [F.gamma_coord_self, G.gamma_coord_self, ← AlgHom.mapPowerSeries_apply, map_smul,
          AlgHom.mapPowerSeries_apply, hF, hG, map_C, RingHom.coe_coe]
      · rw [F.gamma_coord_of_ne hij, G.gamma_coord_of_ne hij, hF, hG, map_C, RingHom.coe_coe]
  have key : s.toLinearMap = t.toLinearMap := linearMap_ext_C fun r ↦ by
    simpa [algebraMap_apply] using AlgHom.congr_fun hst r
  simpa only [AlgHom.toLinearMap_apply, hs, ht] using LinearMap.congr_fun key f

/-- **Naturality of the `q`-derivatives.** In the situation of
`TauCeti.QFraming.map_gamma_of_formallyUnramified`, the map `R⟦X⟧ → S⟦X⟧` commutes with the
`q`-derivatives. -/
theorem map_qDeriv_of_formallyUnramified
    (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyUnramified) (φ : R →ₐ[A] S)
    (hF : ∀ i, F.coord i = C (x i)) (hG : ∀ i, G.coord i = C (φ (x i))) (i : ι) (f : R⟦X⟧) :
    PowerSeries.map (φ : R →+* S) (F.qDeriv i f) =
      G.qDeriv i (PowerSeries.map (φ : R →+* S) f) := by
  simpa using F.map_qDeriv G φ.mapPowerSeries.toLinearMap (fun f ↦ by simp [hF, hG])
    (fun f ↦ by simpa using F.map_gamma_of_formallyUnramified G hx φ hF hG i f) f

/-- **Uniqueness of framings.** If `R` is formally unramified over `A[T_i]`, there is at most one
`q`-framing of `R⟦X⟧` with `q = 1 + X` and coordinates `T_i`. -/
theorem eq_of_formallyUnramified
    (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyUnramified)
    {F F' : QFraming ι R⟦X⟧ (1 + X : A⟦X⟧)} (hF : ∀ i, F.coord i = C (x i))
    (hF' : ∀ i, F'.coord i = C (x i)) : F = F' :=
  QFraming.ext (funext fun i ↦ (hF i).trans (hF' i).symm) <| funext fun i ↦ AlgEquiv.ext fun f ↦ by
    simpa using F.map_gamma_of_formallyUnramified F' hx (.id A R) hF hF' i f

end Unique

section Reduction

variable (F : QFraming ι R⟦X⟧ (1 + X : A⟦X⟧))

/-- **The `q`-derivatives modulo `X` are the partial derivatives.** Let `F` be a `q`-framing of
`R⟦X⟧`, where `q = 1 + X`, with coordinates `T_i` whose differentials form a basis `b` of
`Ω[R⁄A]`, for instance formally étale coordinates (`RingHom.FormallyEtale.kaehlerBasis`). Then
`∇_i f ≡ ∂_i f₀` modulo `X` for every `f ∈ R⟦X⟧` with constant coefficient `f₀`, where `∂_i` is the
partial derivative in the coordinate `T_i`, the derivation dual to `b i`. -/
theorem constantCoeff_qDeriv {b : Module.Basis ι R Ω[R⁄A]}
    (hb : ∀ i, KaehlerDifferential.D A R (x i) = b i) (hF : ∀ i, F.coord i = C (x i)) (i : ι)
    (f : R⟦X⟧) : constantCoeff (F.qDeriv i f) = b.dualDerivation i (constantCoeff f) := by
  let J : Ideal A⟦X⟧ := Ideal.span {X}
  have hq : (1 + X : A⟦X⟧) - 1 ∈ J := by simp [J]
  have hJ : J.map (algebraMap A⟦X⟧ R⟦X⟧) = Ideal.span {X} := by
    simp [J, Ideal.map_span]
  -- The constant coefficient factors through the quotient by `X`.
  let ψ : (R⟦X⟧ ⧸ J.map (algebraMap A⟦X⟧ R⟦X⟧)) →ₐ[R] R :=
    ((Ideal.quotientEquivAlgOfEq R hJ).trans (quotientSpanXAlgEquiv R R)).toAlgHom
  have hψ (g : R⟦X⟧) : ψ (Ideal.Quotient.mk _ g) = constantCoeff g := by simp [ψ]
  -- The reduction of `∇_i` modulo `X`, as a derivation of `R`.
  let δ : Derivation A R R :=
    ψ.toLinearMap.compDer (((F.reducedDeriv J hq i).restrictScalars A).compAlgebraMap R)
  have hδ (r : R) : δ r = constantCoeff (F.qDeriv i (C r)) := by
    simp only [δ, Derivation.coe_comp, LinearMap.coe_comp, Function.comp_apply,
      Derivation.coeFn_coe, Derivation.compAlgebraMap_apply, Derivation.coe_restrictScalars]
    rw [← Ideal.Quotient.mk_algebraMap, ← C_eq_algebraMap, F.reducedDeriv_mk hq,
      LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, hψ]
  have key : δ = b.dualDerivation i := Derivation.ext_of_kaehlerD_eq_basis hb fun j ↦ by
    rw [hδ, ← hF]
    obtain rfl | hij := eq_or_ne j i
    · rw [qDeriv_coord_self, map_one, Module.Basis.dualDerivation_apply_self_of_kaehlerD_eq hb]
    · rw [qDeriv_coord_of_ne F hij, map_zero,
        Module.Basis.pairwise_dualDerivation_apply_eq_zero hb hij.symm]
  -- `f` and its constant coefficient agree modulo `X`, so their reduced derivatives agree.
  have hf : Ideal.Quotient.mk (J.map (algebraMap A⟦X⟧ R⟦X⟧)) f =
      Ideal.Quotient.mk _ (C (constantCoeff f)) := by
    rw [hJ, mk_span_X_eq_iff, constantCoeff_C]
  rw [← key, hδ, ← hψ, ← hψ, ← F.reducedDeriv_mk hq, ← F.reducedDeriv_mk hq, hf]

end Reduction

section Rational

variable [Algebra ℚ S] {y : ι → S}
  (hy : (MvPolynomial.aeval (R := A) y).toRingHom.FormallyEtale) (hy₀ : ∀ i, y i ∈ S⁰)

/-- The `q`-framing of `S⟦X⟧`, for `q = 1 + X`, attached to elements `y i` of a `ℚ`-algebra `S` that
are nonzerodivisors and over which `S` is formally étale: `TauCeti.QFraming.ofDerivations` for the
partial derivatives in the coordinates `y i`. If `A[T_i] → S` is flat, for instance étale, the
`y i` are nonzerodivisors by `RingHom.Flat.map_mem_nonZeroDivisors`. -/
noncomputable def ofFormallyEtale : QFraming ι S⟦X⟧ (1 + X : A⟦X⟧) :=
  ofDerivations y hy.kaehlerBasis.dualDerivation
    (Module.Basis.pairwise_commute_dualDerivation fun i ↦ (hy.kaehlerBasis_apply i).symm)
    (Module.Basis.dualDerivation_apply_self_of_kaehlerD_eq fun i ↦ (hy.kaehlerBasis_apply i).symm)
    (Module.Basis.pairwise_dualDerivation_apply_eq_zero fun i ↦ (hy.kaehlerBasis_apply i).symm)
    hy₀

/-- `TauCeti.QFraming.ofFormallyEtale` is `TauCeti.QFraming.ofDerivations` for the derivations dual
to the basis `d (y i)` of `Ω[S⁄A]`, so that the results on the latter, such as
`TauCeti.QFraming.ofDerivationsKoszulIso`, apply to it. -/
theorem ofFormallyEtale_eq_ofDerivations
    (hd : Pairwise fun i j ↦ Commute (hy.kaehlerBasis.dualDerivation i : Module.End A S)
      (hy.kaehlerBasis.dualDerivation j))
    (hself : ∀ i, hy.kaehlerBasis.dualDerivation i (y i) = 1)
    (hne : Pairwise fun i j ↦ hy.kaehlerBasis.dualDerivation i (y j) = 0) :
    ofFormallyEtale hy hy₀ = ofDerivations y hy.kaehlerBasis.dualDerivation hd hself hne hy₀ :=
  (rfl)

@[simp]
theorem ofFormallyEtale_coord (i : ι) : (ofFormallyEtale hy hy₀).coord i = C (y i) := by
  rw [ofFormallyEtale, ofDerivations_coord]

@[simp]
theorem ofFormallyEtale_gamma (i : ι) :
    (ofFormallyEtale hy hy₀).gamma i = (hy.kaehlerBasis.dualDerivation i).qScaling (y i) := by
  rw [ofFormallyEtale, ofDerivations_gamma]

/-- **The framed `q`-derivatives in formally étale coordinates over `ℚ`**: `∇_i = u_i ∂_i`, where
`∂_i` is the partial derivative in the coordinate `y i`, extended coefficientwise to `S⟦X⟧`, and
`u_i` is the invertible operator `Derivation.qDerivUnit`. -/
@[simp]
theorem ofFormallyEtale_qDeriv_apply (i : ι) (f : S⟦X⟧) :
    (ofFormallyEtale hy hy₀).qDeriv i f =
      ((hy.kaehlerBasis.dualDerivation i).qDerivUnit (y i) : Module.End A⟦X⟧ S⟦X⟧)
        ((hy.kaehlerBasis.dualDerivation i).mapCoeffsPowerSeries f) := by
  rw [ofFormallyEtale, ofDerivations_qDeriv_apply]

/-- **The framed `q`-derivatives after rationalisation.** Let `F` be a `q`-framing of `R⟦X⟧`, where
`q = 1 + X`, with coordinates `T_i` over which `R` is formally unramified. Let `φ : R → S` be a map
to a `ℚ`-algebra that is formally étale over the `φ T_i`, which are nonzerodivisors. Then `φ`
carries the `q`-derivatives of `F` to those of `TauCeti.QFraming.ofFormallyEtale`. By
`TauCeti.QFraming.ofFormallyEtale_qDeriv_apply` the latter are `u_i ∂_i`, where `∂_i` is the partial
derivative of `S` in the coordinate `φ T_i` and `u_i` is the invertible operator
`Derivation.qDerivUnit`. -/
theorem map_qDeriv_ofFormallyEtale (F : QFraming ι R⟦X⟧ (1 + X : A⟦X⟧))
    (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyUnramified)
    (hF : ∀ i, F.coord i = C (x i)) (φ : R →ₐ[A] S)
    (hφ : (MvPolynomial.aeval (R := A) (φ ∘ x)).toRingHom.FormallyEtale)
    (hφ₀ : ∀ i, φ (x i) ∈ S⁰) (i : ι) (f : R⟦X⟧) :
    PowerSeries.map (φ : R →+* S) (F.qDeriv i f) =
      (ofFormallyEtale hφ hφ₀).qDeriv i (PowerSeries.map (φ : R →+* S) f) :=
  F.map_qDeriv_of_formallyUnramified _ hx φ hF (ofFormallyEtale_coord hφ hφ₀) i f

end Rational

end QFraming

end TauCeti
