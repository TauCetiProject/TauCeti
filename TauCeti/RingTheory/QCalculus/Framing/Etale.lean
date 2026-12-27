/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Coordinates
public import TauCeti.RingTheory.Kaehler.DualDerivation
public import TauCeti.RingTheory.QCalculus.Framing.Rational
public import TauCeti.RingTheory.Etale.PowerSeries
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.QCalculus.Framing.Reduction
import TauCeti.RingTheory.RingHom.Etale

/-!
# Framings of power series rings with étale coordinates

Let `R` be an algebra over a commutative ring `A` with elements `T_i` such that `A[T_i] → R` is
formally étale, and let `q = 1 + X` in `A⟦X⟧`. This file constructs the framed `q`-derivatives on
`R⟦X⟧`, whose Koszul complex is the framed `q`-de Rham complex of `R`.

For every `i` there is a unique automorphism `γ_i` of the `A⟦X⟧`-algebra `R⟦X⟧` that is the identity
modulo `X`, multiplies `T_i` by `q` and fixes the other coordinates
(`RingHom.FormallyEtale.existsUnique_framedGamma`). If the `T_i` are nonzerodivisors, for instance
if `R` is étale over `A[T_i]`, the `γ_i` form a `q`-framing of `R⟦X⟧`
(`TauCeti.QFraming.ofFormallyEtale`): `γ_i f - f` is divisible by `X T_i`, because `γ_i` is the
identity on `(R ⧸ T_i)⟦X⟧`. So there are `q`-derivatives `∇_i f = (γ_i f - f) / (X T_i)`. No
integers are inverted, and `A` may have torsion or positive characteristic.

If `A[T_i] → R` is only formally unramified, there is at most one such `q`-framing, and it is
compatible with maps of algebras that send coordinates to distinct coordinates
(`TauCeti.QFraming.map_qDeriv_of_formallyUnramified`); the `q`-derivatives in the remaining
directions vanish on the image (`TauCeti.QFraming.qDeriv_map_eq_zero_of_formallyUnramified`).
Modulo `X` the `q`-derivatives are the partial derivatives in the coordinates `T_i`
(`TauCeti.QFraming.constantCoeff_qDeriv`), as soon as the differentials `d T_i` form a basis of
`Ω[R⁄A]`.

Over a `ℚ`-algebra the `q`-derivatives are `∇_i = u_i ∂_i` for the partial derivatives `∂_i` in the
coordinates and explicit invertible operators `u_i`
(`TauCeti.QFraming.ofFormallyEtale_qDeriv_apply_eq_qDerivUnit`). By functoriality this describes the
`q`-derivatives of `R⟦X⟧` after mapping `R` to a `ℚ`-algebra with étale coordinates, for instance to
`R ⊗ ℚ`.

## Main definitions

* `TauCeti.QFraming.ofFormallyEtale`: the `q`-framing of `R⟦X⟧` attached to formally étale
  coordinates of `R` that are nonzerodivisors.

## Main results

* `RingHom.FormallyEtale.existsUnique_framedGamma`: existence and uniqueness of the automorphisms.
* `TauCeti.QFraming.eq_ofFormallyEtale_gamma`: the automorphisms of the `q`-framing are the unique
  ones.
* `TauCeti.QFraming.map_gamma_of_formallyUnramified`,
  `TauCeti.QFraming.map_qDeriv_of_formallyUnramified`: naturality of the automorphisms and of the
  `q`-derivatives.
* `TauCeti.QFraming.eq_of_formallyUnramified`, `TauCeti.QFraming.eq_ofFormallyEtale`: uniqueness of
  the `q`-framing.
* `TauCeti.QFraming.map_ofFormallyEtale_qDeriv`: functoriality in algebras with étale coordinates.
* `TauCeti.QFraming.constantCoeff_qDeriv`: modulo `X`, `∇_i` is the partial derivative `∂_i`.
* `TauCeti.QFraming.ofFormallyEtale_qDeriv_apply_eq_qDerivUnit`: `∇_i = u_i ∂_i` over `ℚ`.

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

variable {ι κ A R S : Type*} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
  {x : ι → R}

section Unique

variable (F : QFraming ι R⟦X⟧ (1 + X : A⟦X⟧)) (G : QFraming κ S⟦X⟧ (1 + X : A⟦X⟧))

/-- The automorphisms of a `q`-framing for `q = 1 + X` are the identity modulo `X`. -/
@[simp]
theorem constantCoeff_gamma (i : ι) (f : R⟦X⟧) :
    constantCoeff (F.gamma i f) = constantCoeff f := by
  rw [F.gamma_eq_add, add_sub_cancel_left, X_smul_eq_X_mul]
  simp

/-- **Naturality of the automorphisms.** Let `R` be formally unramified over `A[T_i]`, let
`φ : R → S` be a map of `A`-algebras, and let `e` be an injective map of index sets. For any
`q`-framings of `R⟦X⟧` with coordinates `T_i` and of `S⟦X⟧` with coordinates `T'_k`, where
`q = 1 + X` and `T'_(e i) = φ T_i`, the map `R⟦X⟧ → S⟦X⟧` commutes with the automorphisms. -/
theorem map_gamma_of_formallyUnramified
    (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyUnramified) (φ : R →ₐ[A] S)
    {e : ι → κ} (he : Function.Injective e) (hF : ∀ i, F.coord i = C (x i))
    (hG : ∀ i, G.coord (e i) = C (φ (x i))) (i : ι) (f : R⟦X⟧) :
    PowerSeries.map (φ : R →+* S) (F.gamma i f) =
      G.gamma (e i) (PowerSeries.map (φ : R →+* S) f) := by
  have key : φ.mapPowerSeries.comp (F.gamma i : R⟦X⟧ →ₐ[A⟦X⟧] R⟦X⟧) =
      (G.gamma (e i) : S⟦X⟧ →ₐ[A⟦X⟧] S⟦X⟧).comp φ.mapPowerSeries :=
    hx.powerSeries_algHom_ext_aeval (by simp [constantCoeff_map]) fun j ↦ by
      have h (k : ι) : φ.mapPowerSeries (F.coord k) = G.coord (e k) := by simp [hF, hG]
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← hF, h]
      obtain rfl | hij := eq_or_ne j i
      · simp only [gamma_coord_self, map_smul, h]
      · simp only [gamma_coord_of_ne _ hij, gamma_coord_of_ne _ (he.ne hij), h]
  simpa using AlgHom.congr_fun key f

/-- **Extra coordinates.** Let `R` be formally unramified over `A[T_i]`, and let `φ : R → S` be a
map of `A`-algebras. If a coordinate `T'_k` of a `q`-framing of `S⟦X⟧`, where `q = 1 + X`, is not
one of the coordinates `T'_(e i) = φ T_i`, then its automorphism fixes the image of `R⟦X⟧`. -/
theorem gamma_map_eq_map_of_formallyUnramified
    (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyUnramified) (φ : R →ₐ[A] S)
    {e : ι → κ} (hG : ∀ i, G.coord (e i) = C (φ (x i))) {k : κ} (hk : ∀ i, e i ≠ k) (f : R⟦X⟧) :
    G.gamma k (PowerSeries.map (φ : R →+* S) f) = PowerSeries.map (φ : R →+* S) f := by
  have key : (G.gamma k : S⟦X⟧ →ₐ[A⟦X⟧] S⟦X⟧).comp φ.mapPowerSeries = φ.mapPowerSeries :=
    hx.powerSeries_algHom_ext_aeval (by simp) fun i ↦ by
      simpa [hG] using G.gamma_coord_of_ne (hk i)
  simpa using AlgHom.congr_fun key f

/-- **Naturality of the `q`-derivatives.** In the situation of
`TauCeti.QFraming.map_gamma_of_formallyUnramified`, the map `R⟦X⟧ → S⟦X⟧` commutes with the
`q`-derivatives. -/
theorem map_qDeriv_of_formallyUnramified
    (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyUnramified) (φ : R →ₐ[A] S)
    {e : ι → κ} (he : Function.Injective e) (hF : ∀ i, F.coord i = C (x i))
    (hG : ∀ i, G.coord (e i) = C (φ (x i))) (i : ι) (f : R⟦X⟧) :
    PowerSeries.map (φ : R →+* S) (F.qDeriv i f) =
      G.qDeriv (e i) (PowerSeries.map (φ : R →+* S) f) := by
  simpa using F.map_qDeriv G φ.mapPowerSeries.toLinearMap (fun f ↦ by simp [hF, hG])
    (fun f ↦ by simpa using F.map_gamma_of_formallyUnramified G hx φ he hF hG i f) f

/-- In the situation of `TauCeti.QFraming.gamma_map_eq_map_of_formallyUnramified`, the
`q`-derivative in the direction of an extra coordinate vanishes on the image of `R⟦X⟧`. -/
theorem qDeriv_map_eq_zero_of_formallyUnramified
    (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyUnramified) (φ : R →ₐ[A] S)
    {e : ι → κ} (hG : ∀ i, G.coord (e i) = C (φ (x i))) {k : κ} (hk : ∀ i, e i ≠ k) (f : R⟦X⟧) :
    G.qDeriv k (PowerSeries.map (φ : R →+* S) f) = 0 :=
  G.qDeriv_eq_zero_iff.2 (G.gamma_map_eq_map_of_formallyUnramified hx φ hG hk f)

/-- **Uniqueness of framings.** If `R` is formally unramified over `A[T_i]`, there is at most one
`q`-framing of `R⟦X⟧` with `q = 1 + X` and coordinates `T_i`. -/
theorem eq_of_formallyUnramified
    (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyUnramified)
    {F F' : QFraming ι R⟦X⟧ (1 + X : A⟦X⟧)} (hF : ∀ i, F.coord i = C (x i))
    (hF' : ∀ i, F'.coord i = C (x i)) : F = F' :=
  QFraming.ext (funext fun i ↦ (hF i).trans (hF' i).symm) <| funext fun i ↦ AlgEquiv.ext fun f ↦ by
    simpa using
      F.map_gamma_of_formallyUnramified F' hx (.id A R) Function.injective_id hF hF' i f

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

section FormallyEtale

/-- The coordinates `T_j`, with `T_i` multiplied by `1 + X`. -/
private noncomputable def scaledCoord (A : Type*) {ι R : Type*} [CommRing A] [CommRing R]
    [Algebra A R] (x : ι → R) (i : ι) : ι → R⟦X⟧ :=
  open scoped Classical in Function.update (fun j ↦ C (x j)) i ((1 + X : A⟦X⟧) • C (x i))

private theorem scaledCoord_self (i : ι) : scaledCoord A x i i = (1 + X : A⟦X⟧) • C (x i) := by
  simp [scaledCoord]

private theorem scaledCoord_of_ne {i j : ι} (h : j ≠ i) : scaledCoord A x i j = C (x j) := by
  simp [scaledCoord, h]

private theorem scaledCoord_eq_ite [DecidableEq ι] (i j : ι) :
    scaledCoord A x i j = if i = j then (1 + X : A⟦X⟧) • C (x j) else C (x j) := by
  split_ifs with h
  · rw [h, scaledCoord_self]
  · rw [scaledCoord_of_ne (Ne.symm h)]

private theorem scaledCoord_sub (i j : ι) :
    scaledCoord A x i j - C (x j) = 0 ∨ scaledCoord A x i j - C (x j) = X * C (x i) := by
  obtain rfl | h := eq_or_ne j i
  · right
    rw [scaledCoord_self, add_smul, one_smul, add_sub_cancel_left, X_smul_eq_X_mul]
  · left
    rw [scaledCoord_of_ne h, sub_self]

private theorem constantCoeff_scaledCoord (i j : ι) :
    constantCoeff (scaledCoord A x i j) = x j := by
  rw [← sub_eq_zero, ← constantCoeff_C (x j), ← map_sub]
  obtain h | h := scaledCoord_sub (A := A) (x := x) i j <;> simp [h]

variable (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyEtale) (hx₀ : ∀ i, x i ∈ R⁰)
  {y : κ → S} (hy : (MvPolynomial.aeval (R := A) y).toRingHom.FormallyEtale)
  (hy₀ : ∀ k, y k ∈ S⁰)

include hx in
/-- **The coordinate scalings.** If `R` is formally étale over `A[T_i]`, then for every `i` there is
exactly one automorphism of the `A⟦X⟧`-algebra `R⟦X⟧` that is the identity modulo `X`, multiplies
`T_i` by `1 + X` and fixes the other coordinates. If the `T_i` are nonzerodivisors, it is the
automorphism `γ_i` of `TauCeti.QFraming.ofFormallyEtale`, by
`TauCeti.QFraming.eq_ofFormallyEtale_gamma`. -/
theorem _root_.RingHom.FormallyEtale.existsUnique_framedGamma [DecidableEq ι] (i : ι) :
    ∃! γ : R⟦X⟧ ≃ₐ[A⟦X⟧] R⟦X⟧, (∀ f, constantCoeff (γ f) = constantCoeff f) ∧
      ∀ j, γ (C (x j)) = if i = j then (1 + X : A⟦X⟧) • C (x j) else C (x j) := by
  simp only [← scaledCoord_eq_ite (A := A)]
  exact ⟨hx.deformCoordinates _ (constantCoeff_scaledCoord i), ⟨by simp, by simp⟩,
    fun γ ⟨h₀, h⟩ ↦ AlgEquiv.ext <| AlgHom.congr_fun <|
      hx.eq_deformCoordinates _ _ (f := (γ : R⟦X⟧ →ₐ[A⟦X⟧] R⟦X⟧)) (fun r ↦ by simp [h₀]) h⟩

/-- **The `q`-framing attached to étale coordinates.** Let `R` be formally étale over `A[T_i]`, and
let the `T_i` be nonzerodivisors of `R`. This is the `q`-framing of `R⟦X⟧`, for `q = 1 + X`, with
coordinates `T_i`. Its automorphism `γ_i` is the unique automorphism of the `A⟦X⟧`-algebra `R⟦X⟧`
that is the identity modulo `X`, sends `T_i` to `q T_i` and fixes `T_j` for `j ≠ i`. No integers
are inverted.

If `A[T_i] → R` is flat, for instance étale, then the `T_i` are nonzerodivisors by
`RingHom.Flat.mem_nonZeroDivisors_of_mvPolynomial_aeval`. -/
noncomputable def ofFormallyEtale : QFraming ι R⟦X⟧ (1 + X : A⟦X⟧) where
  coord i := C (x i)
  gamma i := hx.deformCoordinates (scaledCoord A x i) (constantCoeff_scaledCoord i)
  gamma_comm i j f := by
    -- Two automorphisms that are the identity modulo `X` commute if they do on the coordinates.
    obtain rfl | hij := eq_or_ne i j
    · rfl
    let γ i := hx.deformCoordinates (scaledCoord A x i) (constantCoeff_scaledCoord i)
    have h i j : γ i (C (x j)) = scaledCoord A x i j := hx.deformCoordinates_C_coord ..
    refine AlgHom.congr_fun (hx.formallyUnramified.powerSeries_algHom_ext_aeval
      (f := (γ i : R⟦X⟧ →ₐ[A⟦X⟧] R⟦X⟧).comp (γ j)) (g := (γ j : R⟦X⟧ →ₐ[A⟦X⟧] R⟦X⟧).comp (γ i))
      (by simp [γ]) fun k ↦ ?_) f
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h]
    obtain rfl | hki := eq_or_ne k i
    · simp [scaledCoord_self, scaledCoord_of_ne hij, h]
    obtain rfl | hkj := eq_or_ne k j
    · simp [scaledCoord_self, scaledCoord_of_ne hki, h]
    · simp [scaledCoord_of_ne hki, scaledCoord_of_ne hkj, h]
  gamma_coord_self i := by rw [hx.deformCoordinates_C_coord, scaledCoord_self]
  gamma_coord_of_ne h := by rw [hx.deformCoordinates_C_coord, scaledCoord_of_ne h]
  smul_coord_mem_nonZeroDivisors i := by
    rw [add_sub_cancel_left, X_smul_eq_X_mul, X_mul_C_mem_nonZeroDivisors_iff]
    exact hx₀ i
  smul_coord_dvd i f := by
    rw [add_sub_cancel_left, X_smul_eq_X_mul, X_mul_C_dvd_iff]
    refine ⟨by simp, hx.C_dvd_deformCoordinates_sub _ _ (fun j ↦ ?_) f⟩
    obtain h | h := scaledCoord_sub (A := A) (x := x) i j <;> simp [h]

@[simp]
theorem ofFormallyEtale_coord (i : ι) : (ofFormallyEtale hx hx₀).coord i = C (x i) :=
  (rfl)

/-- The automorphism `γ_i` multiplies `T_i` by `q = 1 + X` and fixes the other coordinates. -/
@[simp]
theorem ofFormallyEtale_gamma_C_coord [DecidableEq ι] (i j : ι) :
    (ofFormallyEtale hx hx₀).gamma i (C (x j)) =
      if i = j then (1 + X : A⟦X⟧) • C (x j) else C (x j) := by
  split_ifs with h
  · exact h ▸ (ofFormallyEtale hx hx₀).gamma_coord_self i
  · exact (ofFormallyEtale hx hx₀).gamma_coord_of_ne (Ne.symm h)

/-- **Uniqueness of the automorphisms.** A homomorphism of `A⟦X⟧`-algebras `R⟦X⟧ → R⟦X⟧` that is the
identity modulo `X`, multiplies `T_i` by `1 + X` and fixes the other coordinates is the automorphism
`γ_i` of `TauCeti.QFraming.ofFormallyEtale`. -/
theorem eq_ofFormallyEtale_gamma [DecidableEq ι] {i : ι} {γ : R⟦X⟧ →ₐ[A⟦X⟧] R⟦X⟧}
    (h₀ : ∀ r, constantCoeff (γ (C r)) = r)
    (h : ∀ j, γ (C (x j)) = if i = j then (1 + X : A⟦X⟧) • C (x j) else C (x j)) :
    γ = (ofFormallyEtale hx hx₀).gamma i :=
  hx.formallyUnramified.powerSeries_algHom_ext_aeval (by simp [h₀]) (by simp [h])

/-- `∇_i T_j` is `1` for `i = j` and `0` otherwise. -/
@[simp]
theorem ofFormallyEtale_qDeriv_C_coord [DecidableEq ι] (i j : ι) :
    (ofFormallyEtale hx hx₀).qDeriv i (C (x j)) = if i = j then 1 else 0 := by
  split_ifs with h
  · exact h ▸ (ofFormallyEtale hx hx₀).qDeriv_coord_self i
  · exact (ofFormallyEtale hx hx₀).qDeriv_coord_of_ne (Ne.symm h)

/-- `∇_i (T_i ^ n) = [n]_q T_i ^ (n - 1)`, where `[n]_q = 1 + q + ⋯ + q ^ (n - 1)` and
`q = 1 + X`. -/
@[simp]
theorem ofFormallyEtale_qDeriv_C_coord_pow (i : ι) (n : ℕ) :
    (ofFormallyEtale hx hx₀).qDeriv i (C (x i) ^ n) =
      (∑ k ∈ Finset.range n, (1 + X : A⟦X⟧) ^ k) • C (x i) ^ (n - 1) :=
  (ofFormallyEtale hx hx₀).qDeriv_coord_pow i n

/-- Every `q`-framing of `R⟦X⟧` for `q = 1 + X` with formally étale coordinates `T_i` is
`TauCeti.QFraming.ofFormallyEtale`. -/
theorem eq_ofFormallyEtale {F : QFraming ι R⟦X⟧ (1 + X : A⟦X⟧)} (hF : ∀ i, F.coord i = C (x i)) :
    F = ofFormallyEtale hx hx₀ :=
  eq_of_formallyUnramified hx.formallyUnramified hF (ofFormallyEtale_coord hx hx₀)

/-- **Functoriality of the framed `q`-derivatives.** Let `R` and `S` be formally étale over
`A[T_i]` and `A[T'_k]`, and let `φ : R → S` send the coordinates `T_i` to distinct coordinates
`T'_(e i)`. Then the map `R⟦X⟧ → S⟦X⟧` commutes with the `q`-derivatives. -/
theorem map_ofFormallyEtale_qDeriv (φ : R →ₐ[A] S) {e : ι → κ} (he : Function.Injective e)
    (hφ : ∀ i, φ (x i) = y (e i)) (i : ι) (f : R⟦X⟧) :
    PowerSeries.map (φ : R →+* S) ((ofFormallyEtale hx hx₀).qDeriv i f) =
      (ofFormallyEtale hy hy₀).qDeriv (e i) (PowerSeries.map (φ : R →+* S) f) :=
  map_qDeriv_of_formallyUnramified _ _ hx.formallyUnramified φ he (ofFormallyEtale_coord hx hx₀)
    (fun i ↦ by rw [ofFormallyEtale_coord, hφ]) i f

end FormallyEtale

section Rational

variable [Algebra ℚ S] {y : ι → S}
  (hy : (MvPolynomial.aeval (R := A) y).toRingHom.FormallyEtale) (hy₀ : ∀ i, y i ∈ S⁰)

/-- Over a `ℚ`-algebra, the `q`-framing attached to formally étale coordinates is
`TauCeti.QFraming.ofDerivations` for the partial derivatives in the coordinates `y i`, the
derivations dual to the basis `d (y i)` of `Ω[S⁄A]`. So the results on the latter, such as
`TauCeti.QFraming.ofDerivationsKoszulIso`, apply to it. -/
theorem ofFormallyEtale_eq_ofDerivations
    (hd : Pairwise fun i j ↦ Commute (hy.kaehlerBasis.dualDerivation i : Module.End A S)
      (hy.kaehlerBasis.dualDerivation j))
    (hself : ∀ i, hy.kaehlerBasis.dualDerivation i (y i) = 1)
    (hne : Pairwise fun i j ↦ hy.kaehlerBasis.dualDerivation i (y j) = 0) :
    ofFormallyEtale hy hy₀ = ofDerivations y hy.kaehlerBasis.dualDerivation hd hself hne hy₀ :=
  (eq_ofFormallyEtale hy hy₀ (ofDerivations_coord y _ hd hself hne hy₀)).symm

private theorem exists_ofFormallyEtale_eq_ofDerivations : ∃ hd hself hne,
    ofFormallyEtale hy hy₀ = ofDerivations y hy.kaehlerBasis.dualDerivation hd hself hne hy₀ :=
  have hb i := (hy.kaehlerBasis_apply i).symm
  ⟨_, _, _, ofFormallyEtale_eq_ofDerivations hy hy₀
    (Module.Basis.pairwise_commute_dualDerivation hb)
    (Module.Basis.dualDerivation_apply_self_of_kaehlerD_eq hb)
    (Module.Basis.pairwise_dualDerivation_apply_eq_zero hb)⟩

/-- Over a `ℚ`-algebra, the automorphism `γ_i` is the Taylor expansion
`f ↦ ∑ₙ Xⁿ (y i)ⁿ ∂_iⁿ f / n!` along the partial derivative `∂_i` in the coordinate `y i`. -/
theorem ofFormallyEtale_gamma_eq_qScaling (i : ι) :
    (ofFormallyEtale hy hy₀).gamma i = (hy.kaehlerBasis.dualDerivation i).qScaling (y i) := by
  obtain ⟨_, _, _, h⟩ := exists_ofFormallyEtale_eq_ofDerivations hy hy₀
  rw [h, ofDerivations_gamma]

/-- **The framed `q`-derivatives in formally étale coordinates over `ℚ`**: `∇_i = u_i ∂_i`, where
`∂_i` is the partial derivative in the coordinate `y i`, extended coefficientwise to `S⟦X⟧`, and
`u_i` is the invertible operator `Derivation.qDerivUnit`. With
`TauCeti.QFraming.map_ofFormallyEtale_qDeriv` this computes the `q`-derivatives of an algebra with
étale coordinates after mapping it to a `ℚ`-algebra, for instance to its rationalisation. -/
theorem ofFormallyEtale_qDeriv_apply_eq_qDerivUnit (i : ι) (f : S⟦X⟧) :
    (ofFormallyEtale hy hy₀).qDeriv i f =
      ((hy.kaehlerBasis.dualDerivation i).qDerivUnit (y i) : Module.End A⟦X⟧ S⟦X⟧)
        ((hy.kaehlerBasis.dualDerivation i).mapCoeffsPowerSeries f) := by
  obtain ⟨_, _, _, h⟩ := exists_ofFormallyEtale_eq_ofDerivations hy hy₀
  rw [h, ofDerivations_qDeriv_apply]

end Rational

end QFraming

end TauCeti
