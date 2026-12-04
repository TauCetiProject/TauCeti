/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.RingHom.Etale
public import TauCeti.RingTheory.AdicCompletion.CompletedGenericField.Derivation
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Kaehler.FormallyEtale
import TauCeti.RingTheory.LocalRing.Module

/-!
# Coordinate derivations of the completed generic field

Let `S = A_(π)` be the generic local ring of an affine lift and let `E` be its
completed generic field. Suppose the coefficient ring and the generic local ring of a smooth
lift have the same uniformizer. If the differential of a coordinate generates the residue
differentials, the coordinate is formally étale on the generic local ring. The criterion
`formallyEtale_genericLocalRing_aeval_of_residue` lifts the basis using Nakayama's lemma. Its
residue hypotheses hold for a separating element of the residue function field.

Polynomial differentiation extends through a formally étale coordinate `x` to `S`, then to the
ring of integers and to `E`. We construct the resulting operator `d/dx`, show that it is
the unique continuous derivation sending `x` to one when the uniformizer comes from the coefficient
ring, and give the change-of-coordinate formula. These derivations are used in generic
differential equations and their Taylor expansions.

## References

* [N. Tsuzuki, *Minimal slope conjecture of F-isocrystals*](https://arxiv.org/abs/1910.03871v3),
  §§3.1 and 3.3.
-/

public section

open Polynomial

namespace TauCeti.AdicCompletion

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (π : A) [(Ideal.span {π}).IsPrime]

local notation "L" => genericLocalRing π

section ResidueCoordinate

open scoped TensorProduct
open KaehlerDifferential _root_.IsLocalRing

variable [IsLocalRing R]

local notation "k" => ResidueField R
local notation "F" => ResidueField L

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem genericLocalRing_residue_isPushout [IsLocalHom (algebraMap R L)] (ϖ : R)
    (hϖ : algebraMap R A ϖ = π) (hmax : maximalIdeal R = Ideal.span {ϖ}) :
    Algebra.IsPushout R k L F := by
  have heq : (maximalIdeal R).map (algebraMap R L) = maximalIdeal L := calc
    (maximalIdeal R).map (algebraMap R L) = Ideal.span {algebraMap R L ϖ} := by
      simp only [hmax, Ideal.map_span, Set.image_singleton]
    _ = _ := by
      rw [IsScalarTower.algebraMap_apply R A L, hϖ, maximalIdeal_genericLocalRing]
  let : Algebra k (L ⧸ (maximalIdeal R).map (algebraMap R L)) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let e : (L ⧸ (maximalIdeal R).map (algebraMap R L)) ≃ₐ[k] F :=
    .ofCommutes (Ideal.quotEquivOfEq heq) fun z ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      rfl
  let q : (L ⧸ (maximalIdeal R).map (algebraMap R L)) ≃ₐ[k] k ⊗[R] L :=
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor L (maximalIdeal R)
  refine Algebra.IsPushout.of_equiv (R := R) (R' := k) (S := L) (S' := k ⊗[R] L)
    (q.symm.trans e) ?_
  ext1 a
  exact (congrArg e (q.symm_apply_eq.mpr
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk L (maximalIdeal R) a).symm)).trans rfl

/-- If the generic local ring of a smooth affine lift has the same uniformizer as the base,
a coordinate with nonzero differential in the one-dimensional space of residue differentials
is formally étale on the generic local ring. -/
theorem formallyEtale_genericLocalRing_aeval_of_residue
    [Algebra.FormallySmooth R A] [Algebra.FiniteType R A] [IsLocalHom (algebraMap R L)]
    (ϖ : R) (hϖ : algebraMap R A ϖ = π) (hmax : maximalIdeal R = Ideal.span {ϖ})
    (x : L) (hdim : Module.finrank F Ω[F⁄k] = 1) (hx : D k F (residue L x) ≠ 0) :
    (aeval (R := R) x).toRingHom.FormallyEtale := by
  have : Algebra.IsPushout R k L F := genericLocalRing_residue_isPushout π ϖ hϖ hmax
  have : Algebra.FormallyEtale A L := .of_isLocalization (Ideal.span {π}).primeCompl
  have : Algebra.FormallySmooth R L := .comp R A L
  have : Module.Finite L Ω[L⁄R] :=
    .equiv (tensorKaehlerEquivOfFormallyEtale R A L)
  have : Module.Free L Ω[L⁄R] := Module.free_of_flat_of_isLocalRing
  let e := tensorKaehlerEquiv R k L F
  have hdim' : Module.finrank F (F ⊗[L] Ω[L⁄R]) = 1 := e.finrank_eq.trans hdim
  have hx' : (1 : F) ⊗ₜ[L] D R L x ≠ 0 := by
    intro hz
    apply hx
    simpa [e, tensorKaehlerEquiv_tmul_D] using congrArg e hz
  have hspan :=
    (TauCeti.IsLocalRing.span_singleton_eq_top_iff_one_tmul_ne_zero hdim' (D R L x)).mpr hx'
  rw [Module.finrank_baseChange] at hdim'
  obtain ⟨g⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hdim'
  have hg : IsUnit (g.symm (D R L x)) := by
    obtain ⟨a, ha⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hspan (g 1)
    have h := congrArg g.symm ha
    simp only [map_smul, LinearEquiv.symm_apply_apply, smul_eq_mul] at h
    exact IsUnit.of_mul_eq_one_right a h
  let b := (Module.Basis.singleton Unit L).map ((LinearEquiv.smulOfUnit hg.unit).trans g)
  exact formallyEtale_polynomial_aeval_of_basis (R := R) x b fun i ↦ by
    simp [b, LinearEquiv.smulOfUnit]

end ResidueCoordinate

/-- The extension of polynomial differentiation to the generic local ring for the coordinate
`x`. -/
private noncomputable def coordinateDerivation (x : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyEtale) : Derivation R L L := by
  let f := aeval (R := R) x
  letI : Algebra R[X] L := f.toRingHom.toAlgebra
  letI : IsScalarTower R R[X] L := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  letI : Algebra.FormallyEtale R[X] L := hx
  exact (mkDerivation R (1 : L)).extendOfFormallyEtale L

private theorem coordinateDerivation_self (x : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyEtale) :
    coordinateDerivation π x hx x = 1 := by
  let f := aeval (R := R) x
  let : Algebra R[X] L := f.toRingHom.toAlgebra
  let : IsScalarTower R R[X] L := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  let : Algebra.FormallyEtale R[X] L := hx
  have hf : algebraMap R[X] L X = x := aeval_X x
  calc
    coordinateDerivation π x hx x =
        coordinateDerivation π x hx (algebraMap R[X] L X) :=
      congrArg (coordinateDerivation π x hx) hf.symm
    _ = 1 := by
      simpa only [coordinateDerivation, mkDerivation_X] using
        (Derivation.extendOfFormallyEtale_algebraMap (T := L) (mkDerivation R (1 : L)) (X : R[X]))

variable [IsNoetherianRing A] (hπ : π ∈ nonZeroDivisors A)

local notation "E" => completedGenericField π hπ
local notation "C" => completedGenericIntegers π

/-- The coordinate derivation `d/dx` of the completed generic field. The local coordinate
`x` makes the generic local ring formally étale over `R[X]` via `X ↦ x`. -/
noncomputable def completedGenericFieldCoordinateDerivation (x : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyEtale) : Derivation R E E :=
  completedGenericFieldDerivation π hπ (coordinateDerivation π x hx)

/-- The coordinate derivation sends its coordinate to one. -/
@[simp]
theorem completedGenericFieldCoordinateDerivation_self (x : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyEtale) :
    completedGenericFieldCoordinateDerivation π hπ x hx (algebraMap L E x) = 1 := by
  rw [completedGenericFieldCoordinateDerivation,
    completedGenericFieldDerivation_algebraMap_genericLocalRing, coordinateDerivation_self, map_one]

/-- The coordinate derivation maps the valuation ring into itself. -/
theorem valuation_completedGenericFieldCoordinateDerivation_le_one (x : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyEtale) {a : E} (ha : Valued.v a ≤ 1) :
    Valued.v (completedGenericFieldCoordinateDerivation π hπ x hx a) ≤ 1 :=
  valuation_completedGenericFieldDerivation_le_one π hπ _ ha

open scoped WithZero in
/-- If the uniformizer comes from the coefficient ring, the coordinate derivation does not
increase the valuation of any element of the completed generic field. -/
theorem valuation_completedGenericFieldCoordinateDerivation_le (x : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyEtale) (ϖ : R)
    (hϖ : algebraMap R A ϖ = π) (a : E) :
    Valued.v (completedGenericFieldCoordinateDerivation π hπ x hx a) ≤ Valued.v a := by
  let D := completedGenericFieldCoordinateDerivation π hπ x hx
  let v : Valuation E ℤᵐ⁰ := Valued.v
  let t := algebraMap A E π
  have ht : v t = WithZero.exp (-1 : ℤ) := valuation_completedGenericField_algebraMap π hπ
  have ht_coeff : t = algebraMap R E ϖ := by
    have : IsScalarTower R A E := .to₁₂₄ R A C E
    rw [IsScalarTower.algebraMap_apply R A E, hϖ]
  have hDt : D t = 0 := by rw [ht_coeff, D.map_algebraMap]
  by_cases ha : a = 0
  · simp [ha]
  -- Divide by a power of the uniformizer with the same valuation as `a`.
  have hva : v a ≠ 0 := by simpa [v] using ha
  let n := -WithZero.log (v a)
  have hn : v (t ^ n) = v a := by
    rw [map_zpow₀, ht, ← WithZero.exp_zsmul]
    simpa [n] using WithZero.exp_log hva
  have huv : v (a / t ^ n) ≤ 1 := by rw [map_div₀, hn, div_self hva]
  have hDu : v (D (a / t ^ n)) ≤ 1 :=
    valuation_completedGenericFieldCoordinateDerivation_le_one π hπ x hx huv
  have hDpow : D (t ^ n) = 0 := by rw [D.leibniz_zpow, hDt, smul_zero, smul_zero]
  have hne : t ^ n ≠ 0 := by
    intro hz
    exact hva (by simpa [hz] using hn.symm)
  have hmul : t ^ n * (a / t ^ n) = a := by rw [mul_comm, div_mul_cancel₀ _ hne]
  have hcalc : D a = t ^ n * D (a / t ^ n) := calc
    D a = D (t ^ n * (a / t ^ n)) := congrArg D hmul.symm
    _ = _ := by simp [D.leibniz, hDpow, smul_eq_mul]
  calc
    v (D a) = v (t ^ n) * v (D (a / t ^ n)) := by rw [hcalc, map_mul]
    _ ≤ v a := hn ▸ mul_le_of_le_one_right zero_le hDu

open scoped WithZero in
/-- The coordinate derivation is continuous in the valuation topology when the uniformizer
comes from the coefficient ring. -/
theorem continuous_completedGenericFieldCoordinateDerivation (x : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyEtale) (ϖ : R)
    (hϖ : algebraMap R A ϖ = π) :
    Continuous (completedGenericFieldCoordinateDerivation π hπ x hx) := by
  let D := completedGenericFieldCoordinateDerivation π hπ x hx
  let v : Valuation E ℤᵐ⁰ := Valued.v
  refine (uniformContinuous_of_continuousAt_zero D ?_).continuous
  have hb := Valued.hasBasis_nhds_zero E ℤᵐ⁰
  rw [ContinuousAt, map_zero, hb.tendsto_iff hb]
  simp only [true_and, forall_const]
  exact fun γ ↦ ⟨γ, fun a ha ↦
    (v.restrict_le_iff.mpr (valuation_completedGenericFieldCoordinateDerivation_le
      π hπ x hx ϖ hϖ a)).trans_lt ha⟩

/-- Two derivations preserving the valuation ring agree if they agree at one formally
étale coordinate of the generic local ring. -/
theorem completedGenericField_derivation_ext_of_coordinate (x : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyUnramified) {D₁ D₂ : Derivation R E E}
    (hD₁ : ∀ a, Valued.v a ≤ 1 → Valued.v (D₁ a) ≤ 1)
    (hD₂ : ∀ a, Valued.v a ≤ 1 → Valued.v (D₂ a) ≤ 1)
    (h : D₁ (algebraMap L E x) = D₂ (algebraMap L E x)) : D₁ = D₂ := by
  let f := aeval (R := R) x
  let : Algebra R[X] L := f.toRingHom.toAlgebra
  let : Algebra.FormallyUnramified R[X] L := hx
  have : IsScalarTower R L E := .to₁₂₄ R L C E
  let j := IsScalarTower.toAlgHom R L E
  have hloc : D₁.compAlgebraMap L = D₂.compAlgebraMap L :=
    Derivation.eq_of_formallyUnramified (S := R[X]) fun p ↦ by
      have hp : algebraMap L E (algebraMap R[X] L p) = aeval (algebraMap L E x) p :=
        (aeval_algHom_apply j x p).symm
      simp only [Derivation.compAlgebraMap_apply]
      rw [hp, D₁.comp_aeval_eq, D₂.comp_aeval_eq, h]
  have : IsScalarTower A L E := .to₁₂₄ A L C E
  refine completedGenericField_derivation_ext π hπ hD₁ hD₂ fun a ↦ ?_
  simpa only [Derivation.compAlgebraMap_apply, ← IsScalarTower.algebraMap_apply] using
    DFunLike.congr_fun hloc (algebraMap A L a)

/-- The coordinate derivation is the unique derivation preserving the valuation ring that
sends the chosen coordinate to one. -/
theorem eq_completedGenericFieldCoordinateDerivation (x : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyEtale) {D : Derivation R E E}
    (hD : ∀ a, Valued.v a ≤ 1 → Valued.v (D a) ≤ 1) (h : D (algebraMap L E x) = 1) :
    D = completedGenericFieldCoordinateDerivation π hπ x hx :=
  completedGenericField_derivation_ext_of_coordinate π hπ x
    ((@Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth
      R[X] L _ _ (aeval (R := R) x).toRingHom.toAlgebra).mp hx).1 hD
    (fun _ ↦ valuation_completedGenericFieldCoordinateDerivation_le_one π hπ x hx)
    (h.trans (completedGenericFieldCoordinateDerivation_self π hπ x hx).symm)

/-- In an étale coordinate `x`, every derivation preserving the valuation ring equals its value
on `x` times `d/dx`. In particular, applying this to `d/dy` gives the chain rule between
two coordinates. -/
theorem completedGenericField_derivation_eq_smul_coordinateDerivation (x : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyEtale) (D : Derivation R E E)
    (hD : ∀ a, Valued.v a ≤ 1 → Valued.v (D a) ≤ 1) :
    D = D (algebraMap L E x) • completedGenericFieldCoordinateDerivation π hπ x hx := by
  have hxint : Valued.v (algebraMap L E x) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply L C E]
    exact (completedGenericField_integers π hπ).map_le_one _
  refine completedGenericField_derivation_ext_of_coordinate π hπ x
    ((@Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth
      R[X] L _ _ (aeval (R := R) x).toRingHom.toAlgebra).mp hx).1 hD
    (fun a ha ↦ ?_) (by simp)
  rw [smul_apply, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_right zero_le
    (valuation_completedGenericFieldCoordinateDerivation_le_one π hπ x hx ha)).trans (hD _ hxint)

open scoped WithZero in
/-- If the uniformizer comes from the coefficient ring, every continuous derivation is determined
by its value on the coordinate. In particular `d/dx` is the unique continuous derivation with
value one at `x`. -/
theorem completedGenericField_derivation_eq_smul_coordinateDerivation_of_continuous (x : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyEtale) (ϖ : R)
    (hϖ : algebraMap R A ϖ = π) (D : Derivation R E E) (hD : Continuous D) :
    D = D (algebraMap L E x) • completedGenericFieldCoordinateDerivation π hπ x hx := by
  let v : Valuation E ℤᵐ⁰ := Valued.v
  let t := algebraMap A E π
  have ht : v t = WithZero.exp (-1 : ℤ) := valuation_completedGenericField_algebraMap π hπ
  have hDt : D t = 0 := by
    have : IsScalarTower R A E := .to₁₂₄ R A C E
    have he : t = algebraMap R E ϖ := by rw [IsScalarTower.algebraMap_apply R A E, hϖ]
    rw [he, D.map_algebraMap]
  have hb := Valued.hasBasis_nhds_zero E ℤᵐ⁰
  have hD₀ : Filter.Tendsto D (nhds (0 : E)) (nhds 0) := by
    simpa only [ContinuousAt, map_zero] using hD.continuousAt (x := 0)
  obtain ⟨γ, _, hγ⟩ := (hb.tendsto_iff hb).mp hD₀ 1 trivial
  -- A sufficiently high power of the uniformizer sends the valuation ring into this ball.
  obtain ⟨n, hn⟩ := Valued.exists_pow_lt_of_le_exp_neg_one ht.le
    (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding (f := (v : E →*₀ ℤᵐ⁰))) γ)
  have hDpow : D (t ^ n) = 0 := by rw [D.leibniz_pow, hDt, smul_zero, smul_zero]
  have hpres (a : E) (ha : v a ≤ 1) : v ((t ^ n • D) a) ≤ 1 := by
    have hball : v.restrict (t ^ n * a) < γ.val := by
      rw [v.restrict_lt_iff_lt_embedding, map_mul, map_pow]
      exact (mul_le_of_le_one_right zero_le ha).trans_lt hn
    have hlt : v (D (t ^ n * a)) < 1 :=
      v.restrict_lt_one_iff.mp (by simpa only [Units.val_one, Set.mem_ofPred_eq] using hγ _ hball)
    simpa only [D.leibniz, hDpow, smul_apply, smul_eq_mul, mul_zero, add_zero] using hlt.le
  have hscaled := completedGenericField_derivation_eq_smul_coordinateDerivation π hπ x hx
    (t ^ n • D) hpres
  have htn : t ^ n ≠ 0 := pow_ne_zero _ fun ht₀ ↦
    WithZero.exp_ne_zero (ht.symm.trans (by rw [ht₀, map_zero]))
  simp only [smul_apply, smul_eq_mul, ← smul_smul] at hscaled
  exact smul_right_injective _ htn hscaled

/-- The derivation in coordinate `x` is the derivation in coordinate `y` multiplied by
the inverse of `dx/dy`. -/
theorem completedGenericFieldCoordinateDerivation_eq_inv_smul (x y : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyEtale)
    (hy : (aeval (R := R) y).toRingHom.FormallyEtale) :
    completedGenericFieldCoordinateDerivation π hπ x hx =
      (completedGenericFieldCoordinateDerivation π hπ y hy (algebraMap L E x))⁻¹ •
        completedGenericFieldCoordinateDerivation π hπ y hy := by
  let dx := completedGenericFieldCoordinateDerivation π hπ x hx
  let dy := completedGenericFieldCoordinateDerivation π hπ y hy
  have hd := completedGenericField_derivation_eq_smul_coordinateDerivation π hπ x hx dy
    (fun _ ↦ valuation_completedGenericFieldCoordinateDerivation_le_one π hπ y hy)
  have hc : dy (algebraMap L E x) * dx (algebraMap L E y) = 1 := by
    simpa only [smul_apply, smul_eq_mul, completedGenericFieldCoordinateDerivation_self, dy] using
      (DFunLike.congr_fun hd (algebraMap L E y)).symm
  have hn : dy (algebraMap L E x) ≠ 0 := left_ne_zero_of_mul_eq_one hc
  calc
    dx = (dy (algebraMap L E x))⁻¹ • (dy (algebraMap L E x) • dx) := by
      rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    _ = _ := congrArg ((dy (algebraMap L E x))⁻¹ • ·) hd.symm

end TauCeti.AdicCompletion
