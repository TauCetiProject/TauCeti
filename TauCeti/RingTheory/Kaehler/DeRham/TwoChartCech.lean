/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.Basic

/-!
# Two-chart Čech–de Rham total complex

Given a commutative ring `R` and two `R`-algebras `S₀, S₁` with restriction homomorphisms
`f₀ : S₀ →ₐ[R] S₀₁` and `f₁ : S₁ →ₐ[R] S₀₁` to an overlap algebra `S₀₁`, the two-chart
Čech–de Rham total cochain module in degree `n : ℤ` consists of triples `(α₀, α₁, β)` where
`α₀ ∈ Ωⁿ(S₀/R)`, `α₁ ∈ Ωⁿ(S₁/R)`, and `β ∈ Ωⁿ⁻¹(S₀₁/R)` (taking the degree-`n` submodules of
`TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading`, which are `⊥` in negative degrees).

With the Čech difference `δ(α₀, α₁) = f₁(α₁) - f₀(α₀)`, the signed total differential
`d_T(α₀, α₁, β) = (d α₀, d α₁, d β + (-1)^n (f₁ α₁ - f₀ α₀))` is `R`-linear and satisfies
`d_T ∘ d_T = 0` (`TauCeti.KaehlerDeRham.twoChartTotalDiff_comp_twoChartTotalDiff`), because
`d² = 0` on each chart and overlap and the two mixed terms cancel by the sign flip
`(-1)^(n + 1) = -(-1)^n` and compatibility of `d` with restriction.

## Main definitions

* `TauCeti.KaehlerDeRham.TwoChartCochain`: degree-`n` cochains `(α₀, α₁, β)` of the two-chart
  Čech–de Rham complex.
* `TauCeti.KaehlerDeRham.twoChartCechDiff`: Čech difference `f₁ α₁ - f₀ α₀` in form degree `n`.
* `TauCeti.KaehlerDeRham.twoChartTotalDiff`: signed total differential `d_T` from degree `n` to
  degree `n + 1`.

## Main results

* `TauCeti.KaehlerDeRham.twoChartTotalDiff_fst`,
  `TauCeti.KaehlerDeRham.twoChartTotalDiff_snd_fst`,
  `TauCeti.KaehlerDeRham.twoChartTotalDiff_snd_snd`: component formulas for `twoChartTotalDiff`.
* `TauCeti.KaehlerDeRham.twoChartTotalDiff_zero_snd_snd`: explicit degree-zero overlap formula.
* `TauCeti.KaehlerDeRham.twoChartTotalDiff_twoChartTotalDiff`: `d_T (d_T x) = 0`.
* `TauCeti.KaehlerDeRham.twoChartTotalDiff_comp_twoChartTotalDiff`: `d_T ∘ₗ d_T = 0`.
-/

public section

open scoped KaehlerDifferential

namespace TauCeti.KaehlerDeRham

section TwoChart

variable {R S₀ S₁ S₀₁ : Type*} [CommRing R] [CommRing S₀] [CommRing S₁] [CommRing S₀₁]
  [Algebra R S₀] [Algebra R S₁] [Algebra R S₀₁]

/-- The degree-`n` cochain module `(α₀, α₁, β)` of the two-chart Čech–de Rham total complex for
restrictions `f₀ : S₀ →ₐ[R] S₀₁` and `f₁ : S₁ →ₐ[R] S₀₁`, where `α₀, α₁` have form degree `n`
and `β` has form degree `n - 1`. -/
abbrev TwoChartCochain (_f₀ : S₀ →ₐ[R] S₀₁) (_f₁ : S₁ →ₐ[R] S₀₁) (n : ℤ) :=
  (TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S₀ Ω[S₀⁄R] n) ×
    (TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S₁ Ω[S₁⁄R] n) ×
    (TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S₀₁ Ω[S₀₁⁄R] (n - 1))

private noncomputable def extDerivDeg (S : Type*) [CommRing S] [Algebra R S] (n : ℤ) :
    TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R] n →ₗ[R]
      TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R] (n + 1) where
  toFun α := ⟨extDeriv R S α.val, extDeriv_mem_grading α.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (_root_.map_smul _ _ _)

private noncomputable def extDerivDegPred (S : Type*) [CommRing S] [Algebra R S] (n : ℤ) :
    TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R] (n - 1) →ₗ[R]
      TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R] n where
  toFun β :=
    ⟨extDeriv R S β.val, by
      have h := extDeriv_mem_grading β.property
      rwa [sub_add_cancel] at h⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (_root_.map_smul _ _ _)

/-- The Čech difference `δ(α₀, α₁) = f₁(α₁) - f₀(α₀)` in form degree `n`. -/
noncomputable def twoChartCechDiff (f₀ : S₀ →ₐ[R] S₀₁) (f₁ : S₁ →ₐ[R] S₀₁) (n : ℤ) :
    (TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S₀ Ω[S₀⁄R] n) ×
      (TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S₁ Ω[S₁⁄R] n) →ₗ[R]
      TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S₀₁ Ω[S₀₁⁄R] n where
  toFun α :=
    ⟨TauCeti.KaehlerDeRham.map f₁ α.2.val - TauCeti.KaehlerDeRham.map f₀ α.1.val,
      sub_mem ((TauCeti.KaehlerDeRham.map f₁).map_mem α.2.property)
        ((TauCeti.KaehlerDeRham.map f₀).map_mem α.1.property)⟩
  map_add' _ _ := Subtype.ext (by simp [sub_add_sub_comm])
  map_smul' _ _ := Subtype.ext (by simp [_root_.map_smul, smul_sub])

/-- Underlying element of `twoChartCechDiff f₀ f₁ n (α₀, α₁)`. -/
@[simp]
theorem coe_twoChartCechDiff (f₀ : S₀ →ₐ[R] S₀₁) (f₁ : S₁ →ₐ[R] S₀₁) (n : ℤ)
    (α₀ : TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S₀ Ω[S₀⁄R] n)
    (α₁ : TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S₁ Ω[S₁⁄R] n) :
    (twoChartCechDiff f₀ f₁ n (α₀, α₁) : ExteriorAlgebra S₀₁ Ω[S₀₁⁄R]) =
      TauCeti.KaehlerDeRham.map f₁ α₁.val - TauCeti.KaehlerDeRham.map f₀ α₀.val :=
  (rfl)

/-- The signed total differential `d_T(α₀, α₁, β) = (d α₀, d α₁, d β + (-1)^n (f₁ α₁ - f₀ α₀))`
on the two-chart Čech–de Rham complex. -/
noncomputable def twoChartTotalDiff (f₀ : S₀ →ₐ[R] S₀₁) (f₁ : S₁ →ₐ[R] S₀₁) (n : ℤ) :
    TwoChartCochain f₀ f₁ n →ₗ[R] TwoChartCochain f₀ f₁ (n + 1) where
  toFun x :=
    (extDerivDeg S₀ n x.1,
      extDerivDeg S₁ n x.2.1,
      ⟨(extDerivDegPred S₀₁ n x.2.2).val +
          (n.negOnePow : ℤ) • (twoChartCechDiff f₀ f₁ n (x.1, x.2.1)).val, by
        have hmem := add_mem (extDerivDegPred S₀₁ n x.2.2).property
          (zsmul_mem (twoChartCechDiff f₀ f₁ n (x.1, x.2.1)).property (n.negOnePow : ℤ))
        rwa [add_sub_cancel_right]⟩)
  map_add' x y := by
    refine Prod.ext (map_add (extDerivDeg S₀ n) x.1 y.1)
      (Prod.ext (map_add (extDerivDeg S₁ n) x.2.1 y.2.1) (Subtype.ext ?_))
    simp only [extDerivDegPred, twoChartCechDiff, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add,
      Prod.snd_add, Submodule.coe_add, map_add, smul_sub, smul_add]
    abel
  map_smul' r x := by
    refine Prod.ext (_root_.map_smul (extDerivDeg S₀ n) r x.1)
      (Prod.ext (_root_.map_smul (extDerivDeg S₁ n) r x.2.1) (Subtype.ext ?_))
    simp only [extDerivDegPred, twoChartCechDiff, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst,
      Prod.smul_snd, Submodule.coe_smul, _root_.map_smul, RingHom.id_apply, smul_add, smul_sub,
      smul_comm (n.negOnePow : ℤ) r]

/-- First chart component of `twoChartTotalDiff f₀ f₁ n`. -/
@[simp]
theorem twoChartTotalDiff_fst (f₀ : S₀ →ₐ[R] S₀₁) (f₁ : S₁ →ₐ[R] S₀₁) (n : ℤ)
    (x : TwoChartCochain f₀ f₁ n) :
    ((twoChartTotalDiff f₀ f₁ n x).1 : ExteriorAlgebra S₀ Ω[S₀⁄R]) = extDeriv R S₀ x.1.val :=
  (rfl)

/-- Second chart component of `twoChartTotalDiff f₀ f₁ n`. -/
@[simp]
theorem twoChartTotalDiff_snd_fst (f₀ : S₀ →ₐ[R] S₀₁) (f₁ : S₁ →ₐ[R] S₀₁) (n : ℤ)
    (x : TwoChartCochain f₀ f₁ n) :
    ((twoChartTotalDiff f₀ f₁ n x).2.1 : ExteriorAlgebra S₁ Ω[S₁⁄R]) = extDeriv R S₁ x.2.1.val :=
  (rfl)

/-- Overlap component of `twoChartTotalDiff f₀ f₁ n`. -/
@[simp]
theorem twoChartTotalDiff_snd_snd (f₀ : S₀ →ₐ[R] S₀₁) (f₁ : S₁ →ₐ[R] S₀₁) (n : ℤ)
    (x : TwoChartCochain f₀ f₁ n) :
    ((twoChartTotalDiff f₀ f₁ n x).2.2 : ExteriorAlgebra S₀₁ Ω[S₀₁⁄R]) =
      extDeriv R S₀₁ x.2.2.val +
        (n.negOnePow : ℤ) •
          (TauCeti.KaehlerDeRham.map f₁ x.2.1.val - TauCeti.KaehlerDeRham.map f₀ x.1.val) :=
  (rfl)

/-- In total degree `0`, the overlap component of `d_T(α₀, α₁, β)` is `f₁(α₁) - f₀(α₀)` (since
`β` lies in degree `-1`, which is `⊥`). -/
theorem twoChartTotalDiff_zero_snd_snd (f₀ : S₀ →ₐ[R] S₀₁) (f₁ : S₁ →ₐ[R] S₀₁)
    (x : TwoChartCochain f₀ f₁ 0) :
    ((twoChartTotalDiff f₀ f₁ 0 x).2.2 : ExteriorAlgebra S₀₁ Ω[S₀₁⁄R]) =
      TauCeti.KaehlerDeRham.map f₁ x.2.1.val - TauCeti.KaehlerDeRham.map f₀ x.1.val := by
  have hβ : x.2.2.val = 0 := by
    have hmem := TauCeti.ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff.mp x.2.2.property
    have hneg : (0 - 1 : ℤ) < 0 := by decide
    rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hneg, Submodule.mem_bot] at hmem
    exact hmem
  rw [twoChartTotalDiff_snd_snd, hβ]
  simp

/-- **The two-chart Čech–de Rham total differential squares to zero (`d_T (d_T x) = 0`)**. -/
@[simp]
theorem twoChartTotalDiff_twoChartTotalDiff (f₀ : S₀ →ₐ[R] S₀₁) (f₁ : S₁ →ₐ[R] S₀₁) (n : ℤ)
    (x : TwoChartCochain f₀ f₁ n) :
    twoChartTotalDiff f₀ f₁ (n + 1) (twoChartTotalDiff f₀ f₁ n x) = 0 := by
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · simp [extDeriv_extDeriv]
  · simp [extDeriv_extDeriv]
  · simp only [twoChartTotalDiff_snd_snd, twoChartTotalDiff_fst, twoChartTotalDiff_snd_fst,
      map_add, extDeriv_extDeriv, zero_add, map_zsmul, map_sub,
      (TauCeti.KaehlerDeRham.map f₁).map_d, (TauCeti.KaehlerDeRham.map f₀).map_d,
      Int.negOnePow_succ, Units.val_neg, neg_smul, add_neg_cancel, Prod.snd_zero,
      Submodule.coe_zero]

/-- As a composition of `R`-linear maps, `twoChartTotalDiff` squares to zero:
`twoChartTotalDiff f₀ f₁ (n + 1) ∘ₗ twoChartTotalDiff f₀ f₁ n = 0`. -/
@[simp]
theorem twoChartTotalDiff_comp_twoChartTotalDiff (f₀ : S₀ →ₐ[R] S₀₁) (f₁ : S₁ →ₐ[R] S₀₁) (n : ℤ) :
    (twoChartTotalDiff f₀ f₁ (n + 1)).comp (twoChartTotalDiff f₀ f₁ n) = 0 :=
  LinearMap.ext (twoChartTotalDiff_twoChartTotalDiff f₀ f₁ n)

end TwoChart

end TauCeti.KaehlerDeRham
