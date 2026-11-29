/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval.Basic

import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst.Linear
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Eval.Algebra
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius.Eval
import TauCeti.RingTheory.Trace.EmbeddingsMatrix.Normed

/-!
# Coefficient recovery in the coordinates of local field embeddings

Let `F/ℚ_p` have degree `k` and let `σ₁, …, σ_k : F → K` be distinct embeddings over
`ℚ_p`. Evaluating a restricted series at `(σᵢ(y))ᵢ` for `y` in any sufficiently small
ball about zero determines all its coefficients when bounded `ℚ_p`-linear maps into
normed fields jointly separate the points of the Banach coefficient algebra. This
includes coefficient algebras with nilpotents that admit such a family.

The linear change from a small `ℚ_p`-basis of `F` to the embedding coordinates is
invertible by linear independence of embeddings (Mathlib's
`linearIndependent_algHom_toLinearMap`). Coefficient recovery then uses the
identity theorem on `ℤ_pⁿ` for module-valued restricted families.
-/

public section

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries Matrix

variable {K R : Type*} [NormedField K] [NormedCommRing R] [NormedAlgebra K R]
  [IsUltrametricDist R] [CompleteSpace R] {k : ℕ} {r : Fin k → ℝ}

variable {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F]
  [NormedAlgebra ℚ_[p] F] [Algebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] F] [NormedSpace ℚ_[p] R] [IsScalarTower ℚ_[p] K R]

omit [IsUltrametricDist R] [CompleteSpace R] in
private theorem exists_bounded_embeddingsMatrix
    (σ : Fin k → F →ₐ[ℚ_[p]] K) (hσ : Function.Injective σ)
    (hk : Module.finrank ℚ_[p] F = k) {ε C : ℝ} (hε : 0 < ε) (hC : 1 ≤ C)
    (hbound : ∀ y : F, ‖y‖ ≤ ε → ∀ i, ‖algebraMap K R (σ i y)‖ ≤ r i) :
    ∃ b : Module.Basis (Fin k) ℚ_[p] F, (∀ j, ‖b j‖ ≤ ε) ∧
      IsUnit ((Algebra.embeddingsMatrix ℚ_[p] K (b : Fin k → F)).submatrix id σ) ∧
      ∀ i j, ‖algebraMap K R (σ i (b j))‖ * C ≤ r i := by
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℚ_[p] C
  have htpos : 0 < ‖t‖ := (zero_lt_one.trans_le hC).trans ht
  obtain ⟨b, hb, hu⟩ :=
    exists_norm_lt_isUnit_embeddingsMatrix σ hσ hk (div_pos hε htpos)
  refine ⟨b, fun j ↦ (hb j).le.trans (div_le_self hε.le (hC.trans ht.le)), hu, ?_⟩
  intro i j
  have htb : ‖t • b j‖ ≤ ε := by
    rw [norm_smul]
    simpa [mul_comm] using ((lt_div_iff₀ htpos).mp (hb j)).le
  have hscaled := hbound (t • b j) htb i
  rw [map_smul, ← Algebra.ofId_apply (R := K) R, (Algebra.ofId K R).map_smul_of_tower,
    norm_smul] at hscaled
  exact (mul_le_mul_of_nonneg_left ht.le (norm_nonneg _)).trans
    (by simpa [mul_comm] using hscaled)

/-- A restricted series over `R` is zero if its values in the coordinates of a full family
of distinct embeddings of `F/ℚ_p` vanish on a positive-radius ball about zero in `F`.
The bounded `ℚ_p`-linear maps `φ j : R → L j` must jointly separate the points of `R`. -/
theorem eq_zero_of_restrictedEval₂_algHom_arg_eq_zero
    (σ : Fin k → F →ₐ[ℚ_[p]] K) (hσ : Function.Injective σ)
    (hk : Module.finrank ℚ_[p] F = k) {ε : ℝ} (hε : 0 < ε)
    {ι : Type*} {L : ι → Type*} [∀ j, NormedField (L j)] [∀ j, NormedAlgebra ℚ_[p] (L j)]
    (φ : ∀ j, R →L[ℚ_[p]] L j) (hφ : ∀ a, (∀ j, φ j a = 0) → a = 0)
    (f : IsRestricted.subring (R := R) r)
    (hbound : ∀ (y : F), ‖y‖ ≤ ε → ∀ i, ‖algebraMap K R (σ i y)‖ ≤ r i)
    (h : ∀ (y : F) (hy : ‖y‖ ≤ ε),
      restrictedEval₂ (RingHom.id R) (fun i ↦ algebraMap K R (σ i y))
        (fun _ ↦ le_rfl) (hbound y hy) f = 0) :
    f = 0 := by
  let C : ℝ := max 1 ‖(1 : R)‖
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨b, hb, hu₀, hA'⟩ :=
    exists_bounded_embeddingsMatrix σ hσ hk hε (le_max_left _ _) hbound
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  let : ∀ i, Fact (0 ≤ r i) := fun i ↦
    ⟨(norm_nonneg _).trans (hbound 0 (by simpa using hε.le) i)⟩
  let : Fact (0 < C) := ⟨hC⟩
  let A₀ : Matrix (Fin k) (Fin k) K :=
    ((Algebra.embeddingsMatrix ℚ_[p] K (b : Fin k → F)).submatrix id σ)ᵀ
  have hA₀ (i j : Fin k) : A₀ i j = σ i (b j) := by
    simp only [A₀, transpose_apply, submatrix_apply, Algebra.embeddingsMatrix_apply, id_eq]
  let A : Matrix (Fin k) (Fin k) R := (algebraMap K R).mapMatrix A₀
  have hA : ∀ i j, ‖A i j‖ * C ≤ r i := by simpa [A, hA₀] using hA'
  have hu : IsUnit A := (A₀.isUnit_iff_isUnit_det.mpr (by
    simpa only [A₀, det_transpose] using (isUnit_iff_isUnit_det _).mp hu₀)).map
      (algebraMap K R).mapMatrix
  let g := restrictedLinearSubst A hA f
  have hg : g = 0 := by
    apply Subtype.ext
    ext d
    have hgR := (isRestrictedFamily_coeff_iff _).mpr
      (isRestricted_of_le (IsRestricted.mem_subring.mp g.property)
        (fun _ ↦ zero_le_one) (fun _ ↦ le_max_left 1 ‖(1 : R)‖))
    suffices hzero : (fun d ↦ coeff d (g : MvPowerSeries (Fin k) R)) = 0 by
      simpa using congrFun hzero d
    refine hgR.eq_zero_of_familyEval_padicInt_eq_zero (K := K) φ hφ fun x ↦ ?_
    let z (j : Fin k) := algebraMap ℚ_[p] K (x j : ℚ_[p])
    have hzR (j : Fin k) : ‖algebraMap K R (z j)‖ ≤ C := by
      dsimp only [z]
      rw [← Algebra.ofId_apply (R := K) R, Algebra.algebraMap_eq_smul_one,
        (Algebra.ofId K R).map_smul_of_tower, map_one, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one (x j))).trans
        (le_max_right _ _)
    let y := ∑ j, (x j : ℚ_[p]) • b j
    have hy : ‖y‖ ≤ ε :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun j _ ↦ by
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one (x j))).trans (hb j)
    have harg : A.map (RingHom.id R) *ᵥ (fun j ↦ algebraMap K R (z j)) =
        fun i ↦ algebraMap K R (σ i y) := by
      funext i
      simp [A, hA₀, mulVec_apply_eq_sum, y, z, Algebra.smul_def, mul_comm]
    rw [← restrictedEval₂_algebraMap_arg_eq_familyEval g z hzR]
    dsimp only [g]
    rw [restrictedEval₂_restrictedLinearSubst A (RingHom.id R) hA]
    rw [restrictedEval₂_congr _ _ _ _ (hbound y hy) harg]
    exact h y hy
  exact restrictedLinearSubst_injective_of_isUnit A hA hu (by simpa [g] using hg)

/-- Two restricted series have equal formal coefficients if they agree in the coordinates of
all embeddings on a common positive-radius ball. The series may have different polyradii, and
no multiplicativity condition on either series is needed. The bounded maps `φ j` must jointly
separate the points of the coefficient algebra. -/
theorem coe_eq_of_restrictedEval₂_algHom_arg_eq
    (σ : Fin k → F →ₐ[ℚ_[p]] K) (hσ : Function.Injective σ)
    (hk : Module.finrank ℚ_[p] F = k) {ε : ℝ} (hε : 0 < ε)
    {ι : Type*} {L : ι → Type*} [∀ j, NormedField (L j)] [∀ j, NormedAlgebra ℚ_[p] (L j)]
    (φ : ∀ j, R →L[ℚ_[p]] L j) (hφ : ∀ a, (∀ j, φ j a = 0) → a = 0)
    {s : Fin k → ℝ} (f : IsRestricted.subring (R := R) r)
    (g : IsRestricted.subring (R := R) s)
    (hboundr : ∀ y : F, ‖y‖ ≤ ε → ∀ i, ‖algebraMap K R (σ i y)‖ ≤ r i)
    (hbounds : ∀ y : F, ‖y‖ ≤ ε → ∀ i, ‖algebraMap K R (σ i y)‖ ≤ s i)
    (h : ∀ (y : F) (hy : ‖y‖ ≤ ε),
      restrictedEval₂ (RingHom.id R) (fun i ↦ algebraMap K R (σ i y))
          (fun _ ↦ le_rfl) (hboundr y hy) f =
        restrictedEval₂ (RingHom.id R) (fun i ↦ algebraMap K R (σ i y))
          (fun _ ↦ le_rfl) (hbounds y hy) g) :
    (f : MvPowerSeries (Fin k) R) = g := by
  let c : Fin k → ℝ := fun i ↦ min (r i) (s i)
  have hc (i : Fin k) : 0 ≤ c i := le_min
    ((norm_nonneg _).trans (hboundr 0 (by simpa using hε.le) i))
    ((norm_nonneg _).trans (hbounds 0 (by simpa using hε.le) i))
  have hcr : c ≤ r := fun i ↦ min_le_left _ _
  have hcs : c ≤ s := fun i ↦ min_le_right _ _
  let f' := restrictedRadiusHom hc hcr f
  let g' := restrictedRadiusHom hc hcs g
  have hbound (y : F) (hy : ‖y‖ ≤ ε) (i : Fin k) :
      ‖algebraMap K R (σ i y)‖ ≤ c i := le_min (hboundr y hy i) (hbounds y hy i)
  have hfg : f' = g' := by
    apply sub_eq_zero.mp
    refine eq_zero_of_restrictedEval₂_algHom_arg_eq_zero
      σ hσ hk hε φ hφ (f' - g') hbound ?_
    intro y hy
    rw [map_sub, sub_eq_zero]
    simpa only [f', g', restrictedEval₂_restrictedRadiusHom] using h y hy
  have hcoeff := congrArg
    (fun w : IsRestricted.subring (R := R) c ↦ (w : MvPowerSeries (Fin k) R)) hfg
  simpa only [f', g', coe_restrictedRadiusHom] using hcoeff

end TauCeti.MvPowerSeries
