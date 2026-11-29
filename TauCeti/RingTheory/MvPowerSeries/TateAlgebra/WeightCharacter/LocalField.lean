/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.WeightCharacter.Basic

import Mathlib.Algebra.Order.Field.Pi
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval.Embeddings

/-!
# Uniqueness of local analytic weights

Over a finite extension of `ℚ_p`, the character on the units determines its restricted
expansion of `x ↦ n(1 + a * x)` on any sufficiently small ball, for `a` in the closed
unit ball, in the coordinates of the full family of embeddings, when bounded `ℚ_p`-linear maps
into normed fields jointly separate the points of the coefficient algebra. At fixed polyradii this
also determines the associated automorphy factor and slash action.
-/

public section

namespace TauCeti.MvPowerSeries.AnalyticWeight

open _root_.MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {F K R : Type*}
  [NormedField F] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
  [NormedField K]
  [NormedCommRing R] [NormedAlgebra K R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedSpace ℚ_[p] R]
  {k : ℕ} {r s : Fin k → ℝ}

private theorem exists_common_radius [∀ i, Fact (0 < r i)] [∀ i, Fact (0 < s i)] :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (∀ i, ε ≤ r i) ∧ (∀ i, ε ≤ s i) := by
  obtain ⟨δ, hδ, hδrs⟩ := Pi.exists_forall_pos_add_lt
    (x := fun _ ↦ (0 : ℝ)) (y := fun i ↦ min (r i) (s i))
    (fun i ↦ lt_min (Fact.out : 0 < r i) (Fact.out : 0 < s i))
  simp only [zero_add, lt_min_iff] at hδrs
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_, ?_⟩
  · exact fun i ↦ (min_le_left _ _).trans (hδrs i).1.le
  · exact fun i ↦ (min_le_left _ _).trans (hδrs i).2.le

section Scaled

variable [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K R]

/-- The expansion of `x ↦ n(1 + a * x)` on a common closed ball of radius `0 < δ < 1` is
unique in the embedding coordinates, even at different polyradii. The scale `a` may be any
element of the closed unit ball, including `1` or a positive power of a uniformizer. The radius
bounds and evaluation equations are needed only on this small ball. -/
theorem coe_eq_of_restrictedEval₂_eq_char
    (σ : Fin k → F →ₐ[ℚ_[p]] K) (hσ : Function.Injective σ)
    (hk : Module.finrank ℚ_[p] F = k)
    {ι : Type*} {L : ι → Type*} [∀ j, NormedField (L j)] [∀ j, NormedAlgebra ℚ_[p] (L j)]
    (φ : ∀ j, R →L[ℚ_[p]] L j) (hφ : ∀ b, (∀ j, φ j b = 0) → b = 0) :
    letI : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
    ∀ (n : (Subring.unitClosedBall F)ˣ →* R)
      (a : Subring.unitClosedBall F) (δ : ℝ) (_hδ : 0 < δ) (_hδ1 : δ < 1)
      (f : IsRestricted.subring (R := R) r) (g : IsRestricted.subring (R := R) s)
      (hboundr : ∀ x : Subring.unitClosedBall F, ‖(x : F)‖ ≤ δ →
        ∀ i, ‖algebraMap K R (σ i (x : F))‖ ≤ r i)
      (hbounds : ∀ x : Subring.unitClosedBall F, ‖(x : F)‖ ≤ δ →
        ∀ i, ‖algebraMap K R (σ i (x : F))‖ ≤ s i),
      (∀ (x : Subring.unitClosedBall F) (hx : ‖(x : F)‖ ≤ δ)
          (u : (Subring.unitClosedBall F)ˣ),
        (u : Subring.unitClosedBall F) = 1 + a * x →
        restrictedEval₂ (RingHom.id R) (fun i ↦ algebraMap K R (σ i (x : F)))
          (fun _ ↦ le_rfl) (hboundr x hx) f = n u) →
      (∀ (x : Subring.unitClosedBall F) (hx : ‖(x : F)‖ ≤ δ)
          (u : (Subring.unitClosedBall F)ˣ),
        (u : Subring.unitClosedBall F) = 1 + a * x →
        restrictedEval₂ (RingHom.id R) (fun i ↦ algebraMap K R (σ i (x : F)))
          (fun _ ↦ le_rfl) (hbounds x hx) g = n u) →
      (f : MvPowerSeries (Fin k) R) = g := by
  intro n a δ hδ hδ1 f g hboundr hbounds hf hg
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  let : CompleteSpace F := FiniteDimensional.completeSpace ℚ_[p] F
  let x (y : F) (hy : ‖y‖ ≤ δ) : Subring.unitClosedBall F :=
    ⟨y, Subring.mem_unitClosedBall.mpr (hy.trans hδ1.le)⟩
  refine coe_eq_of_restrictedEval₂_algHom_arg_eq σ hσ hk hδ φ hφ f g
    (fun y hy ↦ hboundr (x y hy) hy) (fun y hy ↦ hbounds (x y hy) hy) ?_
  intro y hy
  have hu : IsUnit (1 + a * x y hy) := by
    apply isUnit_unitClosedBall_of_norm_sub_one_lt
    simpa only [Subring.coe_add, Subring.coe_one, Subring.coe_mul, add_sub_cancel_left,
      norm_mul] using ((mul_le_of_le_one_left (norm_nonneg y)
        (Subring.mem_unitClosedBall.mp a.property)).trans hy).trans_lt hδ1
  obtain ⟨u, hu⟩ := hu
  exact (hf (x y hy) hy u hu).trans (hg (x y hy) hy u hu).symm

end Scaled

section Bundled

variable [NormedAlgebra ℚ_[p] K] [IsScalarTower ℚ_[p] K R]

/-- Expansions of the same local unit character have the same formal coefficients, even when
the polyradii at which the two series are restricted differ. The coordinates come from the full
family of embeddings. The bounded `ℚ_p`-linear maps `φ j : R → L j` must jointly separate the
points of `R`. -/
theorem coe_expansion_eq_of_char_eq [∀ i, Fact (0 < r i)] [∀ i, Fact (0 < s i)]
    (σ : Fin k → F →ₐ[ℚ_[p]] K) (hσ : Function.Injective σ) (hk : Module.finrank ℚ_[p] F = k)
    {ι : Type*} {L : ι → Type*} [∀ j, NormedField (L j)] [∀ j, NormedAlgebra ℚ_[p] (L j)]
    (φ : ∀ j, R →L[ℚ_[p]] L j) (hφ : ∀ a, (∀ j, φ j a = 0) → a = 0) :
    letI : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
    ∀ {κ : AnalyticWeight R (fun i ↦
        (algebraMap K R).comp ((σ i).toRingHom.comp (Subring.unitClosedBall F).subtype)) r}
      {κ' : AnalyticWeight R (fun i ↦
        (algebraMap K R).comp ((σ i).toRingHom.comp (Subring.unitClosedBall F).subtype)) s},
      κ.char = κ'.char → (κ.expansion : MvPowerSeries (Fin k) R) = κ'.expansion := by
  intro κ κ' hchar
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  obtain ⟨ε, hε, hε1, hεr, hεs⟩ := exists_common_radius (r := r) (s := s)
  let C : ℝ := max 1 ‖(1 : R)‖
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := ε / C
  have hδ : 0 < δ := div_pos hε hC
  have hδε : δ ≤ ε := div_le_self hε.le (le_max_left _ _)
  have hbound (y : F) (hy : ‖y‖ ≤ δ) (i : Fin k) : ‖algebraMap K R (σ i y)‖ ≤ ε := by
    rw [norm_algebraMap, (σ i).isometry.norm_map_of_map_zero (map_zero (σ i))]
    exact (mul_le_mul hy (le_max_right _ _) (norm_nonneg _) hδ.le).trans_eq
      (div_mul_cancel₀ ε hC.ne')
  have hboundr (x : Subring.unitClosedBall F) (hx : ‖(x : F)‖ ≤ δ) (i : Fin k) :=
    (hbound x hx i).trans (hεr i)
  have hbounds (x : Subring.unitClosedBall F) (hx : ‖(x : F)‖ ≤ δ) (i : Fin k) :=
    (hbound x hx i).trans (hεs i)
  have heval {t : Fin k → ℝ}
      (ht : ∀ x : Subring.unitClosedBall F, ‖(x : F)‖ ≤ δ →
        ∀ i, ‖algebraMap K R (σ i (x : F))‖ ≤ t i)
      (w : AnalyticWeight R (fun i ↦
        (algebraMap K R).comp ((σ i).toRingHom.comp (Subring.unitClosedBall F).subtype)) t)
      (x : Subring.unitClosedBall F) (hx : ‖(x : F)‖ ≤ δ)
      (u : (Subring.unitClosedBall F)ˣ) (hu : (u : Subring.unitClosedBall F) = 1 + 1 * x) :
      restrictedEval₂ (RingHom.id R) (fun i ↦ algebraMap K R (σ i (x : F)))
        (fun _ ↦ le_rfl) (ht x hx) w.expansion = w.char u := by
    have hcoord (i : Fin k) :
        ((algebraMap K R).comp
          ((σ i).toRingHom.comp (Subring.unitClosedBall F).subtype)) x =
        algebraMap K R (σ i (x : F)) := by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Subring.subtype_apply]
    have hz (i : Fin k) :
        ‖((algebraMap K R).comp
          ((σ i).toRingHom.comp (Subring.unitClosedBall F).subtype)) x‖ ≤ t i := by
      rw [hcoord]
      exact ht x hx i
    rw [← RingHom.restrictedEval₂_congr _ _ _ hz (ht x hx) (funext hcoord)]
    exact (w.char_eq_restrictedEval₂ u x hz (by simpa using hu)).symm
  refine coe_eq_of_restrictedEval₂_eq_char σ hσ hk φ hφ κ.char 1 δ hδ
    (hδε.trans_lt hε1) κ.expansion κ'.expansion hboundr hbounds (heval hboundr κ) ?_
  intro x hx u hu
  exact (heval hbounds κ' x hx u hu).trans (DFunLike.congr_fun hchar u).symm

/-- At fixed polyradii the local unit character determines the analytic weight, hence its
automorphy factor and slash action. -/
theorem eq_of_char_eq [∀ i, Fact (0 < r i)] (σ : Fin k → F →ₐ[ℚ_[p]] K)
    (hσ : Function.Injective σ) (hk : Module.finrank ℚ_[p] F = k)
    {ι : Type*} {L : ι → Type*} [∀ j, NormedField (L j)] [∀ j, NormedAlgebra ℚ_[p] (L j)]
    (φ : ∀ j, R →L[ℚ_[p]] L j) (hφ : ∀ a, (∀ j, φ j a = 0) → a = 0) :
    letI : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
    ∀ {κ κ' : AnalyticWeight R (fun i ↦
        (algebraMap K R).comp ((σ i).toRingHom.comp (Subring.unitClosedBall F).subtype)) r},
      κ.char = κ'.char → κ = κ' := by
  intro κ κ' hchar
  exact AnalyticWeight.ext hchar (Subtype.ext (coe_expansion_eq_of_char_eq σ hσ hk φ hφ hchar))

end Bundled

end TauCeti.MvPowerSeries.AnalyticWeight
