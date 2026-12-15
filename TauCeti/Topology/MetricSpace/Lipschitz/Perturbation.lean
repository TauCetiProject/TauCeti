/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Extending small perturbations to ambient homeomorphisms

A Lipschitz displacement on a subset of a finite-dimensional real normed space extends to an
ambient homeomorphism when its Lipschitz constant is sufficiently small. A prescribed set can be
fixed provided the displacement is bounded by its distance to that set. Consequently, a small
Lipschitz perturbation of an antilipschitz map with compact image is induced by an ambient
homeomorphism fixing the complement of any prescribed open neighbourhood of its image.

The construction extends the displacement by zero on the fixed set, then uses Mathlib's
`ApproximatesLinearOn.exists_homeomorph_extension`. The latter uses the finite-dimensional
Lipschitz extension theorem and the contraction mapping theorem. No smoothness of the
perturbation is required.
-/

public section

open Set Function Metric
open scoped NNReal

namespace LipschitzOnWith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A sufficiently small Lipschitz displacement on `s` extends to an ambient homeomorphism
fixing `t`, if its norm is bounded by the same constant times the distance to every point of
`t`. The sets may intersect; the distance bound forces the displacement to vanish there. -/
theorem exists_homeomorph_eqOn_add_eqOn {u : E → E} {s t : Set E} {c : ℝ≥0}
    (hu : LipschitzOnWith c u s) (hc : lipschitzExtensionConstant E * c < 1)
    (ht : ∀ x ∈ s, ∀ y ∈ t, ‖u x‖ ≤ c * dist x y) :
    ∃ Φ : E ≃ₜ E, EqOn Φ (fun x => x + u x) s ∧ EqOn Φ id t := by
  classical
  -- Prescribe zero displacement on the fixed set before applying the extension theorem.
  let v := s.piecewise u 0
  have hvs (x : E) (hx : x ∈ s) : v x = u x := piecewise_eq_of_mem s u 0 hx
  have hvt (x : E) (hx : x ∈ t) : v x = 0 := by
    by_cases hs : x ∈ s
    · rw [hvs x hs]
      exact norm_le_zero_iff.mp (by simpa using ht x hs x hx)
    · exact piecewise_eq_of_notMem s u 0 hs
  have hv : LipschitzOnWith c v (s ∪ t) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · simpa only [hvs x hx, hvs y hy] using hu.dist_le_mul x hx y hy
    · simpa only [hvs x hx, hvt y hy, dist_zero_right] using ht x hx y hy
    · simpa only [hvt x hx, hvs y hy, dist_zero_left, dist_comm x y] using ht y hy x hx
    · simp only [hvt x hx, hvt y hy, dist_self]; positivity
  have ha : ApproximatesLinearOn (fun x => x + v x)
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (s ∪ t) c := by
    apply LipschitzOnWith.approximatesLinearOn
    simpa only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply, Pi.sub_def,
      id_eq, add_sub_cancel_left] using hv
  obtain ⟨Φ, hΦ⟩ := ha.exists_homeomorph_extension (by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · exact Or.inr (by simpa using hc))
  exact ⟨Φ, fun x hx => (hΦ (Or.inl hx)).symm.trans (by simp only [hvs x hx]),
    fun x hx => (hΦ (Or.inr hx)).symm.trans (by simp [hvt x hx])⟩

end LipschitzOnWith

namespace AntilipschitzWith

variable {X E : Type*} [PseudoMetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every sufficiently small Lipschitz perturbation of an antilipschitz map with compact image
is induced by an ambient homeomorphism fixing the complement of a prescribed open
neighbourhood of its image. Both the size and the Lipschitz constant of the displacement are
measured on the original domain. -/
theorem exists_pos_forall_exists_homeomorph_comp_eq {f : X → E} {C : ℝ≥0}
    (hf : AntilipschitzWith C f) (hcompact : IsCompact (range f)) {U : Set E}
    (hU : IsOpen U) (hfU : range f ⊆ U) :
    ∃ δ > (0 : ℝ), ∀ g : X → E,
      (∀ x y, ‖(g x - f x) - (g y - f y)‖ ≤ δ * dist x y) →
      (∀ x, ‖g x - f x‖ ≤ δ) →
      ∃ Φ : E ≃ₜ E, (∀ x, Φ (f x) = g x) ∧ EqOn Φ id Uᶜ := by
  classical
  obtain ⟨r, hr, hrU⟩ := hcompact.exists_thickening_subset_open hU hfU
  -- Reserve room both for the extension constant and for the distance to the fixed set.
  obtain ⟨c, hc, hcext⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ≥0) < 1)
    (lipschitzExtensionConstant E)
  let δ : ℝ := min (c / (C + 1 : ℝ)) (c * r)
  have hδ : 0 < δ := lt_min (div_pos hc (by positivity)) (mul_pos hc hr)
  have hδC : δ * C ≤ c := by
    have h : δ * (C + 1) ≤ c :=
      (le_div_iff₀ (by positivity)).mp (min_le_left (c / (C + 1 : ℝ)) (c * r))
    nlinarith
  refine ⟨δ, hδ, fun g hlip hsize => ?_⟩
  let u : E → E := extend f (fun x => g x - f x) 0
  have hfactor : (fun x => g x - f x).FactorsThrough f := by
    intro x y hxy
    have hd : dist x y = 0 := le_antisymm (by simpa [hxy] using hf.le_mul_dist x y) dist_nonneg
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [hd] using hlip x y))
  have hu (x : X) : u (f x) = g x - f x := hfactor.extend_apply _ x
  have hulip : LipschitzOnWith c u (range f) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hu, hu, dist_eq_norm]
    exact (hlip x y).trans ((mul_le_mul_of_nonneg_left (hf.le_mul_dist x y) hδ.le).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hδC (dist_nonneg (x := f x))))
  obtain ⟨Φ, hΦ, hfix⟩ := hulip.exists_homeomorph_eqOn_add_eqOn hcext (t := Uᶜ) (by
    rintro _ ⟨x, rfl⟩ y hy
    have hdist : r ≤ dist (f x) y := by
      by_contra! hdist
      exact hy (hrU (mem_thickening_iff.mpr ⟨f x, mem_range_self x, by rwa [dist_comm]⟩))
    rw [hu]
    exact (hsize x).trans ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left hdist c.coe_nonneg)))
  exact ⟨Φ, fun x => (hΦ (mem_range_self x)).trans (by simp only [hu, add_sub_cancel]), hfix⟩

end AntilipschitzWith
