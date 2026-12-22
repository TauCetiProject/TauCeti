/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.UniformSpace.Dini
public import TauCeti.Topology.MetricSpace.Length

/-!
# Busemann functions of geodesic rays

For an isometric ray, the distance approximants `t - dist (γ t) x` converge monotonically to
a 1-Lipschitz function, uniformly on compact sets. In a proper geodesic space, the function
increases by exactly the radius at some point of each sphere. The sum for the two orientations
of an isometric line is nonpositive and vanishes on the line.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 2.3 and Lemma 2.14.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Filter Set
open scoped Topology

namespace TauCeti

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The positive-sign distance approximant for the ray `γ`. -/
def busemannApprox (γ : Ici (0 : ℝ) → X) (t : Ici (0 : ℝ)) (x : X) : ℝ :=
  (t : ℝ) - dist (γ t) x

/-- The ray-time formula for the Busemann approximant. -/
@[simp] theorem busemannApprox_apply (γ : Ici (0 : ℝ) → X) (t : Ici (0 : ℝ)) (x : X) :
    busemannApprox γ t x = (t : ℝ) - dist (γ t) x :=
  (rfl)

/-- The Busemann function with positive sign along the ray. For an isometric ray this
supremum is finite and equals the limit of the distance approximants. -/
def busemann (γ : Ici (0 : ℝ) → X) (x : X) : ℝ :=
  ⨆ t, busemannApprox γ t x

/-- The Busemann function is the supremum of its distance approximants. -/
theorem busemann_def (γ : Ici (0 : ℝ) → X) (x : X) :
    busemann γ x = ⨆ t, busemannApprox γ t x :=
  (rfl)

variable {γ : Ici (0 : ℝ) → X}

private theorem dist_ray (hγ : Isometry γ) {s t : Ici (0 : ℝ)} (h : s ≤ t) :
    dist (γ t) (γ s) = (t : ℝ) - (s : ℝ) := by
  rw [hγ.dist_eq, Subtype.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mp h))]

private theorem dist_ray_zero (hγ : Isometry γ) (t : Ici (0 : ℝ)) :
    dist (γ t) (γ ⟨0, le_rfl⟩) = (t : ℝ) := by
  simpa only [sub_zero] using
    dist_ray hγ (s := ⟨0, le_rfl⟩) (t := t) (Subtype.coe_le_coe.mpr t.property)

/-- Each distance approximant is 1-Lipschitz in its spatial argument. -/
theorem lipschitzWith_busemannApprox (γ : Ici (0 : ℝ) → X) (t : Ici (0 : ℝ)) :
    LipschitzWith 1 (busemannApprox γ t) := by
  apply LipschitzWith.mk_one
  intro x y
  simp only [Real.dist_eq, busemannApprox_apply, sub_sub_sub_cancel_left, dist_comm (γ t)]
  simpa only [dist_comm y x] using abs_dist_sub_le y x (γ t)

/-- Along an isometric ray, the distance approximants are increasing in the ray time. -/
theorem monotone_busemannApprox (hγ : Isometry γ) (x : X) :
    Monotone (fun t ↦ busemannApprox γ t x) := by
  intro s t hst
  have htri := dist_triangle (γ t) (γ s) x
  rw [dist_ray hγ hst] at htri
  simp only [busemannApprox_apply]
  linarith

/-- Each approximant is bounded above by the distance to the origin of the ray. -/
theorem busemannApprox_le_dist (hγ : Isometry γ) (t : Ici (0 : ℝ)) (x : X) :
    busemannApprox γ t x ≤ dist (γ ⟨0, le_rfl⟩) x := by
  have htri := dist_triangle (γ t) x (γ ⟨0, le_rfl⟩)
  rw [dist_ray_zero hγ, dist_comm x] at htri
  rw [busemannApprox_apply]
  linarith

/-- The range of the Busemann approximants at a fixed point is bounded above. -/
theorem bddAbove_range_busemannApprox (hγ : Isometry γ) (x : X) :
    BddAbove (range (fun t ↦ busemannApprox γ t x)) := by
  refine ⟨dist (γ ⟨0, le_rfl⟩) x, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact busemannApprox_le_dist hγ t x

/-- Each distance approximant is a lower bound on the Busemann function. -/
theorem busemannApprox_le_busemann (hγ : Isometry γ) (t : Ici (0 : ℝ)) (x : X) :
    busemannApprox γ t x ≤ busemann γ x := by
  rw [busemann_def]
  exact le_ciSup (bddAbove_range_busemannApprox hγ x) t

/-- The distance approximants converge pointwise to the Busemann function. -/
theorem tendsto_busemannApprox (hγ : Isometry γ) (x : X) :
    Tendsto (fun t ↦ busemannApprox γ t x) atTop (𝓝 (busemann γ x)) := by
  rw [busemann_def]
  exact tendsto_atTop_ciSup (monotone_busemannApprox hγ x) (bddAbove_range_busemannApprox hγ x)

/-- The Busemann function of an isometric ray is 1-Lipschitz. -/
theorem lipschitzWith_busemann (hγ : Isometry γ) : LipschitzWith 1 (busemann γ) := by
  apply LipschitzWith.mk_one
  intro x y
  exact le_of_tendsto ((tendsto_busemannApprox hγ x).dist (tendsto_busemannApprox hγ y))
    (Eventually.of_forall fun t ↦ (lipschitzWith_busemannApprox γ t).dist_le_mul x y |>.trans_eq
      (by simp))

/-- The increase of a ray's Busemann function between two points is at most their distance. -/
theorem busemann_le_busemann_add_dist (hγ : Isometry γ) (x y : X) :
    busemann γ x ≤ busemann γ y + dist x y := by
  simpa only [NNReal.coe_one, one_mul] using (lipschitzWith_busemann hγ).le_add_mul x y

/-- Distance approximants converge uniformly on any compact set. -/
theorem tendstoUniformlyOn_busemannApprox (hγ : Isometry γ) {K : Set X}
    (hK : IsCompact K) :
    TendstoUniformlyOn (busemannApprox γ) (busemann γ) atTop K :=
  Monotone.tendstoUniformlyOn_of_forall_tendsto hK
    (fun t ↦ (lipschitzWith_busemannApprox γ t).continuous.continuousOn)
    (fun x _ ↦ monotone_busemannApprox hγ x)
    (lipschitzWith_busemann hγ).continuous.continuousOn (fun x _ ↦ tendsto_busemannApprox hγ x)

/-- The Busemann function recovers the time parameter on the ray. -/
@[simp] theorem busemann_apply_ray (hγ : Isometry γ) (s : Ici (0 : ℝ)) :
    busemann γ (γ s) = (s : ℝ) := by
  apply tendsto_nhds_unique (tendsto_busemannApprox hγ (γ s))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [busemannApprox_apply, dist_ray hγ ht, sub_sub_cancel]

/-- Busemann functions commute with postcomposition of the ray by an isometry, on the
image of that isometry. -/
@[simp] theorem busemann_comp_isometry (γ : Ici (0 : ℝ) → X) {f : X → Y} (hf : Isometry f)
    (x : X) : busemann (f ∘ γ) (f x) = busemann γ x := by
  simp only [busemann_def, busemannApprox_apply, Function.comp_apply, hf.dist_eq]

variable {ℓ : ℝ → X}

/-- The two Busemann functions of an isometric line have nonpositive sum. -/
theorem busemann_add_reverse_le_zero (hℓ : Isometry ℓ) (x : X) :
    busemann (fun t : Ici (0 : ℝ) ↦ ℓ t) x +
      busemann (fun t : Ici (0 : ℝ) ↦ ℓ (-t)) x ≤ 0 := by
  have hforward : Isometry (fun t : Ici (0 : ℝ) ↦ ℓ t) := hℓ.comp isometry_subtypeVal
  have hbackward : Isometry (fun t : Ici (0 : ℝ) ↦ ℓ (-t)) :=
    (hℓ.comp (LinearIsometryEquiv.neg ℝ).isometry).comp isometry_subtypeVal
  apply le_of_tendsto ((tendsto_busemannApprox hforward x).add (tendsto_busemannApprox hbackward x))
  exact Eventually.of_forall fun t ↦ by
    have h := dist_triangle (ℓ (t : ℝ)) x (ℓ (-(t : ℝ)))
    rw [hℓ.dist_eq, Real.dist_eq, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg t.property t.property), dist_comm x] at h
    simp only [busemannApprox_apply]
    linarith

/-- The forward Busemann function of an isometric line recovers the parameter on the
whole line. -/
@[simp] theorem busemann_apply_line (hℓ : Isometry ℓ) (s : ℝ) :
    busemann (fun t : Ici (0 : ℝ) ↦ ℓ t) (ℓ s) = s := by
  have hforward : Isometry (fun t : Ici (0 : ℝ) ↦ ℓ t) := hℓ.comp isometry_subtypeVal
  apply tendsto_nhds_unique (tendsto_busemannApprox hforward _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (⟨max s 0, le_max_right _ _⟩ : Ici (0 : ℝ))] with t ht
  have ht' : s ≤ (t : ℝ) := (le_max_left s 0).trans (Subtype.coe_le_coe.mp ht)
  rw [busemannApprox_apply, hℓ.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'),
    sub_sub_cancel]

/-- The reverse Busemann function of an isometric line recovers the negated parameter. -/
@[simp] theorem busemann_apply_reverse_line (hℓ : Isometry ℓ) (s : ℝ) :
    busemann (fun t : Ici (0 : ℝ) ↦ ℓ (-t)) (ℓ s) = -s := by
  have hrev : Isometry (fun t : ℝ ↦ ℓ (-t)) := hℓ.comp (LinearIsometryEquiv.neg ℝ).isometry
  simpa only [neg_neg] using busemann_apply_line hrev (-s)

/-- The sum of the Busemann functions for opposite orientations vanishes on the line. -/
theorem busemann_add_reverse_apply_line (hℓ : Isometry ℓ) (s : ℝ) :
    busemann (fun t : Ici (0 : ℝ) ↦ ℓ t) (ℓ s) +
      busemann (fun t : Ici (0 : ℝ) ↦ ℓ (-t)) (ℓ s) = 0 := by
  simp only [busemann_apply_line hℓ, busemann_apply_reverse_line hℓ, add_neg_cancel]

section Calibration

variable [IsGeodesicSpace X]

/-- On each positive-radius sphere there is a point whose increase in Busemann function is
within any given positive error of the radius. -/
theorem exists_dist_eq_and_lt_busemann (hγ : Isometry γ) (x : X) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ y : X, dist x y = r ∧ busemann γ x + r - ε < busemann γ y := by
  have hnear := (tendsto_order.1 (tendsto_busemannApprox hγ x)).1
    (busemann γ x - ε) (sub_lt_self _ hε)
  let T : Ici (0 : ℝ) := ⟨r + dist (γ ⟨0, le_rfl⟩) x, add_nonneg hr.le dist_nonneg⟩
  obtain ⟨t, htx, ht⟩ := (hnear.and (eventually_ge_atTop T)).exists
  have hbound := busemannApprox_le_dist hγ t x
  rw [busemannApprox_apply] at hbound
  have ht' : r + dist (γ ⟨0, le_rfl⟩) x ≤ (t : ℝ) := Subtype.coe_le_coe.mp ht
  have hd : r ≤ dist x (γ t) := by
    rw [dist_comm]
    linarith
  obtain ⟨y, hxy, hyt⟩ := IsGeodesicSpace.exists_dist_eq_dist_sub hr.le hd
  have hy := busemannApprox_le_busemann hγ t y
  simp only [busemannApprox_apply] at htx hy
  rw [dist_comm (γ t) y, hyt, dist_comm x (γ t)] at hy
  exact ⟨y, hxy, by linarith⟩

/-- The Busemann function of an isometric ray attains its full Lipschitz increment on
every sphere in a proper geodesic space. -/
theorem exists_dist_eq_and_busemann_eq_add [ProperSpace X] (hγ : Isometry γ) (x : X) {r : ℝ}
    (hr : 0 < r) : ∃ y : X, dist x y = r ∧ busemann γ y = busemann γ x + r := by
  have hlip := lipschitzWith_busemann hγ
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x, Metric.mem_closedBall_self hr.le⟩ hlip.continuous.continuousOn
  have hupper : busemann γ y - busemann γ x ≤ dist x y := by
    have h := hlip.dist_le_mul y x
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm y x] at h
    exact (le_abs_self _).trans h
  have hlower : busemann γ x + r ≤ busemann γ y := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨z, hzx, hzlower⟩ := exists_dist_eq_and_lt_busemann hγ x hr hε
    have hz : z ∈ Metric.closedBall x r := Metric.mem_closedBall.mpr (by rw [dist_comm, hzx])
    have hzmax : busemann γ z ≤ busemann γ y := hmax hz
    linarith
  have hy' := Metric.mem_closedBall.mp hy
  rw [dist_comm y x] at hy'
  exact ⟨y, by linarith, by linarith⟩

end Calibration

end TauCeti
