/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Uniform local properties and norm bounds over compact parameter sets

This file records a uniform local boundedness consequence of continuity over a compact family.
Such bounds provide constant dominating functions for compact-parameter integration.
It also gives a norm-ball version of the tube lemma for properties near a compact fiber.

## Main declarations

* `IsCompact.exists_pos_forall_norm_lt`: a property holding near each point of `{0} × K`
  holds on a uniform norm-ball times `K`.
* `IsCompact.exists_pos_forall_le_of_eventually`: a property of fibre vectors holding up to a
  positive length near each point of a compact set holds up to one positive length on all of it.
* `IsCompact.exists_eventually_norm_le`: a function continuous at every point of a compact fiber
  is uniformly bounded on nearby fibers, which remain in any open set containing the original
  fiber.
* `IsCompact.exists_pos_forall_norm_sub_le`: a function continuous at the points of the graph of a
  map over a compact set is uniformly continuous there, in the fibre direction.
* `ContinuousOn.exists_forall_norm_le_of_isCompact`: a family of functions, jointly continuous on
  `K × L` for compact `K` and `L`, and vanishing outside `L` for the parameters in `K`, is uniformly
  bounded over `K`.
* `IsCompact.exists_forall_norm_le_of_eventually_eq_zero`: a function continuous on `K × X`, with
  `K` compact, vanishing outside `K × L` for a compact `L ⊆ X`, is bounded on `K × X`.
* `IsCompact.exists_forall_norm_le_of_forall_exists_eq`: a function continuous on a compact set
  `K` and taking each of its values at a point of `K` is bounded.
* `IsCompact.exists_forall_le_and_one_le_mul_of_continuousOn`: a real function continuous and
  positive on a compact set `K` satisfies `w ≤ Λ` and `1 ≤ Λ w` on `K`, for some `Λ ≥ 0`.
* `IsCompact.continuousAt_of_abs_sub_le_mul`: a real function whose increments at `σ₀` are
  controlled by the supremum over a compact set `K` of a continuous nonnegative function vanishing
  at `σ₀` is continuous at `σ₀`.
* `IsCompact.exists_norm_sum_smul_le`: on a compact set, a finite combination with continuous
  coefficients is bounded by a constant times a common bound of the vectors.
* `TauCeti.exists_nonneg_forall_notMem_norm_lt`: in a compact space covered by open sets `U` and
  `V`, the coordinates of the points of `U` outside `V` are bounded.
* `TauCeti.exists_pos_forall_norm_le_and_exists_norm_eq`: a continuous injective map from a compact
  space with two distinct points into a normed group attains a positive maximal norm.
* `TauCeti.exists_isCompact_subset_mapsTo_affine`: small affine variations of a compact interval
  path fit in one compact subset of its open spatial domain.
* `TauCeti.eventually_principal_closedBall_prod_cocompact_iff`: a statement holds eventually
  along `𝓟 (closedBall 0 s) ×ˢ cocompact E` exactly when it holds on a region `‖p‖ ≤ s`,
  `‖z‖ ≥ R`.
* `TauCeti.isBigO_principal_closedBall_prod_cocompact_of_forall_eq_of_forall_norm_le`: bounds on a
  region `‖p‖ < r₂`, `‖z‖ > R₁` give `O(ρ)` along `𝓟 (closedBall 0 s) ×ˢ cocompact E` for `s < r₂`.
* `TauCeti.not_exists_isCompact_forall_mapsTo_of_tendsto_norm_atTop`: a family whose values at
  one point of `S` have norms tending to infinity has images of `S` in no fixed compact set.
* `TauCeti.tendsto_comap_fst_cocompact_of_eq_zero`: a map on `ℝ × X` vanishing for `|s| > R`
  tends to zero as `|s| → ∞`, uniformly in the second coordinate.
* `TauCeti.tendsto_abs_cocompact_atTop`: `|x|` tends to infinity along `cocompact ℝ`.
-/

public section

open Filter Set
open scoped NNReal Topology

variable {X P H : Type*} [TopologicalSpace X] [TopologicalSpace P] [SeminormedAddGroup H]

/-- A property holding near every point of `{0} × K`, with `K` compact, holds uniformly on
the product of a sufficiently small norm-ball about zero with `K`. -/
theorem IsCompact.exists_pos_forall_norm_lt {K : Set P} (hK : IsCompact K)
    {Q : H → P → Prop} (hQ : ∀ y ∈ K, ∀ᶠ z in 𝓝 ((0 : H), y), Q z.1 z.2) :
    ∃ r > 0, ∀ ⦃x : H⦄, ‖x‖ < r → ∀ y ∈ K, Q x y := by
  simpa using Metric.eventually_nhds_iff.1 (hK.eventually_forall_of_forall_eventually hQ)

/-- Let `ℓ` measure the lengths of fibre vectors, for instance by norms or seminorms. A property of
fibre vectors that holds up to a positive length locally on the base holds up to one positive length
over a compact set. -/
theorem IsCompact.exists_pos_forall_le_of_eventually {W : P → Type*} {ℓ : ∀ b, W b → ℝ}
    {K : Set P} (hK : IsCompact K) {Q : ∀ b, W b → Prop}
    (h : ∀ b ∈ K, ∃ r > 0, ∀ᶠ y in 𝓝 b, ∀ v : W y, ℓ y v ≤ r → Q y v) :
    ∃ r > 0, ∀ b ∈ K, ∀ v : W b, ℓ b v ≤ r → Q b v := by
  obtain ⟨⟨r, hr⟩, hK'⟩ := hK.exists_forall_of_forall_exists_eventually (α := Ioi (0 : ℝ))
    (r := (· ≥ ·)) (p := fun r y ↦ ∀ v : W y, ℓ y v ≤ (r : ℝ) → Q y v)
    (fun _ _ hab _ hy v hv ↦ hy v (hv.trans hab)) fun b hb ↦ by
      obtain ⟨r, hr, hev⟩ := h b hb
      exact ⟨⟨r, hr⟩, nhdsWithin_le_nhds hev⟩
  exact ⟨r, hr, hK'⟩

/-- A function continuous at every point of `{x₀} × K`, with `K` compact, is uniformly bounded
on `{x} × K` for `x` near `x₀`. These nearby fibers also lie in any open set `W` containing
the original fiber. -/
theorem IsCompact.exists_eventually_norm_le {K : Set P} (hK : IsCompact K)
    {W : Set (X × P)} {F : X × P → H} {x₀ : X} (hW : IsOpen W)
    (hF : ∀ y ∈ K, ContinuousAt F (x₀, y)) (hx₀ : ∀ y ∈ K, (x₀, y) ∈ W) :
    ∃ C, ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, (x, y) ∈ W ∧ ‖F (x, y)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn fun y hy ↦
    ((hF y hy).comp (Continuous.prodMk_right x₀).continuousAt).continuousWithinAt
  refine ⟨C + 1, hK.eventually_forall_of_forall_eventually fun y hy ↦ ?_⟩
  filter_upwards [hW.eventually_mem (hx₀ y hy),
    (hF y hy).norm.eventually_lt_const ((hC y hy).trans_lt (lt_add_one C))] with z hzW hz
  exact ⟨hzW, hz.le⟩

/-- **Uniform continuity at a compact graph.** Let `x : P → E` be continuous on a compact set `K`,
and let `Φ : P × E → G` be continuous at the points `(p, x p)`, `p ∈ K`. For every `ε > 0` there is
`δ > 0` such that `‖Φ (p, y) - Φ (p, x p)‖ ≤ ε` for every `p ∈ K` and every `y` with
`‖y - x p‖ ≤ δ`. -/
theorem IsCompact.exists_pos_forall_norm_sub_le {M E G : Type*} [PseudoMetricSpace M]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup G] {K : Set M} (hK : IsCompact K)
    {x : M → E} (hx : ContinuousOn x K) {Φ : M × E → G}
    (hΦ : ∀ p ∈ K, ContinuousAt Φ (p, x p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ K, ∀ y : E, ‖y - x p‖ ≤ δ → ‖Φ (p, y) - Φ (p, x p)‖ ≤ ε := by
  -- `Φ` is uniformly continuous at the compact graph `{(p, x p) | p ∈ K}`.
  obtain ⟨δ, hδ, h⟩ := hK.exists_pos_forall_dist_lt hx hΦ hε
  refine ⟨δ / 2, by positivity, fun p hp y hy ↦ ?_⟩
  rw [← dist_eq_norm]
  exact (h p hp y (by rw [dist_eq_norm]; linarith)).le

/-- A family of functions `g t`, jointly continuous on `K × L` for compact sets `K` of parameters
and `L` of points, such that `g t` vanishes outside `L` for every `t ∈ K`, is uniformly bounded over
`K`. -/
theorem ContinuousOn.exists_forall_norm_le_of_isCompact {K : Set P} {L : Set X} {g : P → X → H}
    (hg : ContinuousOn (Function.uncurry g) (K ×ˢ L)) (hK : IsCompact K) (hL : IsCompact L)
    (h0 : ∀ t ∈ K, ∀ x ∉ L, g t x = 0) : ∃ C : ℝ≥0, ∀ t ∈ K, ∀ x, ‖g t x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.prod hL).exists_bound_of_continuousOn hg
  refine ⟨C.toNNReal, fun t ht x ↦ ?_⟩
  by_cases hx : x ∈ L
  · exact (hC (t, x) ⟨ht, hx⟩).trans (Real.le_coe_toNNReal C)
  · rw [h0 t ht x hx, norm_zero]
    exact NNReal.coe_nonneg _

/-- A function `Y` continuous on `K × X`, with `K` compact, and vanishing at `(t, x)` for `x`
outside a compact subset of `X`, is bounded on `K × X`. -/
theorem IsCompact.exists_forall_norm_le_of_eventually_eq_zero {K : Set P} (hK : IsCompact K)
    {Y : P × X → H} (hY : ContinuousOn Y (K ×ˢ univ))
    (hYc : ∀ᶠ p in comap Prod.snd (cocompact X), Y p = 0) :
    ∃ C, ∀ t ∈ K, ∀ x, ‖Y (t, x)‖ ≤ C := by
  obtain ⟨s, hs, hsY⟩ := mem_comap.1 hYc
  obtain ⟨L, hL, hLs⟩ := mem_cocompact.1 hs
  obtain ⟨C, hC⟩ := ContinuousOn.exists_forall_norm_le_of_isCompact (g := Function.curry Y)
    (hY.mono (prod_mono subset_rfl (subset_univ L))) hK hL fun t _ x hx ↦ hsY (hLs hx)
  exact ⟨C, hC⟩

/-- A function that is continuous on a compact set `K` and takes each of its values at a point of
`K` is bounded. -/
theorem IsCompact.exists_forall_norm_le_of_forall_exists_eq {K : Set X} (hK : IsCompact K)
    {F : X → H} (hF : ContinuousOn F K) (h : ∀ x, ∃ x₀ ∈ K, F x = F x₀) :
    ∃ B, ∀ x, ‖F x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF
  exact ⟨B, fun x ↦ by obtain ⟨x₀, hx₀, hx⟩ := h x; exact hx ▸ hB x₀ hx₀⟩

/-- A real function `w` that is continuous and positive on a compact set `K` is bounded above and
away from zero there: there is `Λ ≥ 0` with `w ≤ Λ` and `1 ≤ Λ w` on `K`. -/
theorem IsCompact.exists_forall_le_and_one_le_mul_of_continuousOn {K : Set X} (hK : IsCompact K)
    {w : X → ℝ} (hwc : ContinuousOn w K) (hwK : ∀ z ∈ K, 0 < w z) :
    ∃ Λ, 0 ≤ Λ ∧ ∀ z ∈ K, w z ≤ Λ ∧ 1 ≤ Λ * w z := by
  obtain ⟨Λ, hΛ⟩ := hK.exists_bound_of_continuousOn (hwc.add (hwc.inv₀ fun z hz ↦ (hwK z hz).ne'))
  refine ⟨max Λ 0, le_max_right _ _, fun z hz ↦ ?_⟩
  have hw := hwK z hz
  have h : w z + (w z)⁻¹ ≤ max Λ 0 :=
    (Real.le_norm_self _).trans ((hΛ z hz).trans (le_max_left Λ 0))
  refine ⟨by linarith [inv_pos.2 hw], ?_⟩
  rw [← inv_mul_cancel₀ hw.ne']
  exact mul_le_mul_of_nonneg_right (by linarith) hw.le

/-- A real function `f` on `X` is continuous at `σ₀` if `|f σ - f σ₀| ≤ C c` whenever `c` bounds
`N (σ, ·)` on a compact set `K`, for a nonnegative continuous function `N` on `X × P` which
vanishes at `σ₀`. -/
theorem IsCompact.continuousAt_of_abs_sub_le_mul {K : Set P} (hK : IsCompact K) {N : X × P → ℝ}
    (hN : Continuous N) (hN_nonneg : ∀ p, 0 ≤ N p) {f : X → ℝ} {σ₀ : X} {C : ℝ}
    (hN₀ : ∀ y, N (σ₀, y) = 0)
    (hf : ∀ σ (c : ℝ≥0), (∀ y ∈ K, N (σ, y) ≤ c) → |f σ - f σ₀| ≤ C * c) :
    ContinuousAt f σ₀ := by
  set q : X → ℝ := fun σ ↦ sSup ((fun y ↦ N (σ, y)) '' K)
  have hq : Continuous q := hK.continuous_sSup (f := fun σ y ↦ N (σ, y)) hN
  have hq_nonneg (σ : X) : 0 ≤ q σ := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ hN_nonneg _
  have hq₀ : q σ₀ = 0 := le_antisymm
    (Real.sSup_nonpos fun _ ⟨y, _, h⟩ ↦ h ▸ (hN₀ y).le) (hq_nonneg σ₀)
  have hlim : Tendsto (fun σ ↦ C * q σ) (𝓝 σ₀) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := C)).mul (hq.tendsto σ₀)
    rwa [hq₀, mul_zero] at h
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm (fun σ ↦ ?_) hlim
  rw [norm_norm, Real.norm_eq_abs]
  exact hf σ ⟨q σ, hq_nonneg σ⟩ fun y hy ↦
    le_csSup (hK.image (hN.comp (continuous_const.prodMk continuous_id))).bddAbove ⟨y, hy, rfl⟩

/-- On a compact set `K`, a combination `∑ i, r x i • s i` with finitely many coefficients
`r · i` continuous on `K` is bounded by a constant, which depends only on `K` and `r`, times any
common bound `S` of the `‖s i‖`. -/
theorem IsCompact.exists_norm_sum_smul_le {ι R F : Type*} [Fintype ι] [SeminormedRing R]
    [SeminormedAddCommGroup F] [Module R F] [IsBoundedSMul R F] {K : Set X} (hK : IsCompact K)
    {r : X → ι → R} (hr : ∀ i, ContinuousOn (fun x ↦ r x i) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ (s : ι → F) (S : ℝ), 0 ≤ S → (∀ i, ‖s i‖ ≤ S) →
      ‖∑ i, r x i • s i‖ ≤ C * S := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_finsetSum _ fun i _ ↦ (hr i).norm)
  refine ⟨max C 0, le_max_right _ _, fun x hx s S hS hs ↦ ?_⟩
  calc ‖∑ i, r x i • s i‖ ≤ ∑ i, ‖r x i‖ * S := norm_sum_le_of_le _ fun i _ ↦
        (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hs i) (norm_nonneg _))
    _ = (∑ i, ‖r x i‖) * S := (Finset.sum_mul _ _ _).symm
    _ ≤ max C 0 * S := by
        refine mul_le_mul_of_nonneg_right ?_ hS
        have := hC x hx
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)] at this
        exact this.trans (le_max_left _ _)

namespace TauCeti

/-- An affine variation of a continuous path, for sufficiently small parameters, takes
values in a compact subset of the open set containing the original path. -/
theorem exists_isCompact_subset_mapsTo_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {U : Set E}
    (hU : IsOpen U) (u η : ℝ → E) (hu : ContinuousOn u (Icc a b))
    (hη : ContinuousOn η (Icc a b)) (huU : MapsTo u (Icc a b) U) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : ℝ, |ε| < δ → MapsTo (fun s ↦ u s + ε • η s) (Icc a b) K := by
  have hcompact := isCompact_Icc.image_of_continuousOn hu
  obtain ⟨r, hr, hmargin⟩ := hcompact.exists_cthickening_subset_open hU
    (image_subset_iff.mpr huU)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hη
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCp : 0 < C + 1 := by linarith only [hC]
  let δ := min 1 (r / (C + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hr hCp)
  have hδr : δ * (C + 1) ≤ r := (le_div_iff₀ hCp).mp (min_le_right _ _)
  let f : ℝ × ℝ → E := fun z ↦ u z.1 + z.2 • η z.1
  let S := Icc a b ×ˢ Icc (-δ) δ
  have hfst : MapsTo Prod.fst S (Icc a b) := fun _ hz ↦ hz.1
  have hf : ContinuousOn f S :=
    (hu.comp continuousOn_fst hfst).add
      (continuousOn_snd.smul (hη.comp continuousOn_fst hfst))
  refine ⟨f '' S, (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hf, ?_,
    δ, hδ, min_le_left _ _, ?_⟩
  · rintro _ ⟨⟨s, ε⟩, ⟨hs, hε⟩, rfl⟩
    have hηbound : ‖η s‖ ≤ C := (hD s hs).trans (le_max_left _ _)
    have hnorm : ‖ε • η s‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul (abs_le.mpr hε) hηbound (norm_nonneg _) hδ.le
      nlinarith
    apply hmargin (Metric.mem_cthickening_of_dist_le _ (u s) _ _ (mem_image_of_mem u hs) ?_)
    simpa only [dist_eq_norm, add_sub_cancel_left, f] using hnorm
  · exact fun ε hε s hs ↦ ⟨(s, ε), ⟨hs, abs_le.mp hε.le⟩, rfl⟩

/-- In a compact space covered by open sets `U` and `V`, the points of `U` outside `V` have
bounded coordinates in any homeomorphism `eU : U ≃ₜ H` with a seminormed group. -/
theorem exists_nonneg_forall_notMem_norm_lt [CompactSpace X] {U V : Set X} (hV : IsOpen V)
    (hUV : U ∪ V = univ) (eU : U ≃ₜ H) : ∃ R, 0 ≤ R ∧ ∀ x : U, (x : X) ∉ V → ‖eU x‖ < R := by
  have hK : IsCompact ((↑) ⁻¹' Vᶜ : Set U) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 fun x hx ↦ (eq_univ_iff_forall.1 hUV x).resolve_right hx]
    exact hV.isClosed_compl.isCompact
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn eU.continuous.continuousOn
  exact ⟨max C 0 + 1, by positivity, fun x hx ↦ (hC x hx).trans_lt (by linarith [le_max_left C 0])⟩

/-- **The radius of a compact submanifold is positive.** Let `L` be a compact space with at least
two points, such as a compact, nonempty manifold modelled on a nontrivial real normed space
(`ModelWithCorners.perfectSpace` and `PerfectSpace.nontrivial`), and `i : L → F` continuous and
injective, such as a compact Lagrangian submanifold of `ℂⁿ`, `n ≥ 1`. Then `‖i‖` attains its
maximum `R`, and `R > 0`. -/
theorem exists_pos_forall_norm_le_and_exists_norm_eq {L F : Type*} [TopologicalSpace L]
    [CompactSpace L] [Nontrivial L] [NormedAddCommGroup F] {i : L → F} (hi : Continuous i)
    (hinj : Function.Injective i) :
    ∃ R > 0, (∀ x, ‖i x‖ ≤ R) ∧ ∃ x, ‖i x‖ = R := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_norm.comp hi).continuousOn
  have hle : ∀ x, ‖i x‖ ≤ ‖i x₀‖ := fun x ↦ hx₀ (mem_univ x)
  -- The range of `i` has two distinct points, so one of them is nonzero.
  obtain ⟨x, y, hxy⟩ := exists_pair_ne L
  have hrange : (range i).Nontrivial := ⟨i x, mem_range_self x, i y, mem_range_self y, hinj.ne hxy⟩
  exact ⟨‖i x₀‖, hrange.pos_of_forall_norm_le (forall_mem_range.2 hle), hle, x₀, rfl⟩

/-- A statement holds eventually along `𝓟 (closedBall 0 s) ×ˢ cocompact E` exactly when it holds
on a region `‖p‖ ≤ s`, `‖z‖ ≥ R`. -/
theorem eventually_principal_closedBall_prod_cocompact_iff {E : Type*} [SeminormedAddGroup E]
    [ProperSpace E] {s : ℝ} {q : H × E → Prop} :
    (∀ᶠ w in 𝓟 (Metric.closedBall (0 : H) s) ×ˢ cocompact E, q w) ↔
      ∃ R, ∀ w : H × E, ‖w.1‖ ≤ s → R ≤ ‖w.2‖ → q w := by
  constructor
  · intro h
    obtain ⟨pa, hpa, pb, hpb, hq⟩ := eventually_prod_iff.1 h
    obtain ⟨R, -, hR⟩ :=
      hasBasis_cobounded_norm.eventually_iff.mp (Metric.cobounded_eq_cocompact (α := E) ▸ hpb)
    exact ⟨R, fun w hw₁ hw₂ ↦ hq (eventually_principal.1 hpa w.1 (mem_closedBall_zero_iff.2 hw₁))
      (hR (Set.mem_ofPred.mpr hw₂))⟩
  · rintro ⟨R, hR⟩
    exact eventually_prod_iff.2 ⟨fun p ↦ ‖p‖ ≤ s,
      eventually_principal.2 fun p hp ↦ mem_closedBall_zero_iff.1 hp, fun z ↦ R ≤ ‖z‖,
      tendsto_norm_cocompact_atTop.eventually_ge_atTop R, fun hp _ hz ↦ hR (_, _) hp hz⟩

/-- Bounds on a region for `φ` give the same bounds, as `O(ρ)` along
`𝓟 (closedBall 0 s) ×ˢ cocompact E`, for a function `φ'` agreeing with `φ` on a smaller region
`‖p‖ < r₂`, `‖z‖ > R₁`, for `s < r₂`. -/
theorem isBigO_principal_closedBall_prod_cocompact_of_forall_eq_of_forall_norm_le {E F : Type*}
    [SeminormedAddGroup E] [ProperSpace E] [Norm F] {φ φ' : H × E → F} {ρ : H × E → ℝ}
    (hρ : ∀ w, 0 ≤ ρ w) {s r₂ R₁ K : ℝ} (hs : s < r₂)
    (heq : ∀ w : H × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ → φ' w = φ w)
    (hK : ∀ w : H × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ → ‖φ w‖ ≤ K * ρ w) :
    φ' =O[𝓟 (Metric.closedBall (0 : H) s) ×ˢ cocompact E] ρ := by
  refine Asymptotics.IsBigO.of_bound K (eventually_principal_closedBall_prod_cocompact_iff.2
    ⟨R₁ + 1, fun w hw₁ hw₂ ↦ ?_⟩)
  have h₁ : ‖w.1‖ < r₂ := by linarith
  have h₂ : R₁ < ‖w.2‖ := by linarith
  rw [heq w h₁ h₂, Real.norm_of_nonneg (hρ w)]
  exact hK w h₁ h₂

/-- **Unbounded values violate every image bound.** If the norms of the values `u i z` at one point
`z ∈ S` tend to infinity, then no compact set contains the images `u i '' S` for every `i`. -/
theorem not_exists_isCompact_forall_mapsTo_of_tendsto_norm_atTop {ι α E : Type*}
    [SeminormedAddCommGroup E] {l : Filter ι} [l.NeBot] {u : ι → α → E} {S : Set α} {z : α}
    (hz : z ∈ S) (hu : Tendsto (fun i ↦ ‖u i z‖) l atTop) :
    ¬ ∃ K : Set E, IsCompact K ∧ ∀ i, MapsTo (u i) S K :=
  not_exists_isCompact_forall_mapsTo_of_tendsto_cocompact hz
    ((tendsto_norm_atTop_iff_cobounded.1 hu).mono_right Metric.cobounded_le_cocompact)

/-- A map on `ℝ × X` vanishing for `|s| > R` tends to zero along both ends `|s| → ∞`, uniformly
in the second coordinate. -/
theorem tendsto_comap_fst_cocompact_of_eq_zero {X W : Type*} [Zero W] [TopologicalSpace W]
    {u : ℝ × X → W} {R : ℝ} (hR : ∀ z, R < |z.1| → u z = 0) :
    Tendsto u (comap Prod.fst (cocompact ℝ)) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ z : ℝ × X in comap Prod.fst (cocompact ℝ), R < |z.1| :=
    tendsto_comap.eventually ((tendsto_norm_cocompact_atTop.eventually_gt_atTop R).mono
      fun s hs ↦ by rwa [Real.norm_eq_abs] at hs)
  filter_upwards [hev] with z hz
  exact (hR z hz).symm

/-- The absolute value tends to infinity along the cocompact filter of `ℝ`. -/
theorem tendsto_abs_cocompact_atTop : Tendsto (fun x : ℝ ↦ |x|) (cocompact ℝ) atTop :=
  tendsto_norm_cocompact_atTop.congr Real.norm_eq_abs

end TauCeti
