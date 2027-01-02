/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Data.Real.Supremum
import TauCeti.Topology.UniformSpace.Equicontinuity
import TauCeti.Topology.UniformSpace.Equicontinuity.Prod

/-!
# Equicontinuity from slice distance bounds, and uniform attainment from rate bounds

When `g : X × Y → Z` is jointly continuous on a product with `Y` compact, the tube lemma around
each compact slice `{x₀} × Y` upgrades pointwise continuity of `g` to locally uniform control in
`y : Y`: every `δ > 0` holds uniformly across `Y` on a neighbourhood of `x₀`. Consequently, any
family `F : ι → X → W` into a pseudometric space whose distances are controlled linearly by uniform
`Y`-slice distance bounds of `g` (such as marginal integrals, suprema, infima, or log-partition
transforms of `g`) is equicontinuous on `X`.

Separately, uniform equicontinuity of a family `(g_k)` turns a bound `F k p ≤ C (η + s(p) L)`,
valid whenever `g_k` moves by at most `η` over distances at most `√(s p)`, into the uniform
smallness `F k p < ε` for all `k` once `s p` is small enough.

The infimum `y ↦ ⨅ x, (c (x, y) - φ x)` of a real function `c` on a product, minus a function of the
other variable, is uniformly continuous when the sections `c (x, ·)` are uniformly equicontinuous.

Finally, the iterates of a `1`-Lipschitz map are
`1`-Lipschitz, so they form a uniformly equicontinuous family, maps that are Hölder on a set with
one constant and one positive exponent form a family uniformly equicontinuous on that set, a family
that is eventually `K`-Lipschitz along a filter `l` upgrades pointwise convergence on `s` to
`x ∈ closure s` when the pointwise limit has a within-set limit, and an eventually `K`-Lipschitz
family on a totally bounded set upgrades pointwise convergence on that set to uniform convergence.

## Main statements

* `Metric.uniformEquicontinuousOn_iff`: uniform equicontinuity on a set in terms of distances.
* `Metric.equicontinuous_of_forall_dist_le`: a family `F : ι → X → W` controlled linearly by every
  uniform `Y`-slice distance bound of a jointly continuous map `g : X × Y → Z` with `Y` compact is
  equicontinuous.
* `Continuous.uniformEquicontinuous_of_isCompact`: a jointly continuous family of maps that vanish
  off a common compact set is uniformly equicontinuous over a compact set of parameters.
* `UniformEquicontinuous.exists_forall_lt_of_le_mul_add_mul`: a bound of the form
  `C (η + s L)` over a uniformly equicontinuous family gives uniform attainment as `s → 0`.
* `UniformEquicontinuous.uniformContinuous_iInf_sub`: if the sections `c (x, ·)` are uniformly
  equicontinuous, then `y ↦ ⨅ x, (c (x, y) - φ x)` is uniformly continuous for every `φ`;
  `UniformContinuous.iInf_sub` is the case of a uniformly continuous `c`.
* `LipschitzWith.uniformEquicontinuous_iterate`: the iterates of a `1`-Lipschitz map are uniformly
  equicontinuous.
* `HolderOnWith.uniformEquicontinuousOn`: maps sharing a Hölder constant and a positive exponent on
  a set are uniformly equicontinuous on it.
* `Metric.uniformEquicontinuous_of_dist_le_mul_rpow`: so are maps that satisfy a common Hölder
  bound at all sufficiently small distances.
* `TauCeti.tendsto_of_mem_closure_of_lipschitzWith`: pointwise convergence on a subset extends to
  a closure point where the pointwise limit has a within-set limit, for an eventually `K`-Lipschitz
  family.
* `TauCeti.tendsto_of_tendsto_dist_of_mapClusterPt`: a family converges to a cluster point `z` as
  soon as its distances to every point of a set whose closure contains `z` converge.
* `TauCeti.tendstoUniformlyOn_of_lipschitzWith`: pointwise convergence on a totally bounded set
  upgrades to uniform convergence on that set for an eventually `K`-Lipschitz family.
-/

public section

open Filter Set Topology

namespace Metric

/-- **Tube-lemma equicontinuity criterion.** If `g : X × Y → Z` is jointly continuous into a
pseudometric space with `Y` compact, and a family `F : ι → X → W` into a pseudometric space has
distances controlled linearly by every uniform `Y`-slice distance bound of `g`, then `F` is
equicontinuous. -/
theorem equicontinuous_of_forall_dist_le {X Y Z W ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PseudoMetricSpace Z] [PseudoMetricSpace W]
    {g : X × Y → Z} (hg : Continuous g) {F : ι → X → W} {L : ℝ}
    (hosc : ∀ x₁ x₂ δ, 0 ≤ δ → (∀ y, dist (g (x₁, y)) (g (x₂, y)) ≤ δ) →
      ∀ i, dist (F i x₁) (F i x₂) ≤ L * δ) :
    Equicontinuous F := by
  intro x₀
  rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
  intro r hr
  set M : ℝ := max L 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  set δ : ℝ := r / (2 * M)
  have hδ : 0 < δ := div_pos hr (mul_pos two_pos hM)
  have hn : IsOpen {z : X × Y | dist (g z) (g (x₀, z.2)) < δ} :=
    isOpen_lt (hg.dist (hg.comp (continuous_const.prodMk continuous_snd))) continuous_const
  obtain ⟨u, v, hu, -, hx₀u, huv_univ, huv⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := x₀)) isCompact_univ hn
      (by rintro ⟨x, y⟩ ⟨rfl, _⟩; simpa using hδ)
  filter_upwards [hu.mem_nhds (hx₀u rfl)] with x hxu i
  rw [dist_comm]
  calc dist (F i x) (F i x₀)
      ≤ L * δ := hosc x x₀ δ hδ.le (fun y ↦ (huv ⟨hxu, huv_univ (mem_univ y)⟩).le) i
    _ ≤ M * δ := mul_le_mul_of_nonneg_right (le_max_left L 1) hδ.le
    _ = r / 2 := by simp only [δ]; field_simp [hM.ne']
    _ < r := half_lt_self hr

/-- Characterization of uniform equicontinuity on a set for families of functions between
(pseudo) metric spaces. -/
theorem uniformEquicontinuousOn_iff {ι X W : Type*} [PseudoMetricSpace X] [PseudoMetricSpace W]
    {F : ι → X → W} {S : Set X} :
    UniformEquicontinuousOn F S ↔ ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → ∀ i, dist (F i x) (F i y) < ε := by
  rw [(uniformity_basis_dist.inf_principal (S ×ˢ S)).uniformEquicontinuousOn_iff
    uniformity_basis_dist]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h x hx y hy hxy ↦ h x y ⟨hxy, hx, hy⟩, fun h x y hxy ↦ h x hxy.2.1 y hxy.2.2 hxy.1⟩

end Metric

/-- **Continuous families with compact support over a compact parameter set are uniformly
equicontinuous.** Let `f z y` be jointly continuous, and let `A` and `S` be compact sets such that
`f z` vanishes off `S` for every `z ∈ A`. Then the maps `f (g i)` are uniformly equicontinuous, for
every family `g` of parameters in `A`. -/
theorem Continuous.uniformEquicontinuous_of_isCompact {X Y Z ι : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] [Zero Z] {f : X → Y → Z}
    (hf : Continuous (Function.uncurry f)) {A : Set X} (hA : IsCompact A) {S : Set Y}
    (hS : IsCompact S) (h0 : ∀ z ∈ A, ∀ y ∉ S, f z y = 0) {g : ι → X} (hg : ∀ i, g i ∈ A) :
    UniformEquicontinuous fun i ↦ f (g i) := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  -- `f` is uniformly continuous at the compact set `A × S`, and vanishes on `A × Sᶜ`.
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1
    ((hA.prod hS).uniformContinuousAt_of_continuousAt (Function.uncurry f)
      (fun _ _ ↦ hf.continuousAt) (Metric.dist_mem_uniformity hε))
  refine ⟨δ, hδ, fun x y hxy i ↦ ?_⟩
  have hd : dist (g i, x) (g i, y) < δ := by
    rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  by_cases hx : x ∈ S
  · exact h hd ⟨hg i, hx⟩
  by_cases hy : y ∈ S
  · rw [dist_comm]
    exact h (dist_comm (g i, x) (g i, y) ▸ hd) ⟨hg i, hy⟩
  rw [h0 _ (hg i) x hx, h0 _ (hg i) y hy, dist_self]
  exact hε

namespace UniformEquicontinuous

open Real

/-- `X ε / (2 (X + 1)) < ε / 2` for `X ≥ 0` and `ε > 0`. -/
private theorem mul_div_two_mul_add_one_lt {ε : ℝ} (hε : 0 < ε) (X : ℝ) (hX : 0 ≤ X) :
    X * (ε / (2 * (X + 1))) < ε / 2 := by
  have hX1 : X / (X + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  calc X * (ε / (2 * (X + 1))) = ε / 2 * (X / (X + 1)) := by field_simp
    _ < ε / 2 * 1 := mul_lt_mul_of_pos_left hX1 (by positivity)
    _ = ε / 2 := mul_one _

/-- **From a rate of attainment to uniform attainment.** Let `(g_k)` be a uniformly equicontinuous
family of real functions, and let `F k p ≤ C (η + s(p) L)` whenever `g_k` moves by at most `η`
over distances at most `√(s p)`, where `C ≥ 0` and `s ≥ 0`. Then `F k p < ε` for all `k` and all
`p` with `s p` small enough. -/
theorem exists_forall_lt_of_le_mul_add_mul {κ X P : Type*} [PseudoMetricSpace X]
    {g : κ → X → ℝ} (hg : UniformEquicontinuous g) {F : κ → P → ℝ} {s : P → ℝ}
    (hs : ∀ p, 0 ≤ s p) {C L : ℝ} (hC : 0 ≤ C)
    (hF : ∀ η k p, (∀ x y, dist x y ≤ √(s p) → |g k x - g k y| ≤ η) →
      F k p ≤ C * (η + s p * L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ k p, s p < δ → F k p < ε := by
  set R := C * |L|
  set η := ε / (2 * (C + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁η⟩ := Metric.uniformEquicontinuous_iff.1 hg η hη
  refine ⟨min (δ₁ ^ 2) (ε / (2 * (R + 1))), by positivity, fun k p hp ↦ ?_⟩
  have hsδ : √(s p) < δ₁ := by
    rw [← sqrt_sq hδ₁.le]
    exact sqrt_lt_sqrt (hs p) (hp.trans_le (min_le_left _ _))
  have key := hF η k p fun x y hxy ↦ by
    simpa [Real.dist_eq] using (hδ₁η x y (hxy.trans_lt hsδ) k).le
  have hR : C * (s p * L) ≤ R * s p := by
    calc _ = C * s p * L := by ring
      _ ≤ C * s p * |L| := mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hC (hs p))
      _ = _ := by ring
  have hRs : R * s p ≤ R * (ε / (2 * (R + 1))) :=
    mul_le_mul_of_nonneg_left (hp.le.trans (min_le_right _ _)) (by positivity)
  -- Each of the two terms is less than `ε / 2`.
  have h₁ := mul_div_two_mul_add_one_lt hε C hC
  have h₂ := mul_div_two_mul_add_one_lt hε R (by positivity)
  calc _ ≤ C * (η + s p * L) := key
    _ = C * η + C * (s p * L) := by ring
    _ < ε := by linarith

/-- If the sections `c (x, ·)` of a real function `c` on a product are uniformly equicontinuous,
then `y ↦ ⨅ x, (c (x, y) - φ x)` is uniformly continuous for every `φ`.

The infima are taken in `ℝ`, where an unbounded infimum takes the junk value `0`. The infima at two
points where the sections are uniformly close are both bounded or both unbounded. -/
theorem uniformContinuous_iInf_sub {X Y : Type*} [UniformSpace Y] {c : X × Y → ℝ} {φ : X → ℝ}
    (hc : UniformEquicontinuous fun x y ↦ c (x, y)) :
    UniformContinuous fun y ↦ ⨅ x, (c (x, y) - φ x) := by
  refine Metric.uniformity_basis_dist.tendsto_right_iff.2 fun ε hε ↦ ?_
  filter_upwards [hc _ (Metric.dist_mem_uniformity (half_pos hε))] with p hp
  rw [Real.dist_eq]
  refine (Real.abs_iInf_sub_iInf_le_of_abs_le (half_pos hε).le fun x ↦ ?_).trans_lt
    (half_lt_self hε)
  simpa only [sub_sub_sub_cancel_right, Real.dist_eq] using (hp x).le

end UniformEquicontinuous

/-- If a real function `c` on a product of uniform spaces is uniformly continuous, then so is
`y ↦ ⨅ x, (c (x, y) - φ x)` for every `φ`. -/
theorem UniformContinuous.iInf_sub {X Y : Type*} [UniformSpace X] [UniformSpace Y] {c : X × Y → ℝ}
    {φ : X → ℝ} (hc : UniformContinuous c) : UniformContinuous fun y ↦ ⨅ x, (c (x, y) - φ x) :=
  hc.uniformEquicontinuous_curry.uniformContinuous_iInf_sub

namespace TauCeti

open scoped NNReal

/-- If a family `F : ι → X → Y` is eventually `K`-Lipschitz along `l : Filter ι`, converges
pointwise to `f` on `s`, and `f` tends to `z` along `𝓝[s] x` at a point `x ∈ closure s`, then
`F · x` tends to `z` along `l`. -/
theorem tendsto_of_mem_closure_of_lipschitzWith {ι X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {l : Filter ι} {F : ι → X → Y} {f : X → Y} {K : ℝ≥0}
    (hF : ∀ᶠ i in l, LipschitzWith K (F i)) {s : Set X} {x : X} {z : Y}
    (hf : Tendsto f (𝓝[s] x) (𝓝 z)) (hs : ∀ y ∈ s, Tendsto (F · y) l (𝓝 (f y)))
    (hx : x ∈ closure s) : Tendsto (F · x) l (𝓝 z) := by
  let S : Set ι := {i | LipschitzWith K (F i)}
  have hmap : (l.comap ((↑) : S → ι)).map ((↑) : S → ι) = l :=
    map_comap_of_mem (by rwa [Subtype.range_coe])
  have hmem : Tendsto (fun j : S ↦ F j.val x) (l.comap (↑)) (𝓝 z) :=
    ((LipschitzWith.uniformEquicontinuous (fun j : S ↦ F j.val) K
      fun j ↦ j.property).equicontinuous x).tendsto_of_mem_closure hf
      (fun y hy ↦ (hs y hy).comp tendsto_comap) hx
  rwa [← hmap, tendsto_map'_iff]

/-- Let `z` be a cluster point of a family `x`, and `D` a set with `z ∈ closure D` such that
`dist (x i) d` converges for every `d ∈ D`. Then `x` converges to `z`. Fejér-type estimates make
the distances to the points of a countable dense subset of a target set converge, and this turns
them into convergence of the family as soon as it has a cluster point in the target set. -/
theorem tendsto_of_tendsto_dist_of_mapClusterPt {ι X : Type*} [PseudoMetricSpace X]
    {l : Filter ι} {x : ι → X} {D : Set X} {z : X} (hz : z ∈ closure D)
    (hD : ∀ d ∈ D, ∃ r, Tendsto (fun i ↦ dist (x i) d) l (𝓝 r)) (hcl : MapClusterPt z l x) :
    Tendsto x l (𝓝 z) := by
  -- Since `z` is a cluster point of `x`, the limit of `dist (x i) d` is `dist z d`.
  have hlim (d : X) (hd : d ∈ D) : Tendsto (fun i ↦ dist (x i) d) l (𝓝 (dist z d)) := by
    obtain ⟨r, hr⟩ := hD d hd
    have hc : MapClusterPt (dist z d) l fun i ↦ dist (x i) d :=
      hcl.continuousAt_comp (continuous_id.dist continuous_const).continuousAt
    rwa [eq_of_nhds_neBot (hc.neBot.mono (inf_le_inf_left _ hr))]
  have h := tendsto_of_mem_closure_of_lipschitzWith (K := 1)
    (.of_forall fun i ↦ LipschitzWith.dist_right (x i))
    (((continuous_const.dist continuous_id).tendsto z).mono_left nhdsWithin_le_nhds) hlim hz
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [id, dist_self] using h

end TauCeti

/-- The iterates of a `1`-Lipschitz map are uniformly equicontinuous. -/
theorem LipschitzWith.uniformEquicontinuous_iterate {X : Type*} [PseudoEMetricSpace X]
    {f : X → X} (hf : LipschitzWith 1 f) : UniformEquicontinuous fun n : ℕ ↦ f^[n] :=
  LipschitzWith.uniformEquicontinuous _ 1 fun n ↦ by simpa using hf.iterate n

/-- Maps that are `r`-Hölder on `s` with one constant `C`, for a fixed exponent `r > 0`, form a
family uniformly equicontinuous on `s`. Compare `LipschitzWith.uniformEquicontinuous`. -/
theorem HolderOnWith.uniformEquicontinuousOn {ι X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (f : ι → X → Y) {s : Set X} {C r : NNReal} (hr : 0 < r)
    (h : ∀ i, HolderOnWith C r (f i) s) : UniformEquicontinuousOn f s := by
  rw [(uniformity_basis_edist.inf_principal (s ×ˢ s)).uniformEquicontinuousOn_iff
    uniformity_basis_edist]
  intro ε hε
  have hC : Tendsto (fun d : ENNReal ↦ (C : ENNReal) * d ^ (r : ℝ)) (𝓝 0) (𝓝 0) :=
    ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos ENNReal.coe_ne_top hr
  obtain ⟨δ, hδ, H⟩ := ENNReal.nhds_zero_basis.mem_iff.1 (hC (gt_mem_nhds hε))
  exact ⟨δ, hδ, fun x y hxy i ↦ ((h i).edist_le hxy.2.1 hxy.2.2).trans_lt (H hxy.1)⟩

/-- Maps satisfying `dist (F i x) (F i y) ≤ C * dist x y ^ r` for all `x` and `y` at distance less
than `δ > 0`, with the same `C`, `δ` and `r > 0`, form a uniformly equicontinuous family. Compare
`HolderOnWith.uniformEquicontinuousOn`. -/
theorem Metric.uniformEquicontinuous_of_dist_le_mul_rpow {ι X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {F : ι → X → Y} {C δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (h : ∀ i x y, dist x y < δ → dist (F i x) (F i y) ≤ C * dist x y ^ r) :
    UniformEquicontinuous F := by
  refine Metric.uniformEquicontinuous_iff.2 fun ε hε ↦ ?_
  have hlim : Tendsto (fun d : ℝ ↦ C * d ^ r) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hr.ne'] using
      ((Real.continuousAt_rpow_const 0 r (.inr hr.le)).tendsto.const_mul C)
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨min δ η, by positivity, fun x y hxy i ↦
    (h i x y (hxy.trans_le (min_le_left _ _))).trans_lt (H ?_)⟩
  simpa using hxy.trans_le (min_le_right _ _)

namespace TauCeti

open scoped NNReal

variable {ι X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- If a family `F : ι → X → Y` is eventually `K`-Lipschitz along `l : Filter ι` and converges
pointwise to `f` on a totally bounded set `s`, then `F` converges uniformly to `f` on `s` along
`l`. -/
theorem tendstoUniformlyOn_of_lipschitzWith {l : Filter ι} {F : ι → X → Y} {f : X → Y}
    {s : Set X} {K : ℝ≥0} (hF : ∀ᶠ i in l, LipschitzWith K (F i)) (hs : TotallyBounded s)
    (hpt : ∀ x ∈ s, Tendsto (F · x) l (𝓝 (f x))) : TendstoUniformlyOn F f l s :=
  tendstoUniformlyOn_of_uniformEquicontinuousOn hF
    ((LipschitzWith.uniformEquicontinuous
      (fun j : {i | LipschitzWith K (F i)} ↦ F j.val) K
      fun j ↦ j.property).uniformEquicontinuousOn s)
    hs hpt

end TauCeti
