/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Topology.Baire.BaireOne
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Separation.PerfectlyNormal
import TauCeti.Algebra.Order.Group.Lattice
import TauCeti.Topology.GDelta.Basic

/-!
# The Lebesgue–Hausdorff theorem

A real function on a perfectly normal space (for instance a metrizable space) is of the first
Baire class, that is, a pointwise limit of a sequence of continuous functions, if and only if the
preimage of every closed set is a `Gδ` set (`TauCeti.isBaireOne_iff_isGδ_preimage`).
Equivalently, the preimage of every open set is a countable union of closed sets.

## Main results

* `TauCeti.IsBaireOne.isGδ_preimage`: under a function of the first Baire class from any
  topological space to a perfectly normal space, closed sets have `Gδ` preimages.
* `TauCeti.isBaireOne_of_continuousOn`: on a normal space, a function with values in a space with
  the Tietze extension property is of the first Baire class if it is continuous on each member
  of a sequence of closed sets that eventually contains every point.
* `TendstoUniformly.isBaireOne`: a uniform limit of real functions of the first Baire class is
  of the first Baire class.
* `TauCeti.isBaireOne_iff_isGδ_preimage` (**Lebesgue–Hausdorff theorem**): on a perfectly normal
  space, a real function is of the first Baire class if and only if closed sets have `Gδ`
  preimages under it.

## Method

For the forward direction, a closed set of a perfectly normal space is the zero set of a continuous
real function, which reduces the claim to real functions. If `gₙ → f` pointwise with `gₙ`
continuous and `s` is closed, then
`f x ∈ s` exactly when, for every `k`, the points `gₙ x` are not eventually at extended distance at
least `1 / k` from `s`; this describes `f ⁻¹' s` as a countable intersection of open sets.

For the converse, fix `ε > 0` and cover `ℝ` by the open intervals `(ε (k - 1), ε (k + 1))`,
`k ∈ ℤ`. Their preimages are countable unions of closed sets, since their complements are `Gδ`.
Listing all of these closed sets in one sequence and disjointifying it gives a partition of the
space into countably many pieces, each a countable union of closed sets because the space is
perfectly normal. The step function equal to `ε k` on the pieces coming from the `k`-th interval
is within `ε` of `f`, and it is continuous on every finite union of the closed sets making up the
pieces, so by the Tietze extension theorem it is of the first Baire class. Thus `f` is a uniform
limit of functions of the first Baire class. For the uniform limit, choose members `uₖ` with
`|uₖ₊₁ - uₖ| ≤ 2 ⋅ 2⁻ᵏ`, approximate each `uₖ` by continuous functions, and sum the differences
of the approximants truncated at `2 ⋅ 2⁻ᵏ`; Tannery's theorem gives the pointwise convergence.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer,
  1995, Theorem (24.10), p. 192, there for metrizable domains; the proof here uses only perfect
  normality of the domain.
-/

public section

open Filter Set Topology Metric
open scoped ENNReal

namespace TauCeti

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- Under a function of the first Baire class into a pseudometrizable space, the preimage of a
closed set is a `Gδ` set. The perfectly normal case `TauCeti.IsBaireOne.isGδ_preimage` reduces to
this one for real functions. -/
private theorem IsBaireOne.isGδ_preimage_of_pseudoMetrizable {Y : Type*} [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] {f : X → Y} (hf : IsBaireOne f) {s : Set Y}
    (hs : IsClosed s) : IsGδ (f ⁻¹' s) := by
  let _ : PseudoMetricSpace Y := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  obtain ⟨g, hg, hlim⟩ := isBaireOne_iff.1 hf
  -- the closed sets of points at extended distance at least `1 / k` from `s`
  set C : ℕ → Set Y := fun k ↦ {y | (k : ℝ≥0∞)⁻¹ ≤ infEDist y s}
  have hC (k : ℕ) : IsClosed (C k) := isClosed_le continuous_const continuous_infEDist
  have heq : f ⁻¹' s = ⋂ k, ⋂ N, (⋂ m ≥ N, g m ⁻¹' C k)ᶜ := by
    ext x
    simp only [mem_preimage, mem_iInter, mem_compl_iff]
    refine ⟨fun hx k N hN ↦ ?_, fun hx ↦ ?_⟩
    · -- if `gₘ x` eventually stays in `C k`, so does its limit `f x`, which lies in `s`
      have hfx : f x ∈ C k := (hC k).mem_of_tendsto (hlim x)
        (eventually_atTop.2 ⟨N, hN⟩)
      have h0 : (k : ℝ≥0∞)⁻¹ ≤ 0 := by
        simpa only [C, mem_ofPred_eq, infEDist_zero_of_mem hx] using hfx
      exact (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k)) (nonpos_iff_eq_zero.1 h0)
    · by_contra hx'
      -- a point outside the closed set `s` is at positive extended distance from it
      have hpos : infEDist (f x) s ≠ 0 := by
        rwa [Ne, ← mem_closure_iff_infEDist_zero, hs.closure_eq]
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hpos
      have hev : ∀ᶠ m in atTop, g m x ∈ {y | (k : ℝ≥0∞)⁻¹ < infEDist y s} :=
        hlim x ((isOpen_lt continuous_const continuous_infEDist).mem_nhds hk)
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      exact hx k N fun m hm ↦ mem_ofPred.2 (mem_ofPred.1 (hN m hm)).le
  rw [heq]
  exact IsGδ.iInter fun k ↦ IsGδ.iInter fun N ↦
    (isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦ (hC k).preimage (hg m)).isOpen_compl.isGδ

/-- Under a function of the first Baire class into a perfectly normal space (for instance a
pseudometrizable space), the preimage of a closed set is a `Gδ` set. -/
theorem IsBaireOne.isGδ_preimage {Y : Type*} [TopologicalSpace Y] [PerfectlyNormalSpace Y]
    {f : X → Y} (hf : IsBaireOne f) {s : Set Y} (hs : IsClosed s) : IsGδ (f ⁻¹' s) := by
  -- `s` is the zero set of a continuous real function `h`, and `h ∘ f` is of the first class
  obtain ⟨h, rfl, -⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.1 ‹_› s hs
  exact (h.continuous.comp_isBaireOne hf).isGδ_preimage_of_pseudoMetrizable isClosed_singleton

/-- On a normal space, a function with values in a space with the Tietze extension property (for
instance `ℝ`) is of the first Baire class if it is continuous on each member of a sequence of
closed sets, every point lying in all but finitely many of them. -/
theorem isBaireOne_of_continuousOn [NormalSpace X] {Y : Type v} [TopologicalSpace Y]
    [TietzeExtension.{u, v} Y] {f : X → Y} {C : ℕ → Set X} (hC : ∀ n, IsClosed (C n))
    (hf : ∀ n, ContinuousOn f (C n)) (hmem : ∀ x, ∀ᶠ n in atTop, x ∈ C n) : IsBaireOne f := by
  -- extend `f` from each `C n` to a continuous function on the whole space
  have hext (n : ℕ) : ∃ g : C(X, Y), ∀ x ∈ C n, g x = f x := by
    obtain ⟨g, hg⟩ :=
      ContinuousMap.exists_restrict_eq (hC n) ⟨(C n).domRestrict f, (hf n).domRestrict⟩
    exact ⟨g, fun x hx ↦ by
      simpa only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, domRestrict_apply]
        using DFunLike.congr_fun hg ⟨x, hx⟩⟩
  choose g hg using hext
  refine isBaireOne_iff.2 ⟨fun n ↦ g n, fun n ↦ (g n).continuous, fun x ↦ ?_⟩
  exact tendsto_const_nhds.congr' ((hmem x).mono fun n hn ↦ (hg n x hn).symm)

/-- The pointwise limit of a sequence `u` of real functions of the first Baire class is of the
first Baire class when successive terms differ by at most the terms of a summable sequence. -/
private theorem isBaireOne_of_tendsto_of_abs_sub_le {u : ℕ → X → ℝ} {f : X → ℝ} {b : ℕ → ℝ}
    (hu : ∀ k, IsBaireOne (u k)) (hb : Summable b) (hub : ∀ k x, |u (k + 1) x - u k x| ≤ b k)
    (hlim : ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (f x))) : IsBaireOne f := by
  -- the telescoping series of the differences sums to `f - u 0`
  have htel (x : X) : ∑' k, (u (k + 1) x - u k x) = f x - u 0 x := by
    have hs : Summable fun k ↦ u (k + 1) x - u k x :=
      Summable.of_norm_bounded hb fun k ↦ by simpa only [Real.norm_eq_abs] using hub k x
    refine tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ?_
    simp_rw [Finset.sum_range_sub (fun k ↦ u k x)]
    exact (hlim x).sub_const _
  -- continuous approximants `φ k m` of each `u k`, whose differences are truncated at `b k`
  choose φ hφ hφlim using fun k ↦ isBaireOne_iff.1 (hu k)
  set clamp : ℕ → ℝ → ℝ := fun k t ↦ max (-b k) (min (b k) t)
  have hc (k : ℕ) : Continuous (clamp k) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp (k : ℕ) (x : X) : clamp k (u (k + 1) x - u k x) = u (k + 1) x - u k x := by
    obtain ⟨h1, h2⟩ := abs_le.1 (hub k x)
    simp only [clamp, min_eq_right h2, max_eq_right h1]
  refine isBaireOne_iff.2
    ⟨fun m x ↦ φ 0 m x + ∑ k ∈ Finset.range m, clamp k (φ (k + 1) m x - φ k m x),
      fun m ↦ ?_, fun x ↦ ?_⟩
  · exact (hφ 0 m).add
      (continuous_finsetSum _ fun k _ ↦ (hc k).comp ((hφ (k + 1) m).sub (hφ k m)))
  -- Tannery's theorem, with the summable bound `|b k|`, gives the convergence of the sums
  have hterm (k : ℕ) : Tendsto (fun m ↦ (↑(Finset.range m) : Set ℕ).indicator
      (fun k ↦ clamp k (φ (k + 1) m x - φ k m x)) k) atTop (𝓝 (u (k + 1) x - u k x)) := by
    rw [← hclamp k x]
    refine (((hc k).tendsto _).comp ((hφlim (k + 1) x).sub (hφlim k x))).congr' ?_
    filter_upwards [eventually_gt_atTop k] with m hm
    rw [indicator_of_mem (Finset.mem_coe.2 (Finset.mem_range.2 hm)), Function.comp_apply]
  have hT := tendsto_tsum_of_dominated_convergence hb.abs hterm (Eventually.of_forall fun m k ↦ by
    by_cases hk : k ∈ (↑(Finset.range m) : Set ℕ)
    · simpa only [indicator_of_mem hk, Real.norm_eq_abs] using abs_neg_sup_inf_le (b k) _
    · simpa only [indicator_of_notMem hk, norm_zero] using abs_nonneg (b k))
  simp_rw [← sum_eq_tsum_indicator, htel x] at hT
  simpa only [add_sub_cancel] using (hφlim 0 x).add hT

/-- A uniform limit, along any filter, of real functions that are frequently of the first Baire
class is of the first Baire class. -/
theorem _root_.TendstoUniformly.isBaireOne {ι : Type*} {p : Filter ι} {F : ι → X → ℝ} {f : X → ℝ}
    (h : TendstoUniformly F f p) (hF : ∃ᶠ i in p, IsBaireOne (F i)) : IsBaireOne f := by
  -- functions `F (n k)` of the first Baire class within `2⁻ᵏ` of `f`
  have hsub (k : ℕ) : ∃ i, (∀ x, dist (f x) (F i x) < (1 / 2 : ℝ) ^ k) ∧ IsBaireOne (F i) :=
    ((Metric.tendstoUniformly_iff.1 h _ (by positivity)).and_frequently hF).exists
  choose n hn hnF using hsub
  refine isBaireOne_of_tendsto_of_abs_sub_le (u := fun k ↦ F (n k)) hnF
    (summable_geometric_two.mul_left 2) (fun k x ↦ ?_) (fun x ↦ ?_)
  · have h1 := hn (k + 1) x
    have h2 := hn k x
    rw [Real.dist_eq] at h1 h2
    have : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) k.le_succ
    calc |F (n (k + 1)) x - F (n k) x| = |(f x - F (n k) x) - (f x - F (n (k + 1)) x)| := by
          rw [sub_sub_sub_cancel_left]
      _ ≤ |f x - F (n k) x| + |f x - F (n (k + 1)) x| := abs_sub _ _
      _ ≤ 2 * (1 / 2) ^ k := by linarith
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)))
    rw [dist_comm]
    exact (hn k x).le

/-- On a normal space, a function `c ∘ φ` with `φ : X → ℕ` is of the first Baire class when each
fibre of `φ` is a countable union of closed sets, that is, has `Gδ` complement. -/
private theorem isBaireOne_comp_of_isGδ_compl_preimage [NormalSpace X] {Y : Type v}
    [TopologicalSpace Y] [TietzeExtension.{u, v} Y] (c : ℕ → Y) {φ : X → ℕ}
    (hφ : ∀ i, IsGδ (φ ⁻¹' {i})ᶜ) : IsBaireOne (c ∘ φ) := by
  -- write each fibre as a countable union of closed sets `L i j`
  have hL (i : ℕ) : ∃ L : ℕ → Set X, (∀ j, IsClosed (L j)) ∧ ⋃ j, L j = φ ⁻¹' {i} := by
    obtain ⟨L, hLc, hLu⟩ := (hφ i).exists_isClosed_iUnion_eq_compl
    exact ⟨L, hLc, by rw [hLu, compl_compl]⟩
  choose L hLc hLu using hL
  have hLφ {i j : ℕ} {x : X} (hx : x ∈ L i j) : φ x = i := by
    have hx' : x ∈ φ ⁻¹' {i} := by
      rw [← hLu i]
      exact mem_iUnion.2 ⟨j, hx⟩
    exact mem_singleton_iff.1 (mem_preimage.1 hx')
  -- `c ∘ φ` is continuous on each finite union `C N` of the closed sets `L i j`
  set L' : ℕ → Set X := fun p ↦ L (Nat.unpair p).1 (Nat.unpair p).2
  set C : ℕ → Set X := fun N ↦ ⋃ p ∈ Finset.range (N + 1), L' p
  refine isBaireOne_of_continuousOn (C := C) (fun N ↦ isClosed_biUnion_finset fun p _ ↦ hLc _ _)
    (fun N x _ ↦ ?_) (fun x ↦ ?_)
  · -- the closed sets of `C N` in the other fibres stay away from `x`
    set B := ⋃ q ∈ (Finset.range (N + 1)).filter (fun q ↦ (Nat.unpair q).1 ≠ φ x), L' q
    have hB : Bᶜ ∈ 𝓝 x := by
      refine (isClosed_biUnion_finset fun q _ ↦ hLc _ _).isOpen_compl.mem_nhds ?_
      simp only [mem_compl_iff, mem_iUnion₂, Finset.mem_filter, not_exists]
      exact fun q hq hxq ↦ hq.2 (hLφ hxq).symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hB, self_mem_nhdsWithin] with y hyB hyC
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hyC
    have hqi : (Nat.unpair q).1 = φ x := by
      by_contra hne
      exact hyB (mem_iUnion₂.2 ⟨q, Finset.mem_filter.2 ⟨hq, hne⟩, hyq⟩)
    simp only [Function.comp_apply, hLφ hyq, hqi]
  · have hx : x ∈ ⋃ j, L (φ x) j := by
      rw [hLu]
      exact mem_preimage.2 (mem_singleton _)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    filter_upwards [eventually_ge_atTop (Nat.pair (φ x) j)] with N hN
    refine mem_iUnion₂.2 ⟨Nat.pair (φ x) j, Finset.mem_range.2 (Nat.lt_succ_of_le hN), ?_⟩
    simpa only [L', Nat.unpair_pair] using hj

/-- Under a real function whose closed-set preimages are `Gδ`, on a perfectly normal space, the
function is within `ε` of a function of the first Baire class. -/
private theorem exists_isBaireOne_abs_sub_lt [PerfectlyNormalSpace X] {f : X → ℝ}
    (hf : ∀ s : Set ℝ, IsClosed s → IsGδ (f ⁻¹' s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : X → ℝ, IsBaireOne φ ∧ ∀ x, |f x - φ x| < ε := by
  classical
  -- the preimage of each interval `(ε (k - 1), ε (k + 1))` is a countable union of closed sets
  have hK (k : ℤ) : ∃ K : ℕ → Set X, (∀ i, IsClosed (K i)) ∧
      ⋃ i, K i = f ⁻¹' Ioo (ε * (k - 1)) (ε * (k + 1)) := by
    obtain ⟨K, hKc, hKu⟩ := (hf _ isOpen_Ioo.isClosed_compl).exists_isClosed_iUnion_eq_compl
    exact ⟨K, hKc, by rw [hKu, preimage_compl, compl_compl]⟩
  choose K hKc hKu using hK
  -- one sequence `E` listing all these closed sets, with the label `lab i` of its interval
  set lab : ℕ → ℤ := fun i ↦ Denumerable.ofNat ℤ (Nat.unpair i).1
  set E : ℕ → Set X := fun i ↦ K (lab i) (Nat.unpair i).2
  have hE (i : ℕ) : ∀ x ∈ E i, |f x - ε * lab i| < ε := by
    intro x hx
    have hx' : f x ∈ Ioo (ε * (lab i - 1)) (ε * (lab i + 1)) := by
      rw [← mem_preimage, ← hKu]
      exact mem_iUnion.2 ⟨_, hx⟩
    rw [abs_lt]
    constructor <;> nlinarith [hx'.1, hx'.2]
  have hEu (x : X) : ∃ i, x ∈ E i := by
    set k : ℤ := ⌊f x / ε⌋
    have hx : x ∈ ⋃ j, K k j := by
      rw [hKu]
      have h1 := Int.floor_le (f x / ε)
      have h2 := Int.lt_floor_add_one (f x / ε)
      rw [le_div_iff₀ hε] at h1
      rw [div_lt_iff₀ hε] at h2
      constructor <;> nlinarith
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    refine ⟨Nat.pair (Encodable.encode k) j, ?_⟩
    simpa only [E, lab, Nat.unpair_pair, Denumerable.ofNat_encode] using hj
  -- the step function `ε * lab i` on the `i`-th piece of the disjointified cover
  refine ⟨(fun i ↦ ε * lab i) ∘ fun x ↦ Nat.find (hEu x), ?_,
    fun x ↦ hE _ x (Nat.find_spec (hEu x))⟩
  refine isBaireOne_comp_of_isGδ_compl_preimage _ fun i ↦ ?_
  rw [preimage_find_eq_disjointed]
  exact isGδ_compl_disjointed (fun j ↦ (hKc _ _).isGδ) (fun j ↦ (hKc _ _).isOpen_compl.isGδ) i

/-- A real function on a perfectly normal space under which closed sets have `Gδ` preimages is of
the first Baire class. -/
theorem isBaireOne_of_isGδ_preimage [PerfectlyNormalSpace X] {f : X → ℝ}
    (hf : ∀ s : Set ℝ, IsClosed s → IsGδ (f ⁻¹' s)) : IsBaireOne f := by
  choose φ hφ hφf using fun k : ℕ ↦ exists_isBaireOne_abs_sub_lt hf (Nat.one_div_pos_of_nat
    (n := k) (α := ℝ))
  refine TendstoUniformly.isBaireOne (p := atTop) (F := φ)
    (Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_) (Frequently.of_forall hφ)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop N] with k hk x
  rw [Real.dist_eq]
  refine (hφf k x).trans_le (le_trans ?_ hN.le)
  exact Nat.one_div_le_one_div hk

/-- **The Lebesgue–Hausdorff theorem** (Kechris, Theorem (24.10)): a real function on a perfectly
normal space, for instance a metrizable space, is of the first Baire class if and only if the
preimage of every closed set under it is a `Gδ` set. -/
theorem isBaireOne_iff_isGδ_preimage [PerfectlyNormalSpace X] {f : X → ℝ} :
    IsBaireOne f ↔ ∀ s : Set ℝ, IsClosed s → IsGδ (f ⁻¹' s) :=
  ⟨fun hf _ hs ↦ hf.isGδ_preimage hs, isBaireOne_of_isGδ_preimage⟩

end TauCeti
