/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Topology.Baire.BaireOne
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Separation.PerfectlyNormal
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.Topology.Semicontinuity.KatetovTong

/-!
# The Lebesgue–Hausdorff theorem

A real function on a normal space (for instance a metrizable space) is of the first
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
* `TauCeti.isBaireOne_iff_isGδ_preimage` (**Lebesgue–Hausdorff theorem**): on a normal
  space, a real function is of the first Baire class if and only if closed sets have `Gδ`
  preimages under it.

## Method

For the forward direction, a closed set of a perfectly normal space is the zero set of a continuous
real function, which reduces the claim to real functions. If `gₙ → f` pointwise with `gₙ`
continuous and `s` is closed, then
`f x ∈ s` exactly when, for every `k`, the points `gₙ x` are not eventually at extended distance at
least `1 / k` from `s`; this describes `f ⁻¹' s` as a countable intersection of open sets.

For the other direction it suffices that the preimages of closed half-lines are `G_δ` sets
(`TauCeti.isBaireOne_of_isGδ_preimage_Iic_of_Ici`). For every rational `q`, `{q < f}` is then a
countable union of closed sets, so `f` is the limit of an increasing sequence of upper
semicontinuous functions `φ n` (`TauCeti.exists_monotone_upperSemicontinuous_tendsto`), and by
symmetry of a decreasing sequence of lower semicontinuous functions `ψ n`. As `φ n ≤ f ≤ ψ n`, the
Katětov–Tong theorem gives a continuous function between `φ n` and `ψ n`, and these functions
converge to `f`. This differs from the proof of Kechris, which approximates `f` uniformly by
functions with finitely many values.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer,
  1995, Theorem (24.10), p. 192, for separable metrizable spaces.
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
    · simpa only [indicator_of_mem hk, Real.norm_eq_abs] using abs_max_min_le (b k) _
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

/-- If the closed sets `K i` cover `X` and `q i < f` on `K i`, then `f` has an upper semicontinuous
minorant: at `x` its value is the minimum of `q 0, …, q n`, where `n` is the first index with
`x ∈ K n`. -/
private theorem exists_upperSemicontinuous_le {f : X → ℝ} {K : ℕ → Set X} (hK : ∀ i, IsClosed (K i))
    (hcov : ∀ x, ∃ i, x ∈ K i) {q : ℕ → ℝ} (hq : ∀ i, ∀ x ∈ K i, q i < f x) :
    ∃ φ : X → ℝ, UpperSemicontinuous φ ∧ φ ≤ f := by
  classical
  refine ⟨fun x ↦ -partialSups (-q) (Nat.find (hcov x)), fun x c hc ↦ ?_, fun x ↦ ?_⟩
  · -- near `x` the first index is at least that of `x`
    have hopen : IsOpen (⋂ i ∈ Finset.range (Nat.find (hcov x)), (K i)ᶜ) :=
      isOpen_biInter_finset fun i _ ↦ (hK i).isOpen_compl
    filter_upwards [hopen.mem_nhds (mem_iInter₂.2 fun i hi ↦
      Nat.find_min (hcov x) (Finset.mem_range.1 hi))] with y hy
    refine (neg_le_neg ((partialSups (-q)).monotone (not_lt.1 fun h ↦ ?_))).trans_lt hc
    exact mem_iInter₂.1 hy _ (Finset.mem_range.2 h) (Nat.find_spec (hcov y))
  · exact (neg_le.1 (le_partialSups (-q) (Nat.find (hcov x)))).trans
      (hq _ x (Nat.find_spec (hcov x))).le

/-- A real function `f` with `G_δ` sublevel sets `{f ≤ c}` is the pointwise limit of an increasing
sequence of upper semicontinuous functions. -/
theorem exists_monotone_upperSemicontinuous_tendsto {f : X → ℝ}
    (hf : ∀ c, IsGδ (f ⁻¹' Iic c)) : ∃ φ : ℕ → X → ℝ, Monotone φ ∧
      (∀ n, UpperSemicontinuous (φ n)) ∧ ∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 (f x)) := by
  classical
  -- closed sets `K i` with `q i < f` on `K i`, such that the `K i` with `q i = r` cover `{r < f}`
  choose V hV hVf using fun c ↦ (hf c).eq_iInter_nat
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℕ)
  let q (i : ℕ) : ℝ := (e i).1
  let K (i : ℕ) : Set X := (V (q i) (e i).2)ᶜ
  have hK (i : ℕ) : IsClosed (K i) := (hV _ _).isClosed_compl
  have hq (i : ℕ) (x : X) (hx : x ∈ K i) : q i < f x :=
    not_le.1 fun h ↦ hx (mem_iInter.1 ((hVf (q i)).subset h) _)
  have hex {x : X} {b : ℝ} (hb : b < f x) : ∃ i, x ∈ K i ∧ b < q i := by
    obtain ⟨r, hbr, hrf⟩ := exists_rat_btwn hb
    obtain ⟨k, hk⟩ := not_forall.1 (mt mem_iInter.2 fun h ↦ not_le.2 hrf ((hVf r).superset h))
    obtain ⟨i, hi⟩ := he (r, k)
    exact ⟨i, by simpa [K, q, hi] using hk, by simpa [q, hi] using hbr⟩
  obtain ⟨φ₀, hφ₀, hφ₀f⟩ := exists_upperSemicontinuous_le hK
    (fun x ↦ (hex (sub_one_lt (f x))).imp fun _ h ↦ h.1) hq
  -- the largest function that is `φ₀` off `K i` and at least `q i` on `K i`
  let T (i : ℕ) (x : X) : ℝ := if x ∈ K i then max (q i) (φ₀ x) else φ₀ x
  have hT (i : ℕ) : UpperSemicontinuous (T i) := fun x c hc ↦ by
    by_cases hx : x ∈ K i
    · simp only [T, hx, ite_true, max_lt_iff] at hc
      filter_upwards [hφ₀ x c hc.2] with y hy
      by_cases hy' : y ∈ K i <;> simp [T, hy', hy, hc.1]
    · simp only [T, hx, ite_false] at hc
      filter_upwards [hφ₀ x c hc, (hK i).isOpen_compl.mem_nhds hx] with y hy hy'
      simpa [T, notMem_of_mem_compl hy'] using hy
  have hTf (i : ℕ) (x : X) : T i x ≤ f x := by
    by_cases hx : x ∈ K i
    · simpa [T, hx] using ⟨(hq i x hx).le, hφ₀f x⟩
    · simpa [T, hx] using hφ₀f x
  refine ⟨partialSups T, (partialSups T).monotone, fun n ↦ ?_, fun x ↦ ?_⟩
  · induction n with
    | zero => simpa using hT 0
    | succ n ih =>
      rw [← Order.succ_eq_add_one, partialSups_succ]
      exact ih.sup (hT _)
  · refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ .of_forall fun n ↦
      (partialSups_le T n f (fun i _ ↦ hTf i) x).trans_lt hb⟩
    obtain ⟨i, hi, hbi⟩ := hex hb
    have hTi : q i ≤ T i x := by simp [T, hi]
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (hbi.trans_le hTi).trans_le (le_partialSups_of_le T hn x)

/-- A real function on a normal space is of the first Baire class if the preimages of the closed
half-lines are `G_δ` sets. -/
theorem isBaireOne_of_isGδ_preimage_Iic_of_Ici [NormalSpace X] {f : X → ℝ}
    (hIic : ∀ c, IsGδ (f ⁻¹' Iic c)) (hIci : ∀ c, IsGδ (f ⁻¹' Ici c)) : IsBaireOne f := by
  obtain ⟨φ, hφm, hφ, hφlim⟩ := exists_monotone_upperSemicontinuous_tendsto hIic
  obtain ⟨ψ, hψm, hψ, hψlim⟩ := exists_monotone_upperSemicontinuous_tendsto (f := -f)
    fun c ↦ by simpa [preimage, Iic, Ici, neg_le] using hIci (-c)
  -- a continuous function between `φ n ≤ f` and `-ψ n ≥ f`
  have hle (n : ℕ) : φ n ≤ -ψ n := fun x ↦
    ((hφm.apply₂ x).ge_of_tendsto (hφlim x) n).trans
      (le_neg.1 ((hψm.apply₂ x).ge_of_tendsto (hψlim x) n))
  choose g hφg hgψ using fun n ↦ (hφ n).exists_continuousMap_between
    (continuous_neg.comp_upperSemicontinuous_antitone (hψ n) fun _ _ h ↦ neg_le_neg h) (hle n)
  refine isBaireOne_iff.2 ⟨fun n ↦ g n, fun n ↦ (g n).continuous, fun x ↦ ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hφlim x) (by simpa using (hψlim x).neg)
    (fun n ↦ hφg n x) (fun n ↦ hgψ n x)

/-- A real function on a normal space under which closed sets have `Gδ` preimages is of
the first Baire class. -/
theorem isBaireOne_of_isGδ_preimage [NormalSpace X] {f : X → ℝ}
    (hf : ∀ s : Set ℝ, IsClosed s → IsGδ (f ⁻¹' s)) : IsBaireOne f :=
  isBaireOne_of_isGδ_preimage_Iic_of_Ici (fun _ ↦ hf _ isClosed_Iic) fun _ ↦ hf _ isClosed_Ici

/-- **The Lebesgue–Hausdorff theorem** (Kechris, Theorem (24.10)): a real function on a normal
space, for instance a metrizable space, is of the first Baire class if and only if the
preimage of every closed set under it is a `Gδ` set. -/
theorem isBaireOne_iff_isGδ_preimage [NormalSpace X] {f : X → ℝ} :
    IsBaireOne f ↔ ∀ s : Set ℝ, IsClosed s → IsGδ (f ⁻¹' s) :=
  ⟨fun hf _ hs ↦ hf.isGδ_preimage hs, isBaireOne_of_isGδ_preimage⟩

end TauCeti
