/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# Sums of a function of the increments of a càdlàg path along fine grids

Let `x : ℝ≥0 → E` be càdlàg and let `f : E → F` be continuous and vanish on the open ball of
radius `ε > 0` about `0`. Only the finitely many jumps of `x` of size at least `ε` in `(a, b]`
see `f`, so the sum `∑_{a < s ≤ b} f(x s - x (s-))` over the jumps of `x` is a finite sum.

Along a partition `a = u₀ ≤ u₁ ≤ ⋯ ≤ uₙ = b` whose mesh is small, the sum
`∑ᵢ f(x uᵢ₊₁ - x uᵢ)` of `f` over the increments of `x` is close to this sum of `f` over the jumps:
each large jump sits in its own cell, whose increment is close to the jump, and the increment over
every other cell is smaller than `ε`, so that `f` vanishes on it. In particular the sums along the
uniform grids `uᵢ = a + i (b - a) / n` converge to the sum over the jumps.

Applied to the paths of a Lévy process, this identifies `∑_{a < s ≤ b} f(ΔX_s)` as a limit of sums
of `f` over independent, identically distributed increments, whose expectations are computed by the
small-time behaviour of the law of `X_t`.

## Main results

* `IsCadlag.finite_Ioc_inter_support_jump`: the sum of `f` over the jumps in `(a, b]` has only
  finitely many nonzero terms.
* `IsCadlag.exists_pos_norm_sum_sub_finsum_mem_lt`: along every partition of `[a, b]` of mesh
  smaller than some `δ > 0`, the sum of `f` over the increments is within `η` of the sum of `f`
  over the jumps.
* `IsCadlag.tendsto_sum_grid`: along the uniform grids of `[a, b]` with `n` cells, the sums of `f`
  over the increments converge to the sum of `f` over the jumps.
-/

public section

open Filter Function Set Finset
open scoped NNReal Topology

namespace IsCadlag

/-- Let `f` vanish on the open ball of radius `ε > 0`. On a window `(a, b]`, only finitely many
jumps of a càdlàg path lie outside that ball, so `f` vanishes on the jumps at all but finitely many
times: the sum `∑ᶠ s ∈ Ioc a b, f (x s - leftLim x s)` over the jumps is a finite sum. -/
theorem finite_Ioc_inter_support_jump {X E F : Type*} [ConditionallyCompleteLinearOrderBot X]
    [TopologicalSpace X] [OrderTopology X] [SeminormedAddCommGroup E] [Zero F] {x : X → E}
    (hx : IsCadlag x) {f : E → F} {ε : ℝ} (hε : 0 < ε) (hf0 : ∀ y, ‖y‖ < ε → f y = 0)
    (a b : X) :
    (Ioc a b ∩ support fun s ↦ f (x s - leftLim x s)).Finite := by
  refine (hx.finite_setOf_dist_leftLim_gt (half_pos hε) b).subset fun s ⟨hs, hfs⟩ ↦ ⟨hs.2, ?_⟩
  rw [dist_eq_norm']
  exact (half_lt_self hε).trans_le (not_lt.1 fun hlt ↦ hfs (hf0 _ hlt))

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {x : ℝ≥0 → E}

/-- Let `J` contain every jump in `(a, b]` larger than `ε / 2`, and let `(u, v] ⊆ (a, b]` be a cell
holding at most one point of `J`, over which the increment of `x` is smaller than `ε` as soon as
every jump in the cell is at most `ε / 2`. Then the value of `f` at the increment is the sum of that
value over the points of `J` in the cell: if the cell holds no such point, `f` vanishes at the
increment. -/
private theorem apply_eq_sum_filter {f : E → F} {ε : ℝ} (hf0 : ∀ y, ‖y‖ < ε → f y = 0)
    {a b u v : ℝ≥0} {J : Finset ℝ≥0}
    (hJ : ∀ s ∈ Ioc a b, ε / 2 < ‖x s - leftLim x s‖ → s ∈ J)
    (hsmall : (∀ p ∈ Ioc u v, ‖x p - leftLim x p‖ ≤ ε / 2) → ‖x v - x u‖ < ε)
    (hgap : ∀ s ∈ J, ∀ t ∈ J, s ≠ t → (v : ℝ) - u < dist s t) (hau : a ≤ u) (hvb : v ≤ b) :
    f (x v - x u) = ∑ s ∈ J with s ∈ Ioc u v, f (x v - x u) := by
  have hcard : (J.filter (· ∈ Ioc u v)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun s hs t ht ↦ by_contra fun hst ↦ ?_
    obtain ⟨hsJ, hs₁, hs₂⟩ := Finset.mem_filter.1 hs
    obtain ⟨htJ, ht₁, ht₂⟩ := Finset.mem_filter.1 ht
    have h := hgap s hsJ t htJ hst
    have : (u : ℝ) < s := NNReal.coe_lt_coe.2 hs₁
    have : (u : ℝ) < t := NNReal.coe_lt_coe.2 ht₁
    have : (s : ℝ) ≤ v := NNReal.coe_le_coe.2 hs₂
    have : (t : ℝ) ≤ v := NNReal.coe_le_coe.2 ht₂
    have hst' : |(s : ℝ) - t| < v - u := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    rw [NNReal.dist_eq] at h
    linarith
  rw [Finset.sum_const]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h | h
  · rw [h, zero_smul]
    refine hf0 _ (hsmall fun p hp ↦ not_lt.1 fun hp' ↦ ?_)
    exact Finset.card_ne_zero.2 ⟨p, Finset.mem_filter.2
      ⟨hJ p ⟨hau.trans_lt hp.1, hp.2.trans hvb⟩ hp', hp⟩⟩ h
  · rw [h, one_smul]

/-- Let `J` be the set of jumps in `(a, b]` larger than `ε / 2`, and let `a = u 0 ≤ ⋯ ≤ u n = b` be
a partition whose cells are shorter than `δ`, where `δ` separates the points of `J`, is small enough
for the estimate of the increment near each point of `J` to within `ρ`, and for the increment over
a cell without jumps larger than `ε / 2` to be smaller than `ε`. If increments within `ρ` of a jump
in `J` give values of `f` within `η'` of its value, the sum of `f` over the increments is within
`J.card * η'` of the sum of `f` over the jumps in `J`. -/
private theorem norm_sum_sub_sum_le {f : E → F} {ε ρ η' : ℝ} (hf0 : ∀ y, ‖y‖ < ε → f y = 0)
    {a b δ : ℝ≥0} {J : Finset ℝ≥0}
    (hmemJ : ∀ s, s ∈ J ↔ s ∈ Ioc a b ∧ ε / 2 < ‖x s - leftLim x s‖)
    (hcont : ∀ s ∈ J, ∀ y, ‖y - (x s - leftLim x s)‖ < ρ →
      ‖f y - f (x s - leftLim x s)‖ < η')
    (hloc : ∀ s ∈ J, ∀ u v, u ≤ v → dist u s < δ → dist v s < δ → s ∈ Ioc u v →
      ‖x v - x u - (x s - leftLim x s)‖ < ρ)
    (hsmall : ∀ u v, u ≤ v → v ≤ b → v - u < δ →
      (∀ p ∈ Ioc u v, ‖x p - leftLim x p‖ ≤ ε / 2) → ‖x v - x u‖ < ε)
    (hgap : ∀ s ∈ J, ∀ t ∈ J, s ≠ t → (δ : ℝ) < dist s t)
    {n : ℕ} {u : ℕ → ℝ≥0} (hu : Monotone u) (hu0 : u 0 = a) (hun : u n = b)
    (hmesh : ∀ i < n, u (i + 1) - u i < δ) :
    ‖∑ i ∈ range n, f (x (u (i + 1)) - x (u i)) - ∑ s ∈ J, f (x s - leftLim x s)‖ ≤
      J.card * η' := by
  classical
  have hmesh' (i : ℕ) (hi : i < n) : (u (i + 1) : ℝ) - u i < δ := by
    rw [← NNReal.coe_sub (hu i.le_succ)]
    exact_mod_cast hmesh i hi
  -- Each cell contributes the value of `f` at its increment once for each point of `J` it holds.
  have h₁ : ∑ i ∈ range n, f (x (u (i + 1)) - x (u i)) =
      ∑ s ∈ J, ∑ i ∈ range n with s ∈ Ioc (u i) (u (i + 1)), f (x (u (i + 1)) - x (u i)) := by
    rw [Finset.sum_congr rfl fun i hi ↦ apply_eq_sum_filter hf0
      (fun s hs h ↦ (hmemJ s).2 ⟨hs, h⟩)
      (hsmall _ _ (hu i.le_succ) (hun ▸ hu (Finset.mem_range.1 hi))
        (hmesh i (Finset.mem_range.1 hi)))
      (fun s hs t ht hst ↦ (hmesh' i (Finset.mem_range.1 hi)).trans (hgap s hs t ht hst))
      (hu0 ▸ hu (Nat.zero_le i)) (hun ▸ hu (Finset.mem_range.1 hi))]
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  -- Each point of `J` lies in exactly one cell, whose increment is close to its jump.
  have h₂ (s : ℝ≥0) (hs : s ∈ J) : ‖∑ i ∈ range n with s ∈ Ioc (u i) (u (i + 1)),
      f (x (u (i + 1)) - x (u i)) - f (x s - leftLim x s)‖ ≤ η' := by
    obtain ⟨i, hin, hsi⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc (τ := u) (n := n) (t := s)
      (by rw [hu0, hun]; exact ((hmemJ s).1 hs).1)
    have hi : ((range n).filter fun j ↦ s ∈ Ioc (u j) (u (j + 1))) = {i} := by
      refine Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 hin, hsi⟩, fun j hj ↦ by_contra fun hji ↦ ?_⟩
      obtain ⟨hjn, hsj⟩ := Finset.mem_filter.1 hj
      exact (hu.monotoneOn _).notMem_Ioc_of_mem_Ioc_of_ne (Finset.mem_range.1 hjn) hin hji hsi hsj
    rw [hi, Finset.sum_singleton]
    have hm := hmesh' i hin
    have : (u i : ℝ) < s := NNReal.coe_lt_coe.2 hsi.1
    have : (s : ℝ) ≤ u (i + 1) := NNReal.coe_le_coe.2 hsi.2
    refine (hcont s hs _ (hloc s hs (u i) (u (i + 1)) (hu i.le_succ) ?_ ?_ hsi)).le <;>
      rw [NNReal.dist_eq, abs_sub_lt_iff] <;> constructor <;> linarith
  rw [h₁, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_card_nsmul J _ η' h₂)

/-- **Sums along fine partitions.** Let `x` be càdlàg and `f` continuous, vanishing on the open
ball of radius `ε > 0`. For every `η > 0` there is `δ > 0` such that along every partition
`a = u 0 ≤ u 1 ≤ ⋯ ≤ u n = b` of mesh smaller than `δ`, the sum of `f` over the increments of `x`
is within `η` of the sum `∑ᶠ s ∈ (a, b], f (x s - x (s-))` of `f` over the jumps of `x`. -/
theorem exists_pos_norm_sum_sub_finsum_mem_lt (hx : IsCadlag x) {f : E → F} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) (hf0 : ∀ y, ‖y‖ < ε → f y = 0) (a b : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (n : ℕ) (u : ℕ → ℝ≥0), Monotone u → u 0 = a → u n = b →
      (∀ i < n, u (i + 1) - u i < δ) →
      ‖∑ i ∈ range n, f (x (u (i + 1)) - x (u i)) -
        ∑ᶠ s ∈ Ioc a b, f (x s - leftLim x s)‖ < η := by
  classical
  -- `J`: the jumps in `(a, b]` larger than `ε / 2`, finitely many.
  set J : Finset ℝ≥0 :=
    (hx.finite_setOf_dist_leftLim_gt (half_pos hε) b).toFinset.filter (a < ·) with hJdef
  have hmemJ (s : ℝ≥0) : s ∈ J ↔ s ∈ Ioc a b ∧ ε / 2 < ‖x s - leftLim x s‖ := by
    simp only [hJdef, Finset.mem_filter, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioc,
      dist_eq_norm']
    tauto
  -- Only the jumps in `J` contribute to the sum over the jumps.
  have hfin : ∑ᶠ s ∈ Ioc a b, f (x s - leftLim x s) = ∑ s ∈ J, f (x s - leftLim x s) := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun s ↦ ?_)
    simp only [mem_inter_iff, mem_support, Finset.mem_coe, hmemJ]
    refine ⟨fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    exact (half_lt_self hε).trans_le (not_lt.1 fun hlt ↦ h.2 (hf0 _ hlt))
  -- `ρ`: increments within `ρ` of a jump in `J` give values of `f` within `η'` of its value.
  set η' := η / (J.card + 1) with hη'
  obtain ⟨ρ, hcont, hρ⟩ : ∃ ρ : ℝ, (∀ s ∈ J, ∀ y, ‖y - (x s - leftLim x s)‖ < ρ →
      ‖f y - f (x s - leftLim x s)‖ < η') ∧ 0 < ρ := by
    refine (((Finset.eventually_all J).2 fun s _ ↦ ?_).and self_mem_nhdsWithin).exists
      (f := 𝓝[>] (0 : ℝ))
    obtain ⟨ρ₀, hρ₀, h⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := x s - leftLim x s))
      η' (div_pos hη (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ hρ y hy
    rw [← dist_eq_norm] at hy ⊢
    exact h (hy.trans hρ.2)
  -- `δ`: small enough for the local estimates at the points of `J`, for the estimate away from
  -- large jumps, and to separate the points of `J`.
  choose r hr0 hr using fun p ↦ hx.exists_pos_norm_sub_lt p hρ
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := hx.exists_pos_dist_lt_add 0 b (half_pos hε)
  simp only [dist_eq_norm'] at hδ₀'
  have hev (c : ℝ) (hc : 0 < c) : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, (δ : ℝ) < c :=
    nhdsWithin_le_nhds ((NNReal.continuous_coe.tendsto 0).eventually
      (eventually_lt_nhds (by simpa using hc)))
  obtain ⟨δ, ⟨⟨hδδ₀, hδr⟩, hgap⟩, hδ⟩ : ∃ δ : ℝ≥0, (((δ : ℝ) < δ₀ ∧ ∀ s ∈ J, (δ : ℝ) < r s) ∧
      ∀ s ∈ J, ∀ t ∈ J, s ≠ t → (δ : ℝ) < dist s t) ∧ 0 < δ := by
    refine ((((hev _ (by exact_mod_cast hδ₀)).and ((Finset.eventually_all J).2 fun s _ ↦
      hev _ (hr0 s))).and ((Finset.eventually_all J).2 fun s _ ↦
      (Finset.eventually_all J).2 fun t _ ↦ ?_)).and self_mem_nhdsWithin).exists
    by_cases hst : s = t
    · exact Eventually.of_forall fun _ h ↦ absurd hst h
    · exact (hev _ (dist_pos.2 hst)).mono fun _ h _ ↦ h
  refine ⟨δ, hδ, fun n u hu hu0 hun hmesh ↦ hfin ▸ ?_⟩
  refine (norm_sum_sub_sum_le hf0 hmemJ hcont
    (fun s hs u v huv hus hvs ↦ (hr s u v huv (hus.trans (hδr s hs)) (hvs.trans (hδr s hs))).1)
    (fun u v huv hvb hvu h ↦ by linarith [hδ₀' u v zero_le huv hvb (by
      rw [NNReal.dist_eq, ← NNReal.coe_sub huv, NNReal.abs_eq]
      exact (NNReal.coe_lt_coe.2 hvu).trans hδδ₀) (ε / 2) (half_pos hε).le h])
    hgap hu hu0 hun hmesh).trans_lt ?_
  rw [hη', mul_div_assoc', div_lt_iff₀ (by positivity)]
  linarith

/-- **Sums along uniform grids.** Let `x` be càdlàg and `f` continuous, vanishing on the open ball
of radius `ε > 0`. Along the uniform grids `a + i (b - a) / n`, `i ≤ n`, of `[a, b]`, the sums of
`f` over the increments of `x` converge to the sum `∑ᶠ s ∈ (a, b], f (x s - x (s-))` of `f` over
the jumps of `x`. -/
theorem tendsto_sum_grid (hx : IsCadlag x) {f : E → F} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε)
    (hf0 : ∀ y, ‖y‖ < ε → f y = 0) {a b : ℝ≥0} (hab : a ≤ b) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ range n,
        f (x (a + (i + 1) * ((b - a) / n)) - x (a + i * ((b - a) / n)))) atTop
      (𝓝 (∑ᶠ s ∈ Ioc a b, f (x s - leftLim x s))) := by
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  obtain ⟨δ, hδ, h⟩ := hx.exists_pos_norm_sum_sub_finsum_mem_lt hf hε hf0 a b hη
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (b - a)).eventually (gt_mem_nhds hδ),
    eventually_ge_atTop 1] with n hn hn1
  have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have := h n (fun i : ℕ ↦ a + i * ((b - a) / n)) (fun i j hij ↦ by dsimp only; gcongr) (by simp)
    (by rw [mul_div_cancel₀ _ hn0, add_tsub_cancel_of_le hab]) fun i _ ↦ by
      rwa [Nat.cast_succ, add_mul, one_mul, ← add_assoc, add_tsub_cancel_left]
  simpa [dist_eq_norm, Nat.cast_succ] using this

end IsCadlag
