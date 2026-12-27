/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Order.Cadlag.ClosedRelation

/-!
# Convergence in variation

Let `ℓ N` be functions on a linear order with values in a seminormed group. If the variations of
`ℓ M - ℓ N` on a set `s` tend to `0` as `N ≤ M` tend to infinity and `ℓ N` is a Cauchy sequence at
one point of `s`, then it is a Cauchy sequence at every point of `s`
(`Filter.Tendsto.cauchySeq_of_eVariationOn_sub_le`). If moreover the `ℓ N` have a pointwise limit
on `s`, which is automatic when the group is complete, then they converge to it in variation on `s`
(`eVariationOn_sub_le_of_tendsto`), and the limit is continuous within `s` at the points of `s` at
which the `ℓ N` are (`Filter.Tendsto.continuousWithinAt_of_eVariationOn_sub`).

The rest of the file applies this to paths whose increments satisfy the *Cauchy estimate*

`‖(ℓ M t - ℓ N t) - (ℓ M s - ℓ N s)‖ ≤ 2 * √((h t - h s) * (k N t - k N s)) + (k N t - k N s)`

for `s ≤ t` and `N ≤ M`, where `h` and `k N` are nondecreasing and the increments of `k N` tend to
`0`. This is the estimate satisfied by a quadratic quantity: if `q` is a bounded bilinear map of
norm at most `1`, then `‖q (x + y) (x + y) - q x x‖ ≤ 2 ‖x‖ ‖y‖ + ‖y‖ ^ 2`, and summing over the
cells of a partition gives the increments of `h` for `‖x‖ ^ 2` and those of `k N` for `‖y‖ ^ 2`. The
finite-dimensional compressions of the tensor quadratic variation of a Hilbert-valued semimartingale
almost surely have such paths. By the Cauchy–Schwarz inequality the variation of `ℓ M - ℓ N` on
`[a, b]` is at most the right-hand side at `s = a`, `t = b`
(`MonotoneOn.eVariationOn_Icc_le_of_dist_le_sqrt`). By the inequality of arithmetic and geometric
means its increments are also bounded by those of the nondecreasing function
`ε * h + (1 + ε⁻¹) * k N`, for every `ε > 0` (`dist_le_sub_of_dist_le_sqrt`).

## Main statements

* `exists_tendsto_eVariationOn_sub`: let `ℓ N` be right-continuous paths in a complete space, on a
  time order with a least element `⊥`, which form a Cauchy sequence at `⊥` and satisfy the Cauchy
  estimate at the points of a set `D` approximating every time from the right, with `h` and `k N`
  nondecreasing and right-continuous and `k N T - k N ⊥` tending to `0` for `T` in `D`. Then they
  converge, at every time and in variation on every `(-∞, t]`, to a right-continuous path.
* `MonotoneOn.eVariationOn_sub_le_of_norm_sub_sub_le`: if paths `ℓ N` satisfying the Cauchy estimate
  on `[a, b]` converge pointwise there, an explicit bound of the variation on `[a, b]` of the
  difference between the limit and `ℓ N`.

## Provenance

The statements about the Cauchy estimate follow brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Ito/TraceQuadVariation.lean` by Rémy Degenne, declarations
`norm_sub_sub_le_of_forall_mem_denseSet`, `cauchySeq_of_norm_sub_sub_le` and
`tendsto_eVariationOn_sub_of_norm_sub_sub_le`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace TauCeti

variable {α κ E : Type*} [LinearOrder α]

/-! ### Sequences which are Cauchy in variation -/

section CauchyInVariation

/-- If the variations of `ℓ M - ℓ N` on `s` are at most `C` for `M ≥ N`, then so is the variation of
`L - ℓ N`, where `L` is the pointwise limit of the `ℓ M` on `s`. -/
theorem eVariationOn_sub_le_of_tendsto [PseudoEMetricSpace E] [Sub E] [ContinuousSub E]
    [Preorder κ] [IsDirectedOrder κ] {ℓ : κ → α → E} {L : α → E} {s : Set α} {N : κ} {C : ℝ≥0∞}
    (hℓ : ∀ M, N ≤ M → eVariationOn (ℓ M - ℓ N) s ≤ C)
    (hL : ∀ x ∈ s, Tendsto (fun M ↦ ℓ M x) atTop (𝓝 (L x))) :
    eVariationOn (L - ℓ N) s ≤ C := by
  have : Nonempty κ := ⟨N⟩
  simpa using eVariationOn_le_liminf_of_eventually_le (f := L - ℓ N) (u := fun _ ↦ C)
    ((eventually_ge_atTop N).mono hℓ) fun x hx ↦ (hL x hx).sub_const (ℓ N x)

variable [SeminormedAddCommGroup E] {ℓ : κ → α → E} {L : α → E} {s : Set α} {x y : α}

/-- If the variations of `ℓ M - ℓ N` on `s` tend to `0` as `N ≤ M` tend to infinity and `ℓ N` is a
Cauchy sequence at one point of `s`, then it is a Cauchy sequence at every point of `s`. -/
theorem _root_.Filter.Tendsto.cauchySeq_of_eVariationOn_sub_le [SemilatticeSup κ] {b : κ → ℝ≥0∞}
    (hb : Tendsto b atTop (𝓝 0)) (hℓ : ∀ N M, N ≤ M → eVariationOn (ℓ M - ℓ N) s ≤ b N)
    (hx : x ∈ s) (hy : y ∈ s) (h : CauchySeq fun N ↦ ℓ N x) : CauchySeq fun N ↦ ℓ N y := by
  have : Nonempty κ := h.nonempty
  suffices h' : CauchySeq fun N ↦ ℓ N y - ℓ N x by
    simpa [Pi.add_def] using h'.add h
  refine EMetric.cauchySeq_iff'.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (hb.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, fun M hM ↦ lt_of_le_of_lt ?_ hN⟩
  calc edist (ℓ M y - ℓ M x) (ℓ N y - ℓ N x) = edist ((ℓ M - ℓ N) y) ((ℓ M - ℓ N) x) := by
        rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]
    _ ≤ b N := (eVariationOn.edist_le _ hy hx).trans (hℓ N M hM)

/-- If the `ℓ N` converge to `L` in variation on `s`, then `L` is continuous within `s` at every
point of `s` at which the `ℓ N` are. -/
theorem _root_.Filter.Tendsto.continuousWithinAt_of_eVariationOn_sub [TopologicalSpace α]
    {l : Filter κ} (hL : Tendsto (fun N ↦ eVariationOn (L - ℓ N) s) l (𝓝 0)) (hx : x ∈ s)
    (hℓ : ∃ᶠ N in l, ContinuousWithinAt (ℓ N) s x) : ContinuousWithinAt L s x := by
  refine continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt hx fun u hu ↦ ?_
  obtain ⟨ε, hε, hεu⟩ := mem_uniformity_edist.1 hu
  obtain ⟨N, hN, hNε⟩ := (hℓ.and_eventually (hL.eventually (gt_mem_nhds hε))).exists
  -- `ℓ N`, translated so that it agrees with `L` at `x`, is uniformly close to `L` on `s`.
  refine ⟨s, self_mem_nhdsWithin, fun y ↦ ℓ N y + (L x - ℓ N x), hN.add_const _,
    fun y hy ↦ hεu (lt_of_le_of_lt ?_ hNε)⟩
  calc edist (L y) (ℓ N y + (L x - ℓ N x)) = edist ((L - ℓ N) y) ((L - ℓ N) x) := by
        rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, Pi.sub_apply, Pi.sub_apply, sub_sub]
    _ ≤ eVariationOn (L - ℓ N) s := eVariationOn.edist_le _ hy hx

end CauchyInVariation

/-! ### The Cauchy estimate -/

/-- If the increments of `f` on `[a, b]` satisfy
`dist (f x) (f y) ≤ 2 * √((h y - h x) * (k y - k x)) + (k y - k x)` with `h` and `k` nondecreasing,
then the variation of `f` on `[a, b]` satisfies the same bound. -/
theorem _root_.MonotoneOn.eVariationOn_Icc_le_of_dist_le_sqrt [PseudoMetricSpace E]
    {f : α → E} {h k : α → ℝ} {a b : α} (hh : MonotoneOn h (Icc a b)) (hk : MonotoneOn k (Icc a b))
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      dist (f x) (f y) ≤ 2 * √((h y - h x) * (k y - k x)) + (k y - k x)) :
    eVariationOn f (Icc a b) ≤
      ENNReal.ofReal (2 * √((h b - h a) * (k b - k a)) + (k b - k a)) := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  have hab : a ≤ b := (hus 0).1.trans (hus 0).2
  have hh' (i : ℕ) : 0 ≤ h (u (i + 1)) - h (u i) :=
    sub_nonneg.2 (hh (hus i) (hus _) (hu i.le_succ))
  have hk' (i : ℕ) : 0 ≤ k (u (i + 1)) - k (u i) :=
    sub_nonneg.2 (hk (hus i) (hus _) (hu i.le_succ))
  -- The increments of a monotone function along `u` add up to at most its increment on `[a, b]`.
  have hsum {g : α → ℝ} (hg : MonotoneOn g (Icc a b)) :
      ∑ i ∈ Finset.range n, (g (u (i + 1)) - g (u i)) ≤ g b - g a := by
    rw [Finset.sum_range_sub fun i ↦ g (u i)]
    exact sub_le_sub (hg (hus n) (right_mem_Icc.2 hab) (hus n).2)
      (hg (left_mem_Icc.2 hab) (hus 0) (hus 0).1)
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal
          (2 * √((h (u (i + 1)) - h (u i)) * (k (u (i + 1)) - k (u i)))
            + (k (u (i + 1)) - k (u i))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [edist_comm, edist_dist]
        exact ENNReal.ofReal_le_ofReal (hf _ (hus i) _ (hus _) (hu i.le_succ))
    _ = ENNReal.ofReal (2 * ∑ i ∈ Finset.range n,
          √(h (u (i + 1)) - h (u i)) * √(k (u (i + 1)) - k (u i))
            + ∑ i ∈ Finset.range n, (k (u (i + 1)) - k (u i))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ add_nonneg (by positivity) (hk' i),
          Finset.sum_add_distrib, Finset.mul_sum]
        simp_rw [Real.sqrt_mul (hh' _)]
    _ ≤ ENNReal.ofReal (2 * √((h b - h a) * (k b - k a)) + (k b - k a)) := by
        rw [Real.sqrt_mul (sub_nonneg.2 (hh (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab))]
        grw [Real.sum_sqrt_mul_sqrt_le _ hh' hk', hsum hh, hsum hk]

omit [LinearOrder α] in
/-- If an increment of `f` satisfies
`dist (f x) (f y) ≤ 2 * √((h y - h x) * (k y - k x)) + (k y - k x)` with `h x ≤ h y` and
`k x ≤ k y`, then for every `ε > 0` it is bounded by the increment of the function
`ε * h + (1 + ε⁻¹) * k`. -/
theorem dist_le_sub_of_dist_le_sqrt [PseudoMetricSpace E] {f : α → E} {h k : α → ℝ}
    {x y : α} (hh : h x ≤ h y) (hk : k x ≤ k y)
    (hf : dist (f x) (f y) ≤ 2 * √((h y - h x) * (k y - k x)) + (k y - k x))
    {ε : ℝ} (hε : 0 < ε) :
    dist (f x) (f y) ≤ (ε * h y + (1 + ε⁻¹) * k y) - (ε * h x + (1 + ε⁻¹) * k x) := by
  refine hf.trans ?_
  have _ : 0 ≤ h y - h x := sub_nonneg.2 hh
  have _ : 0 ≤ k y - k x := sub_nonneg.2 hk
  have key : 2 * √((h y - h x) * (k y - k x)) ≤ ε * (h y - h x) + ε⁻¹ * (k y - k x) := by
    have := two_mul_le_add_mul_sq (a := √(h y - h x)) (b := √(k y - k x)) hε
    rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_assoc,
      ← Real.sqrt_mul (by positivity)] at this
  linarith

section CauchyEstimate

variable [SeminormedAddCommGroup E] {ℓ : κ → α → E} {L : α → E} {h : α → ℝ} {k : κ → α → ℝ}
  {a b : α}

/-- The right-hand side of the Cauchy estimate tends to `0` with the increments of `k N`. -/
private theorem tendsto_ofReal_sqrt_add {l : Filter κ} {c : ℝ} {v : κ → ℝ}
    (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun N ↦ ENNReal.ofReal (2 * √(c * v N) + v N)) l (𝓝 0) := by
  simpa using ENNReal.tendsto_ofReal (((hv.const_mul c).sqrt.const_mul 2).add hv)

/-- The Cauchy estimate bounds the variation of `ℓ M - ℓ N` on `[a, b]`. -/
private theorem eVariationOn_sub_le [LE κ] (hh : MonotoneOn h (Icc a b))
    (hk : ∀ N, MonotoneOn (k N) (Icc a b))
    (hc : ∀ N M, N ≤ M → ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖(ℓ M t - ℓ N t) - (ℓ M s - ℓ N s)‖
        ≤ 2 * √((h t - h s) * (k N t - k N s)) + (k N t - k N s))
    {N M : κ} (hNM : N ≤ M) :
    eVariationOn (ℓ M - ℓ N) (Icc a b) ≤
      ENNReal.ofReal (2 * √((h b - h a) * (k N b - k N a)) + (k N b - k N a)) :=
  hh.eVariationOn_Icc_le_of_dist_le_sqrt (hk N) fun s hs t ht hst ↦ by
    simpa [dist_eq_norm_sub'] using hc N M hNM s hs t ht hst

/-- **Convergence under the Cauchy estimate.** If the increments of `k N` on `[a, b]` tend to `0`,
paths which satisfy the Cauchy estimate on `[a, b]` and form a Cauchy sequence at `a` form a Cauchy
sequence at every point of `[a, b]`. -/
theorem _root_.MonotoneOn.cauchySeq_of_norm_sub_sub_le [SemilatticeSup κ]
    (hh : MonotoneOn h (Icc a b)) (hk : ∀ N, MonotoneOn (k N) (Icc a b))
    (hc : ∀ N M, N ≤ M → ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖(ℓ M t - ℓ N t) - (ℓ M s - ℓ N s)‖
        ≤ 2 * √((h t - h s) * (k N t - k N s)) + (k N t - k N s))
    (hk_lim : Tendsto (fun N ↦ k N b - k N a) atTop (𝓝 0)) (ha : CauchySeq fun N ↦ ℓ N a)
    {t : α} (ht : t ∈ Icc a b) : CauchySeq fun N ↦ ℓ N t :=
  (tendsto_ofReal_sqrt_add hk_lim).cauchySeq_of_eVariationOn_sub_le
    (fun _ _ hNM ↦ eVariationOn_sub_le hh hk hc hNM) (left_mem_Icc.2 (ht.1.trans ht.2)) ht ha

/-- **Rate of convergence in variation under the Cauchy estimate.** If paths `ℓ N` satisfying the
Cauchy estimate on `[a, b]` converge pointwise to `L`, the variation of `L - ℓ N` on `[a, b]` is
bounded by the right-hand side of the estimate at the endpoints. -/
theorem _root_.MonotoneOn.eVariationOn_sub_le_of_norm_sub_sub_le [Preorder κ] [IsDirectedOrder κ]
    (hh : MonotoneOn h (Icc a b)) (hk : ∀ N, MonotoneOn (k N) (Icc a b))
    (hc : ∀ N M, N ≤ M → ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖(ℓ M t - ℓ N t) - (ℓ M s - ℓ N s)‖
        ≤ 2 * √((h t - h s) * (k N t - k N s)) + (k N t - k N s))
    (hL : ∀ t ∈ Icc a b, Tendsto (fun N ↦ ℓ N t) atTop (𝓝 (L t))) (N : κ) :
    eVariationOn (L - ℓ N) (Icc a b) ≤
      ENNReal.ofReal (2 * √((h b - h a) * (k N b - k N a)) + (k N b - k N a)) :=
  eVariationOn_sub_le_of_tendsto (fun _ hNM ↦ eVariationOn_sub_le hh hk hc hNM) hL

/-- **Convergence in variation under the Cauchy estimate.** If the increments of `k N` on `[a, b]`
tend to `0` and paths `ℓ N` satisfying the Cauchy estimate on `[a, b]` converge pointwise to `L`,
then they converge to `L` in variation on `[a, b]`. -/
theorem _root_.MonotoneOn.tendsto_eVariationOn_sub_of_norm_sub_sub_le [Preorder κ]
    [IsDirectedOrder κ] (hh : MonotoneOn h (Icc a b)) (hk : ∀ N, MonotoneOn (k N) (Icc a b))
    (hc : ∀ N M, N ≤ M → ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖(ℓ M t - ℓ N t) - (ℓ M s - ℓ N s)‖
        ≤ 2 * √((h t - h s) * (k N t - k N s)) + (k N t - k N s))
    (hk_lim : Tendsto (fun N ↦ k N b - k N a) atTop (𝓝 0))
    (hL : ∀ t ∈ Icc a b, Tendsto (fun N ↦ ℓ N t) atTop (𝓝 (L t))) :
    Tendsto (fun N ↦ eVariationOn (L - ℓ N) (Icc a b)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_ofReal_sqrt_add hk_lim)
    (fun _ ↦ zero_le) (hh.eVariationOn_sub_le_of_norm_sub_sub_le hk hc hL)

end CauchyEstimate

section RightContinuous

variable [TopologicalSpace α] [ClosedIciTopology α] [SeminormedAddCommGroup E] {D : Set α}
  {ℓ : κ → α → E} {h : α → ℝ} {k : κ → α → ℝ}

/-- **Extension of the Cauchy estimate.** If right-continuous paths satisfy the Cauchy estimate at
the points of a set `D` that approximates every point from the right, then they satisfy it
everywhere. -/
theorem norm_sub_sub_le_of_forall_mem [LE κ] (hD : ∀ t, t ∈ closure (D ∩ Ici t))
    (hℓ : ∀ N, IsRightContinuous (ℓ N)) (hh : IsRightContinuous h)
    (hk : ∀ N, IsRightContinuous (k N))
    (hc : ∀ N M, N ≤ M → ∀ s ∈ D, ∀ t ∈ D, s ≤ t →
      ‖(ℓ M t - ℓ N t) - (ℓ M s - ℓ N s)‖
        ≤ 2 * √((h t - h s) * (k N t - k N s)) + (k N t - k N s))
    {N M : κ} (hNM : N ≤ M) {s t : α} (hst : s ≤ t) :
    ‖(ℓ M t - ℓ N t) - (ℓ M s - ℓ N s)‖
      ≤ 2 * √((h t - h s) * (k N t - k N s)) + (k N t - k N s) :=
  IsRightContinuous.mk_mem_of_isClosed (f := fun t ↦ (ℓ M t - ℓ N t, h t, k N t))
    (fun t ↦ ((hℓ M t).sub (hℓ N t)).prodMk ((hh t).prodMk (hk N t))) hD
    (R := {p | ‖p.2.1 - p.1.1‖ ≤ 2 * √((p.2.2.1 - p.1.2.1) * (p.2.2.2 - p.1.2.2))
      + (p.2.2.2 - p.1.2.2)}) (isClosed_le (by fun_prop) (by fun_prop)) (hc N M hNM) hst

/-- **Pathwise limits under a Cauchy estimate.** Let `ℓ N` be right-continuous paths in a complete
space, `h` and `k N` nondecreasing right-continuous functions, and `D` a set that approximates every
time from the right. Suppose that the increments of `ℓ M - ℓ N` between points of `D` satisfy the
Cauchy estimate, that `ℓ N` converges at `⊥`, and that `k N T - k N ⊥` tends to `0` for `T` in `D`.
Then `ℓ N` converges at every time, and in variation on every `(-∞, t]`, to a right-continuous
path. -/
theorem exists_tendsto_eVariationOn_sub [CompleteSpace E] [OrderBot α] [SemilatticeSup κ]
    (hD : ∀ t, t ∈ closure (D ∩ Ici t)) (hℓ : ∀ N, IsRightContinuous (ℓ N))
    (hh : IsRightContinuous h) (hk : ∀ N, IsRightContinuous (k N)) (hh_mono : Monotone h)
    (hk_mono : ∀ N, Monotone (k N))
    (hc : ∀ N M, N ≤ M → ∀ s ∈ D, ∀ t ∈ D, s ≤ t →
      ‖(ℓ M t - ℓ N t) - (ℓ M s - ℓ N s)‖
        ≤ 2 * √((h t - h s) * (k N t - k N s)) + (k N t - k N s))
    (hℓ_bot : CauchySeq fun N ↦ ℓ N ⊥)
    (hk_lim : ∀ T ∈ D, Tendsto (fun N ↦ k N T - k N ⊥) atTop (𝓝 0)) :
    ∃ L : α → E, IsRightContinuous L ∧ (∀ t, Tendsto (fun N ↦ ℓ N t) atTop (𝓝 (L t))) ∧
      ∀ t, Tendsto (fun N ↦ eVariationOn (L - ℓ N) (Iic t)) atTop (𝓝 0) := by
  have : Nonempty κ := hℓ_bot.nonempty
  have hc' (t : α) (N M : κ) (hNM : N ≤ M) (u : α) (_ : u ∈ Icc ⊥ t) (v : α) (_ : v ∈ Icc ⊥ t)
      (huv : u ≤ v) := norm_sub_sub_le_of_forall_mem hD hℓ hh hk hc hNM huv
  -- Every time is dominated by a point of `D`.
  have hk_lim' (t : α) : Tendsto (fun N ↦ k N t - k N ⊥) atTop (𝓝 0) := by
    obtain ⟨T, hT, htT⟩ := closure_nonempty_iff.1 ⟨t, hD t⟩
    exact squeeze_zero (fun N ↦ sub_nonneg.2 (hk_mono N bot_le))
      (fun N ↦ sub_le_sub_right (hk_mono N htT) _) (hk_lim T hT)
  choose L hL using fun t ↦ cauchySeq_tendsto_of_complete <|
    (hh_mono.monotoneOn _).cauchySeq_of_norm_sub_sub_le (fun N ↦ (hk_mono N).monotoneOn _) (hc' t)
      (hk_lim' t) hℓ_bot (right_mem_Icc.2 bot_le)
  have hvar (t : α) : Tendsto (fun N ↦ eVariationOn (L - ℓ N) (Iic t)) atTop (𝓝 0) := by
    simpa only [Icc_bot] using (hh_mono.monotoneOn _).tendsto_eVariationOn_sub_of_norm_sub_sub_le
      (fun N ↦ (hk_mono N).monotoneOn _) (hc' t) (hk_lim' t) fun u _ ↦ hL u
  refine ⟨L, fun t ↦ ?_, hL, hvar⟩
  by_cases ht : ∃ T, t < T
  · obtain ⟨T, hT⟩ := ht
    -- `L` is the limit in variation of the `ℓ N` on `(-∞, T]`, a neighbourhood of `t`.
    have hIci (N : κ) : ContinuousWithinAt (ℓ N) (Ici t) t :=
      isRightContinuous_iff_continuousWithinAt_Ici.1 (hℓ N) t
    have : ContinuousWithinAt L (Icc t T) t := Tendsto.continuousWithinAt_of_eVariationOn_sub
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hvar T) (fun _ ↦ zero_le)
        fun N ↦ eVariationOn.mono _ Icc_subset_Iic_self) (left_mem_Icc.2 hT.le)
      (Eventually.of_forall fun N ↦ (hIci N).mono Icc_subset_Ici_self).frequently
    exact this.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hT)
  · rw [show Ioi t = ∅ from eq_empty_of_forall_notMem fun u hu ↦ ht ⟨u, hu⟩]
    simp [ContinuousWithinAt]

end RightContinuous

end TauCeti
