/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact

/-!
# The sweeping lemma

Let `ψ` be a continuous real function on `Ω × [0, 1]`, and write `S_t = {x ∈ Ω | ψ x t = 0}` for
the level sets of the family `ψ(·, t)`. The sweeping lemma propagates the vanishing of a function,
or of anything that vanishes on open sets, from the region `{ψ(·, 0) < 0}` to the region
`{ψ(·, 1) < 0}`, by moving the hypersurfaces `S_t` continuously. Its only analytic input is
uniqueness across each `S_t` away from a set `U` on which vanishing is already known. This is
how Holmgren's local uniqueness theorem across a noncharacteristic hypersurface becomes John's
global uniqueness theorem, for functions and for distributions alike.

The set `{x | u = 0 near x}` is open, and in the set-theoretic form `O` stands for it
(`TauCeti.sep_subset_of_sweeping`). Suppose that
* `O` is open and contains `U` and `{x ∈ Ω | ψ x 0 < 0}`;
* the sets `S_t \ U`, `t ∈ [0, 1)`, all lie in one compact subset `K` of `Ω`;
* for each `t ∈ [0, 1)`, if `{x ∈ Ω | ψ x t < 0} ⊆ O`, then every point of `S_t \ U` lies in `O`.

Then `{x ∈ Ω | ψ x 1 < 0} ⊆ O`. The last hypothesis is implied by local uniqueness across
`S_t` off `U`: if `u = 0` on `{ψ(·, t) < 0}` near `x ∈ S_t \ U`, then `u = 0` near `x`.
No monotonicity of `ψ` in `t` is needed. For a function `u` the same statement reads
`u = 0` on `{x ∈ Ω | ψ x 1 < 0}` (`TauCeti.eqOn_zero_of_sweeping`).

The proof is a connectedness argument on `[0, 1]`. The set of `t` with
`{x ∈ Ω | ψ x t < 0} ⊆ O` is closed, since `ψ(x, ·)` is continuous. It is open to the right of
each of its points `t < 1`: `ψ(·, t)` is positive on the compact set `K \ O`, hence so is
`ψ(·, s)` for `s` near `t`, and a point `x ∉ O` with `ψ(x, s) < 0 ≤ ψ(x, t)` lies on some `S_r`
with `r` between `t` and `s`, by the intermediate value theorem, so in `U` or in `K`.

## Main declarations

* `TauCeti.sep_subset_of_sweeping`: the sweeping lemma for an open set `O`.
* `TauCeti.eqOn_zero_of_sweeping`: the sweeping lemma for the vanishing of a function.

## References

* F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Chapter 3.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 1983,
  Section 8.6.
-/

public section

open Set Filter Function Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {Ω U K : Set X} {ψ : X → ℝ → ℝ}

/-- The step of the sweeping argument: if `{x ∈ Ω | ψ x t < 0} ⊆ O` for some `t ∈ [0, 1)`, then
the same holds for every `s` slightly larger than `t`. -/
private theorem eventually_sep_subset_of_sweeping {O : Set X}
    (hψ : ContinuousOn (uncurry ψ) (Ω ×ˢ Icc 0 1)) (hO : IsOpen O) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hSK : ∀ t ∈ Ico (0 : ℝ) 1, {x ∈ Ω | ψ x t = 0} \ U ⊆ K) (hUO : U ⊆ O)
    (hloc : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x ∈ {x ∈ Ω | ψ x t = 0} \ U,
      {y ∈ Ω | ψ y t < 0} ⊆ O → x ∈ O)
    {t : ℝ} (ht01 : t ∈ Ico 0 1) (htΛ : {x ∈ Ω | ψ x t < 0} ⊆ O) :
    ∀ᶠ s in 𝓝[>] t, {x ∈ Ω | ψ x s < 0} ⊆ O := by
  -- `ψ(·, t)` is positive on the compact set `K \ O`.
  have hpos (x : X) (hx : x ∈ K \ O) : 0 < ψ x t := by
    have hxΩ := hKΩ hx.1
    rcases lt_trichotomy (ψ x t) 0 with h | h | h
    · exact absurd (htΛ ⟨hxΩ, h⟩) hx.2
    · by_cases hxU : x ∈ U
      · exact absurd (hUO hxU) hx.2
      · exact absurd (hloc t ht01 x ⟨⟨hxΩ, h⟩, hxU⟩ htΛ) hx.2
    · exact h
  -- Hence so is `ψ(·, s)` for every `s ∈ [0, 1]` near `t`.
  have hnear : ∀ᶠ s in 𝓝 t, ∀ x ∈ K \ O, s ∈ Icc 0 1 → 0 < ψ x s := by
    have hmem : {p : X × ℝ | p.1 ∈ Ω → p.2 ∈ Icc 0 1 → 0 < ψ p.1 p.2} ∈
        𝓝ˢ (K \ O) ×ˢ 𝓝 t := by
      refine (hK.diff hO).mem_nhdsSet_prod_of_forall fun x hx ↦ ?_
      rw [← nhds_prod_eq]
      have hcont := hψ (x, t) ⟨hKΩ hx.1, Ico_subset_Icc_self ht01⟩
      filter_upwards [eventually_nhdsWithin_iff.1 (hcont.eventually_const_lt (hpos x hx))]
        with p hp hp1 hp2 using hp ⟨hp1, hp2⟩
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hmem
    filter_upwards [hB] with s hs x hx hs01 using
      hAB (mk_mem_prod (subset_of_mem_nhdsSet hA hx) hs) (hKΩ hx.1) hs01
  -- A point `x ∉ O` with `ψ(x, s) < 0 ≤ ψ(x, t)` lies on some `S_r`, `t ≤ r ≤ s`, so in `K \ O`,
  -- where `ψ(·, r) > 0` for `s` close to `t`.
  obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff.1 hnear
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_add_of_pos_right t hε) ht01.2)] with s hs x hx
  by_contra hxO
  have hts' : Icc t s ⊆ Ico 0 1 :=
    (Icc_subset_Icc_left ht01.1).trans (Icc_subset_Ico_right (hs.2.trans_le (min_le_right _ _)))
  have hts : Icc t s ⊆ Icc 0 1 := hts'.trans Ico_subset_Icc_self
  have hxt : 0 ≤ ψ x t := not_lt.1 fun h ↦ hxO (htΛ ⟨hx.1, h⟩)
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs.1.le
    ((hψ.comp (Continuous.prodMk_right x).continuousOn fun _ hr ↦ ⟨hx.1, hr⟩).mono hts)
    ⟨hx.2.le, hxt⟩
  have hxK : x ∈ K := hSK r (hts' hr) ⟨⟨hx.1, hr0⟩, fun h ↦ hxO (hUO h)⟩
  have hdist : dist r t < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]
    linarith [hr.2, hs.2.trans_le (min_le_left _ _)]
  exact (hεt hdist x ⟨hxK, hxO⟩ (hts hr)).ne' hr0

/-- **The sweeping lemma.** Let `ψ` be continuous on `Ω × [0, 1]`, with level sets
`S_t = {x ∈ Ω | ψ x t = 0}`, and let `O` be open (the set near whose points some `u` vanishes).
Suppose that `O` contains `U` and `{x ∈ Ω | ψ x 0 < 0}`, that every `S_t \ U`, `t ∈ [0, 1)`, lies
in a fixed compact set `K ⊆ Ω`, and that for each `t ∈ [0, 1)`, once `{x ∈ Ω | ψ x t < 0} ⊆ O`,
every point of `S_t \ U` lies in `O` (as local uniqueness across `S_t` off `U` gives). Then
`{x ∈ Ω | ψ x 1 < 0} ⊆ O`. -/
theorem sep_subset_of_sweeping {O : Set X} (hψ : ContinuousOn (uncurry ψ) (Ω ×ˢ Icc 0 1))
    (hO : IsOpen O) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hSK : ∀ t ∈ Ico (0 : ℝ) 1, {x ∈ Ω | ψ x t = 0} \ U ⊆ K) (hUO : U ⊆ O)
    (h₀ : {x ∈ Ω | ψ x 0 < 0} ⊆ O)
    (hloc : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x ∈ {x ∈ Ω | ψ x t = 0} \ U,
      {y ∈ Ω | ψ y t < 0} ⊆ O → x ∈ O) :
    {x ∈ Ω | ψ x 1 < 0} ⊆ O := by
  -- `Λ` is the set of times up to which vanishing has been propagated.
  set Λ : Set ℝ := {t | {x ∈ Ω | ψ x t < 0} ⊆ O} with hΛ
  -- `Λ` is closed: it is cut out by the closed conditions `0 ≤ ψ(x, t)` for `x ∈ Ω \ O`.
  have hclosed : IsClosed (Λ ∩ Icc 0 1) := by
    have hΛeq : Λ ∩ Icc 0 1 = Icc 0 1 ∩ ⋂ x ∈ Ω \ O, Icc 0 1 ∩ ψ x ⁻¹' Ici 0 := by
      ext t
      simp only [hΛ, mem_inter_iff, mem_ofPred_eq, mem_iInter, Set.mem_sdiff, mem_preimage,
        mem_Ici, subset_def, and_imp]
      constructor
      · exact fun ⟨h, ht⟩ ↦ ⟨ht, fun x hx hxO ↦ ⟨ht, not_lt.1 fun hlt ↦ hxO (h x hx hlt)⟩⟩
      · exact fun ⟨ht, h⟩ ↦ ⟨fun x hx hlt ↦ by_contra fun hxO ↦ (h x hx hxO).2.not_gt hlt, ht⟩
    rw [hΛeq]
    exact isClosed_Icc.inter <| isClosed_biInter fun x hx ↦
      (hψ.comp (Continuous.prodMk_right x).continuousOn fun _ ht ↦ ⟨hx.1, ht⟩)
        |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  -- `Λ` contains `0` and is open to the right of each of its points `t < 1`, so it contains `1`.
  exact hclosed.Icc_subset_of_forall_mem_nhdsWithin h₀
    (fun t ht ↦ eventually_sep_subset_of_sweeping hψ hO hK hKΩ hSK hUO hloc ht.2 ht.1)
    ⟨zero_le_one, le_rfl⟩

/-- **The sweeping lemma for functions.** Let `ψ` be continuous on `Ω × [0, 1]`, with level sets
`S_t = {x ∈ Ω | ψ x t = 0}`, and let `U` be open. Suppose that `u` vanishes on `U ∩ Ω` and on
`{x ∈ Ω | ψ x 0 < 0}`, that every `S_t \ U`, `t ∈ [0, 1)`, lies in a fixed compact set `K ⊆ Ω`,
and that for each `t ∈ [0, 1)`, once `u = 0` on `{x ∈ Ω | ψ x t < 0}`, `u` vanishes on `Ω` near
every point of `S_t \ U` (as local uniqueness across `S_t` off `U` gives). Then `u = 0` on
`{x ∈ Ω | ψ x 1 < 0}`. -/
theorem eqOn_zero_of_sweeping {M : Type*} [Zero M] {u : X → M}
    (hψ : ContinuousOn (uncurry ψ) (Ω ×ˢ Icc 0 1)) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hSK : ∀ t ∈ Ico (0 : ℝ) 1, {x ∈ Ω | ψ x t = 0} \ U ⊆ K) (hU : IsOpen U)
    (huU : EqOn u 0 (U ∩ Ω)) (hu₀ : EqOn u 0 {x ∈ Ω | ψ x 0 < 0})
    (hloc : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x ∈ {x ∈ Ω | ψ x t = 0} \ U,
      EqOn u 0 {y ∈ Ω | ψ y t < 0} → ∀ᶠ y in 𝓝 x, y ∈ Ω → u y = 0) :
    EqOn u 0 {x ∈ Ω | ψ x 1 < 0} := by
  -- Apply `sep_subset_of_sweeping` to the set of points near which `u` vanishes on `Ω`.
  set O : Set X := interior {x | x ∈ Ω → u x = 0}
  have hO (x : X) (hx : x ∈ O) (hxΩ : x ∈ Ω) : u x = 0 := interior_subset hx hxΩ
  have hψ₀ : ContinuousOn (fun x ↦ ψ x 0) Ω :=
    hψ.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦
      ⟨hx, left_mem_Icc.2 zero_le_one⟩
  have hUO : U ⊆ O :=
    (hU.subset_interior_iff (t := {x | x ∈ Ω → u x = 0})).2 fun y hyU hyΩ ↦ huU ⟨hyU, hyΩ⟩
  refine fun x hx ↦ hO x (sep_subset_of_sweeping hψ isOpen_interior hK hKΩ hSK hUO
    (fun y hy ↦ ?_) (fun t ht y hy hsub ↦ ?_) hx) hx.1
  · refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [eventually_nhdsWithin_iff.1 ((hψ₀ y hy.1).eventually_lt_const hy.2)]
      with z hz hzΩ using hu₀ ⟨hzΩ, hz hzΩ⟩
  · exact mem_interior_iff_mem_nhds.2 (hloc t ht y hy fun z hz ↦ hO z (hsub hz) hz.1)

end TauCeti
