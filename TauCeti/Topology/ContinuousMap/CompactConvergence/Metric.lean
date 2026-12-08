/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.SpecificLimits.HalfPowSucc

/-!
# An explicit metric for compact convergence

Let `K` be a compact exhaustion of a topological space `X` and let `β` be a pseudometric space.
For continuous maps `f g : C(X, β)` write `s_n(f, g) = sup_{x ∈ K n} dist (f x) (g x)`
(`CompactExhaustion.stageDist`, zero when `K n` is empty) and

`d(f, g) = ∑_{n ≥ 0} 2^{-(n+1)} s_n(f, g) / (1 + s_n(f, g))`

(`CompactExhaustion.compactConvergenceDist`). This file proves that `d` is a pseudometric, a
metric when `β` is a metric space, and that it induces exactly Mathlib's uniformity of compact
convergence on `C(X, β)` (`CompactExhaustion.hasBasis_uniformity_compactConvergenceDist`).
Accordingly `CompactExhaustion.compactConvergencePseudoMetricSpace` and
`CompactExhaustion.compactConvergenceMetricSpace` are pseudometric and metric space structures
whose uniform structure is the native one. They are definitions, not instances: the uniformity
of compact convergence is canonical, while `d` depends on the chosen exhaustion.

The comparison is quantitative. A bound `d(f, g) < 2^{-(n+1)} ε / (1 + ε)` forces
`dist (f x) (g x) < ε` on `K n` (`CompactExhaustion.dist_lt_of_compactConvergenceDist_lt`), and
conversely `dist (f x) (g x) ≤ δ` on `K N` forces `d(f, g) ≤ δ + 2^{-N}`
(`CompactExhaustion.compactConvergenceDist_le_of_forall_dist_le`). Consequently convergence and
the Cauchy property for `d` are those of compact convergence, restriction to a compact subset is
uniformly continuous for `d`, and metrics built from two exhaustions are uniformly equivalent.
Finally `d` is comparable with the variant using `min 1 s_n` in place of `s_n / (1 + s_n)`.

## Main declarations

* `CompactExhaustion.stageDist`: the sup-distance on the stage `K n`.
* `CompactExhaustion.compactConvergenceDist`: the comparison distance `d`, with value given by
  `CompactExhaustion.hasSum_compactConvergenceDist`.
* `CompactExhaustion.hasBasis_uniformity_compactConvergenceDist`: the sets `{d < ε}`, `ε > 0`,
  form a basis of the uniformity of compact convergence.
* `CompactExhaustion.compactConvergencePseudoMetricSpace`,
  `CompactExhaustion.compactConvergenceMetricSpace`: the corresponding (pseudo)metric structures.
* `CompactExhaustion.tendsto_iff_compactConvergenceDist_tendsto_zero`,
  `CompactExhaustion.cauchySeq_iff_compactConvergenceDist`: convergence and Cauchy sequences.
* `CompactExhaustion.exists_pos_dist_restrict_lt`: uniform continuity of restriction to a compact
  set, with values in Mathlib's sup metric on `C(C, β)`.

## References

* A. Rainer, *Advanced Complex Analysis*, §11, equation (11.2).
* J. B. Conway, *Functions of One Complex Variable I*, 2nd ed., §VII.1.
-/

public section

open Filter Set Topology Uniformity

namespace CompactExhaustion

variable {X β : Type*} [TopologicalSpace X] [PseudoMetricSpace β] (K : CompactExhaustion X)

/-! ### Sup-distances on the stages -/

/-- The stages of a compact exhaustion are compact spaces. -/
private local instance compactSpace_stage (n : ℕ) : CompactSpace (K n) :=
  isCompact_iff_compactSpace.mp (K.isCompact n)

/-- The sup-distance `sup_{x ∈ K n} dist (f x) (g x)` of two continuous maps on the stage `K n`
of a compact exhaustion; it is `0` when `K n` is empty. -/
noncomputable def stageDist (n : ℕ) (f g : C(X, β)) : ℝ :=
  ⨆ x : K n, dist (f x) (g x)

/-- The sup-distance on a stage is the distance of the restrictions in Mathlib's sup metric on
continuous maps from the compact stage. -/
theorem stageDist_eq_dist_restrict (n : ℕ) [CompactSpace (K n)] (f g : C(X, β)) :
    K.stageDist n f g = dist (f.restrict (K n)) (g.restrict (K n)) := by
  simp only [stageDist, ContinuousMap.dist_eq_iSup, ContinuousMap.restrict_apply]

variable {K} {m n : ℕ} {f g h : C(X, β)}

/-- Sup-distances are nonnegative. -/
theorem stageDist_nonneg : 0 ≤ K.stageDist n f g :=
  Real.iSup_nonneg fun _ ↦ dist_nonneg

/-- A map is at sup-distance `0` from itself. -/
@[simp]
theorem stageDist_self : K.stageDist n f f = 0 := by
  simp [stageDist]

/-- The sup-distance on a stage is symmetric. -/
theorem stageDist_comm : K.stageDist n f g = K.stageDist n g f := by
  simp only [stageDist, dist_comm]

/-- The sup-distance on a stage satisfies the triangle inequality. -/
theorem stageDist_triangle : K.stageDist n f h ≤ K.stageDist n f g + K.stageDist n g h := by
  simp only [stageDist_eq_dist_restrict]
  exact dist_triangle _ _ _

/-- The pointwise distance on `K n` is bounded by the sup-distance on `K n`. -/
theorem dist_le_stageDist {x : X} (hx : x ∈ K n) : dist (f x) (g x) ≤ K.stageDist n f g := by
  rw [stageDist_eq_dist_restrict]
  exact ContinuousMap.dist_apply_le_dist (f := f.restrict (K n)) (g := g.restrict (K n)) ⟨x, hx⟩

/-- For `0 ≤ δ`, the sup-distance on `K n` is at most `δ` exactly when every pointwise distance on
`K n` is. -/
theorem stageDist_le_iff {δ : ℝ} (hδ : 0 ≤ δ) :
    K.stageDist n f g ≤ δ ↔ ∀ x ∈ K n, dist (f x) (g x) ≤ δ := by
  rw [stageDist_eq_dist_restrict, ContinuousMap.dist_le hδ]
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h x ↦ h x x.property⟩

/-- The sup-distances increase along the exhaustion. -/
theorem stageDist_mono (hmn : m ≤ n) : K.stageDist m f g ≤ K.stageDist n f g :=
  (stageDist_le_iff stageDist_nonneg).mpr fun _ hx ↦ dist_le_stageDist (K.subset hmn hx)

/-- On a stage where both maps are constant, the sup-distance is the distance of the values. -/
theorem stageDist_const (hn : (K n).Nonempty) (a b : β) :
    K.stageDist n (ContinuousMap.const X a) (ContinuousMap.const X b) = dist a b := by
  have := hn.to_subtype
  simp [stageDist]

/-! ### The comparison distance -/

open TauCeti (hasSum_two_inv_pow_succ)

variable (K) in
/-- The comparison distance of compact convergence along the exhaustion `K`:
`∑_{n ≥ 0} 2^{-(n+1)} s_n / (1 + s_n)` with `s_n = K.stageDist n f g`. -/
noncomputable def compactConvergenceDist (f g : C(X, β)) : ℝ :=
  ∑' n : ℕ, 2⁻¹ ^ (n + 1) * (K.stageDist n f g / (1 + K.stageDist n f g))

private theorem term_nonneg (n : ℕ) :
    0 ≤ (2⁻¹ : ℝ) ^ (n + 1) * (K.stageDist n f g / (1 + K.stageDist n f g)) := by
  have := stageDist_nonneg (K := K) (n := n) (f := f) (g := g)
  positivity

private theorem term_le (n : ℕ) :
    (2⁻¹ : ℝ) ^ (n + 1) * (K.stageDist n f g / (1 + K.stageDist n f g)) ≤ 2⁻¹ ^ (n + 1) :=
  mul_le_of_le_one_right (by positivity) (TauCeti.div_one_add_le_one stageDist_nonneg)

variable (K f g) in
/-- The series defining `compactConvergenceDist` converges. -/
theorem summable_compactConvergenceDist :
    Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * (K.stageDist n f g / (1 + K.stageDist n f g)) :=
  hasSum_two_inv_pow_succ.summable.of_nonneg_of_le term_nonneg term_le

variable (K f g) in
/-- The series defining `compactConvergenceDist` sums to the comparison distance. -/
theorem hasSum_compactConvergenceDist :
    HasSum (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * (K.stageDist n f g / (1 + K.stageDist n f g)))
      (K.compactConvergenceDist f g) :=
  (summable_compactConvergenceDist K f g).hasSum

/-- The comparison distance is nonnegative. -/
theorem compactConvergenceDist_nonneg : 0 ≤ K.compactConvergenceDist f g :=
  tsum_nonneg term_nonneg

/-- The comparison distance is at most `1`. -/
theorem compactConvergenceDist_le_one : K.compactConvergenceDist f g ≤ 1 := by
  rw [← hasSum_two_inv_pow_succ.tsum_eq]
  exact (summable_compactConvergenceDist K f g).tsum_le_tsum term_le
    hasSum_two_inv_pow_succ.summable

/-- A map is at comparison distance `0` from itself. -/
@[simp]
theorem compactConvergenceDist_self : K.compactConvergenceDist f f = 0 := by
  simp [compactConvergenceDist]

/-- The comparison distance is symmetric. -/
theorem compactConvergenceDist_comm : K.compactConvergenceDist f g = K.compactConvergenceDist g f :=
  by simp only [compactConvergenceDist, stageDist_comm]

/-- The comparison distance satisfies the triangle inequality, termwise by the subadditivity of
`t ↦ t / (1 + t)`. -/
theorem compactConvergenceDist_triangle :
    K.compactConvergenceDist f h ≤ K.compactConvergenceDist f g + K.compactConvergenceDist g h := by
  rw [compactConvergenceDist, compactConvergenceDist, compactConvergenceDist,
    ← (summable_compactConvergenceDist K f g).tsum_add (summable_compactConvergenceDist K g h)]
  refine (summable_compactConvergenceDist K f h).tsum_le_tsum (fun n ↦ ?_)
    ((summable_compactConvergenceDist K f g).add (summable_compactConvergenceDist K g h))
  rw [← mul_add]
  gcongr
  calc K.stageDist n f h / (1 + K.stageDist n f h)
      ≤ (K.stageDist n f g + K.stageDist n g h) / (1 + (K.stageDist n f g + K.stageDist n g h)) :=
        (TauCeti.div_one_add_le_div_one_add_iff stageDist_nonneg
          (add_nonneg stageDist_nonneg stageDist_nonneg)).mpr stageDist_triangle
    _ ≤ _ := TauCeti.div_one_add_add_le stageDist_nonneg stageDist_nonneg

/-- Each term of the series is bounded by the comparison distance. -/
theorem two_inv_pow_mul_le_compactConvergenceDist (n : ℕ) :
    (2⁻¹ : ℝ) ^ (n + 1) * (K.stageDist n f g / (1 + K.stageDist n f g)) ≤
      K.compactConvergenceDist f g :=
  (summable_compactConvergenceDist K f g).le_tsum n fun j _ ↦ term_nonneg j

/-- **Small distance forces uniform closeness on a stage.** If
`d(f, g) < 2^{-(n+1)} ε / (1 + ε)` with `0 ≤ ε`, then `dist (f x) (g x) < ε` on `K n`. -/
theorem dist_lt_of_compactConvergenceDist_lt {ε : ℝ} (hε : 0 ≤ ε)
    (hd : K.compactConvergenceDist f g < 2⁻¹ ^ (n + 1) * (ε / (1 + ε))) {x : X} (hx : x ∈ K n) :
    dist (f x) (g x) < ε := by
  have h := (two_inv_pow_mul_le_compactConvergenceDist n).trans_lt hd
  rw [mul_lt_mul_iff_right₀ (by positivity),
    TauCeti.div_one_add_lt_div_one_add_iff stageDist_nonneg hε] at h
  exact (dist_le_stageDist hx).trans_lt h

/-- **Uniform closeness on a stage bounds the distance.** If `dist (f x) (g x) ≤ δ` on `K N`, then
`d(f, g) ≤ δ + 2^{-N}`: the first `N` terms contribute at most `δ` and the tail at most `2^{-N}`. -/
theorem compactConvergenceDist_le_of_forall_dist_le {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x ∈ K N, dist (f x) (g x) ≤ δ) :
    K.compactConvergenceDist f g ≤ δ + 2⁻¹ ^ N := by
  have htail : Summable fun n : ℕ ↦ if N ≤ n then (2⁻¹ : ℝ) ^ n else 0 :=
    (summable_geometric_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).of_nonneg_of_le
      (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> first | exact le_rfl | positivity)
  have hhead := hasSum_two_inv_pow_succ.mul_right δ
  rw [one_mul] at hhead
  calc K.compactConvergenceDist f g
      ≤ ∑' n : ℕ, ((2⁻¹ : ℝ) ^ (n + 1) * δ + 2⁻¹ * if N ≤ n then 2⁻¹ ^ n else 0) := by
        refine (summable_compactConvergenceDist K f g).tsum_le_tsum (fun n ↦ ?_)
          (hhead.summable.add (htail.mul_left _))
        split_ifs with hn
        · rw [← pow_succ']
          exact (term_le n).trans (le_add_of_nonneg_left (by positivity))
        · have hs : K.stageDist n f g ≤ δ := (stageDist_mono (not_le.mp hn).le).trans
            ((stageDist_le_iff hδ).mpr h)
          rw [mul_zero, add_zero]
          gcongr
          exact (TauCeti.div_one_add_le_self stageDist_nonneg).trans hs
    _ = δ + 2⁻¹ ^ N := by
        rw [hhead.summable.tsum_add (htail.mul_left _), hhead.tsum_eq, tsum_mul_left,
          tsum_geometric_inv_two_ge, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]

/-- The comparison distance vanishes exactly when the maps agree up to distance zero at every
point; this uses that the stages cover `X`. -/
theorem compactConvergenceDist_eq_zero_iff :
    K.compactConvergenceDist f g = 0 ↔ ∀ x, dist (f x) (g x) = 0 := by
  refine ⟨fun hd x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn⟩ := K.exists_mem x
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) dist_nonneg
    rw [zero_add]
    exact dist_lt_of_compactConvergenceDist_lt hε.le (by rw [hd]; positivity) hn
  · have hs (n : ℕ) : K.stageDist n f g = 0 :=
      le_antisymm ((stageDist_le_iff le_rfl).mpr fun x _ ↦ (h x).le) stageDist_nonneg
    simp [compactConvergenceDist, hs]

/-- If every stage is nonempty, the comparison distance of two constant maps is
`dist a b / (1 + dist a b)`. -/
theorem compactConvergenceDist_const (hK : ∀ n, (K n).Nonempty) (a b : β) :
    K.compactConvergenceDist (ContinuousMap.const X a) (ContinuousMap.const X b) =
      dist a b / (1 + dist a b) := by
  simp only [compactConvergenceDist, stageDist_const (hK _)]
  rw [tsum_mul_right, hasSum_two_inv_pow_succ.tsum_eq, one_mul]

/-! ### Comparison with the `min 1 s_n` metric -/

private theorem summable_min (f g : C(X, β)) :
    Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * min 1 (K.stageDist n f g) :=
  hasSum_two_inv_pow_succ.summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (le_min zero_le_one stageDist_nonneg))
    fun n ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _)

/-- The comparison distance is at most the series built from `min 1 s_n`. -/
theorem compactConvergenceDist_le_tsum_min :
    K.compactConvergenceDist f g ≤ ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * min 1 (K.stageDist n f g) :=
  (summable_compactConvergenceDist K f g).tsum_le_tsum
    (fun _ ↦ by gcongr; exact TauCeti.div_one_add_le_min_one stageDist_nonneg) (summable_min f g)

/-- The series built from `min 1 s_n` is at most twice the comparison distance. -/
theorem tsum_min_le_two_mul_compactConvergenceDist :
    ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * min 1 (K.stageDist n f g) ≤
      2 * K.compactConvergenceDist f g := by
  rw [compactConvergenceDist, ← tsum_mul_left]
  refine (summable_min f g).tsum_le_tsum (fun n ↦ ?_)
    ((summable_compactConvergenceDist K f g).mul_left 2)
  have := TauCeti.min_one_div_two_le_div_one_add (stageDist_nonneg (K := K) (n := n) (f := f)
    (g := g))
  rw [mul_left_comm]
  gcongr
  linarith

/-! ### The induced uniformity -/

variable (K) in
/-- **The comparison distance induces compact convergence.** The sets `{(f, g) | d(f, g) < ε}`,
`ε > 0`, form a basis of the uniformity of compact convergence on `C(X, β)`. -/
theorem hasBasis_uniformity_compactConvergenceDist :
    (𝓤 C(X, β)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      fun ε ↦ {p | K.compactConvergenceDist p.1 p.2 < ε} := by
  refine (K.hasBasis_compactConvergenceUniformity Metric.uniformity_basis_dist).to_hasBasis
    (fun i (hi : 0 < i.2) ↦ ⟨2⁻¹ ^ (i.1 + 1) * (i.2 / (1 + i.2)), by positivity,
      fun p hp x hx ↦ dist_lt_of_compactConvergenceDist_lt hi.le hp hx⟩) fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2⁻¹ : ℝ) < 1)
  refine ⟨(N, ε / 4), by positivity, fun p hp ↦ ?_⟩
  have hle := compactConvergenceDist_le_of_forall_dist_le (by positivity)
    fun x hx ↦ (hp x hx : dist (p.1 x) (p.2 x) < ε / 4).le
  exact hle.trans_lt (by linarith)

variable (K) in
/-- The uniformity of compact convergence is the uniformity of the comparison distance. -/
theorem uniformity_eq_iInf_compactConvergenceDist :
    𝓤 C(X, β) = ⨅ ε > 0, 𝓟 {p : C(X, β) × C(X, β) | K.compactConvergenceDist p.1 p.2 < ε} :=
  (hasBasis_uniformity_compactConvergenceDist K).eq_biInf

variable (K) in
/-- The pseudometric space structure on `C(X, β)` given by the comparison distance of the compact
exhaustion `K`. Its uniform structure is the uniformity of compact convergence. This is not an
instance: the distance depends on `K`. -/
@[instance_reducible]
noncomputable def compactConvergencePseudoMetricSpace : PseudoMetricSpace C(X, β) where
  dist := K.compactConvergenceDist
  dist_self _ := compactConvergenceDist_self
  dist_comm _ _ := compactConvergenceDist_comm
  dist_triangle _ _ _ := compactConvergenceDist_triangle
  toUniformSpace := ContinuousMap.compactConvergenceUniformSpace
  uniformity_dist := uniformity_eq_iInf_compactConvergenceDist K

/-- The distance of `K.compactConvergencePseudoMetricSpace` is `K.compactConvergenceDist`. -/
@[simp]
theorem compactConvergencePseudoMetricSpace_dist :
    @dist _ K.compactConvergencePseudoMetricSpace.toDist f g = K.compactConvergenceDist f g :=
  (rfl)

/-- The uniform structure of `K.compactConvergencePseudoMetricSpace` is the uniformity of compact
convergence. -/
@[simp]
theorem compactConvergencePseudoMetricSpace_toUniformSpace :
    K.compactConvergencePseudoMetricSpace.toUniformSpace =
      (ContinuousMap.compactConvergenceUniformSpace : UniformSpace C(X, β)) :=
  (rfl)

/-- Convergence for compact convergence is convergence to zero of the comparison distance. -/
theorem tendsto_iff_compactConvergenceDist_tendsto_zero {ι : Type*} {p : Filter ι}
    {F : ι → C(X, β)} {f : C(X, β)} :
    Tendsto F p (𝓝 f) ↔ Tendsto (fun i ↦ K.compactConvergenceDist (F i) f) p (𝓝 0) := by
  rw [(nhds_basis_uniformity (hasBasis_uniformity_compactConvergenceDist K)).tendsto_right_iff,
    Metric.tendsto_nhds]
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg compactConvergenceDist_nonneg,
    SetRel.mem_ball, mem_ofPred_eq]

/-- The comparison distance tends to zero exactly when the maps converge uniformly on every
compact set. -/
theorem compactConvergenceDist_tendsto_zero_iff {ι : Type*} {p : Filter ι}
    {F : ι → C(X, β)} {f : C(X, β)} :
    Tendsto (fun i ↦ K.compactConvergenceDist (F i) f) p (𝓝 0) ↔
      ∀ s, IsCompact s → TendstoUniformlyOn (fun i ↦ F i) f p s :=
  tendsto_iff_compactConvergenceDist_tendsto_zero.symm.trans
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn

/-- A sequence is Cauchy for compact convergence exactly when it is Cauchy for the comparison
distance. -/
theorem cauchySeq_iff_compactConvergenceDist {F : ℕ → C(X, β)} :
    CauchySeq F ↔ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, K.compactConvergenceDist (F m) (F n) < ε :=
  (hasBasis_uniformity_compactConvergenceDist K).cauchySeq_iff

/-- **Independence of the exhaustion.** The comparison distances of two compact exhaustions are
uniformly equivalent. -/
theorem exists_pos_compactConvergenceDist_lt_imp (L : CompactExhaustion X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f g : C(X, β), K.compactConvergenceDist f g < δ →
      L.compactConvergenceDist f g < ε := by
  obtain ⟨δ, hδ, h⟩ := (hasBasis_uniformity_compactConvergenceDist (β := β) K).mem_iff.mp
    ((hasBasis_uniformity_compactConvergenceDist L).mem_of_mem hε)
  exact ⟨δ, hδ, fun f g ↦ by simpa only [mem_ofPred_eq] using @h (f, g)⟩

/-- **Restriction to a stage is uniformly continuous.** If `C ⊆ K n` is compact and
`d(f, g) < 2^{-(n+1)} ε / (1 + ε)`, the restrictions of `f` and `g` to `C` are at distance less
than `ε` in Mathlib's sup metric on `C(C, β)`. -/
theorem dist_restrict_lt_of_compactConvergenceDist_lt {C : Set X} [CompactSpace C]
    (hC : C ⊆ K n) {ε : ℝ} (hε : 0 ≤ ε)
    (hd : K.compactConvergenceDist f g < 2⁻¹ ^ (n + 1) * (ε / (1 + ε))) :
    dist (f.restrict C) (g.restrict C) < ε := by
  -- For `ε = 0` the hypothesis contradicts `0 ≤ d(f, g)`.
  have hε' : 0 < ε := hε.lt_of_ne <| by
    rintro rfl
    simp only [zero_div, mul_zero] at hd
    exact hd.not_ge compactConvergenceDist_nonneg
  exact (ContinuousMap.dist_lt_iff hε').mpr fun x ↦
    dist_lt_of_compactConvergenceDist_lt hε hd (hC x.property)

variable (K) in
/-- **Restriction to a compact set is uniformly continuous** for the comparison distance, with
values in Mathlib's sup metric on `C(C, β)`. -/
theorem exists_pos_dist_restrict_lt (C : Set X) [CompactSpace C] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f g : C(X, β), K.compactConvergenceDist f g < δ →
      dist (f.restrict C) (g.restrict C) < ε := by
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact (isCompact_iff_compactSpace.mpr ‹_›)
  exact ⟨2⁻¹ ^ (n + 1) * (ε / (1 + ε)), by positivity,
    fun f g ↦ dist_restrict_lt_of_compactConvergenceDist_lt hn hε.le⟩

variable (K) in
/-- The metric space structure on `C(X, β)`, for a metric space `β`, given by the comparison
distance of the compact exhaustion `K`. Its uniform structure is the uniformity of compact
convergence. This is not an instance: the distance depends on `K`. -/
@[instance_reducible]
noncomputable def compactConvergenceMetricSpace {β : Type*} [MetricSpace β] :
    MetricSpace C(X, β) where
  __ := K.compactConvergencePseudoMetricSpace
  eq_of_dist_eq_zero h := ContinuousMap.ext fun x ↦
    dist_eq_zero.mp (compactConvergenceDist_eq_zero_iff.mp h x)

/-- The metric space `K.compactConvergenceMetricSpace` has the pseudometric structure
`K.compactConvergencePseudoMetricSpace`. -/
@[simp]
theorem compactConvergenceMetricSpace_toPseudoMetricSpace {β : Type*} [MetricSpace β] :
    (K.compactConvergenceMetricSpace (β := β)).toPseudoMetricSpace =
      K.compactConvergencePseudoMetricSpace :=
  (rfl)

end CompactExhaustion
