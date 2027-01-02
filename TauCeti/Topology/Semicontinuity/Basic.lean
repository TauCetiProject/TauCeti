/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Data.EReal.Basic

/-!
# Semicontinuity of suprema, series, and locally constant sums

A function of the form `x ↦ ⨆ s ∈ 𝓝 x, G s`, for an arbitrary `G : Set X → β` with values in a
complete linear order, is lower semicontinuous (`TauCeti.lowerSemicontinuous_iSup_nhds`): a strict
lower bound witnessed by a neighbourhood of `x` is witnessed by the same set at every point of its
interior. Lower envelopes and lower and upper Γ-limits are of this form.

A lower semicontinuous subadditive function `A` with values in `ℝ≥0∞` and `A 0 = 0`, such as a
lower semicontinuous extended seminorm, satisfies the triangle inequality for convergent series:
`A (∑ f) ≤ ∑' b, A (f b)` (`LowerSemicontinuous.le_tsum_of_hasSum`). No continuity of `A` is needed,
because the bound on the partial sums passes to their limit through the closed sublevel set.
In the same way, a bound `g (u i) ≤ c + ε i` along a family `u`, with errors `ε i` tending to `0`,
passes to every cluster point of `u` (`MapClusterPt.le_of_eventually_le_add`).

Two upper semicontinuous functions with values in `ℕ` whose sum is locally constant are each
locally constant (`UpperSemicontinuous.isLocallyConstant_of_isLocallyConstant_add`): near a point
neither can increase, so neither can decrease. This is how constancy of a sum of fibre dimensions
forces constancy of each summand.

Similarly, finitely many lower semicontinuous functions with values in `ℕ` are locally constant on
each level set of their sum (`LowerSemicontinuousAt.eventually_forall_eq_of_sum_eq`).

A function lower semicontinuous on a closed set `K` and redefined to be `⊤` off `K` is lower
semicontinuous everywhere (`LowerSemicontinuousOn.lowerSemicontinuous_piecewise_top`), so results
about globally lower semicontinuous functions apply to it. Likewise a function on `Y` is lower
semicontinuous if and only if its extension by `⊤` along a closed embedding `Y → X` is
(`Topology.IsClosedEmbedding.lowerSemicontinuousOn_extend_top_iff`).

If `f` and `g` are lower semicontinuous on a compact set `K`, with `f ≥ 0` on `K` and `g > 0` at
the zeros of `f` in `K`, then `t f + g` is positive on `K` for every sufficiently large `t`
(`IsCompact.eventually_forall_mul_add_pos`).

If a function with values in a linear order is lower semicontinuous at `x`, then `f x ≤ f y` for
every `y` which specializes to `x` (`LowerSemicontinuousAt.le_of_specializes`). Hence a lower
semicontinuous function takes the same value at inseparable points
(`LowerSemicontinuous.eq_of_inseparable`), so it descends to the separation quotient, and
the induced function is lower semicontinuous (`LowerSemicontinuous.separationQuotient_lift`).

An upper semicontinuous extended-real function that never takes the value `⊤` on a compact set is
bounded above there by a real number (`UpperSemicontinuousOn.exists_forall_le_coe`), since it
attains its supremum. On a compact space, an upper semicontinuous function into a
nonempty linear order has range bounded above (`UpperSemicontinuous.bddAbove_range`).

If `f` is upper semicontinuous at `x` and the sets `s i` shrink to `x`, eventually containing it,
then the suprema of `f` over the `s i` tend to `f x`
(`UpperSemicontinuousAt.tendsto_ciSup_of_tendsto_smallSets`).
-/

public section

open Topology

/-- The set where an upper semicontinuous function lies strictly below a lower semicontinuous
function is open. -/
theorem UpperSemicontinuous.isOpen_lt {X β : Type*} [TopologicalSpace X] [LinearOrder β]
    {f g : X → β} (hf : UpperSemicontinuous f) (hg : LowerSemicontinuous g) :
    IsOpen {x | f x < g x} := by
  refine isOpen_iff_eventually.2 fun x hx ↦ ?_
  obtain ⟨a, ha, b, hb, hlt⟩ := (Set.mem_ofPred.1 hx).exists_disjoint_Iio_Ioi
  filter_upwards [hf x a ha, hg x b hb] with y hy hy' using hlt _ hy _ hy'

/-- If `y` specializes to `x`, so that `y` lies in every neighbourhood of `x`, then a function with
values in a linear order which is lower semicontinuous at `x` satisfies `f x ≤ f y`. -/
theorem LowerSemicontinuousAt.le_of_specializes {X β : Type*} [TopologicalSpace X] [LinearOrder β]
    {f : X → β} {x y : X} (hf : LowerSemicontinuousAt f x) (h : y ⤳ x) : f x ≤ f y :=
  le_of_forall_lt fun c hc ↦
    Filter.eventually_pure.1 ((hf c hc).filter_mono (specializes_iff_pure.1 h))

/-- A lower semicontinuous function with values in a linear order takes the same value at
inseparable points. -/
theorem LowerSemicontinuous.eq_of_inseparable {X β : Type*} [TopologicalSpace X] [LinearOrder β]
    {f : X → β} (hf : LowerSemicontinuous f) {x y : X} (h : Inseparable x y) : f x = f y :=
  ((hf.lowerSemicontinuousAt x).le_of_specializes h.specializes').antisymm
    ((hf.lowerSemicontinuousAt y).le_of_specializes h.specializes)

/-- The function induced on the separation quotient by a lower semicontinuous function with values
in a linear order is lower semicontinuous. -/
theorem LowerSemicontinuous.separationQuotient_lift {X β : Type*} [TopologicalSpace X]
    [LinearOrder β] {f : X → β} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (SeparationQuotient.lift f fun _ _ ↦ hf.eq_of_inseparable) :=
  lowerSemicontinuous_iff_isOpen_preimage.2 fun a ↦
    SeparationQuotient.isQuotientMap_mk.isOpen_preimage.1 <| by
      rw [← Set.preimage_comp, SeparationQuotient.lift_comp_mk]
      exact hf.isOpen_preimage a

/-- A function lower semicontinuous on a closed set becomes lower semicontinuous everywhere when
it is redefined to be `⊤` off that set. -/
theorem LowerSemicontinuousOn.lowerSemicontinuous_piecewise_top {X β : Type*}
    [TopologicalSpace X] [Preorder β] [OrderTop β] {f : X → β} {K : Set X}
    [DecidablePred (· ∈ K)] (hK : IsClosed K) (hf : LowerSemicontinuousOn f K) :
    LowerSemicontinuous (K.piecewise f ⊤) := by
  intro x y hy
  by_cases hx : x ∈ K
  · rw [Set.piecewise_eq_of_mem _ _ _ hx] at hy
    filter_upwards [eventually_nhdsWithin_iff.1 (hf x hx y hy)] with z hz
    by_cases hzK : z ∈ K
    · rw [Set.piecewise_eq_of_mem _ _ _ hzK]
      exact hz hzK
    · rw [Set.piecewise_eq_of_notMem _ _ _ hzK, Pi.top_apply]
      exact hy.trans_le le_top
  · rw [Set.piecewise_eq_of_notMem _ _ _ hx, Pi.top_apply] at hy
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with z hz
    rwa [Set.piecewise_eq_of_notMem _ _ _ hz, Pi.top_apply]

/-- **Extension by `⊤` along a closed embedding.** Let `i : Y → X` be a closed embedding. The
extension of `g` along `i`, with the value `⊤` off the range of `i`, is lower semicontinuous on `s`
if and only if `g` is lower semicontinuous on the preimage of `s`. -/
theorem Topology.IsClosedEmbedding.lowerSemicontinuousOn_extend_top_iff {X Y β : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Preorder β] [OrderTop β] {i : Y → X}
    (hi : IsClosedEmbedding i) {g : Y → β} {s : Set X} :
    LowerSemicontinuousOn (Function.extend i g ⊤) s ↔ LowerSemicontinuousOn g (i ⁻¹' s) := by
  refine ⟨fun h ↦ ?_, fun h x hx t ht ↦ ?_⟩
  · have := h.comp hi.continuous.continuousOn (Set.mapsTo_preimage i s)
    simpa only [Function.comp_def, hi.injective.extend_apply] using this
  beta_reduce at ht ⊢
  by_cases hxi : x ∈ Set.range i
  · -- Near a point of the range, the extension is large on the range by hypothesis and `⊤` off it.
    obtain ⟨y, rfl⟩ := hxi
    rw [hi.injective.extend_apply] at ht
    have hev := eventually_nhdsWithin_iff.1 (h y hx t ht)
    rw [hi.isInducing.nhds_eq_comap, Filter.eventually_comap] at hev
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev, eventually_mem_nhdsWithin] with z hz hzs
    by_cases hzi : z ∈ Set.range i
    · obtain ⟨w, rfl⟩ := hzi
      rw [hi.injective.extend_apply]
      exact hz w rfl hzs
    · rw [Function.extend_apply' _ _ _ hzi, Pi.top_apply]
      exact ht.trans_le le_top
  · -- The complement of the range is open, and the extension is `⊤` there.
    rw [Function.extend_apply' _ _ _ hxi, Pi.top_apply] at ht
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hi.isClosed_range.isOpen_compl.mem_nhds hxi)] with z hz
    rwa [Function.extend_apply' _ _ _ hz, Pi.top_apply]

namespace TauCeti

variable {X β : Type*} [TopologicalSpace X] [CompleteLinearOrder β]

/-- A function of the form `x ↦ ⨆ s ∈ 𝓝 x, G s` is lower semicontinuous. -/
theorem lowerSemicontinuous_iSup_nhds (G : Set X → β) :
    LowerSemicontinuous fun x ↦ ⨆ s ∈ 𝓝 x, G s := by
  intro x c hc
  obtain ⟨s, hcs⟩ := lt_iSup_iff.1 hc
  obtain ⟨hs, hcs⟩ := lt_iSup_iff.1 hcs
  filter_upwards [eventually_mem_nhds_iff.2 hs] with y hy
  exact hcs.trans_le (le_iSup₂_of_le s hy le_rfl)

end TauCeti

open scoped ENNReal

namespace LowerSemicontinuous

variable {E β : Type*} [AddCommMonoid E] [TopologicalSpace E] {A : E → ℝ≥0∞}

/-- A lower semicontinuous subadditive function with values in `ℝ≥0∞` vanishing at zero bounds
the sum of a convergent series by the sum of its values on the terms. -/
theorem le_tsum_of_hasSum (hA : LowerSemicontinuous A) (h0 : A 0 = 0)
    (hadd : ∀ x y, A (x + y) ≤ A x + A y) {f : β → E} {s : E} (hf : HasSum f s) :
    A s ≤ ∑' b, A (f b) :=
  (hA.isClosed_preimage _).mem_of_tendsto hf <| Filter.Eventually.of_forall fun t ↦
    (Finset.le_sum_of_subadditive A h0.le hadd t f).trans (sum_le_tsum t)

end LowerSemicontinuous

namespace MapClusterPt

open Filter

variable {X β ι : Type*} [TopologicalSpace X] [AddCommGroup β] [LinearOrder β]
  [IsOrderedAddMonoid β] [DenselyOrdered β] [TopologicalSpace β] [OrderTopology β]

/-- **Bounds with vanishing errors pass to cluster points.** If a lower semicontinuous `g`
satisfies `g (u i) ≤ c + ε i` eventually along `l`, with errors `ε i` tending to `0`, then
`g x ≤ c` at every cluster point `x` of `u` along `l`. -/
theorem le_of_eventually_le_add {l : Filter ι} {u : ι → X} {x : X} (hx : MapClusterPt x l u)
    {g : X → β} (hg : LowerSemicontinuous g) {c : β} {ε : ι → β} (hε : Tendsto ε l (𝓝 0))
    (hu : ∀ᶠ i in l, g (u i) ≤ c + ε i) : g x ≤ c := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ (hg.isClosed_preimage (c + δ)).mem_of_mapClusterPt hx ?_
  filter_upwards [hu, hε.eventually (eventually_le_nhds hδ)] with i hi hεi
  exact hi.trans (add_le_add_right hεi c)

end MapClusterPt

open Filter in
/-- **Eventual positivity of `t f + g` on a compact set.** Let `f` and `g` be lower semicontinuous
on a compact set `K`, with `f ≥ 0` on `K` and `g > 0` at the points of `K` where `f` vanishes.
Then for every sufficiently large `t`, `t f + g` is positive on all of `K`. For continuous `f` and
`g` this is the scalar form of the case of Finsler's lemma where the first form is positive
semidefinite. -/
theorem IsCompact.eventually_forall_mul_add_pos {X 𝕜 : Type*} [TopologicalSpace X] [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {K : Set X} (hK : IsCompact K) {f g : X → 𝕜}
    (hf : LowerSemicontinuousOn f K) (hg : LowerSemicontinuousOn g K)
    (hf₀ : ∀ x ∈ K, 0 ≤ f x) (hg₀ : ∀ x ∈ K, f x = 0 → 0 < g x) :
    ∀ᶠ t in atTop, ∀ x ∈ K, 0 < t * f x + g x := by
  -- It suffices to find a threshold near each point of `K`; compactness then makes one work.
  have hmem := hK.mem_prod_nhdsSet_of_forall (l := atTop)
    (s := {z : 𝕜 × X | z.2 ∈ K → 0 < z.1 * f z.2 + g z.2}) fun p hp ↦ ?_
  · exact (Filter.Eventually.curry hmem).mono fun t ht x hx ↦ ht.self_of_nhdsSet x hx hx
  -- Lower semicontinuity keeps `f` and `g` above any strict lower bound of their values at `p`.
  have hf' := lowerSemicontinuousWithinAt_iff.1 (lowerSemicontinuousOn_iff.1 hf p hp)
  have hg' := lowerSemicontinuousWithinAt_iff.1 (lowerSemicontinuousOn_iff.1 hg p hp)
  rcases (hf₀ p hp).eq_or_lt with h0 | h0
  · -- Near a zero of `f`, `g` stays positive and `t f ≥ 0` for `t ≥ 0`.
    have hG := hg' 0 (hg₀ p hp h0.symm)
    rw [eventually_nhdsWithin_iff] at hG
    filter_upwards [(eventually_ge_atTop 0).prod_mk hG] with z ⟨hz₁, hz₂⟩ hzK
    exact add_pos_of_nonneg_of_pos (mul_nonneg hz₁ (hf₀ _ hzK)) (hz₂ hzK)
  · -- Near a point where `f` is positive, `f > f p / 2` and `g > g p - 1`, so `t f` dominates
    -- `g` once `t ≥ T = 2 (|g p| + 1) / f p`.
    have hFG := (hf' _ (half_lt_self h0)).and (hg' _ (sub_one_lt _))
    rw [eventually_nhdsWithin_iff] at hFG
    set T := 2 * (|g p| + 1) / f p
    have hT : 0 ≤ T := by positivity
    have hTf : T * (f p / 2) = |g p| + 1 := by
      simp only [T]
      field_simp
    filter_upwards [(eventually_ge_atTop T).prod_mk hFG] with z ⟨hz₁, hz₂⟩ hzK
    obtain ⟨hzf, hzg⟩ := hz₂ hzK
    have h₁ : z.1 * (f p / 2) ≤ z.1 * f z.2 := mul_le_mul_of_nonneg_left hzf.le (hT.trans hz₁)
    have h₂ : T * (f p / 2) ≤ z.1 * (f p / 2) := mul_le_mul_of_nonneg_right hz₁ (by positivity)
    linarith [neg_abs_le (g p)]

namespace UpperSemicontinuous

variable {X : Type*} [TopologicalSpace X] {u v : X → ℕ}

/-- An upper semicontinuous function on a compact space has range bounded above. -/
theorem bddAbove_range [CompactSpace X] {β : Type*} [LinearOrder β] [Nonempty β]
    {f : X → β} (hf : UpperSemicontinuous f) : BddAbove (Set.range f) := by
  rw [← Set.image_univ]
  exact (hf.upperSemicontinuousOn Set.univ).bddAbove_of_isCompact isCompact_univ

/-- If two upper semicontinuous functions with values in `ℕ` have a locally constant sum, then the
first is locally constant. -/
theorem isLocallyConstant_of_isLocallyConstant_add (hu : UpperSemicontinuous u)
    (hv : UpperSemicontinuous v) (h : IsLocallyConstant fun x ↦ u x + v x) :
    IsLocallyConstant u := by
  refine (IsLocallyConstant.iff_eventually_eq u).2 fun x ↦ ?_
  filter_upwards [hu x _ (Nat.lt_succ_self _), hv x _ (Nat.lt_succ_self _), h.eventually_eq x]
    with y hux hvx hx
  omega

end UpperSemicontinuous

/-- An upper semicontinuous extended-real function that never takes the value `⊤` on a compact set
is bounded above there by a real number. -/
theorem UpperSemicontinuousOn.exists_forall_le_coe {X : Type*} [TopologicalSpace X]
    {u : X → EReal} {K : Set X} (hu : UpperSemicontinuousOn u K) (hK : IsCompact K)
    (htop : ∀ x ∈ K, u x ≠ ⊤) : ∃ C : ℝ, ∀ x ∈ K, u x ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x hx ↦ absurd hx (Set.notMem_empty x)⟩
  obtain ⟨x₀, hx₀K, hx₀⟩ := hu.exists_isMaxOn hne hK
  exact ⟨(u x₀).toReal, fun x hx ↦ (hx₀ hx).trans (EReal.le_coe_toReal (htop x₀ hx₀K))⟩

namespace UpperSemicontinuousAt

open Filter

variable {X β ι : Type*} [TopologicalSpace X] [ConditionallyCompleteLinearOrder β]
  [TopologicalSpace β] [OrderTopology β]

/-- **Suprema over shrinking sets.** Let `f` be upper semicontinuous at `x`, and let the sets
`s i` shrink to `x` along `l`: eventually inside every neighbourhood of `x`, and eventually
containing `x`. Then the suprema of `f` over the `s i` tend to `f x`. The supremum is the
conditionally complete one over the subtype `s i`; its junk value for a set on which `f` is
unbounded above does not occur eventually. -/
theorem tendsto_ciSup_of_tendsto_smallSets {f : X → β} {x : X} (hf : UpperSemicontinuousAt f x)
    {l : Filter ι} {s : ι → Set X} (hs : Tendsto s l (𝓝 x).smallSets)
    (hx : ∀ᶠ i in l, x ∈ s i) : Tendsto (fun i ↦ ⨆ y : s i, f y) l (𝓝 (f x)) := by
  have hlt (b : β) (hb : f x < b) : ∀ᶠ i in l, ∀ y ∈ s i, f y < b :=
    tendsto_smallSets_iff.1 hs _ (hf b hb)
  have hbdd : ∀ᶠ i in l, BddAbove (Set.range fun y : s i ↦ f y) := by
    by_cases htop : ∃ b, f x < b
    · obtain ⟨b, hb⟩ := htop
      filter_upwards [hlt b hb] with i hi
      exact ⟨b, by rintro _ ⟨y, rfl⟩; exact (hi y y.property).le⟩
    · push Not at htop
      exact Eventually.of_forall fun i ↦ ⟨f x, by rintro _ ⟨y, rfl⟩; exact htop _⟩
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [hbdd, hx] with i hi hxi
    exact hb.trans_le (le_ciSup (f := fun y : s i ↦ f y) hi ⟨x, hxi⟩)
  -- Above `f x`, either some `c` lies strictly between, or `f y < b` already forces `f y ≤ f x`.
  by_cases hc : ∃ c, f x < c ∧ c < b
  · obtain ⟨c, hxc, hcb⟩ := hc
    filter_upwards [hlt c hxc, hx] with i hi hxi
    have : Nonempty (s i) := ⟨⟨x, hxi⟩⟩
    exact (ciSup_le (f := fun y : s i ↦ f y) fun y ↦ (hi y y.property).le).trans_lt hcb
  · filter_upwards [hlt b hb, hx] with i hi hxi
    have : Nonempty (s i) := ⟨⟨x, hxi⟩⟩
    exact (ciSup_le (f := fun y : s i ↦ f y) fun y ↦
      not_lt.1 fun h ↦ hc ⟨f y, h, hi y y.property⟩).trans_lt hb

end UpperSemicontinuousAt

open Filter in
/-- Let `f i` be finitely many functions with values in `ℕ` which are lower semicontinuous at `x`.
Near `x`, they are all constant on the level set of their sum through `x`: none of them can
decrease, so none can increase. -/
theorem LowerSemicontinuousAt.eventually_forall_eq_of_sum_eq {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] {f : ι → X → ℕ} {x : X} (hf : ∀ i, LowerSemicontinuousAt (f i) x) :
    ∀ᶠ y in 𝓝 x, ∑ i, f i y = ∑ i, f i x → ∀ i, f i y = f i x := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i, f i x ≤ f i y := eventually_all.2 fun i ↦ by
    rcases h₀ : f i x with _ | t
    · exact .of_forall fun y ↦ Nat.zero_le _
    · exact hf i t (t.lt_succ_self.trans_eq h₀.symm)
  filter_upwards [h] with y hy hsum i
  exact ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ hy i).1 hsum.symm i (Finset.mem_univ i)).symm
