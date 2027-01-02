/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Reindex
public import TauCeti.Topology.UnitInterval
public import Mathlib.Topology.Homotopy.Basic

/-!
# Homotopies of maps to Milnor's join

Let `f` and `g` be continuous maps to Milnor's join `TauCeti.MilnorTotalSpace G`, whose labels agree
at every index at which both `f x` and `g x` have positive weight. Then `f` and `g` are homotopic
along the segments from `f x` to `g x` (`TauCeti.MilnorTotalSpace.lineHomotopy`). The homotopy
commutes with the right action of `G` if `f` and `g` do. The condition holds in particular if no
index has positive weight in both.

This can be reached for any two maps, by moving both so that they use disjoint sets of indices. An
injection `τ : ℕ ↪ ℕ` moves the coordinates of the join (`TauCeti.MilnorTotalSpace.reindex`), and
for `i ≤ τ i` this is homotopic to the identity by a homotopy that commutes with the right action
(`TauCeti.MilnorTotalSpace.reindexHomotopy`). Hence any two equivariant maps to the join are
homotopic through equivariant maps (`TauCeti.MilnorTotalSpace.homotopicWith_of_equivariant`). The
contraction of the join is obtained in the same way.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436.
* T. tom Dieck, *Algebraic Topology*, EMS Textbooks in Mathematics, 2008, §14.4.
-/

public section

noncomputable section

open Function MulOpposite Set unitInterval

namespace TauCeti.MilnorTotalSpace

variable {G : Type*}

/-! ### Weighted combinations of two points -/

section Combine

variable (p q : MilnorTotalSpace G) (a b : ℕ → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
  (h : HasSum (fun i ↦ a i * weight i p + b i * weight i q) 1)

/-- The point with weights `a i * weight i p + b i * weight i q`. Its label at an
index `i` where this weight is positive is that of `p` if `p` contributes to it, and that of `q`
otherwise. -/
private def combine : MilnorTotalSpace G :=
  open Classical in
  ofFinsetCoord ((finite_support_weight p).toFinset ∪ (finite_support_weight q).toFinset)
    (fun i ↦ a i * weight i p + b i * weight i q)
    (fun i ↦ if 0 < a i * weight i p then label i p else label i q)
    (fun i _ ↦ add_nonneg (mul_nonneg (ha i) (weight_nonneg i p))
      (mul_nonneg (hb i) (weight_nonneg i q)))
    ((hasSum_sum_of_ne_finset_zero fun i hi ↦ by
      rw [Finset.mem_union, not_or] at hi
      simp [weight_eq_zero_of_notMem hi.1, weight_eq_zero_of_notMem hi.2]).unique h)

private theorem weight_combine (i : ℕ) :
    weight i (combine p q a b ha hb h) = a i * weight i p + b i * weight i q := by
  rw [combine, weight_ofFinsetCoord]
  split_ifs with hi
  · rfl
  · rw [Finset.mem_union, not_or] at hi
    simp [weight_eq_zero_of_notMem hi.1, weight_eq_zero_of_notMem hi.2]

private theorem label_combine {i : ℕ} (hi : 0 < a i * weight i p + b i * weight i q) :
    label i (combine p q a b ha hb h) =
      if 0 < a i * weight i p then label i p else label i q := by
  refine label_ofFinsetCoord _ _ _ _ _ ?_ hi
  by_contra hS
  rw [Finset.mem_union, not_or] at hS
  simp [weight_eq_zero_of_notMem hS.1, weight_eq_zero_of_notMem hS.2] at hi

/-- A combination is `p` if `p` contributes all of its weights, since then nothing is left for
`q`. -/
private theorem combine_eq_left (hp : ∀ i, a i * weight i p = weight i p) :
    combine p q a b ha hb h = p := by
  have hw (i) : weight i p = weight i (combine p q a b ha hb h) :=
    weight_eq_of_forall_weight_le (fun i ↦ by
      rw [weight_combine, hp]
      exact le_add_of_nonneg_right (mul_nonneg (hb i) (weight_nonneg i q))) i
  refine ext_coord (fun i ↦ (hw i).symm) fun i hi ↦ ?_
  have hi' : 0 < weight i p := (hw i).symm ▸ mem_coordSet_iff.1 hi
  rw [mem_coordSet_iff, weight_combine] at hi
  rw [label_combine _ _ _ _ _ _ _ hi, ite_eq_left (by rwa [hp])]

private theorem combine_eq_right (hq : ∀ i, b i * weight i q = weight i q) :
    combine p q a b ha hb h = q := by
  have hw (i) : weight i q = weight i (combine p q a b ha hb h) :=
    weight_eq_of_forall_weight_le (fun i ↦ by
      rw [weight_combine, hq]
      exact le_add_of_nonneg_left (mul_nonneg (ha i) (weight_nonneg i p))) i
  refine ext_coord (fun i ↦ (hw i).symm) fun i hi ↦ ?_
  have h0 : a i * weight i p = 0 := by
    have := hw i
    rw [weight_combine, hq] at this
    linarith
  rw [mem_coordSet_iff, weight_combine] at hi
  rw [label_combine _ _ _ _ _ _ _ hi, ite_eq_right h0.not_gt]

private theorem combine_op_smul [Monoid G] (g : G)
    (h' : HasSum (fun i ↦ a i * weight i (op g • p) + b i * weight i (op g • q)) 1) :
    combine (op g • p) (op g • q) a b ha hb h' =
      op g • combine p q a b ha hb (by simpa only [weight_smul] using h') := by
  refine ext_coord (fun i ↦ by simp only [weight_combine, weight_smul]) fun i hi ↦ ?_
  rw [mem_coordSet_iff, weight_combine] at hi
  have hi' : 0 < a i * weight i p + b i * weight i q := by simpa only [weight_smul] using hi
  have hc : combine p q a b ha hb (by simpa only [weight_smul] using h') ∈ coordSet G i := by
    rwa [mem_coordSet_iff, weight_combine]
  rw [label_combine _ _ _ _ _ _ _ hi, label_op_smul g hc, label_combine _ _ _ _ _ _ _ hi',
    weight_smul]
  split_ifs with hp
  · exact label_op_smul g (mem_coordSet_iff.2 (pos_of_mul_pos_right hp (ha i)))
  · have hq : 0 < b i * weight i q := by linarith
    exact label_op_smul g (mem_coordSet_iff.2 (pos_of_mul_pos_right hq (hb i)))

end Combine

/-- Combinations of two continuous families are continuous if the labels of the two points agree at
every index that gets weight from both. -/
private theorem continuous_combine [TopologicalSpace G] {Z : Type*} [TopologicalSpace Z]
    {f g : Z → MilnorTotalSpace G} (hf : Continuous f) (hg : Continuous g) {a b : Z → ℕ → ℝ}
    (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    (h : ∀ z, HasSum (fun i ↦ a z i * weight i (f z) + b z i * weight i (g z)) 1)
    (hac : ∀ i, Continuous fun z ↦ a z i) (hbc : ∀ i, Continuous fun z ↦ b z i)
    (hab : ∀ z i, 0 < a z i * weight i (f z) → 0 < b z i * weight i (g z) →
      label i (f z) = label i (g z)) :
    Continuous fun z ↦ combine (f z) (g z) (a z) (b z) (ha z) (hb z) (h z) := by
  have hfc (i) : Continuous fun z ↦ a z i * weight i (f z) := by fun_prop
  have hgc (i) : Continuous fun z ↦ b z i * weight i (g z) := by fun_prop
  refine continuous_iff.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [weight_combine]
    exact (hfc i).add (hgc i)
  simp only [weight_combine]
  refine ContinuousOn.congr (f := fun z ↦ if 0 < a z i * weight i (f z) then label i (f z)
    else label i (g z)) ?_ fun z hz ↦ label_combine _ _ _ _ _ _ _ hz
  refine ContinuousOn.mono (s := {z | 0 < a z i * weight i (f z)} ∪
    {z | 0 < b z i * weight i (g z)}) (ContinuousOn.union_of_isOpen ?_ ?_
      (isOpen_lt continuous_const (hfc i)) (isOpen_lt continuous_const (hgc i))) fun z hz ↦ ?_
  · exact ((continuousOn_label i).comp hf.continuousOn fun z hz ↦
      mem_coordSet_iff.2 (pos_of_mul_pos_right hz (ha z i))).congr fun z hz ↦ ite_eq_left hz
  · exact ((continuousOn_label i).comp hg.continuousOn fun z hz ↦
      mem_coordSet_iff.2 (pos_of_mul_pos_right hz (hb z i))).congr fun z hz ↦ by
        split_ifs with hz'
        exacts [hab z i hz' hz, rfl]
  · by_contra h0
    rw [mem_union, not_or] at h0
    have hz' : 0 < a z i * weight i (f z) + b z i * weight i (g z) := hz
    have h1 : ¬0 < a z i * weight i (f z) := h0.1
    have h2 : ¬0 < b z i * weight i (g z) := h0.2
    linarith

/-! ### The homotopy along segments -/

section Line

private theorem hasSum_line (p q : MilnorTotalSpace G) (s : I) :
    HasSum (fun i ↦ (1 - (s : ℝ)) * weight i p + s * weight i q) 1 := by
  simpa using ((hasSum_weight p).mul_left (1 - (s : ℝ))).add ((hasSum_weight q).mul_left (s : ℝ))

variable [TopologicalSpace G] {X : Type*} [TopologicalSpace X] (f g : C(X, MilnorTotalSpace G))
  (hfg : ∀ x i, f x ∈ coordSet G i → g x ∈ coordSet G i → label i (f x) = label i (g x))

/-- **The homotopy along segments.** If the labels of `f x` and `g x` agree at every index at which
both have positive weight, then `f` and `g` are homotopic: at time `s` the weight at `i` is
`(1 - s) * t_i (f x) + s * t_i (g x)`, and where it is positive the label is that of a point among
`f x` and `g x` that has positive weight there. -/
def lineHomotopy : f.Homotopy g where
  toFun z := combine (f z.2) (g z.2) (fun _ ↦ 1 - z.1) (fun _ ↦ z.1)
    (fun _ ↦ one_sub_nonneg z.1) (fun _ ↦ nonneg z.1) (hasSum_line _ _ _)
  continuous_toFun := continuous_combine (by fun_prop) (by fun_prop) _ _ _ (fun _ ↦ by fun_prop)
    (fun _ ↦ by fun_prop) fun z i hf hg ↦ hfg z.2 i
      (mem_coordSet_iff.2 (pos_of_mul_pos_right hf (one_sub_nonneg z.1)))
      (mem_coordSet_iff.2 (pos_of_mul_pos_right hg (nonneg z.1)))
  map_zero_left x := combine_eq_left _ _ _ _ _ _ _ (by simp)
  map_one_left x := combine_eq_right _ _ _ _ _ _ _ (by simp)

private theorem lineHomotopy_apply (s : I) (x : X) :
    lineHomotopy f g hfg (s, x) = combine (f x) (g x) (fun _ ↦ 1 - s) (fun _ ↦ s)
      (fun _ ↦ one_sub_nonneg s) (fun _ ↦ nonneg s) (hasSum_line _ _ _) := rfl

/-- The weights along `lineHomotopy` are the convex combinations of the weights at its ends. -/
@[simp]
theorem weight_lineHomotopy (i : ℕ) (s : I) (x : X) :
    weight i (lineHomotopy f g hfg (s, x)) = (1 - s) * weight i (f x) + s * weight i (g x) := by
  rw [lineHomotopy_apply, weight_combine]

/-- At an index at which both `f x` and the point at time `s` have positive weight, the label along
`lineHomotopy` is that of `f x`. -/
@[simp]
theorem label_lineHomotopy_left {i : ℕ} {s : I} {x : X}
    (h : lineHomotopy f g hfg (s, x) ∈ coordSet G i) (hf : f x ∈ coordSet G i) :
    label i (lineHomotopy f g hfg (s, x)) = label i (f x) := by
  rw [mem_coordSet_iff, weight_lineHomotopy] at h
  rw [lineHomotopy_apply, label_combine _ _ _ _ _ _ _ h]
  split_ifs with h'
  · rfl
  · exact (hfg x i hf (mem_coordSet_iff.2
      (pos_of_mul_pos_right (by linarith : 0 < (s : ℝ) * weight i (g x)) (nonneg s)))).symm

/-- At an index at which both `g x` and the point at time `s` have positive weight, the label along
`lineHomotopy` is that of `g x`. -/
@[simp]
theorem label_lineHomotopy_right {i : ℕ} {s : I} {x : X}
    (h : lineHomotopy f g hfg (s, x) ∈ coordSet G i) (hg : g x ∈ coordSet G i) :
    label i (lineHomotopy f g hfg (s, x)) = label i (g x) := by
  rw [mem_coordSet_iff, weight_lineHomotopy] at h
  rw [lineHomotopy_apply, label_combine _ _ _ _ _ _ _ h]
  split_ifs with h'
  · exact hfg x i (mem_coordSet_iff.2 (pos_of_mul_pos_right h' (one_sub_nonneg s))) hg
  · rfl

/-- If `f` and `g` are equivariant for a right action of `G`, then so is `lineHomotopy f g`. -/
theorem lineHomotopy_op_smul [Monoid G] [SMul Gᵐᵒᵖ X]
    (hf : ∀ (a : G) x, f (op a • x) = op a • f x) (hg : ∀ (a : G) x, g (op a • x) = op a • g x)
    (a : G) (s : I) (x : X) :
    lineHomotopy f g hfg (s, op a • x) = op a • lineHomotopy f g hfg (s, x) := by
  simp only [lineHomotopy_apply, hf, hg, combine_op_smul]

end Line

/-! ### Moving the coordinates along an injection -/

section Reindex

variable (τ : ℕ ↪ ℕ)

variable [TopologicalSpace G]

/-- The factor by which the homotopy from the identity to `reindex τ` multiplies the weight at `j`
of `reindex τ p` at time `s`: the weight at `i` moves to `τ i` during the `i`-th dyadic arc. -/
private def arrival (s : I) (j : ℕ) : ℝ := extend τ (fun i ↦ (dyadicArcParam i s : ℝ)) 0 j

private theorem arrival_apply (s : I) (i : ℕ) : arrival τ s (τ i) = dyadicArcParam i s :=
  τ.injective.extend_apply _ _ _

private theorem arrival_of_notMem_range (s : I) {j : ℕ} (hj : j ∉ range τ) : arrival τ s j = 0 :=
  extend_apply' _ _ _ hj

private theorem arrival_nonneg (s : I) : 0 ≤ arrival τ s := fun j ↦ by
  by_cases h : j ∈ range τ
  · obtain ⟨i, rfl⟩ := h
    exact (nonneg (dyadicArcParam i s)).trans_eq (arrival_apply τ s i).symm
  · exact (arrival_of_notMem_range τ s h).ge

private theorem hasSum_reindex (p : MilnorTotalSpace G) (s : I) :
    HasSum (fun j ↦ (1 - (dyadicArcParam j s : ℝ)) * weight j p +
      arrival τ s j * weight j (reindex τ p)) 1 := by
  have hs : Summable fun j ↦ (dyadicArcParam j s : ℝ) * weight j p :=
    summable_of_hasFiniteSupport ((finite_support_weight p).subset (support_mul_subset_right _ _))
  have h : HasSum (fun j ↦ arrival τ s j * weight j (reindex τ p))
      (∑' j, (dyadicArcParam j s : ℝ) * weight j p) := by
    refine (τ.injective.hasSum_iff fun j hj ↦ ?_).1 ?_
    · rw [arrival_of_notMem_range τ s hj, zero_mul]
    · simpa only [comp_def, arrival_apply, weight_reindex] using hs.hasSum
  simpa only [sub_mul, one_mul, sub_add_cancel] using ((hasSum_weight p).sub hs.hasSum).add h

/-- **Moving the coordinates is homotopic to the identity** if `i ≤ τ i` for all `i`. During the
arc `[1 / 2 ^ (i + 1), 1 / 2 ^ i]` of time the weight at `i` moves to `τ i`, whose own weight has
moved away before if `i < τ i`. -/
def reindexHomotopy (hτ : ∀ i, i ≤ τ i) :
    (ContinuousMap.id (MilnorTotalSpace G)).Homotopy (reindex τ) where
  toFun z := combine z.2 (reindex τ z.2) (fun j ↦ 1 - dyadicArcParam j z.1) (arrival τ z.1)
    (fun j ↦ one_sub_nonneg (dyadicArcParam j z.1)) (arrival_nonneg τ z.1) (hasSum_reindex τ _ _)
  continuous_toFun := by
    have hd (i : ℕ) : Continuous fun z : I × MilnorTotalSpace G ↦ (dyadicArcParam i z.1 : ℝ) :=
      continuous_subtypeVal.comp ((continuous_dyadicArcParam i).comp continuous_fst)
    refine continuous_combine continuous_snd (by fun_prop) _ _ _
      (fun i ↦ continuous_const.sub (hd i)) (fun j ↦ ?_) fun z j hp hq ↦ ?_ <;>
      by_cases h : j ∈ range τ
    · obtain ⟨i, rfl⟩ := h
      simpa only [arrival_apply] using hd i
    · simpa only [arrival_of_notMem_range τ _ h] using continuous_const
    · obtain ⟨i, rfl⟩ := h
      rw [arrival_apply, weight_reindex] at hq
      rcases (hτ i).eq_or_lt with h | h
      · -- If `τ` fixes `i`, both points have the same label there.
        have hi := mem_coordSet_iff.2 (pos_of_mul_pos_right hq (nonneg (dyadicArcParam i z.1)))
        rw [label_reindex τ hi, ← h]
      · -- Otherwise the weight that was at `τ i` has left when weight arrives there.
        have h0 : 0 < (dyadicArcParam i z.1 : ℝ) := pos_of_mul_pos_left hq (weight_nonneg _ _)
        simp [dyadicArcParam_eq_one_of_lt_of_pos h h0] at hp
    · simp [arrival_of_notMem_range τ _ h] at hq
  map_zero_left p := combine_eq_left _ _ _ _ _ _ _ (by simp)
  map_one_left p := combine_eq_right _ _ _ _ _ _ _ fun j ↦ by
    by_cases h : j ∈ range τ
    · obtain ⟨i, rfl⟩ := h
      simp [arrival_apply]
    · simp [weight_reindex_of_notMem_range τ h]

private theorem reindexHomotopy_apply (hτ : ∀ i, i ≤ τ i) (s : I) (p : MilnorTotalSpace G) :
    reindexHomotopy τ hτ (s, p) = combine p (reindex τ p) (fun j ↦ 1 - dyadicArcParam j s)
      (arrival τ s) (fun j ↦ one_sub_nonneg (dyadicArcParam j s)) (arrival_nonneg τ s)
      (hasSum_reindex τ _ _) := rfl

/-- The weight at `τ i` along `reindexHomotopy`: that of `p` at `τ i` leaves, and that of `p` at `i`
arrives. -/
@[simp]
theorem weight_reindexHomotopy (hτ : ∀ i, i ≤ τ i) (i : ℕ) (s : I) (p : MilnorTotalSpace G) :
    weight (τ i) (reindexHomotopy τ hτ (s, p)) =
      (1 - dyadicArcParam (τ i) s) * weight (τ i) p + dyadicArcParam i s * weight i p := by
  rw [reindexHomotopy_apply, weight_combine, arrival_apply, weight_reindex]

/-- At an index outside the range of `τ` the weight of `p` leaves along `reindexHomotopy`. -/
@[simp]
theorem weight_reindexHomotopy_of_notMem_range (hτ : ∀ i, i ≤ τ i) {i : ℕ} (hi : i ∉ range τ)
    (s : I) (p : MilnorTotalSpace G) :
    weight i (reindexHomotopy τ hτ (s, p)) = (1 - dyadicArcParam i s) * weight i p := by
  rw [reindexHomotopy_apply, weight_combine, arrival_of_notMem_range τ s hi, zero_mul, add_zero]

/-- As long as the weight of `p` at `i` has not left completely, the label at `i` along
`reindexHomotopy` is that of `p`. -/
@[simp]
theorem label_reindexHomotopy_of_lt_one (hτ : ∀ i, i ≤ τ i) {i : ℕ} {s : I}
    {p : MilnorTotalSpace G} (hi : p ∈ coordSet G i) (hs : dyadicArcParam i s < 1) :
    label i (reindexHomotopy τ hτ (s, p)) = label i p := by
  have h : 0 < (1 - (dyadicArcParam i s : ℝ)) * weight i p :=
    mul_pos (sub_pos.2 (unitInterval.coe_lt_one.2 hs)) (mem_coordSet_iff.1 hi)
  rw [reindexHomotopy_apply, label_combine _ _ _ _ _ _ _ (add_pos_of_pos_of_nonneg h
    (mul_nonneg (arrival_nonneg τ s i) (weight_nonneg _ _))), ite_eq_left h]

/-- As soon as some of the weight of `p` at `i` has moved, the label at `τ i` along
`reindexHomotopy` is that of `p` at `i`. -/
@[simp]
theorem label_reindexHomotopy_of_pos (hτ : ∀ i, i ≤ τ i) {i : ℕ} {s : I}
    {p : MilnorTotalSpace G} (hi : p ∈ coordSet G i) (hs : 0 < dyadicArcParam i s) :
    label (τ i) (reindexHomotopy τ hτ (s, p)) = label i p := by
  have h : 0 < (dyadicArcParam i s : ℝ) * weight i p :=
    mul_pos (unitInterval.coe_pos.2 hs) (mem_coordSet_iff.1 hi)
  rw [reindexHomotopy_apply, label_combine]
  · split_ifs with h0
    · -- Weight of `p` is left at `τ i` only if `τ` fixes `i`.
      rcases (hτ i).eq_or_lt with h' | h'
      · rw [← h']
      · simp [dyadicArcParam_eq_one_of_lt_of_pos h' (unitInterval.coe_pos.2 hs)] at h0
    · exact label_reindex τ hi
  · refine add_pos_of_nonneg_of_pos
      (mul_nonneg (one_sub_nonneg (dyadicArcParam (τ i) s)) (weight_nonneg _ _)) ?_
    rwa [arrival_apply, weight_reindex]

/-- The homotopy from the identity to `reindex τ` is equivariant at each time. -/
@[simp]
theorem reindexHomotopy_op_smul [Monoid G] (hτ : ∀ i, i ≤ τ i) (g : G) (s : I)
    (p : MilnorTotalSpace G) :
    reindexHomotopy τ hτ (s, op g • p) = op g • reindexHomotopy τ hτ (s, p) := by
  simp only [reindexHomotopy_apply, reindex_op_smul, combine_op_smul]

end Reindex

/-! ### Uniqueness of equivariant maps -/

/-- **Uniqueness of equivariant maps to Milnor's join.** Any two continuous maps from `X` to the
join of a monoid `G` that commute with the right actions of `G` are homotopic through such maps.
Nothing is assumed about the action on `X`. -/
theorem homotopicWith_of_equivariant [Monoid G] [TopologicalSpace G] {X : Type*}
    [TopologicalSpace X] [SMul Gᵐᵒᵖ X] {f g : C(X, MilnorTotalSpace G)}
    (hf : ∀ (a : G) x, f (op a • x) = op a • f x)
    (hg : ∀ (a : G) x, g (op a • x) = op a • g x) :
    f.HomotopicWith g fun k ↦ ∀ (a : G) x, k (op a • x) = op a • k x := by
  -- Move the coordinates of `f` to odd and those of `g` to positive even indices.
  let o : ℕ ↪ ℕ := ⟨fun i ↦ 2 * i + 1, fun i j h ↦ by simpa using h⟩
  let e : ℕ ↪ ℕ := ⟨fun i ↦ 2 * i + 2, fun i j h ↦ by simpa using h⟩
  have ho (i) : o i = 2 * i + 1 := rfl
  have he (i) : e i = 2 * i + 2 := rfl
  have move {k : C(X, MilnorTotalSpace G)} (hk : ∀ (a : G) x, k (op a • x) = op a • k x)
      (ρ : ℕ ↪ ℕ) (hρ : ∀ i, i ≤ ρ i) :
      k.HomotopicWith ((reindex ρ).comp k)
        fun k ↦ ∀ (a : G) x, k (op a • x) = op a • k x :=
    ⟨⟨(reindexHomotopy ρ hρ).compContinuousMap k, fun s a x ↦ by
      simp [hk, reindexHomotopy_op_smul]⟩⟩
  have hd (x : X) (i : ℕ) :
      weight i (reindex o (f x)) = 0 ∨ weight i (reindex e (g x)) = 0 := by
    by_cases h : i ∈ Set.range o
    · refine .inr (weight_reindex_of_notMem_range e ?_ _)
      rintro ⟨j, hj⟩
      obtain ⟨l, hl⟩ := h
      grind
    · exact .inl (weight_reindex_of_notMem_range o h _)
  have hl (x : X) (i : ℕ) (hi : (reindex o).comp f x ∈ coordSet G i)
      (hj : (reindex e).comp g x ∈ coordSet G i) :
      label i ((reindex o).comp f x) = label i ((reindex e).comp g x) :=
    ((hd x i).elim (mem_coordSet_iff.1 hi).ne' (mem_coordSet_iff.1 hj).ne').elim
  refine ((move hf o fun i ↦ by grind).trans ?_).trans (move hg e fun i ↦ by grind).symm
  exact ⟨⟨lineHomotopy _ _ hl, fun s a x ↦
    lineHomotopy_op_smul _ _ hl (by simp [hf]) (by simp [hg]) a s x⟩⟩

end TauCeti.MilnorTotalSpace
