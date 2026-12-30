/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Basic
public import TauCeti.Topology.UnitInterval
public import Mathlib.Topology.Homotopy.Basic

/-!
# Homotopies of maps to Milnor's join

Two continuous maps `f` and `g` to Milnor's join `TauCeti.MilnorTotalSpace G`, such that no index
has positive weight in both `f x` and `g x`, are homotopic along the segments from `f x` to `g x`
(`TauCeti.MilnorTotalSpace.lineHomotopy`). Every map can be moved away from a given one: an
injection `τ : ℕ ↪ ℕ` moves the coordinates of the join (`TauCeti.MilnorTotalSpace.reindex`), and
for `i < τ i` this is homotopic to the identity (`TauCeti.MilnorTotalSpace.reindexHomotopy`). Both
homotopies commute with the right action of `G`.

The contraction of the join and the uniqueness of equivariant maps to it up to equivariant homotopy
are obtained by composing the two.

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

/-- The point with weights `a i * weight i p + b i * weight i q`. Its label at `i` is that of `p` if
`p` contributes to the weight at `i`, and that of `q` otherwise. -/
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

/-- A combination is `p` if its weights are those of `p` and the remaining part vanishes. -/
private theorem combine_eq_left (hp : ∀ i, a i * weight i p = weight i p)
    (hq : ∀ i, b i * weight i q = 0) : combine p q a b ha hb h = p := by
  have hw (i) : weight i (combine p q a b ha hb h) = weight i p := by
    rw [weight_combine, hp, hq, add_zero]
  refine ext_coord hw fun i hi ↦ ?_
  rw [mem_coordSet_iff, weight_combine] at hi
  rw [label_combine _ _ _ _ _ _ _ hi, ite_eq_left (by simpa [hq] using hi)]

private theorem combine_eq_right (hp : ∀ i, a i * weight i p = 0)
    (hq : ∀ i, b i * weight i q = weight i q) : combine p q a b ha hb h = q := by
  have hw (i) : weight i (combine p q a b ha hb h) = weight i q := by
    rw [weight_combine, hp, hq, zero_add]
  refine ext_coord hw fun i hi ↦ ?_
  rw [mem_coordSet_iff, weight_combine] at hi
  rw [label_combine _ _ _ _ _ _ _ hi, ite_eq_right (hp i).not_gt]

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

/-- Combinations of two continuous families are continuous if no index gets weight from both. -/
private theorem continuous_combine [TopologicalSpace G] {Z : Type*} [TopologicalSpace Z]
    {f g : Z → MilnorTotalSpace G} (hf : Continuous f) (hg : Continuous g) {a b : Z → ℕ → ℝ}
    (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    (h : ∀ z, HasSum (fun i ↦ a z i * weight i (f z) + b z i * weight i (g z)) 1)
    (hac : ∀ i, Continuous fun z ↦ a z i) (hbc : ∀ i, Continuous fun z ↦ b z i)
    (hab : ∀ z i, a z i * weight i (f z) = 0 ∨ b z i * weight i (g z) = 0) :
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
      mem_coordSet_iff.2 (pos_of_mul_pos_right hz (hb z i))).congr fun z hz ↦
        ite_eq_right ((hab z i).resolve_right (ne_of_gt hz)).not_gt
  · rcases hab z i with h0 | h0
    · exact .inr (by simpa [h0] using hz)
    · exact .inl (by simpa [h0] using hz)

/-! ### The homotopy along segments -/

section Line

private theorem hasSum_line (p q : MilnorTotalSpace G) (s : I) :
    HasSum (fun i ↦ (1 - (s : ℝ)) * weight i p + s * weight i q) 1 := by
  simpa using ((hasSum_weight p).mul_left (1 - (s : ℝ))).add ((hasSum_weight q).mul_left (s : ℝ))

variable [TopologicalSpace G] {X : Type*} [TopologicalSpace X] (f g : C(X, MilnorTotalSpace G))
  (hfg : ∀ x i, weight i (f x) = 0 ∨ weight i (g x) = 0)

/-- **The homotopy along segments.** If no index has positive weight in both `f x` and `g x`, then
`f` and `g` are homotopic: at time `s` the weight at `i` is `(1 - s) * t_i (f x) + s * t_i (g x)`,
and each label comes from the one of the two points that has positive weight there. -/
def lineHomotopy : f.Homotopy g where
  toFun z := combine (f z.2) (g z.2) (fun _ ↦ 1 - z.1) (fun _ ↦ z.1)
    (fun _ ↦ one_sub_nonneg z.1) (fun _ ↦ nonneg z.1) (hasSum_line _ _ _)
  continuous_toFun := continuous_combine (by fun_prop) (by fun_prop) _ _ _ (fun _ ↦ by fun_prop)
    (fun _ ↦ by fun_prop) fun z i ↦ (hfg z.2 i).imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  map_zero_left x := combine_eq_left _ _ _ _ _ _ _ (by simp) (by simp)
  map_one_left x := combine_eq_right _ _ _ _ _ _ _ (by simp) (by simp)

private theorem lineHomotopy_apply (s : I) (x : X) :
    lineHomotopy f g hfg (s, x) = combine (f x) (g x) (fun _ ↦ 1 - s) (fun _ ↦ s)
      (fun _ ↦ one_sub_nonneg s) (fun _ ↦ nonneg s) (hasSum_line _ _ _) := rfl

/-- The weights along `lineHomotopy` are the convex combinations of the weights at its ends. -/
@[simp]
theorem weight_lineHomotopy (i : ℕ) (s : I) (x : X) :
    weight i (lineHomotopy f g hfg (s, x)) = (1 - s) * weight i (f x) + s * weight i (g x) := by
  rw [lineHomotopy_apply, weight_combine]

/-- Where `f x` has positive weight, the labels along `lineHomotopy` are those of `f x`. -/
theorem label_lineHomotopy_left {i : ℕ} {s : I} {x : X}
    (h : lineHomotopy f g hfg (s, x) ∈ coordSet G i) (hf : f x ∈ coordSet G i) :
    label i (lineHomotopy f g hfg (s, x)) = label i (f x) := by
  rw [mem_coordSet_iff, weight_lineHomotopy] at h
  rw [lineHomotopy_apply, label_combine _ _ _ _ _ _ _ h, ite_eq_left]
  simpa [(hfg x i).resolve_left (mem_coordSet_iff.1 hf).ne'] using h

/-- Where `g x` has positive weight, the labels along `lineHomotopy` are those of `g x`. -/
theorem label_lineHomotopy_right {i : ℕ} {s : I} {x : X}
    (h : lineHomotopy f g hfg (s, x) ∈ coordSet G i) (hg : g x ∈ coordSet G i) :
    label i (lineHomotopy f g hfg (s, x)) = label i (g x) := by
  rw [mem_coordSet_iff, weight_lineHomotopy] at h
  rw [lineHomotopy_apply, label_combine _ _ _ _ _ _ _ h, ite_eq_right]
  simp [(hfg x i).resolve_right (mem_coordSet_iff.1 hg).ne']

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

private def reindexPt (p : MilnorTotalSpace G) : MilnorTotalSpace G :=
  ofFinsetCoord ((finite_support_weight p).toFinset.map τ) (extend τ (weight · p) 0)
    (extend τ (label · p) (label · p))
    (fun i hi ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      rw [τ.injective.extend_apply]
      exact weight_nonneg j p)
    (by simp [τ.injective.extend_apply,
      sum_weight_of_support_subset fun _ ↦ weight_eq_zero_of_notMem])

private theorem weight_reindexPt (p : MilnorTotalSpace G) (i : ℕ) :
    weight i (reindexPt τ p) = extend τ (weight · p) 0 i := by
  rw [reindexPt, weight_ofFinsetCoord]
  split_ifs with hi
  · rfl
  by_cases h : ∃ j, τ j = i
  · obtain ⟨j, rfl⟩ := h
    rw [τ.injective.extend_apply, weight_eq_zero_of_notMem (by simpa using hi)]
  · rw [extend_apply' _ _ _ h, Pi.zero_apply]

private theorem label_reindexPt {p : MilnorTotalSpace G} {i : ℕ} (hi : 0 < weight i p) :
    label (τ i) (reindexPt τ p) = label i p := by
  rw [reindexPt, label_ofFinsetCoord _ _ _ _ _ (by simpa using hi.ne')
    (by rwa [τ.injective.extend_apply]), τ.injective.extend_apply]

variable [TopologicalSpace G]

/-- **Moving the coordinates of the join** along an injection `τ` of the indices: the weight and the
label of `p` at `i` become those of `reindex τ p` at `τ i`, and the weights outside the range of `τ`
are zero. -/
def reindex : C(MilnorTotalSpace G, MilnorTotalSpace G) where
  toFun := reindexPt τ
  continuous_toFun := by
    refine continuous_iff.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp only [weight_reindexPt] <;>
      by_cases h : ∃ j, τ j = i
    · obtain ⟨j, rfl⟩ := h
      simpa only [τ.injective.extend_apply] using continuous_weight j
    · simpa only [extend_apply' _ _ _ h] using continuous_const
    · obtain ⟨j, rfl⟩ := h
      simp only [τ.injective.extend_apply]
      exact ((continuousOn_label j).mono fun p ↦ mem_coordSet_iff.2).congr fun p ↦
        label_reindexPt τ
    · simp [extend_apply' _ _ _ h]

/-- The weight of `reindex τ p` at `τ i` is the weight of `p` at `i`. -/
@[simp]
theorem weight_reindex (i : ℕ) (p : MilnorTotalSpace G) :
    weight (τ i) (reindex τ p) = weight i p :=
  (weight_reindexPt τ p _).trans (τ.injective.extend_apply _ _ _)

/-- The weights of `reindex τ p` outside the range of `τ` are zero. -/
theorem weight_reindex_of_notMem_range {i : ℕ} (hi : i ∉ range τ) (p : MilnorTotalSpace G) :
    weight i (reindex τ p) = 0 :=
  (weight_reindexPt τ p _).trans (extend_apply' _ _ _ hi)

/-- The label of `reindex τ p` at `τ i` is the label of `p` at `i`, if the weight there is
positive. -/
@[simp]
theorem label_reindex {i : ℕ} {p : MilnorTotalSpace G} (hi : p ∈ coordSet G i) :
    label (τ i) (reindex τ p) = label i p :=
  label_reindexPt τ (mem_coordSet_iff.1 hi)

/-- The point `reindex τ p` is determined by its weights and by its labels at the indices `τ i` for
which `p` has positive weight at `i`. -/
theorem eq_reindex {p q : MilnorTotalSpace G} (hw : ∀ i, weight (τ i) q = weight i p)
    (h0 : ∀ i ∉ range τ, weight i q = 0)
    (hl : ∀ i, p ∈ coordSet G i → label (τ i) q = label i p) : q = reindex τ p := by
  refine ext_coord (fun i ↦ ?_) fun i hi ↦ ?_ <;> by_cases h : i ∈ range τ
  · obtain ⟨j, rfl⟩ := h
    rw [hw, weight_reindex]
  · rw [h0 i h, weight_reindex_of_notMem_range τ h]
  · obtain ⟨j, rfl⟩ := h
    have hj : p ∈ coordSet G j := by simpa [hw] using hi
    rw [hl j hj, label_reindex τ hj]
  · simp [h0 i h] at hi

/-- Moving the coordinates along the identity changes nothing. -/
@[simp]
theorem reindex_refl : reindex (.refl ℕ) = ContinuousMap.id (MilnorTotalSpace G) :=
  ContinuousMap.ext fun _ ↦ (eq_reindex _ (by simp) (by simp) (by simp)).symm

/-- Moving the coordinates along `τ` and then along `ρ` is moving them along the composite. -/
theorem reindex_trans (ρ : ℕ ↪ ℕ) :
    reindex (G := G) (τ.trans ρ) = (reindex ρ).comp (reindex τ) := by
  refine ContinuousMap.ext fun p ↦ (eq_reindex _ (fun i ↦ ?_) (fun i hi ↦ ?_) fun i hi ↦ ?_).symm
  · simp
  · by_cases h : i ∈ range ρ
    · obtain ⟨j, rfl⟩ := h
      rw [ContinuousMap.comp_apply, weight_reindex, weight_reindex_of_notMem_range]
      rintro ⟨k, rfl⟩
      exact hi ⟨k, rfl⟩
    · exact weight_reindex_of_notMem_range ρ h _
  · have hi' : reindex τ p ∈ coordSet G (τ i) := by simpa using hi
    rw [Embedding.trans_apply, ContinuousMap.comp_apply, label_reindex ρ hi', label_reindex τ hi]

/-- Moving the coordinates carries the vertices at `i` to those at `τ i`. -/
@[simp]
theorem reindex_vertex (i : ℕ) (a : G) : reindex τ (vertex i a) = vertex (τ i) a := by
  refine (eq_reindex τ (fun j ↦ ?_) (fun j hj ↦ ?_) fun j hj ↦ ?_).symm
  · simp
  · rw [weight_vertex, ite_eq_right]
    rintro rfl
    exact hj ⟨i, rfl⟩
  · obtain rfl : j = i := by
      by_contra h
      simp [h] at hj
    simp

/-- Moving the coordinates commutes with the right action of `G`. -/
@[simp]
theorem reindex_op_smul [Monoid G] (g : G) (p : MilnorTotalSpace G) :
    reindex τ (op g • p) = op g • reindex τ p := by
  refine (eq_reindex τ (by simp) (fun i hi ↦ ?_) fun i hi ↦ ?_).symm
  · rw [weight_smul, weight_reindex_of_notMem_range τ hi]
  · have hi' : p ∈ coordSet G i := by simpa using hi
    rw [label_op_smul g (by simpa using hi'), label_reindex τ hi', label_op_smul g hi']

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

/-- **Moving the coordinates is homotopic to the identity** if `i < τ i` for all `i`. During the
arc `[1 / 2 ^ (i + 1), 1 / 2 ^ i]` of time the weight at `i` moves to `τ i`, whose own weight has
moved away before. -/
def reindexHomotopy (hτ : ∀ i, i < τ i) :
    (ContinuousMap.id (MilnorTotalSpace G)).Homotopy (reindex τ) where
  toFun z := combine z.2 (reindex τ z.2) (fun j ↦ 1 - dyadicArcParam j z.1) (arrival τ z.1)
    (fun j ↦ one_sub_nonneg (dyadicArcParam j z.1)) (arrival_nonneg τ z.1) (hasSum_reindex τ _ _)
  continuous_toFun := by
    have hd (i : ℕ) : Continuous fun z : I × MilnorTotalSpace G ↦ (dyadicArcParam i z.1 : ℝ) :=
      continuous_subtypeVal.comp ((continuous_dyadicArcParam i).comp continuous_fst)
    refine continuous_combine continuous_snd (by fun_prop) _ _ _
      (fun i ↦ continuous_const.sub (hd i)) (fun j ↦ ?_) fun z j ↦ ?_ <;>
      by_cases h : j ∈ range τ
    · obtain ⟨i, rfl⟩ := h
      simpa only [arrival_apply] using hd i
    · simpa only [arrival_of_notMem_range τ _ h] using continuous_const
    · obtain ⟨i, rfl⟩ := h
      rw [arrival_apply]
      rcases (nonneg (dyadicArcParam i z.1)).eq_or_lt with h0 | h0
      · exact .inr (by rw [← h0, zero_mul])
      · exact .inl (by simp [dyadicArcParam_eq_one_of_lt_of_pos (hτ i) h0])
    · exact .inr (by rw [arrival_of_notMem_range τ _ h, zero_mul])
  map_zero_left p := combine_eq_left _ _ _ _ _ _ _ (by simp) fun j ↦ by
    by_cases h : j ∈ range τ
    · obtain ⟨i, rfl⟩ := h
      simp [arrival_apply]
    · rw [arrival_of_notMem_range τ _ h, zero_mul]
  map_one_left p := combine_eq_right _ _ _ _ _ _ _ (by simp) fun j ↦ by
    by_cases h : j ∈ range τ
    · obtain ⟨i, rfl⟩ := h
      simp [arrival_apply]
    · simp [weight_reindex_of_notMem_range τ h]

private theorem reindexHomotopy_apply (hτ : ∀ i, i < τ i) (s : I) (p : MilnorTotalSpace G) :
    reindexHomotopy τ hτ (s, p) = combine p (reindex τ p) (fun j ↦ 1 - dyadicArcParam j s)
      (arrival τ s) (fun j ↦ one_sub_nonneg (dyadicArcParam j s)) (arrival_nonneg τ s)
      (hasSum_reindex τ _ _) := rfl

/-- The weight at `τ i` along `reindexHomotopy`: that of `p` at `τ i` leaves, and that of `p` at `i`
arrives. -/
@[simp]
theorem weight_reindexHomotopy (hτ : ∀ i, i < τ i) (i : ℕ) (s : I) (p : MilnorTotalSpace G) :
    weight (τ i) (reindexHomotopy τ hτ (s, p)) =
      (1 - dyadicArcParam (τ i) s) * weight (τ i) p + dyadicArcParam i s * weight i p := by
  rw [reindexHomotopy_apply, weight_combine, arrival_apply, weight_reindex]

/-- At an index outside the range of `τ` the weight of `p` leaves along `reindexHomotopy`. -/
theorem weight_reindexHomotopy_of_notMem_range (hτ : ∀ i, i < τ i) {i : ℕ} (hi : i ∉ range τ)
    (s : I) (p : MilnorTotalSpace G) :
    weight i (reindexHomotopy τ hτ (s, p)) = (1 - dyadicArcParam i s) * weight i p := by
  rw [reindexHomotopy_apply, weight_combine, arrival_of_notMem_range τ s hi, zero_mul, add_zero]

/-- As long as the weight of `p` at `i` has not left completely, the label at `i` along
`reindexHomotopy` is that of `p`. -/
theorem label_reindexHomotopy_of_lt_one (hτ : ∀ i, i < τ i) {i : ℕ} {s : I}
    {p : MilnorTotalSpace G} (hi : p ∈ coordSet G i) (hs : dyadicArcParam i s < 1) :
    label i (reindexHomotopy τ hτ (s, p)) = label i p := by
  have h : 0 < (1 - (dyadicArcParam i s : ℝ)) * weight i p :=
    mul_pos (sub_pos.2 hs) (mem_coordSet_iff.1 hi)
  rw [reindexHomotopy_apply, label_combine _ _ _ _ _ _ _ (add_pos_of_pos_of_nonneg h
    (mul_nonneg (arrival_nonneg τ s i) (weight_nonneg _ _))), ite_eq_left h]

/-- As soon as some of the weight of `p` at `i` has moved, the label at `τ i` along
`reindexHomotopy` is that of `p` at `i`. -/
theorem label_reindexHomotopy_of_pos (hτ : ∀ i, i < τ i) {i : ℕ} {s : I}
    {p : MilnorTotalSpace G} (hi : p ∈ coordSet G i) (hs : 0 < dyadicArcParam i s) :
    label (τ i) (reindexHomotopy τ hτ (s, p)) = label i p := by
  have h : 0 < (dyadicArcParam i s : ℝ) * weight i p := mul_pos hs (mem_coordSet_iff.1 hi)
  have h0 : (1 - (dyadicArcParam (τ i) s : ℝ)) * weight (τ i) p = 0 := by
    simp [dyadicArcParam_eq_one_of_lt_of_pos (hτ i) hs]
  rw [reindexHomotopy_apply, label_combine, ite_eq_right h0.not_gt, label_reindex τ hi]
  rwa [h0, zero_add, arrival_apply, weight_reindex]

/-- The homotopy from the identity to `reindex τ` is equivariant at each time. -/
theorem reindexHomotopy_op_smul [Monoid G] (hτ : ∀ i, i < τ i) (g : G) (s : I)
    (p : MilnorTotalSpace G) :
    reindexHomotopy τ hτ (s, op g • p) = op g • reindexHomotopy τ hτ (s, p) := by
  simp only [reindexHomotopy_apply, reindex_op_smul, combine_op_smul]

end Reindex

end TauCeti.MilnorTotalSpace
