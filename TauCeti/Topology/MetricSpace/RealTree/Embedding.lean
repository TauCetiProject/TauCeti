/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.GroupTheory.LambdaTree.ZeroHyperbolic
import TauCeti.Topology.MetricSpace.GromovProduct
import TauCeti.Topology.MetricSpace.RealTree.FourPoint
import TauCeti.Topology.MetricSpace.RealTree.LambdaTree

/-!
# The real tree spanned by a space with the four-point condition

A pseudometric space has an isometry to a real tree if and only if it satisfies the four-point
condition. The isometry identifies exactly the points at distance `0`, so it is injective when the
space is a metric space. So the four-point condition describes the subspaces of real trees, whether
or not they are connected or complete, while real trees themselves are the nonempty geodesic metric
spaces that satisfy it (`TauCeti.isRealTree_iff_fourPointCondition`).

When the space has a point `ρ`, the real tree can be chosen to be *spanned* by the image of the
space: it is the union of the segments from the image of `ρ` to the images of the other points. A
real tree spanned in this way is unique up to a unique isometry, and it embeds in every real tree
that contains the space. This gives real trees from combinatorial data: a tree given by the
distances between its vertices has a version in which the edges are segments.

## Main results

* `TauCeti.FourPointCondition.exists_isRealTree_isometry`: a pseudometric space with the four-point
  condition and a point `ρ` has an isometry to a real tree that is the union of the segments from
  the image of `ρ` to the images of the points of the space.
* `TauCeti.fourPointCondition_iff_exists_isRealTree_isometry`: a pseudometric space, empty or not,
  satisfies the four-point condition if and only if it has an isometry to a real tree.
* `TauCeti.FourPointCondition.existsUnique_isometry_comp_eq`: if `T` satisfies the four-point
  condition and is the union of the segments from `ρ` to the points of a subspace, then an isometry
  from this subspace to a real tree has a unique extension to an isometry from `T`.
* `TauCeti.IsRealTree.existsUnique_isometryEquiv_comp_eq`: two real trees spanned by the same space
  are isometric, by a unique isometry that fixes the points of the space.

## Implementation notes

The tree is made of the pairs `(x, s)` with `0 ≤ s ≤ d(ρ, x)`, where `(x, s)` stands for the point
at distance `s` from `ρ` on the segment from `ρ` to `x`. The segments to `x` and to `y` share their
initial parts of length `(x | y)_ρ`, the Gromov product, so the distance between `(x, s)` and
`(y, t)` is `s + t - 2 min (s, t, (x | y)_ρ)`. The four-point condition gives the triangle
inequality, and pairs at distance `0` are identified.

`TauCeti.LyndonLength.ChiswellTree` is the same construction for a length function on a group with
values in an ordered abelian group, and `TauCeti.LyndonLength.chiswellEmbed` is the counterpart of
the extension theorem. That tree is defined only for a `TauCeti.LyndonLength`, so it does not apply
to a space without a group, such as the vertices of a combinatorial tree. A `TauCeti.LambdaMetric`
does not allow distinct points at distance `0`, so it does not cover pseudometric spaces either.

## References

* I. Chiswell, *Introduction to Λ-trees*, World Scientific, 2001, §2.4, for the construction.
* S. N. Evans, *Probability and Real Trees*, Lecture Notes in Mathematics 1920, Springer, 2008,
  Chapter 3, for real trees and the four-point condition.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  modules `BGW.ContinuumTrees.RootedSampledReconstructionAuxArcs` (definition
  `RootedArcCompletion`) and `BGW.ContinuumTrees.RootedSampledReconstructionAuxTripod` (theorem
  `exists_isometry_arcCompletion`): an earlier formalization of the same construction, followed by a
  completion, for a sequence of points given by its array of distances.
-/

public section

open Metric Set

namespace TauCeti

universe u

/-! ### The construction -/

section Construction

variable {X : Type u} [PseudoMetricSpace X]

/-- The points of the segments from `ρ` to the points of `X`: the pair `(x, s)` stands for the point
at distance `s` from `ρ` on the segment to `x`. The four-point condition is a parameter because the
distance below depends on it. -/
private structure Branch (_ : FourPointCondition X) (ρ : X) : Type u where
  /-- The point `x` at the end of the segment. -/
  tip : X
  /-- The distance `s` from `ρ`. -/
  height : Icc (0 : ℝ) (dist ρ tip)

variable {h : FourPointCondition X} {ρ : X}

/-- The length `min (s, t, (x | y)_ρ)` shared by the segments from `ρ` to `(x, s)` and to
`(y, t)`. -/
private noncomputable def overlap (p q : Branch h ρ) : ℝ :=
  min (min p.height q.height) (gromovProduct ρ p.tip q.tip)

private theorem min_overlap_le (p q r : Branch h ρ) :
    min (overlap p q) (overlap q r) ≤ overlap p r := by
  have := fourPointCondition_iff_gromovProduct.1 h ρ q.tip p.tip r.tip
  grind [overlap, gromovProduct_comm]

private noncomputable instance : PseudoMetricSpace (Branch h ρ) where
  dist p q := p.height + q.height - 2 * overlap p q
  dist_self p := by grind [overlap, gromovProduct_self, p.height.property.2]
  dist_comm p q := by grind [overlap, gromovProduct_comm]
  dist_triangle p q r := by grind [overlap, min_overlap_le p q r]

private theorem dist_branch (p q : Branch h ρ) :
    dist p q = p.height + q.height - 2 * overlap p q :=
  rfl

variable (h) in
/-- The point at distance `s` from `ρ` on the segment to `x`. -/
private noncomputable def point (x : X) (s : Icc (0 : ℝ) (dist ρ x)) :
    SeparationQuotient (Branch h ρ) :=
  SeparationQuotient.mk ⟨x, s⟩

private theorem exists_point_eq (p : SeparationQuotient (Branch h ρ)) : ∃ x s, point h x s = p :=
  let ⟨⟨x, s⟩, hp⟩ := SeparationQuotient.surjective_mk p
  ⟨x, s, hp⟩

private theorem dist_point_point {x y : X} (s : Icc (0 : ℝ) (dist ρ x))
    (t : Icc (0 : ℝ) (dist ρ y)) :
    dist (point h x s) (point h y t) =
      s + t - 2 * min (min (s : ℝ) t) (gromovProduct ρ x y) := by
  rw [point, point, SeparationQuotient.dist_mk, dist_branch, overlap]

private theorem dist_point_self (x : X) (s t : Icc (0 : ℝ) (dist ρ x)) :
    dist (point h x s) (point h x t) = |(s : ℝ) - t| := by
  rw [dist_point_point, gromovProduct_self]
  grind

private theorem isometry_point (x : X) : Isometry (point h (ρ := ρ) x) :=
  .of_dist_eq fun s t ↦ by rw [dist_point_self, Subtype.dist_eq, Real.dist_eq]

variable (h ρ) in
/-- The embedding of `X`, which sends `x` to the end of the segment from `ρ` to `x`. -/
private noncomputable def embed (x : X) : SeparationQuotient (Branch h ρ) :=
  point h x ⟨dist ρ x, right_mem_Icc.2 dist_nonneg⟩

private theorem isometry_embed : Isometry (embed h ρ) :=
  .of_dist_eq fun x y ↦ by
    rw [embed, embed, dist_point_point, min_eq_right (le_min (gromovProduct_le_dist_left ..)
      (gromovProduct_le_dist_right ..)), gromovProduct_eq]
    ring

private theorem dist_embed_point (x : X) (s : Icc (0 : ℝ) (dist ρ x)) :
    dist (embed h ρ ρ) (point h x s) = s := by
  simp [embed, dist_point_point, s.property.1]

private theorem point_mem_treeSegment (x : X) (s : Icc (0 : ℝ) (dist ρ x)) :
    point h x s ∈ treeSegment (embed h ρ ρ) (embed h ρ x) := by
  have hsx : dist (point h x s) (embed h ρ x) = dist ρ x - s := by
    rw [embed, dist_point_self, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 s.property.2)]
  rw [mem_treeSegment, isometry_embed.dist_eq, dist_embed_point, hsx, add_sub_cancel]

/-- Two points of the segment from `ρ` to `x` are joined by a segment. -/
private theorem exists_isSegment_point (x : X) (s t : Icc (0 : ℝ) (dist ρ x)) :
    ∃ σ, (LambdaMetric.ofDist (SeparationQuotient (Branch h ρ))).IsSegment σ
      (point h x s) (point h x t) := by
  have := (isRealTree_Icc (dist_nonneg (x := ρ) (y := x))).isGeodesicSpace
  obtain ⟨σ, hσ⟩ := LambdaMetric.isGeodesic_iff.1 (LambdaMetric.isGeodesic_ofDist_iff.2 this) s t
  exact ⟨_, (isometry_point x).isSegment_ofDist_image_iff.2 hσ⟩

private theorem isGeodesic_branch :
    (LambdaMetric.ofDist (SeparationQuotient (Branch h ρ))).IsGeodesic := by
  refine LambdaMetric.isGeodesic_iff.2 fun p q ↦ ?_
  obtain ⟨x, s, rfl⟩ := exists_point_eq p
  obtain ⟨y, t, rfl⟩ := exists_point_eq q
  -- the segment goes down to the last common point of the segments from `ρ`, and up again
  let m : ℝ := min (min (s : ℝ) t) (gromovProduct ρ x y)
  have hm : 0 ≤ m := le_min (le_min s.property.1 t.property.1) (gromovProduct_nonneg ..)
  have hms : m ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have hmt : m ≤ t := (min_le_left _ _).trans (min_le_right _ _)
  have hmxy : m ≤ gromovProduct ρ x y := min_le_right _ _
  let a : Icc (0 : ℝ) (dist ρ x) := ⟨m, hm, hms.trans s.property.2⟩
  let b : Icc (0 : ℝ) (dist ρ y) := ⟨m, hm, hmt.trans t.property.2⟩
  have hab : point h x a = point h y b := by
    rw [← dist_eq_zero, dist_point_point, min_self, min_eq_left hmxy]
    ring
  obtain ⟨σ, hσ⟩ := exists_isSegment_point (h := h) x s a
  obtain ⟨τ, hτ⟩ := exists_isSegment_point (h := h) y b t
  rw [← hab] at hτ
  have hsa : dist (point h x s) (point h x a) = s - m := by
    rw [dist_point_self, abs_of_nonneg (sub_nonneg.2 hms)]
  have hbt : dist (point h x a) (point h y t) = t - m := by
    rw [hab, dist_point_self, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hmt)]
  refine ⟨σ ∪ τ, hσ.union hτ ?_⟩
  simp only [LambdaMetric.ofDist_apply]
  rw [hsa, hbt, dist_point_point]
  ring

private theorem isRealTree_branch : IsRealTree (SeparationQuotient (Branch h ρ)) := by
  refine isRealTree_iff_isTree_ofDist.2 <|
    isGeodesic_branch.isTree (embed h ρ ρ) (fun _ _ ↦ Even.all _) fun p q r ↦ ?_
  obtain ⟨x, s, rfl⟩ := exists_point_eq p
  obtain ⟨y, t, rfl⟩ := exists_point_eq q
  obtain ⟨z, w, rfl⟩ := exists_point_eq r
  have := min_overlap_le (h := h) (ρ := ρ) ⟨x, s⟩ ⟨y, t⟩ ⟨z, w⟩
  simp only [LambdaMetric.ofDist_apply, dist_embed_point, dist_point_point]
  grind [overlap]

end Construction

/-! ### Existence -/

/-- **A space with the four-point condition spans a real tree.** If a pseudometric space `X`
satisfies the four-point condition, then for every point `ρ` of `X` there is an isometry `f` from
`X` to a real tree which is the union of the segments from `f ρ` to the points `f x`. -/
theorem FourPointCondition.exists_isRealTree_isometry {X : Type u} [PseudoMetricSpace X]
    (h : FourPointCondition X) (ρ : X) :
    ∃ (T : Type u) (_ : MetricSpace T) (f : X → T), IsRealTree T ∧ Isometry f ∧
      ∀ p, ∃ x, p ∈ treeSegment (f ρ) (f x) := by
  refine ⟨_, inferInstance, embed h ρ, isRealTree_branch, isometry_embed, fun p ↦ ?_⟩
  obtain ⟨x, s, rfl⟩ := exists_point_eq p
  exact ⟨x, point_mem_treeSegment x s⟩

/-- **The subspaces of real trees.** A pseudometric space, empty or not, satisfies the four-point
condition if and only if it has an isometry to a real tree. This isometry is injective when the
space is a metric space. -/
theorem fourPointCondition_iff_exists_isRealTree_isometry {X : Type u} [PseudoMetricSpace X] :
    FourPointCondition X ↔
      ∃ (T : Type u) (_ : MetricSpace T) (f : X → T), IsRealTree T ∧ Isometry f := by
  refine ⟨fun h ↦ ?_, fun ⟨T, _, f, hT, hf⟩ ↦ hT.fourPointCondition.of_isometry hf⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨ρ⟩⟩
  · -- the empty space embeds in a point
    exact ⟨PUnit, inferInstance, isEmptyElim,
      isRealTree_iff_isTree_ofDist.2 LambdaMetric.isTree_of_subsingleton, isometry_subsingleton⟩
  · obtain ⟨T, _, f, hT, hf, -⟩ := h.exists_isRealTree_isometry ρ
    exact ⟨T, _, f, hT, hf⟩

/-! ### Uniqueness -/

section Uniqueness

variable {X T T' : Type*} [PseudoMetricSpace X] [MetricSpace T] [MetricSpace T'] {f : X → T}
  {g : X → T'} {ρ : X}

/-- **Extension of isometries.** Let `T` satisfy the four-point condition, and let `f : X → T` be an
isometry such that `T` is the union of the segments from `f ρ` to the points `f x`. Then every
isometry `g` from `X` to a real tree is `e ∘ f` for a unique isometry `e` from `T` to this tree. -/
theorem FourPointCondition.existsUnique_isometry_comp_eq (h : FourPointCondition T)
    (hT' : IsRealTree T') (hf : Isometry f) (hspan : ∀ p, ∃ x, p ∈ treeSegment (f ρ) (f x))
    (hg : Isometry g) : ∃! e : T → T', Isometry e ∧ ∀ x, e (f x) = g x := by
  have := hT'.isGeodesicSpace
  -- distances between points of the segments from `ρ` are the same in both spaces
  have hdist {x y : X} {p q : T} {p' q' : T'} (hp : p ∈ treeSegment (f ρ) (f x))
      (hq : q ∈ treeSegment (f ρ) (f y)) (hp' : p' ∈ treeSegment (g ρ) (g x))
      (hq' : q' ∈ treeSegment (g ρ) (g y)) (hpp' : dist (g ρ) p' = dist (f ρ) p)
      (hqq' : dist (g ρ) q' = dist (f ρ) q) : dist p' q' = dist p q := by
    have h₁ := h.gromovProduct_eq_min_of_mem_treeSegment hp hq
    have h₂ := hT'.fourPointCondition.gromovProduct_eq_min_of_mem_treeSegment hp' hq'
    rw [hf.gromovProduct_eq] at h₁
    rw [hg.gromovProduct_eq, hpp', hqq', ← h₁] at h₂
    simp only [gromovProduct_eq] at h₂
    linarith
  choose x hx using hspan
  have hpoint (p : T) : ∃ p' ∈ treeSegment (g ρ) (g (x p)), dist (g ρ) p' = dist (f ρ) p := by
    obtain ⟨p', h₁, h₂⟩ := IsGeodesicSpace.exists_dist_eq_dist_sub (x := g ρ) (y := g (x p))
      (dist_nonneg (x := f ρ) (y := p))
      (by simpa only [hg.dist_eq, hf.dist_eq] using dist_le_of_mem_treeSegment (hx p))
    exact ⟨p', by rw [mem_treeSegment, h₁, h₂]; ring, h₁⟩
  choose e he hed using hpoint
  refine ⟨e, ⟨.of_dist_eq fun p q ↦ hdist (hx p) (hx q) (he p) (he q) (hed p) (hed q),
    fun y ↦ ?_⟩, fun e' ⟨he', hcomp⟩ ↦ funext fun p ↦ ?_⟩
  · rw [← dist_eq_zero, hdist (hx _) (right_mem_treeSegment _ (f y)) (he _)
      (right_mem_treeSegment _ _) (hed _) (by rw [hg.dist_eq, hf.dist_eq]), dist_self]
  · refine hT'.fourPointCondition.eq_of_mem_treeSegment ?_ (he p) ?_
    · simpa only [mem_treeSegment, ← hcomp, he'.dist_eq] using hx p
    · rw [hed, ← hcomp, he'.dist_eq]

/-- **Uniqueness of the spanned real tree.** If `f` and `g` are isometries from `X` to two real
trees, each of which is the union of the segments from the image of `ρ` to the image of `X`, then a
unique isometry from the first tree onto the second one sends `f x` to `g x` for every `x`. -/
theorem IsRealTree.existsUnique_isometryEquiv_comp_eq (hT : IsRealTree T) (hT' : IsRealTree T')
    (hf : Isometry f) (hspan : ∀ p, ∃ x, p ∈ treeSegment (f ρ) (f x)) (hg : Isometry g)
    (hspan' : ∀ p, ∃ x, p ∈ treeSegment (g ρ) (g x)) :
    ∃! e : T ≃ᵢ T', ∀ x, e (f x) = g x := by
  have h := hT.fourPointCondition
  have h' := hT'.fourPointCondition
  obtain ⟨e, ⟨he, hef⟩, he_unique⟩ := h.existsUnique_isometry_comp_eq hT' hf hspan hg
  obtain ⟨e', ⟨he', heg⟩, -⟩ := h'.existsUnique_isometry_comp_eq hT hg hspan' hf
  have hright : ∀ p, e (e' p) = p := congrFun <|
    (h'.existsUnique_isometry_comp_eq hT' hg hspan' hg).unique
      ⟨he.comp he', fun x ↦ (congrArg e (heg x)).trans (hef x)⟩ ⟨isometry_id, fun _ ↦ rfl⟩
  exact ⟨.mk' e e' hright he, hef,
    fun φ hφ ↦ IsometryEquiv.ext <| congrFun (he_unique φ ⟨φ.isometry, hφ⟩)⟩

end Uniqueness

end TauCeti
