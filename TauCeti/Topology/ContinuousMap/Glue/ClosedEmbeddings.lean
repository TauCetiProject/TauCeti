/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.UnionLift
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Data.Set.Inclusion

/-!
# Gluing continuous maps along two closed embeddings

Let `i : X₁ → Y` and `j : X₂ → Y` be closed embeddings whose ranges cover `Y`. Continuous maps
`a : C(X₁, Z)` and `b : C(X₂, Z)` that agree wherever `i x = j p` glue to a continuous map on `Y`,
`ContinuousMap.glueClosedEmbeddings`, restricting to `a` along `i` and to `b` along `j`. It is the
only such map (`ContinuousMap.eq_glueClosedEmbeddings`), since a continuous map on `Y` is
determined by its restrictions to the two pieces (`ContinuousMap.ext_of_range_union_range`).
Consequently two spaces covered by closed embeddings of the same two pieces, with the same points
of the pieces identified, are homeomorphic (`Homeomorph.ofIsClosedEmbeddings`).

This is the universal property of a space recorded as the union of two closed pieces, as in
`TauCeti.DehnFilling` and `TauCeti.SphereSurgery`. Mathlib's `ContinuousMap.liftCover` needs a
cover by neighbourhoods of every point, which two closed sets need not be.

## Main definitions

* `ContinuousMap.glueClosedEmbeddings`: the glued map, with the evaluation lemmas
  `ContinuousMap.glueClosedEmbeddings_apply_left` and
  `ContinuousMap.glueClosedEmbeddings_apply_right`.
* `Homeomorph.ofIsClosedEmbeddings`: the homeomorphism between two spaces glued from the same two
  pieces along the same identifications.
* `Homeomorph.unionOfIsClosed` glues compatible homeomorphisms on pairs of closed subsets.

## Main results

* `ContinuousMap.ext_of_range_union_range`: continuous maps agreeing along two maps whose ranges
  cover are equal.
* `ContinuousMap.eq_glueClosedEmbeddings`: uniqueness of the glued map.
* `ContinuousMap.exists_prod_extension_of_isClosed`: maps on `W × S` and `W × T`, for closed sets
  `S` and `T` covering `Y`, glue to a map on `W × Y`.

## References

* The PaperLib contributors give the closed-set gluing result
  `TauCeti.homeomorphUnionOfClosed` in
  [PlanarSchoenflies.lean](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/PlanarSchoenflies.lean).
-/

public section

noncomputable section

open Set Topology

namespace ContinuousMap

variable {X₁ X₂ Y Z : Type*} [TopologicalSpace Y] {i : X₁ → Y} {j : X₂ → Y}

/-- **Continuous maps agreeing along two maps whose ranges cover are equal.** -/
theorem ext_of_range_union_range [TopologicalSpace Z] {f g : C(Y, Z)}
    (hij : range i ∪ range j = univ) (hi : ∀ x, f (i x) = g (i x)) (hj : ∀ p, f (j p) = g (j p)) :
    f = g := by
  ext y
  obtain ⟨x, rfl⟩ | ⟨p, rfl⟩ := hij.symm ▸ mem_univ y
  exacts [hi x, hj p]

variable [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- The function underlying `ContinuousMap.glueClosedEmbeddings`: `a` on the range of `i` and `b`
on the range of `j`, glued over the cover of `Y` by the two ranges. -/
private def glueFun {a : X₁ → Z} {b : X₂ → Z} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hij : range i ∪ range j = univ) (hab : ∀ x p, i x = j p → a x = b p) : Y → Z :=
  liftCover (fun k ↦ cond k (range i) (range j))
    (fun k ↦ match k with
      | true => a ∘ hi.toHomeomorph.symm
      | false => b ∘ hj.toHomeomorph.symm)
    (by
      have key (y : Y) (hy : y ∈ range i) (hy' : y ∈ range j) :
          a (hi.toHomeomorph.symm ⟨y, hy⟩) = b (hj.toHomeomorph.symm ⟨y, hy'⟩) :=
        hab _ _ ((congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply ⟨y, hy⟩)).trans
          (congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨y, hy'⟩)).symm)
      rintro (_ | _) (_ | _) y hk hk'
      exacts [rfl, (key y hk' hk).symm, key y hk hk', rfl])
    (union_eq_iUnion.symm.trans hij)

private theorem glueFun_apply_left {a : X₁ → Z} {b : X₂ → Z} (hi : IsEmbedding i)
    (hj : IsEmbedding j) (hij : range i ∪ range j = univ) (hab : ∀ x p, i x = j p → a x = b p)
    (x : X₁) : glueFun hi hj hij hab (i x) = a x :=
  (liftCover_of_mem (i := true) (mem_range_self x)).trans
    (congrArg a (IsEmbedding.toHomeomorph_symm_apply _ x))

private theorem glueFun_apply_right {a : X₁ → Z} {b : X₂ → Z} (hi : IsEmbedding i)
    (hj : IsEmbedding j) (hij : range i ∪ range j = univ) (hab : ∀ x p, i x = j p → a x = b p)
    (p : X₂) : glueFun hi hj hij hab (j p) = b p :=
  (liftCover_of_mem (i := false) (mem_range_self p)).trans
    (congrArg b (IsEmbedding.toHomeomorph_symm_apply _ p))

variable [TopologicalSpace Z]

/-- **Gluing along two closed embeddings.** Continuous maps `a` and `b` on the sources of closed
embeddings `i` and `j` whose ranges cover `Y`, agreeing wherever `i x = j p`, glue to a continuous
map on `Y` (`ContinuousMap.eq_glueClosedEmbeddings`). -/
def glueClosedEmbeddings (a : C(X₁, Z)) (b : C(X₂, Z)) (hi : IsClosedEmbedding i)
    (hj : IsClosedEmbedding j) (hij : range i ∪ range j = univ)
    (hab : ∀ x p, i x = j p → a x = b p) : C(Y, Z) where
  toFun := glueFun hi.isEmbedding hj.isEmbedding hij hab
  continuous_toFun := by
    have hI : ContinuousOn (glueFun hi.isEmbedding hj.isEmbedding hij hab) (range i) := by
      rw [← image_univ, hi.isInducing.continuousOn_image_iff]
      exact (continuous_congr (glueFun_apply_left _ _ hij hab)).2 a.continuous |>.continuousOn
    have hJ : ContinuousOn (glueFun hi.isEmbedding hj.isEmbedding hij hab) (range j) := by
      rw [← image_univ, hj.isInducing.continuousOn_image_iff]
      exact (continuous_congr (glueFun_apply_right _ _ hij hab)).2 b.continuous |>.continuousOn
    rw [← continuousOn_univ, ← hij]
    exact hI.union_of_isClosed hJ hi.isClosed_range hj.isClosed_range

variable (a : C(X₁, Z)) (b : C(X₂, Z)) (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
  (hij : range i ∪ range j = univ) (hab : ∀ x p, i x = j p → a x = b p)

/-- The glued map restricts to `a` along `i`. -/
@[simp]
theorem glueClosedEmbeddings_apply_left (x : X₁) :
    glueClosedEmbeddings a b hi hj hij hab (i x) = a x :=
  glueFun_apply_left hi.isEmbedding hj.isEmbedding hij hab x

/-- The glued map restricts to `b` along `j`. -/
@[simp]
theorem glueClosedEmbeddings_apply_right (p : X₂) :
    glueClosedEmbeddings a b hi hj hij hab (j p) = b p :=
  glueFun_apply_right hi.isEmbedding hj.isEmbedding hij hab p

variable {a b hi hj hij hab} in
/-- **Uniqueness of the glued map**: a continuous map on `Y` restricting to `a` along `i` and to
`b` along `j` is `ContinuousMap.glueClosedEmbeddings`. -/
theorem eq_glueClosedEmbeddings {f : C(Y, Z)} (hfi : ∀ x, f (i x) = a x)
    (hfj : ∀ p, f (j p) = b p) : f = glueClosedEmbeddings a b hi hj hij hab :=
  ext_of_range_union_range hij (by simpa using hfi) (by simpa using hfj)

/-- **Gluing families over two closed subsets.** Let `S` and `T` be closed subsets covering `Y`.
Continuous maps on `W × S` and `W × T` which agree over `S ∩ T` glue to a continuous map on `W × Y`.
For `W` the unit interval, this glues homotopies. -/
theorem exists_prod_extension_of_isClosed {W : Type*} [TopologicalSpace W] {S T : Set Y}
    (hS : IsClosed S) (hT : IsClosed T) (hST : S ∪ T = univ) (a : C(W × S, Z)) (b : C(W × T, Z))
    (hab : ∀ w y (hy : y ∈ S) (hy' : y ∈ T), a (w, ⟨y, hy⟩) = b (w, ⟨y, hy'⟩)) :
    ∃ f : C(W × Y, Z), (∀ w y (hy : y ∈ S), f (w, y) = a (w, ⟨y, hy⟩)) ∧
      ∀ w y (hy : y ∈ T), f (w, y) = b (w, ⟨y, hy⟩) := by
  have hi : IsClosedEmbedding (Prod.map id Subtype.val : W × S → W × Y) :=
    IsClosedEmbedding.id.prodMap hS.isClosedEmbedding_subtypeVal
  have hj : IsClosedEmbedding (Prod.map id Subtype.val : W × T → W × Y) :=
    IsClosedEmbedding.id.prodMap hT.isClosedEmbedding_subtypeVal
  have hij : range (Prod.map id Subtype.val : W × S → W × Y) ∪
      range (Prod.map id Subtype.val : W × T → W × Y) = univ := by
    simp [range_prodMap, ← prod_union, hST]
  have hglue (q : W × S) (r : W × T)
      (hqr : Prod.map id Subtype.val q = Prod.map id Subtype.val r) : a q = b r := by
    obtain ⟨w, y, hy⟩ := q
    obtain ⟨w', y', hy'⟩ := r
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hqr
    exact hab _ _ hy hy'
  exact ⟨glueClosedEmbeddings a b hi hj hij hglue,
    fun w y hy ↦ glueClosedEmbeddings_apply_left a b hi hj hij hglue (w, ⟨y, hy⟩),
    fun w y hy ↦ glueClosedEmbeddings_apply_right a b hi hj hij hglue (w, ⟨y, hy⟩)⟩

end ContinuousMap

namespace Homeomorph

variable {X₁ X₂ Y Y' : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
  [TopologicalSpace Y'] {i : X₁ → Y} {j : X₂ → Y} {i' : X₁ → Y'} {j' : X₂ → Y'}

/-- **Two spaces glued from the same closed pieces along the same identifications are
homeomorphic.** If closed embeddings `i`, `j` cover `Y`, closed embeddings `i'`, `j'` cover `Y'`,
and `i x = j p` exactly when `i' x = j' p`, then `Y ≃ₜ Y'`, by a homeomorphism carrying `i` to `i'`
and `j` to `j'`. -/
def ofIsClosedEmbeddings (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (hij : range i ∪ range j = univ) (hi' : IsClosedEmbedding i') (hj' : IsClosedEmbedding j')
    (hij' : range i' ∪ range j' = univ) (h : ∀ x p, i x = j p ↔ i' x = j' p) : Y ≃ₜ Y' :=
  let f := ContinuousMap.glueClosedEmbeddings ⟨i', hi'.continuous⟩ ⟨j', hj'.continuous⟩ hi hj hij
    fun x p ↦ (h x p).1
  let f' := ContinuousMap.glueClosedEmbeddings ⟨i, hi.continuous⟩ ⟨j, hj.continuous⟩ hi' hj' hij'
    fun x p ↦ (h x p).2
  { toFun := f
    invFun := f'
    left_inv := fun y ↦ by
      obtain ⟨x, rfl⟩ | ⟨p, rfl⟩ := hij.symm ▸ mem_univ y <;> simp [f, f']
    right_inv := fun y ↦ by
      obtain ⟨x, rfl⟩ | ⟨p, rfl⟩ := hij'.symm ▸ mem_univ y <;> simp [f, f']
    continuous_toFun := f.continuous
    continuous_invFun := f'.continuous }

variable (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j) (hij : range i ∪ range j = univ)
  (hi' : IsClosedEmbedding i') (hj' : IsClosedEmbedding j') (hij' : range i' ∪ range j' = univ)
  (h : ∀ x p, i x = j p ↔ i' x = j' p)

/-- The homeomorphism `Homeomorph.ofIsClosedEmbeddings` carries `i` to `i'`. -/
@[simp]
theorem ofIsClosedEmbeddings_apply_left (x : X₁) :
    ofIsClosedEmbeddings hi hj hij hi' hj' hij' h (i x) = i' x :=
  ContinuousMap.glueClosedEmbeddings_apply_left (Z := Y') ⟨i', hi'.continuous⟩
    ⟨j', hj'.continuous⟩ hi hj hij (fun x p ↦ (h x p).1) x

/-- The homeomorphism `Homeomorph.ofIsClosedEmbeddings` carries `j` to `j'`. -/
@[simp]
theorem ofIsClosedEmbeddings_apply_right (p : X₂) :
    ofIsClosedEmbeddings hi hj hij hi' hj' hij' h (j p) = j' p :=
  ContinuousMap.glueClosedEmbeddings_apply_right (Z := Y') ⟨i', hi'.continuous⟩
    ⟨j', hj'.continuous⟩ hi hj hij (fun x p ↦ (h x p).1) p

/-- The inverse of the homeomorphism `Homeomorph.ofIsClosedEmbeddings` carries `i'` to `i`. -/
@[simp]
theorem ofIsClosedEmbeddings_symm_apply_left (x : X₁) :
    (ofIsClosedEmbeddings hi hj hij hi' hj' hij' h).symm (i' x) = i x :=
  (Homeomorph.symm_apply_eq _).2 (ofIsClosedEmbeddings_apply_left hi hj hij hi' hj' hij' h x).symm

/-- The inverse of the homeomorphism `Homeomorph.ofIsClosedEmbeddings` carries `j'` to `j`. -/
@[simp]
theorem ofIsClosedEmbeddings_symm_apply_right (p : X₂) :
    (ofIsClosedEmbeddings hi hj hij hi' hj' hij' h).symm (j' p) = j p :=
  (Homeomorph.symm_apply_eq _).2 (ofIsClosedEmbeddings_apply_right hi hj hij hi' hj' hij' h p).symm

section Union

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  {A₁ A₂ : Set X} {B₁ B₂ : Set Z}

/-- Glue homeomorphisms of closed subsets to a homeomorphism of their unions. A point of the left
source piece and a point of the right source piece must agree exactly when their images agree. -/
def unionOfIsClosed (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (e₁ : A₁ ≃ₜ B₁) (e₂ : A₂ ≃ₜ B₂)
    (h : ∀ (u : A₁) (v : A₂), (u : X) = (v : X) ↔ (e₁ u : Z) = (e₂ v : Z)) :
    ↥(A₁ ∪ A₂) ≃ₜ ↥(B₁ ∪ B₂) := by
  have hi₁ : IsClosedEmbedding (inclusion (subset_union_left : A₁ ⊆ A₁ ∪ A₂)) :=
    .inclusion _ (hA₁.preimage continuous_subtypeVal)
  have hi₂ : IsClosedEmbedding (inclusion (subset_union_right : A₂ ⊆ A₁ ∪ A₂)) :=
    .inclusion _ (hA₂.preimage continuous_subtypeVal)
  have hj₁ : IsClosedEmbedding (inclusion (subset_union_left : B₁ ⊆ B₁ ∪ B₂) ∘ e₁) :=
    (IsClosedEmbedding.inclusion _ (hB₁.preimage continuous_subtypeVal)).comp e₁.isClosedEmbedding
  have hj₂ : IsClosedEmbedding (inclusion (subset_union_right : B₂ ⊆ B₁ ∪ B₂) ∘ e₂) :=
    (IsClosedEmbedding.inclusion _ (hB₂.preimage continuous_subtypeVal)).comp e₂.isClosedEmbedding
  refine ofIsClosedEmbeddings hi₁ hi₂ (range_inclusion_union_range_inclusion A₁ A₂) hj₁ hj₂ ?_ ?_
  · rw [e₁.surjective.range_comp, e₂.surjective.range_comp]
    exact range_inclusion_union_range_inclusion B₁ B₂
  · intro u v
    simpa only [Subtype.ext_iff, Function.comp_apply, coe_inclusion] using h u v

variable (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
  (e₁ : A₁ ≃ₜ B₁) (e₂ : A₂ ≃ₜ B₂)
  (h : ∀ (u : A₁) (v : A₂), (u : X) = (v : X) ↔ (e₁ u : Z) = (e₂ v : Z))

/-- The glued homeomorphism restricts to `e₁` on the left piece. -/
@[simp]
theorem unionOfIsClosed_apply_left (u : A₁) :
    unionOfIsClosed hA₁ hA₂ hB₁ hB₂ e₁ e₂ h (inclusion subset_union_left u) =
      inclusion subset_union_left (e₁ u) := by
  simp only [unionOfIsClosed, ofIsClosedEmbeddings_apply_left, Function.comp_apply]

/-- The glued homeomorphism restricts to `e₂` on the right piece. -/
@[simp]
theorem unionOfIsClosed_apply_right (v : A₂) :
    unionOfIsClosed hA₁ hA₂ hB₁ hB₂ e₁ e₂ h (inclusion subset_union_right v) =
      inclusion subset_union_right (e₂ v) := by
  simp only [unionOfIsClosed, ofIsClosedEmbeddings_apply_right, Function.comp_apply]

/-- The inverse of the glued homeomorphism restricts to `e₁.symm` on the left piece. -/
@[simp]
theorem unionOfIsClosed_symm_apply_left (u : B₁) :
    (unionOfIsClosed hA₁ hA₂ hB₁ hB₂ e₁ e₂ h).symm (inclusion subset_union_left u) =
      inclusion subset_union_left (e₁.symm u) := by
  rw [Homeomorph.symm_apply_eq, unionOfIsClosed_apply_left, e₁.apply_symm_apply]

/-- The inverse of the glued homeomorphism restricts to `e₂.symm` on the right piece. -/
@[simp]
theorem unionOfIsClosed_symm_apply_right (v : B₂) :
    (unionOfIsClosed hA₁ hA₂ hB₁ hB₂ e₁ e₂ h).symm (inclusion subset_union_right v) =
      inclusion subset_union_right (e₂.symm v) := by
  rw [Homeomorph.symm_apply_eq, unionOfIsClosed_apply_right, e₂.apply_symm_apply]

end Union

end Homeomorph
