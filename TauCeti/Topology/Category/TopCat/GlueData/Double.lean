/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopCat.GlueData
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Doubling a space along an open subset

Gluing two copies of a topological space `X` along an open subset `U` by the identity gives the
gluing data `TauCeti.doubleGlueData X U`. Two points of the glued space coming from the charts
are equal exactly when they are images of the same point of `X`, lying in `U` if the charts
differ (`TauCeti.doubleGlueData_ι_eq_iff`). The fold map sends both images back to the original
point of `X`.

Each chart of the double is an open copy of `X`, but the double is Hausdorff only when `X` is
Hausdorff and `U` is closed (`TauCeti.t2Space_doubleGlueData_iff`). The failure happens at the
points `x` in the closure of `U` but not in `U`: such a point has two distinct images in the
double that have no disjoint neighbourhoods (`TauCeti.not_disjoint_nhds_doubleGlueData_ι`), and
the pair `(x, x)` lies in the closure of the relation between the two charts without belonging
to it (`TauCeti.mk_mem_closure_diff_doubleGlueData_chartRel`), so that relation is not closed
(`TauCeti.not_isClosed_doubleGlueData_chartRel`). This makes the double the basic test
case for the Hausdorff criterion `TopCat.GlueData.t2Space_iff_isClosed_chartRel`: the standard
example is the plane with a doubled origin, the double of `ℂ` along `ℂ \ {0}`, which is locally
homeomorphic to `ℂ` but not Hausdorff.

A path of `X` that meets `U` lifts through the fold map to a path of the double with its ends in any
prescribed copies: it changes copies at a parameter where it lies in `U`. So the double is
path-connected exactly when `X` is and `U` is nonempty. Arcs behave differently. Let `U` be the
complement of a point `x`, so that only `x` is doubled. The two copies of `x` are joined by an arc,
that is, by an injective path, exactly when there is a simple loop in `X` based at `x`: the arc
folds to the loop, and the loop lifts to the arc.

## Main declarations

* `TauCeti.doubleGlueData`: two copies of `X` glued along `U` by the identity.
* `TauCeti.doubleGlueData_ι_eq_iff`, `TauCeti.mem_doubleGlueData_chartRel_iff`: the gluing
  relation.
* `TauCeti.doubleFold` restricts to the identity on each copy of `X`.
* `TauCeti.doubleFold_eq_iff`, `TauCeti.injOn_doubleFold`: the points of the double over a point of
  `X` are its two copies, which coincide over `U`.
* `TauCeti.doubleGlueData_range_ι_union_range_ι`: the two copies of `X` cover the double.
* `TauCeti.doubleFoldFiberEquiv` identifies the fibre over a point outside `U` with `Bool`,
  one point from each copy.
* `TauCeti.t2Space_doubleGlueData_iff`: the double is Hausdorff exactly when `X` is Hausdorff and
  `U` is closed.
* `TauCeti.not_isClosed_doubleGlueData_chartRel`: a point of `closure U` outside `U` makes the
  relation between the two charts not closed.
* `TauCeti.not_disjoint_nhds_doubleGlueData_ι`: the two images of a point of `closure U` cannot
  be separated by open sets.
* `Path.exists_path_doubleGlueData`: paths meeting `U` lift to the double, with ends in prescribed
  copies.
* `TauCeti.pathConnectedSpace_doubleGlueData_iff`: the double is path-connected exactly when `X` is
  path-connected and `U` is nonempty.
* `TauCeti.exists_injective_path_doubleGlueData_iff`: when `U` is the complement of a point `x`, the
  two copies of `x` are joined by an arc exactly when there is a simple loop based at `x`.

## References

* Nicolas Bourbaki, *General Topology*, Chapter I, §8.3 (Hausdorff quotient spaces).
* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 1 (the line with two origins).
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Topology Filter Function
open unitInterval

universe u

namespace TauCeti

variable (X : Type u) [TopologicalSpace X] (U : Opens X)

/-- The double of `X` along an open subset `U`: two copies of `X`, indexed by `ULift Bool`, glued
along `U` by the identity. The overlap of distinct copies is `U`, and the transition maps are the
identity. -/
@[expose] noncomputable def doubleGlueData : TopCat.GlueData.{u} :=
  TopCat.GlueData.mk'
    { J := ULift.{u} Bool
      U := fun _ ↦ TopCat.of X
      V := fun i j ↦ ⟨{x | i = j ∨ x ∈ U}, by
        by_cases h : i = j
        · simp [h]
        · simpa [h] using U.isOpen⟩
      t := fun _ _ ↦ TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.property.imp Eq.symm id⟩, by fun_prop⟩
      V_id := fun _ ↦ eq_top_iff.2 fun _ _ ↦ Or.inl rfl
      t_id := fun _ ↦ rfl
      t_inter := fun _ _ _ x hx ↦ x.property.elim (fun h ↦ hx.imp (h ▸ id) id) Or.inr
      cocycle := fun _ _ _ _ _ ↦ rfl }

/-- The double is indexed by `ULift Bool`, one index for each copy of `X`. -/
@[simp] theorem doubleGlueData_J : (doubleGlueData X U).J = ULift.{u} Bool := (rfl)

/-- Each piece of the double is a copy of `X`. -/
@[simp] theorem doubleGlueData_U (i : (doubleGlueData X U).J) :
    (doubleGlueData X U).U i = TopCat.of X := (rfl)

/-- The overlap of the charts `i` and `j` of the double is the subspace of points of `X` lying in
`U` if `i ≠ j`. -/
@[simp] theorem doubleGlueData_V (i j : (doubleGlueData X U).J) :
    (doubleGlueData X U).V (i, j) = TopCat.of {x : X // i = j ∨ x ∈ U} := (rfl)

/-- The overlap of the charts `i` and `j` of the double includes into the chart `i` as a subspace
of `X`. -/
@[simp] theorem doubleGlueData_f (i j : (doubleGlueData X U).J) :
    (doubleGlueData X U).f i j =
      TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C({x : X // i = j ∨ x ∈ U}, X)) :=
  (rfl)

/-- The transition maps of the double are the identity on underlying points of `X`. -/
@[simp] theorem doubleGlueData_t (i j : (doubleGlueData X U).J) :
    (doubleGlueData X U).t i j =
      TopCat.ofHom (⟨fun x ↦ ⟨x.val, x.property.imp Eq.symm id⟩, by fun_prop⟩ :
        C({x : X // i = j ∨ x ∈ U}, {x : X // j = i ∨ x ∈ U})) :=
  (rfl)

variable {X U}

/-- The two copies of `X` in the double are indexed by different charts. -/
theorem doubleGlueData_false_ne_true : (⟨false⟩ : (doubleGlueData X U).J) ≠ ⟨true⟩ :=
  ULift.up_injective.ne Bool.false_ne_true

/-- Two points of the double coming from the charts `i` and `j` are equal exactly when they come
from the same point of `X`, which lies in `U` if `i ≠ j`. -/
@[simp, grind =]
theorem doubleGlueData_ι_eq_iff {i j : (doubleGlueData X U).J} {x y : X} :
    (doubleGlueData X U).toGlueData.ι i x = (doubleGlueData X U).toGlueData.ι j y ↔
      x = y ∧ (i = j ∨ x ∈ U) := by
  -- `TopCat.GlueData.ι_eq_iff_rel` is stated for points of `(doubleGlueData X U).U i`, which is
  -- `X` only after unfolding `doubleGlueData`; apply it rather than rewriting with it.
  refine ((doubleGlueData X U).ι_eq_iff_rel i j x y).trans ⟨?_, ?_⟩
  · rintro ⟨⟨z, hz⟩, hx, hy⟩
    simp only [doubleGlueData_f, doubleGlueData_t] at hx hy
    exact ⟨hx.symm.trans hy, hx ▸ hz⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨x, h⟩, rfl, rfl⟩

/-- The fold map from the double of `X` along `U` to `X`, equal to the identity on both
copies. -/
noncomputable def doubleFold (U : Opens X) : C((doubleGlueData X U).toGlueData.glued, X) :=
  (Multicoequalizer.desc (doubleGlueData X U).toGlueData.diagram (TopCat.of X)
    (fun _ ↦ 𝟙 (TopCat.of X)) (by rintro ⟨i, j⟩; rfl)).hom

@[simp]
theorem doubleFold_ι (i : (doubleGlueData X U).J) (x : X) :
    doubleFold U ((doubleGlueData X U).toGlueData.ι i x) = x :=
  ConcreteCategory.congr_hom (Multicoequalizer.π_desc (doubleGlueData X U).toGlueData.diagram
    (TopCat.of X) (fun _ ↦ 𝟙 (TopCat.of X)) _ i) x

/-- Every point of the double is the copy, in one of the two charts, of its image under the fold
map. -/
theorem exists_doubleGlueData_ι_doubleFold_eq (p : (doubleGlueData X U).toGlueData.glued) :
    ∃ i, (doubleGlueData X U).toGlueData.ι i (doubleFold U p) = p := by
  obtain ⟨i, x, rfl⟩ := (doubleGlueData X U).ι_jointly_surjective p
  exact ⟨i, congrArg _ (doubleFold_ι i x)⟩

/-- The points of the double over `x` are its images under the two charts. -/
theorem doubleFold_eq_iff {i j : (doubleGlueData X U).J} (hij : i ≠ j)
    {p : (doubleGlueData X U).toGlueData.glued} {x : X} :
    doubleFold U p = x ↔
      p = (doubleGlueData X U).toGlueData.ι i x ∨ p = (doubleGlueData X U).toGlueData.ι j x := by
  constructor
  · rintro rfl
    obtain ⟨k, hk⟩ := exists_doubleGlueData_ι_doubleFold_eq p
    have : Finite (doubleGlueData X U).J := by rw [doubleGlueData_J]; infer_instance
    rcases Finite.eq_or_eq_of_card_le_two (by simp [Nat.card_eq_fintype_card]) hij k with rfl | rfl
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm
  · rintro (rfl | rfl) <;> exact doubleFold_ι _ _

/-- The two copies of `X` cover the double. -/
theorem doubleGlueData_range_ι_union_range_ι {i j : (doubleGlueData X U).J} (hij : i ≠ j) :
    range ((doubleGlueData X U).toGlueData.ι i) ∪ range ((doubleGlueData X U).toGlueData.ι j) =
      univ :=
  eq_univ_of_forall fun p ↦ ((doubleFold_eq_iff hij).1 (Eq.refl (doubleFold U p))).imp
    (fun h ↦ ⟨_, h.symm⟩) (fun h ↦ ⟨_, h.symm⟩)

/-- The fold map is injective over the gluing locus: a point of `U` has a single preimage in the
double. -/
theorem injOn_doubleFold : InjOn (doubleFold U) (doubleFold U ⁻¹' U) := by
  intro p hp q _ h
  obtain ⟨i, hi⟩ := exists_doubleGlueData_ι_doubleFold_eq p
  obtain ⟨j, hj⟩ := exists_doubleGlueData_ι_doubleFold_eq q
  rw [← hi, ← hj]
  exact doubleGlueData_ι_eq_iff.2 ⟨h, Or.inr hp⟩

/-- Away from the gluing locus, the fibre of the fold map consists of one point from each
copy of `X`. -/
noncomputable def doubleFoldFiberEquiv {x : X} (hx : x ∉ U) :
    Bool ≃ {p // doubleFold U p = x} :=
  Equiv.ofBijective (fun b ↦ ⟨(doubleGlueData X U).toGlueData.ι ⟨b⟩ x, doubleFold_ι _ _⟩) <| by
    constructor
    · intro i j h
      exact congrArg ULift.down
        ((doubleGlueData_ι_eq_iff.mp (congrArg Subtype.val h)).2.resolve_right hx)
    · rintro ⟨p, hp⟩
      obtain ⟨i, hi⟩ := exists_doubleGlueData_ι_doubleFold_eq p
      rw [hp] at hi
      exact ⟨i.down, Subtype.ext hi⟩

@[simp]
theorem doubleFoldFiberEquiv_apply_coe {x : X} (hx : x ∉ U) (b : Bool) :
    (doubleFoldFiberEquiv hx b).val = (doubleGlueData X U).toGlueData.ι ⟨b⟩ x := (rfl)

/-- A point of the relation between the charts `i` and `j` of the double is a point of the
diagonal of `X`, lying in `U` if `i ≠ j`. -/
@[simp, grind =]
theorem mem_doubleGlueData_chartRel_iff {i j : (doubleGlueData X U).J} {p : X × X} :
    p ∈ (doubleGlueData X U).chartRel i j ↔ p.1 = p.2 ∧ (i = j ∨ p.1 ∈ U) :=
  ((doubleGlueData X U).mem_chartRel_iff).trans doubleGlueData_ι_eq_iff

/-- For a point `x` in the closure of `U`, the pair `(x, x)` lies in the closure of the relation
between any two charts of the double. -/
theorem mk_mem_closure_doubleGlueData_chartRel {x : X} (hx : x ∈ closure (U : Set X))
    (i j : (doubleGlueData X U).J) :
    ((x, x) : X × X) ∈ closure ((doubleGlueData X U).chartRel i j) :=
  map_mem_closure (f := fun y : X ↦ (y, y)) (continuous_id.prodMk continuous_id) hx fun _ hy ↦
    mem_doubleGlueData_chartRel_iff.2 ⟨rfl, Or.inr hy⟩

/-- For a point `x` in the closure of `U` but not in `U`, the pair `(x, x)` lies in the closure of
the relation between two different charts of the double but not in that relation. -/
theorem mk_mem_closure_diff_doubleGlueData_chartRel {x : X} (hx : x ∈ closure (U : Set X))
    (hxU : x ∉ U) {i j : (doubleGlueData X U).J} (hij : i ≠ j) :
    ((x, x) : X × X) ∈
      closure ((doubleGlueData X U).chartRel i j) \ (doubleGlueData X U).chartRel i j :=
  ⟨mk_mem_closure_doubleGlueData_chartRel hx i j, fun h ↦
    (mem_doubleGlueData_chartRel_iff.1 h).2.elim hij hxU⟩

/-- If some point of the closure of `U` is not in `U`, then the relation between two different
charts of the double is not closed. -/
theorem not_isClosed_doubleGlueData_chartRel {x : X} (hx : x ∈ closure (U : Set X)) (hxU : x ∉ U)
    {i j : (doubleGlueData X U).J} (hij : i ≠ j) :
    ¬ IsClosed ((doubleGlueData X U).chartRel i j) := fun h ↦
  (mk_mem_closure_diff_doubleGlueData_chartRel hx hxU hij).2
    (h.closure_subset (mk_mem_closure_doubleGlueData_chartRel hx i j))

/-- The double of `X` along `U` is Hausdorff exactly when `X` is Hausdorff and `U` is closed. -/
theorem t2Space_doubleGlueData_iff :
    T2Space (doubleGlueData X U).toGlueData.glued ↔ T2Space X ∧ IsClosed (U : Set X) := by
  refine (doubleGlueData X U).t2Space_iff_isClosed_chartRel.trans ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · exact t2_iff_isClosed_diagonal.2
      ((doubleGlueData X U).chartRel_self ⟨false⟩ ▸ h ⟨false⟩ ⟨false⟩)
  · -- A point of `closure U` outside `U` would make the relation between the two charts
    -- not closed.
    exact isClosed_of_closure_subset fun x hx ↦ of_not_not fun hxU ↦
      not_isClosed_doubleGlueData_chartRel (i := ⟨false⟩) (j := ⟨true⟩) hx hxU
        doubleGlueData_false_ne_true (h _ _)
  · rintro ⟨hX, hU⟩ i j
    have hrel : (doubleGlueData X U).chartRel i j =
        diagonal X ∩ Prod.fst ⁻¹' {x | i = j ∨ x ∈ U} :=
      Set.ext fun p ↦ mem_doubleGlueData_chartRel_iff
    rw [hrel]
    refine (t2_iff_isClosed_diagonal.1 hX).inter (IsClosed.preimage continuous_fst ?_)
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using hU

/-- The images of a point `x` in the closure of `U` under any two chart inclusions of the double
have no disjoint neighbourhoods. When `i ≠ j` and `x ∉ U` these images are distinct points, by
`TauCeti.doubleGlueData_ι_eq_iff`, so the double is not Hausdorff. -/
theorem not_disjoint_nhds_doubleGlueData_ι {x : X} (hx : x ∈ closure (U : Set X))
    (i j : (doubleGlueData X U).J) :
    ¬ Disjoint (𝓝 ((doubleGlueData X U).toGlueData.ι i x))
      (𝓝 ((doubleGlueData X U).toGlueData.ι j x)) := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  intro h
  -- On `U` the two chart inclusions agree, so they push `𝓝[U] x` forward to the same filter.
  have heq : map ((doubleGlueData X U).toGlueData.ι i) (𝓝[(U : Set X)] x : Filter X) =
      map ((doubleGlueData X U).toGlueData.ι j) (𝓝[(U : Set X)] x : Filter X) :=
    map_congr (eventually_nhdsWithin_of_forall fun y hy ↦
      doubleGlueData_ι_eq_iff.2 ⟨rfl, Or.inr hy⟩)
  -- Each chart inclusion is an open embedding, so it maps `𝓝[U] x ≤ 𝓝 x` below the
  -- neighbourhoods of the image of `x`.
  have h' : Disjoint (map ((doubleGlueData X U).toGlueData.ι i) (𝓝[(U : Set X)] x : Filter X))
      (map ((doubleGlueData X U).toGlueData.ι j) (𝓝[(U : Set X)] x : Filter X)) :=
    h.mono ((map_mono nhdsWithin_le_nhds).trans ((doubleGlueData X U).ι_isOpenEmbedding i
        |>.map_nhds_eq x).le)
      ((map_mono nhdsWithin_le_nhds).trans ((doubleGlueData X U).ι_isOpenEmbedding j
        |>.map_nhds_eq x).le)
  exact (map_neBot (hf := this)).ne (disjoint_self.1 (h'.mono_right heq.le))

/-! ### Paths and arcs in the double -/

variable {x y : X}

/-- A path of `X` that meets `U` lifts through the fold map to a path of the double of `X` along `U`
whose ends lie in any two prescribed copies of `X`. -/
theorem _root_.Path.exists_path_doubleGlueData (γ : Path x y) (hγ : (range γ ∩ U).Nonempty)
    (i j : (doubleGlueData X U).J) :
    ∃ δ : Path ((doubleGlueData X U).toGlueData.ι i x) ((doubleGlueData X U).toGlueData.ι j y),
      ∀ t, doubleFold U (δ t) = γ t := by
  obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := hγ
  have hι (k : (doubleGlueData X U).J) :
      Continuous fun t : I ↦ (doubleGlueData X U).toGlueData.ι k (γ t) :=
    ((doubleGlueData X U).ι_isOpenEmbedding k).continuous.comp γ.continuous
  -- Follow `γ` in the copy `i` up to a parameter where it lies in `U`, then in the copy `j`.
  refine ⟨⟨⟨fun t ↦ if t ≤ t₀ then (doubleGlueData X U).toGlueData.ι i (γ t) else
    (doubleGlueData X U).toGlueData.ι j (γ t), ?_⟩, ?_, ?_⟩, fun t ↦ ?_⟩
  · refine (hι i).if_le (hι j) continuous_id continuous_const ?_
    rintro _ rfl
    exact doubleGlueData_ι_eq_iff.2 ⟨rfl, Or.inr ht₀⟩
  · simp
  · by_cases h : 1 ≤ t₀
    · obtain rfl : t₀ = 1 := le_antisymm le_one' h
      rw [γ.target] at ht₀
      simp [SetLike.mem_coe.1 ht₀]
    · simp [h]
  · dsimp
    split_ifs <;> exact doubleFold_ι _ _

/-- **The double is path-connected exactly when the space is path-connected and the gluing locus is
nonempty.** -/
theorem pathConnectedSpace_doubleGlueData_iff :
    PathConnectedSpace (doubleGlueData X U).toGlueData.glued ↔
      PathConnectedSpace X ∧ (U : Set X).Nonempty := by
  constructor
  · intro h
    have hsurj : Surjective (doubleFold U) := fun x ↦
      ⟨(doubleGlueData X U).toGlueData.ι ⟨false⟩ x, doubleFold_ι _ x⟩
    have hX : PathConnectedSpace X := hsurj.pathConnectedSpace (doubleFold U).continuous
    obtain ⟨x⟩ := hX.nonempty
    obtain ⟨i, j, hij⟩ : ∃ i j : (doubleGlueData X U).J, i ≠ j :=
      ⟨_, _, doubleGlueData_false_ne_true⟩
    -- The two copies of `X` are open and cover the double, so they meet, at a point of `U`.
    have hV := nonempty_inter ((doubleGlueData X U).ι_isOpenEmbedding i).isOpen_range
      ((doubleGlueData X U).ι_isOpenEmbedding j).isOpen_range
      (doubleGlueData_range_ι_union_range_ι hij) ⟨_, x, rfl⟩ ⟨_, x, rfl⟩
    rw [TopCat.GlueData.range_ι_inter_range_ι_nonempty_iff, doubleGlueData_V] at hV
    obtain ⟨⟨u, hu⟩⟩ := hV
    exact ⟨hX, u, hu.resolve_left hij⟩
  · rintro ⟨hX, u, hu⟩
    -- The two copies of `X` are path-connected and share the image of `u`.
    rw [pathConnectedSpace_iff_univ, ← (doubleGlueData X U).iUnion_range_ι]
    have : Nonempty (doubleGlueData X U).J := ⟨⟨false⟩⟩
    have : ∀ i, PathConnectedSpace ((doubleGlueData X U).U i) := fun i ↦ by rwa [doubleGlueData_U]
    exact isPathConnected_iUnion
      (fun i ↦ isPathConnected_range ((doubleGlueData X U).ι_isOpenEmbedding i).continuous)
      ⟨(doubleGlueData X U).toGlueData.ι ⟨false⟩ u, mem_iInter.2 fun i ↦
        ⟨u, doubleGlueData_ι_eq_iff.2 ⟨rfl, Or.inr hu⟩⟩⟩

/-- **The two copies of a doubled point are joined by an arc exactly when the point lies on a simple
loop.** Here the double of `X` is taken along the complement of `x`, so that only `x` is doubled,
and a simple loop is a path from `x` to `x` that is injective on `[0, 1)`. -/
theorem exists_injective_path_doubleGlueData_iff (hU : (U : Set X) = {x}ᶜ)
    {i j : (doubleGlueData X U).J} (hij : i ≠ j) :
    (∃ δ : Path ((doubleGlueData X U).toGlueData.ι i x) ((doubleGlueData X U).toGlueData.ι j x),
        Injective δ) ↔ ∃ γ : Path x x, InjOn γ (Ico 0 1) := by
  have hmem {y : X} : y ∈ U ↔ y ≠ x := by rw [← SetLike.mem_coe, hU, mem_compl_singleton_iff]
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨(δ.map (doubleFold U).continuous).cast (doubleFold_ι i x).symm (doubleFold_ι j x).symm,
      fun s hs t ht hst ↦ hδ ?_⟩
    simp only [Path.cast_coe, Path.map_coe, comp_apply] at hst
    by_cases h : doubleFold U (δ s) = x
    · -- Before the parameter `1`, the path `δ` takes no value over `x` but its source.
      have key {r : I} (hr : r ∈ Ico 0 1) (hrx : doubleFold U (δ r) = x) :=
        ((doubleFold_eq_iff hij).1 hrx).resolve_right fun hrj ↦
          hr.2.ne (hδ (hrj.trans δ.target.symm))
      rw [key hs h, key ht (hst.symm.trans h)]
    · exact injOn_doubleFold (hmem.2 h) (hmem.2 fun h' ↦ h (hst.trans h')) hst
  · rintro ⟨γ, hγ⟩
    have hx {t : I} (ht : t ∈ Ico (0 : I) 1) (h : γ t = x) : t = 0 :=
      hγ ht ⟨le_rfl, zero_lt_one⟩ (h.trans γ.source.symm)
    obtain ⟨m, hm0, hm1⟩ := exists_between (zero_lt_one (α := I))
    obtain ⟨δ, hδ⟩ := γ.exists_path_doubleGlueData
      ⟨γ m, mem_range_self m, hmem.2 fun h ↦ hm0.ne' (hx ⟨hm0.le, hm1⟩ h)⟩ i j
    have hne : δ 0 ≠ δ 1 := by simp [hij, hmem]
    have hinj : InjOn δ (Ico 0 1) :=
      InjOn.of_comp (g := doubleFold U) (hγ.congr fun t _ ↦ (hδ t).symm)
    -- It remains to see that `δ` does not take its value at `1` on `[0, 1)`.
    refine ⟨δ, ?_⟩
    rw [← injOn_univ, univ_eq_Icc, ← insert_right_Ico zero_le_one, injOn_insert right_notMem_Ico]
    refine ⟨hinj, ?_⟩
    rintro ⟨t, ht, hδt⟩
    have ht0 : t = 0 := hx ht (by rw [← hδ, hδt, hδ, γ.target])
    exact hne (ht0 ▸ hδt)

end TauCeti
