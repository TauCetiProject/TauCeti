/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Groupoid.Examples
public import TauCeti.Topology.CategoryTheory.ThinClassifyingSpace
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.SimplexCategory.TopologicalJoinVertex
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete

/-!
# The classifying space of a pair groupoid

The thin classifying space of the pair groupoid on a space `X` contracts to any chosen vertex.
On a simplex of objects of `X`, append the chosen object and move the barycentric mass to it.
In particular, the homogeneous bar space of a topological group is contractible.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 16, §5.
-/

public noncomputable section

open CategoryTheory Opposite Simplicial Topology
open SimplexCategory (joinVertex joinVertexInl joinVertexInl_apply toTop toTopMoveToLast
  continuous_toTopMoveToLast toTopMoveToLast_map toTopMoveToLast_zero toTopMoveToLast_one)
open CategoryTheory.SimplicialObject.geometricRealization (ι ι_map)

universe u

namespace TauCeti.PairGroupoid

variable {X : Type u} [TopologicalSpace X]

/-- The vertex of the thin classifying space corresponding to an object of the pair groupoid. -/
def thinClassifyingSpaceVertex (a : X) : thinClassifyingSpace (Codiscrete X) :=
  ι (topologicalNerve (Codiscrete X)) 0 (ComposableArrows.mk₀ ⟨a⟩, default)

theorem thinClassifyingSpaceVertex_eq (a : X) :
    thinClassifyingSpaceVertex a =
      ι (topologicalNerve (Codiscrete X)) 0 (ComposableArrows.mk₀ ⟨a⟩, default) := (rfl)

/-- A string of `n` arrows in a pair groupoid is determined by its `n + 1` vertices. -/
def nerveHomeomorph (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ComposableArrows (Codiscrete X) n ≃ₜ (Fin (n + 1) → X) where
  toEquiv := Codiscrete.equivFun
  continuous_toFun := continuous_pi fun i ↦
    ((objectHomeomorph X).continuous.comp
      (ComposableArrows.continuous_obj IsTopologicalGroupoid.continuous_source i)).congr
        fun F ↦ objectHomeomorph_apply X (F.obj i)
  continuous_invFun := ComposableArrows.continuous_iff.mpr fun i j _ ↦ by
    apply (arrowHomeomorph X).isInducing.continuous_iff.mpr
    refine ((continuous_apply j).prodMk (continuous_apply i)).congr fun x ↦ ?_
    rw [Function.comp_apply, arrowHomeomorph_apply, ComposableArrows.totalArrow_def]
    -- The inverse of `Codiscrete.equivFun` builds the string with objects `⟨x i⟩`.
    rfl

@[simp]
theorem nerveHomeomorph_apply (n : ℕ) (F : ComposableArrows (Codiscrete X) n) (i : Fin (n + 1)) :
    nerveHomeomorph X n F i = (F.obj i).as := (rfl)

@[simp]
theorem nerveHomeomorph_symm_obj (n : ℕ) (x : Fin (n + 1) → X) (i : Fin (n + 1)) :
    (((nerveHomeomorph X n).symm x).obj i).as = x i := (rfl)

private def appendVertex (a : X) {n : ℕ} (F : (topologicalNerve (Codiscrete X)) _⦋n⦌) :
    (topologicalNerve (Codiscrete X)) _⦋n + 1⦌ :=
  (nerveHomeomorph X (n + 1)).symm (Fin.snoc (α := fun _ ↦ X) (nerveHomeomorph X n F) a)

private theorem continuous_appendVertex (a : X) (n : ℕ) :
    Continuous (appendVertex a : (topologicalNerve (Codiscrete X)) _⦋n⦌ → _) :=
  (nerveHomeomorph X (n + 1)).symm.continuous.comp
    ((nerveHomeomorph X n).continuous.finSnoc (A := fun _ ↦ X) continuous_const)

private theorem appendVertex_coords (a : X) {n : ℕ}
    (F : (topologicalNerve (Codiscrete X)) _⦋n⦌) (i : Fin (n + 2)) :
    nerveHomeomorph X (n + 1) (appendVertex a F) i =
      Fin.snoc (α := fun _ ↦ X) (nerveHomeomorph X n F) a i :=
  congrFun ((nerveHomeomorph X (n + 1)).apply_symm_apply _) i

/-- Simplicial restriction reindexes the vertices of a string along the simplex map. -/
theorem nerveHomeomorph_map_apply {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (F : (topologicalNerve (Codiscrete X)) _⦋n⦌) (i : Fin (m + 1)) :
    nerveHomeomorph X m ((topologicalNerve (Codiscrete X)).map f.op F) i =
      nerveHomeomorph X n F (f.toOrderHom i) :=
  (nerveHomeomorph_apply m _ _).trans <|
    (congrArg Codiscrete.as (CategoryTheory.nerve.map_obj f F i)).trans
      (nerveHomeomorph_apply n _ _).symm

private theorem nerveHomeomorph_map_appendVertex (a : X) {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n + 1⦌) (F : (topologicalNerve (Codiscrete X)) _⦋n⦌)
    (i : Fin (m + 1)) :
    nerveHomeomorph X m ((topologicalNerve (Codiscrete X)).map f.op (appendVertex a F)) i =
      Fin.snoc (α := fun _ ↦ X) (nerveHomeomorph X n F) a (f.toOrderHom i) :=
  (nerveHomeomorph_map_apply f (appendVertex a F) i).trans
    (appendVertex_coords a F (f.toOrderHom i))

private theorem appendVertex_map (a : X) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (F : (topologicalNerve (Codiscrete X)) _⦋n⦌) :
    appendVertex a ((topologicalNerve (Codiscrete X)).map f.op F) =
      (topologicalNerve (Codiscrete X)).map (joinVertex.map f).op (appendVertex a F) := by
  refine nerve.ext_of_isThin (n := op ⦋m + 1⦌) (funext fun i ↦ Codiscrete.ext ?_)
  refine (nerveHomeomorph_apply (m + 1) _ i).symm.trans
    (Eq.trans ?_ (nerveHomeomorph_apply (m + 1) _ i))
  let g : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ := joinVertex.map f
  apply (appendVertex_coords a ((topologicalNerve (Codiscrete X)).map f.op F) i).trans
  refine Eq.trans ?_ (nerveHomeomorph_map_appendVertex a g F i).symm
  -- The two strings have the same objects at old vertices and at the appended vertex.
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hlast : g.toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) :=
      SimplexCategory.joinVertex_map_last f
    simp only [hlast, Fin.snoc_last]
  · have hcast (j : Fin (m + 1)) : g.toOrderHom j.castSucc = (f.toOrderHom j).castSucc :=
      SimplexCategory.joinVertex_map_castSucc f j
    simp only [hcast, Fin.snoc_castSucc]
    exact nerveHomeomorph_map_apply f F j

private def contractionAt (a : X) (s : unitInterval) :
    thinClassifyingSpace (Codiscrete X) → thinClassifyingSpace (Codiscrete X) :=
  SimplicialObject.geometricRealization.descFun
    (fun n p ↦ ι (topologicalNerve (Codiscrete X)) (n + 1)
      (appendVertex a p.1, toTopMoveToLast s p.2)) fun m n f F t ↦ by
        rw [appendVertex_map, toTopMoveToLast_map]
        exact ι_map (topologicalNerve (Codiscrete X))
          (joinVertex.map f : ⦋m + 1⦌ ⟶ ⦋n + 1⦌) (appendVertex a F) (toTopMoveToLast s t)

private theorem contractionAt_apply (a : X) (s : unitInterval) (n : ℕ)
    (F : (topologicalNerve (Codiscrete X)) _⦋n⦌) (t : toTop.{u}.obj ⦋n⦌) :
    contractionAt a s (ι (topologicalNerve (Codiscrete X)) n (F, t)) =
      ι (topologicalNerve (Codiscrete X)) (n + 1) (appendVertex a F, toTopMoveToLast s t) :=
  SimplicialObject.geometricRealization.descFun_ι _ _ _ _

private theorem contractionAt_zero (a : X) (p : thinClassifyingSpace (Codiscrete X)) :
    contractionAt a 0 p = p := by
  obtain ⟨n, F, t, rfl⟩ := SimplicialObject.geometricRealization.ι_jointly_surjective _ p
  let f : ⦋n⦌ ⟶ ⦋n + 1⦌ := joinVertexInl ⦋n⦌
  have hcast (i : Fin (n + 1)) : f.toOrderHom i = i.castSucc := joinVertexInl_apply ⦋n⦌ i
  have hF : (topologicalNerve (Codiscrete X)).map f.op (appendVertex a F) = F := by
    refine nerve.ext_of_isThin (n := op ⦋n⦌) (funext fun i ↦ Codiscrete.ext ?_)
    refine (nerveHomeomorph_apply n _ i).symm.trans (Eq.trans ?_ (nerveHomeomorph_apply n _ i))
    rw [nerveHomeomorph_map_appendVertex a f F, hcast, Fin.snoc_castSucc]
  have ht : toTopMoveToLast 0 t = toTop.map f t := toTopMoveToLast_zero t
  rw [contractionAt_apply, ht, ← ι_map (topologicalNerve (Codiscrete X)) f, hF]

private theorem contractionAt_one (a : X) (p : thinClassifyingSpace (Codiscrete X)) :
    contractionAt a 1 p = thinClassifyingSpaceVertex a := by
  obtain ⟨n, F, t, rfl⟩ := SimplicialObject.geometricRealization.ι_jointly_surjective _ p
  let f : ⦋0⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.const _ _ (Fin.last (n + 1))
  have hlast (i : Fin 1) : f.toOrderHom i = Fin.last (n + 1) :=
    SimplexCategory.const_apply ⦋0⦌ ⦋n + 1⦌ _ i
  have hF : (topologicalNerve (Codiscrete X)).map f.op (appendVertex a F) =
      ComposableArrows.mk₀ ⟨a⟩ := by
    refine nerve.ext_of_isThin (n := op ⦋0⦌) (funext fun i ↦ Codiscrete.ext ?_)
    refine (nerveHomeomorph_apply 0 _ i).symm.trans (Eq.trans ?_ (nerveHomeomorph_apply 0 _ i))
    rw [nerveHomeomorph_map_appendVertex a f F, hlast, Fin.snoc_last, nerveHomeomorph_apply,
      ComposableArrows.mk₀_obj]
  have ht : toTopMoveToLast 1 t = toTop.map f default := toTopMoveToLast_one t
  rw [contractionAt_apply, ht, ← ι_map (topologicalNerve (Codiscrete X)) f, hF,
    thinClassifyingSpaceVertex_eq]

/-- Appending `a` to each simplex contracts the classifying space to the vertex `a`. -/
def thinClassifyingSpaceContraction (a : X) :
    ContinuousMap.Homotopy (ContinuousMap.id (thinClassifyingSpace (Codiscrete X)))
      (ContinuousMap.const _ (thinClassifyingSpaceVertex a)) where
  toFun p := contractionAt a p.1 p.2
  continuous_toFun := (SimplicialObject.geometricRealization.isQuotientMap_sigma
    (topologicalNerve (Codiscrete X))).continuous_lift_prod_right <| by
      have h : Continuous fun p : Σ n : ℕ,
          ((topologicalNerve (Codiscrete X)) _⦋n⦌ × toTop.{u}.obj ⦋n⦌) × unitInterval ↦
          ι (topologicalNerve (Codiscrete X)) (p.1 + 1)
            (appendVertex a p.2.1.1, toTopMoveToLast p.2.2 p.2.1.2) :=
        continuous_sigma fun n ↦ (ι _ (n + 1)).continuous.comp <|
          ((continuous_appendVertex a n).comp (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_toTopMoveToLast ⦋n⦌).comp
              (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
      exact (h.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)).congr
        fun ⟨s, n, F, t⟩ ↦ (contractionAt_apply a s n F t).symm
  map_zero_left := contractionAt_zero a
  map_one_left := contractionAt_one a

/-- On a realized simplex the contraction appends the chosen vertex and moves toward it. -/
theorem thinClassifyingSpaceContraction_apply_ι (a : X) (s : unitInterval) (n : ℕ)
    (F : ComposableArrows (Codiscrete X) n) (t : toTop.{u}.obj ⦋n⦌) :
    thinClassifyingSpaceContraction a (s, ι (topologicalNerve (Codiscrete X)) n (F, t)) =
      ι (topologicalNerve (Codiscrete X)) (n + 1)
        ((nerveHomeomorph X (n + 1)).symm
          (Fin.snoc (α := fun _ ↦ X) (nerveHomeomorph X n F) a), toTopMoveToLast s t) :=
  contractionAt_apply a s n F t

/-- The contraction keeps its chosen vertex fixed throughout. -/
@[simp]
theorem thinClassifyingSpaceContraction_apply_vertex (a : X) (s : unitInterval) :
    thinClassifyingSpaceContraction a (s, thinClassifyingSpaceVertex a) =
      thinClassifyingSpaceVertex a := by
  let F : (topologicalNerve (Codiscrete X)) _⦋0⦌ := ComposableArrows.mk₀ ⟨a⟩
  let f : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.σ 0
  have hF : (topologicalNerve (Codiscrete X)).map f.op F = appendVertex a F := by
    refine nerve.ext_of_isThin (n := op ⦋1⦌) (funext fun i ↦ Codiscrete.ext ?_)
    refine (nerveHomeomorph_apply 1 _ i).symm.trans (Eq.trans ?_ (nerveHomeomorph_apply 1 _ i))
    rw [nerveHomeomorph_map_apply, appendVertex_coords]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last, nerveHomeomorph_apply, F, ComposableArrows.mk₀_obj]
    · rw [Fin.snoc_castSucc, Subsingleton.elim (α := Fin 1) (f.toOrderHom _) j]
  let t : toTop.{u}.obj ⦋0⦌ := default
  let t' := toTopMoveToLast s t
  have ht : toTop.map f t' = t := Subsingleton.elim _ _
  exact (contractionAt_apply a s 0 F t).trans <| by
    rw [← hF, ι_map (topologicalNerve (Codiscrete X)) f F t', ht]
    exact (thinClassifyingSpaceVertex_eq a).symm

/-- The thin classifying space of a nonempty pair groupoid is contractible. -/
instance [Nonempty X] : ContractibleSpace (thinClassifyingSpace (Codiscrete X)) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨thinClassifyingSpaceVertex (Classical.arbitrary X), ⟨thinClassifyingSpaceContraction _⟩⟩

end TauCeti.PairGroupoid

namespace ContinuousMap

open CategoryTheory.SimplicialObject

private theorem codiscreteFunctorOfFun_obj {A B : Type*} (f : A → B) (x : Codiscrete A) :
    (Codiscrete.functorOfFun f).obj x = ⟨f x.as⟩ := (rfl)

variable {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- The map of thin classifying spaces of pair groupoids induced by a continuous map. -/
def pairThinClassifyingSpaceMap (f : C(M, N)) : TauCeti.thinClassifyingSpace (Codiscrete M) ⟶
    TauCeti.thinClassifyingSpace (Codiscrete N) :=
  TauCeti.thinClassifyingSpaceMap (Codiscrete.functorOfFun f) (by
    apply (TauCeti.PairGroupoid.continuous_mapTotal_iff N _).mpr
    simpa only [Function.comp_def, TauCeti.PairGroupoid.arrowHomeomorph_apply,
      Functor.toPrefunctor_obj, codiscreteFunctorOfFun_obj] using
      (f.continuous.comp
        (continuous_fst.comp (TauCeti.PairGroupoid.arrowHomeomorph M).continuous)).prodMk
        (f.continuous.comp
          (continuous_snd.comp (TauCeti.PairGroupoid.arrowHomeomorph M).continuous)))

@[simp] theorem pairThinClassifyingSpaceMap_ι (f : C(M, N)) (n : ℕ)
    (F : ComposableArrows (Codiscrete M) n) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    f.pairThinClassifyingSpaceMap
      (geometricRealization.ι (TauCeti.topologicalNerve (Codiscrete M)) n (F, t)) =
      geometricRealization.ι (TauCeti.topologicalNerve (Codiscrete N)) n
        (((Codiscrete.functorOfFun f).mapComposableArrows n).obj F, t) :=
  TauCeti.thinClassifyingSpaceMap_ι _ _ n F t

/-- A continuous map sends each vertex of the thin classifying space to its image vertex. -/
@[simp] theorem pairThinClassifyingSpaceMap_thinClassifyingSpaceVertex (f : C(M, N)) (a : M) :
    f.pairThinClassifyingSpaceMap (TauCeti.PairGroupoid.thinClassifyingSpaceVertex a) =
      TauCeti.PairGroupoid.thinClassifyingSpaceVertex (f a) := by
  rw [TauCeti.PairGroupoid.thinClassifyingSpaceVertex_eq, pairThinClassifyingSpaceMap_ι,
    TauCeti.PairGroupoid.thinClassifyingSpaceVertex_eq, Functor.mapComposableArrows_obj_mk₀,
    codiscreteFunctorOfFun_obj]

@[simp] theorem pairThinClassifyingSpaceMap_id :
    (ContinuousMap.id M).pairThinClassifyingSpaceMap =
      𝟙 (TauCeti.thinClassifyingSpace (Codiscrete M)) :=
  TauCeti.thinClassifyingSpaceMap_id (Codiscrete M)

theorem pairThinClassifyingSpaceMap_comp (f : C(M, N)) (g : C(N, P)) :
    (g.comp f).pairThinClassifyingSpaceMap =
      f.pairThinClassifyingSpaceMap ≫ g.pairThinClassifyingSpaceMap :=
  TauCeti.thinClassifyingSpaceMap_comp (Codiscrete.functorOfFun f) (Codiscrete.functorOfFun g) _ _

end ContinuousMap
