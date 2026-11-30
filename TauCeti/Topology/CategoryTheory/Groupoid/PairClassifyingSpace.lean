/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Groupoid.Examples
public import TauCeti.Topology.CategoryTheory.ThinClassifyingSpace
public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.AlgebraicTopology.SimplexCategory.JoinVertex

/-!
# The classifying space of a pair groupoid

The thin classifying space of the pair groupoid on a space `X` contracts to any chosen vertex.
On a simplex of objects of `X`, append the chosen object and move the barycentric mass to it.
In particular, the homogeneous bar space of a topological group is contractible.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 16, §5.
-/

public noncomputable section

open CategoryTheory Convexity Opposite Simplicial Topology
open SimplexCategory (joinVertex toTop)
open CategoryTheory.SimplicialObject.geometricRealization (ι ι_map)

universe u

namespace TauCeti.PairGroupoid

variable {X : Type u} [TopologicalSpace X]

/-- The vertex of the thin classifying space corresponding to an object of the pair groupoid. -/
def classifyingSpaceVertex (a : X) : thinClassifyingSpace (Codiscrete X) :=
  ι (topologicalNerve (Codiscrete X)) 0 (ComposableArrows.mk₀ ⟨a⟩, default)

theorem classifyingSpaceVertex_eq (a : X) :
    classifyingSpaceVertex a =
      ι (topologicalNerve (Codiscrete X)) 0 (ComposableArrows.mk₀ ⟨a⟩, default) := (rfl)

/-- A string of `n` arrows in a pair groupoid is determined by its `n + 1` vertices. -/
def nerveHomeomorph (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ComposableArrows (Codiscrete X) n ≃ₜ (Fin (n + 1) → X) where
  toFun F i := (F.obj i).as
  invFun x := Codiscrete.functor x
  left_inv F := Functor.hext (fun _ ↦ Codiscrete.mk_as _) fun _ _ _ ↦
    heq_of_eq (Subsingleton.elim (α := Unit) _ _)
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i ↦
    ((objectHomeomorph X).continuous.comp
      (ComposableArrows.continuous_obj IsTopologicalGroupoid.continuous_source i)).congr
        fun F ↦ objectHomeomorph_apply X (F.obj i)
  continuous_invFun := ComposableArrows.continuous_iff.mpr fun i j _ ↦ by
    apply (arrowHomeomorph X).isInducing.continuous_iff.mpr
    refine ((continuous_apply j).prodMk (continuous_apply i)).congr fun x ↦ ?_
    rw [Function.comp_apply, arrowHomeomorph_apply, ComposableArrows.totalArrow_def]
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

private theorem appendVertex_map (a : X) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (F : (topologicalNerve (Codiscrete X)) _⦋n⦌) :
    appendVertex a ((topologicalNerve (Codiscrete X)).map f.op F) =
      (topologicalNerve (Codiscrete X)).map (joinVertex.map f).op (appendVertex a F) := by
  apply (nerveHomeomorph X (m + 1)).injective
  funext i
  let g : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ := joinVertex.map f
  apply (appendVertex_coords a ((topologicalNerve (Codiscrete X)).map f.op F) i).trans
  refine Eq.trans ?_ ((nerveHomeomorph_map_apply g (appendVertex a F) i).trans
    (appendVertex_coords a F (g.toOrderHom i))).symm
  -- The two strings have the same objects at old vertices and at the appended vertex.
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hlast : g.toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) :=
      SimplexCategory.joinVertex_map_last f
    simp only [hlast, Fin.snoc_last]
  · have hcast (j : Fin (m + 1)) : g.toOrderHom j.castSucc = (f.toOrderHom j).castSucc :=
      SimplexCategory.joinVertex_map_castSucc f j
    simp only [hcast, Fin.snoc_castSucc]
    exact nerveHomeomorph_map_apply f F j

private def moveWeights {n : ℕ} (s : unitInterval) (t : StdSimplex ℝ (Fin (n + 1))) :
    StdSimplex ℝ (Fin (n + 2)) :=
  convexCombPair (R := ℝ) (unitInterval.symm s) s
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
    (t.map Fin.castSucc) (StdSimplex.single (Fin.last (n + 1)))

private def moveToLast {n : ℕ} (s : unitInterval) (t : toTop.{u}.obj ⦋n⦌) :
    toTop.{u}.obj ⦋n + 1⦌ := ULift.up (moveWeights s t.down)

private theorem continuous_moveToLast (n : ℕ) :
    Continuous (fun p : unitInterval × toTop.{u}.obj ⦋n⦌ ↦ moveToLast p.1 p.2) := by
  apply continuous_uliftUp.comp
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
  apply continuous_pi
  intro i
  simp only [Function.comp_apply, moveWeights, StdSimplex.weights_convexCombPair,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h : Continuous ((↑) ∘ unitInterval.symm ∘ (Prod.fst :
      unitInterval × toTop.{u}.obj ⦋n⦌ → unitInterval) : _ → ℝ) :=
    continuous_subtypeVal.comp (unitInterval.continuous_symm.comp continuous_fst)
  exact (h.mul ((StdSimplex.continuous_weights_apply ℝ i).comp
    ((StdSimplex.continuous_map ℝ Fin.castSucc).comp
      (continuous_uliftDown.comp continuous_snd)))).add
    ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)

private theorem moveToLast_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : unitInterval)
    (t : toTop.{u}.obj ⦋m⦌) :
    moveToLast s (toTop.map f t) = toTop.map (joinVertex.map f) (moveToLast s t) := by
  apply ULift.down_injective
  -- In barycentric coordinates the simplex maps push weights forward, an affine operation.
  let g : Fin (m + 2) → Fin (n + 2) := (joinVertex.map f).toOrderHom
  change moveWeights s (StdSimplex.map f.toOrderHom t.down) = (moveWeights s t.down).map g
  have hcomp : g ∘ Fin.castSucc = Fin.castSucc ∘ f.toOrderHom :=
    funext (SimplexCategory.joinVertex_map_castSucc f)
  have hlast : g (Fin.last (m + 1)) = Fin.last (n + 1) :=
    SimplexCategory.joinVertex_map_last f
  simp only [moveWeights, (StdSimplex.isAffineMap_map ℝ g).map_convexCombPair,
    StdSimplex.map_single, hlast, ← StdSimplex.map_comp, hcomp]

private def contractionAt (a : X) (s : unitInterval) :
    thinClassifyingSpace (Codiscrete X) → thinClassifyingSpace (Codiscrete X) :=
  SimplicialObject.geometricRealization.descFun
    (fun n p ↦ ι (topologicalNerve (Codiscrete X)) (n + 1)
      (appendVertex a p.1, moveToLast s p.2)) fun m n f F t ↦ by
        rw [appendVertex_map, moveToLast_map]
        exact ι_map (topologicalNerve (Codiscrete X)) (joinVertex.map f : ⦋m + 1⦌ ⟶ ⦋n + 1⦌)
          (appendVertex a F) (moveToLast s t)

private theorem contractionAt_apply (a : X) (s : unitInterval) (n : ℕ)
    (F : (topologicalNerve (Codiscrete X)) _⦋n⦌) (t : toTop.{u}.obj ⦋n⦌) :
    contractionAt a s (ι (topologicalNerve (Codiscrete X)) n (F, t)) =
      ι (topologicalNerve (Codiscrete X)) (n + 1) (appendVertex a F, moveToLast s t) :=
  SimplicialObject.geometricRealization.descFun_ι _ _ _ _

private theorem contractionAt_zero (a : X) (p : thinClassifyingSpace (Codiscrete X)) :
    contractionAt a 0 p = p := by
  obtain ⟨n, F, t, rfl⟩ := SimplicialObject.geometricRealization.ι_jointly_surjective _ p
  let f : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.δ (Fin.last (n + 1))
  have hcast (i : Fin (n + 1)) : f.toOrderHom i = i.castSucc :=
    (SimplexCategory.δ_apply (Fin.last (n + 1)) i).trans (Fin.succAbove_last_apply i)
  have hF : (topologicalNerve (Codiscrete X)).map f.op (appendVertex a F) = F := by
    apply (nerveHomeomorph X n).injective
    funext i
    refine (nerveHomeomorph_map_apply f (appendVertex a F) i).trans <|
      (appendVertex_coords a F (f.toOrderHom i)).trans ?_
    simp only [hcast, Fin.snoc_castSucc]
  have ht : moveToLast 0 t = toTop.map f t := by
    apply ULift.down_injective
    -- The last coface inserts a zero at the new vertex.
    change moveWeights 0 t.down = StdSimplex.map f.toOrderHom t.down
    simpa [moveWeights] using
      congrArg (fun g : Fin (n + 1) → Fin (n + 2) ↦ StdSimplex.map g t.down) (funext hcast).symm
  exact (contractionAt_apply a 0 n F t).trans <|
    (congrArg (fun q ↦ ι (topologicalNerve (Codiscrete X)) (n + 1)
      (appendVertex a F, q)) ht).trans <|
    (ι_map (topologicalNerve (Codiscrete X)) f (appendVertex a F) t).symm.trans <|
    congrArg (fun F' ↦ ι (topologicalNerve (Codiscrete X)) n (F', t)) hF

private theorem contractionAt_one (a : X) (p : thinClassifyingSpace (Codiscrete X)) :
    contractionAt a 1 p = classifyingSpaceVertex a := by
  obtain ⟨n, F, t, rfl⟩ := SimplicialObject.geometricRealization.ι_jointly_surjective _ p
  let f : ⦋0⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.const _ _ (Fin.last (n + 1))
  have hlast (i : Fin 1) : f.toOrderHom i = Fin.last (n + 1) :=
    SimplexCategory.const_apply ⦋0⦌ ⦋n + 1⦌ _ i
  have hF : (topologicalNerve (Codiscrete X)).map f.op (appendVertex a F) =
      ComposableArrows.mk₀ ⟨a⟩ := by
    apply (nerveHomeomorph X 0).injective
    funext i
    refine (nerveHomeomorph_map_apply f (appendVertex a F) i).trans <|
      (appendVertex_coords a F (f.toOrderHom i)).trans ?_
    simp only [hlast, Fin.snoc_last, nerveHomeomorph_apply]
    rfl
  have ht : moveToLast 1 t = toTop.map f default := by
    apply ULift.down_injective
    -- The standard 0-simplex has all mass at its sole vertex.
    change moveWeights 1 t.down = StdSimplex.map f.toOrderHom (default : toTop.{u}.obj ⦋0⦌).down
    rw [Subsingleton.elim (default : toTop.{u}.obj ⦋0⦌).down (StdSimplex.single 0)]
    simp [moveWeights, StdSimplex.map_single, hlast]
  exact (contractionAt_apply a 1 n F t).trans <|
    (congrArg (fun q ↦ ι (topologicalNerve (Codiscrete X)) (n + 1)
      (appendVertex a F, q)) ht).trans <|
    (ι_map (topologicalNerve (Codiscrete X)) f (appendVertex a F)
      (default : toTop.{u}.obj ⦋0⦌)).symm.trans <|
    congrArg (fun F' ↦ ι (topologicalNerve (Codiscrete X)) 0 (F', default)) hF

/-- Appending `a` to each simplex contracts the classifying space to the vertex `a`. -/
def classifyingSpaceContraction (a : X) :
    ContinuousMap.Homotopy (ContinuousMap.id (thinClassifyingSpace (Codiscrete X)))
      (ContinuousMap.const _ (classifyingSpaceVertex a)) where
  toFun p := contractionAt a p.1 p.2
  continuous_toFun := (SimplicialObject.geometricRealization.isQuotientMap_sigma
    (topologicalNerve (Codiscrete X))).continuous_lift_prod_right <| by
      have h : Continuous fun p : Σ n : ℕ,
          ((topologicalNerve (Codiscrete X)) _⦋n⦌ × toTop.{u}.obj ⦋n⦌) × unitInterval ↦
          ι (topologicalNerve (Codiscrete X)) (p.1 + 1)
            (appendVertex a p.2.1.1, moveToLast p.2.2 p.2.1.2) :=
        continuous_sigma fun n ↦ (ι _ (n + 1)).continuous.comp <|
          ((continuous_appendVertex a n).comp (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_moveToLast n).comp
              (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
      exact (h.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)).congr
        fun ⟨s, n, F, t⟩ ↦ (contractionAt_apply a s n F t).symm
  map_zero_left := contractionAt_zero a
  map_one_left := contractionAt_one a

/-- The contraction keeps its chosen vertex fixed throughout. -/
@[simp]
theorem classifyingSpaceContraction_apply_vertex (a : X) (s : unitInterval) :
    classifyingSpaceContraction a (s, classifyingSpaceVertex a) = classifyingSpaceVertex a := by
  let F : (topologicalNerve (Codiscrete X)) _⦋0⦌ := ComposableArrows.mk₀ ⟨a⟩
  let f : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.σ 0
  have hF : (topologicalNerve (Codiscrete X)).map f.op F = appendVertex a F := by
    apply (nerveHomeomorph X 1).injective
    funext i
    refine (nerveHomeomorph_map_apply f F i).trans <| Eq.symm <|
      (appendVertex_coords a F i).trans ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      rfl
    · simp only [Fin.snoc_castSucc]
      rfl
  let t : toTop.{u}.obj ⦋0⦌ := default
  let t' := moveToLast s t
  exact (contractionAt_apply a s 0 F t).trans <|
    (congrArg (fun q ↦ ι (topologicalNerve (Codiscrete X)) 1 (q, t')) hF.symm).trans <|
    (ι_map (topologicalNerve (Codiscrete X)) f F t').trans <|
    congrArg (fun q ↦ ι (topologicalNerve (Codiscrete X)) 0 (F, q)) (Subsingleton.elim _ _)

/-- The thin classifying space of a nonempty pair groupoid is contractible. -/
instance [Nonempty X] : ContractibleSpace (thinClassifyingSpace (Codiscrete X)) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨classifyingSpaceVertex (Classical.arbitrary X), ⟨classifyingSpaceContraction _⟩⟩

end TauCeti.PairGroupoid

namespace ContinuousMap

open CategoryTheory.SimplicialObject

variable {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- The map on homogeneous topological bar spaces induced by a continuous map. -/
def pairClassifyingSpaceMap (f : C(M, N)) : TauCeti.thinClassifyingSpace (Codiscrete M) ⟶
    TauCeti.thinClassifyingSpace (Codiscrete N) :=
  TauCeti.thinClassifyingSpaceMap (Codiscrete.functorOfFun f) (by
    apply (TauCeti.PairGroupoid.arrowHomeomorph N).isInducing.continuous_iff.mpr
    exact ((f.continuous.comp
      (continuous_fst.comp (TauCeti.PairGroupoid.arrowHomeomorph M).continuous)).prodMk
      (f.continuous.comp
      (continuous_snd.comp (TauCeti.PairGroupoid.arrowHomeomorph M).continuous))).congr
        (fun _ ↦ by
          simp [Function.comp_def, TauCeti.PairGroupoid.arrowHomeomorph_apply,
            Prefunctor.mapTotal, Codiscrete.functorOfFun, Codiscrete.functor]))

@[simp] theorem pairClassifyingSpaceMap_ι (f : C(M, N)) (n : ℕ)
    (F : ComposableArrows (Codiscrete M) n) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    f.pairClassifyingSpaceMap
      (geometricRealization.ι (TauCeti.topologicalNerve (Codiscrete M)) n (F, t)) =
      geometricRealization.ι (TauCeti.topologicalNerve (Codiscrete N)) n
        (((Codiscrete.functorOfFun f).mapComposableArrows n).obj F, t) :=
  TauCeti.thinClassifyingSpaceMap_ι _ _ n F t

@[simp] theorem pairClassifyingSpaceMap_id :
    (ContinuousMap.id M).pairClassifyingSpaceMap =
      𝟙 (TauCeti.thinClassifyingSpace (Codiscrete M)) := by
  apply TauCeti.thinClassifyingSpace.hom_ext
  intro n F t
  rw [pairClassifyingSpaceMap_ι]
  rfl

theorem pairClassifyingSpaceMap_comp (f : C(M, N)) (g : C(N, P)) :
    (g.comp f).pairClassifyingSpaceMap = f.pairClassifyingSpaceMap ≫ g.pairClassifyingSpaceMap := by
  apply TauCeti.thinClassifyingSpace.hom_ext
  intro n F t
  have h := (congrArg (fun x ↦ g.pairClassifyingSpaceMap x)
    (pairClassifyingSpaceMap_ι f n F t)).trans
      (pairClassifyingSpaceMap_ι g n (((Codiscrete.functorOfFun f).mapComposableArrows n).obj F) t)
  exact (pairClassifyingSpaceMap_ι (g.comp f) n F t).trans
    (h.symm.trans (TopCat.comp_app f.pairClassifyingSpaceMap g.pairClassifyingSpaceMap _).symm)

end ContinuousMap
