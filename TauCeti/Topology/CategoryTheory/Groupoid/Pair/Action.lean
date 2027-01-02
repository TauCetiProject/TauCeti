/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Groupoid.Pair.ClassifyingSpace
public import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Algebra.Group.Action.Basic

/-!
# Group actions on the classifying space of a pair groupoid

Let a monoid `M` act on a space `X` by continuous maps. It acts on the thin classifying space of
the pair groupoid of `X` by moving the vertices of each simplex and keeping its barycentric
coordinates: `m • [(x₀, …, xₙ), t] = [(m • x₀, …, m • xₙ), t]`.

Each `m` acts continuously. If `M` is locally compact and acts on `X` jointly continuously, then
the action on the classifying space is jointly continuous, because the product of `M` with the
quotient map from the disjoint union of the spaces `Xⁿ⁺¹ × Δⁿ` is again a quotient map. If `M` is a
group acting freely on `X`, then it acts freely on the classifying space: an element fixing a point
fixes the unique nondegenerate simplex whose interior contains the point, hence its vertices.

For a topological group acting on itself by left translation this is the action on the total space
of the homogeneous bar construction.

## Main results

* `TauCeti.PairGroupoid.instMulActionThinClassifyingSpace`: the action, with its value on
  simplices `TauCeti.PairGroupoid.smul_ι`.
* `TauCeti.PairGroupoid.instContinuousSMulThinClassifyingSpace`: joint continuity for a locally
  compact monoid.
* `TauCeti.PairGroupoid.instIsCancelSMulThinClassifyingSpace`: a free action stays free.
* `ContinuousMap.pairThinClassifyingSpaceMap_smul`: the map induced by an equivariant map is
  equivariant.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 16, §5.
* G. Segal, *Classifying spaces and spectral sequences*, Publ. Math. IHÉS **34** (1968), 105–112.
-/

public noncomputable section

open CategoryTheory Opposite Simplicial Topology
open SimplexCategory (toTop)
open CategoryTheory.SimplicialObject.geometricRealization

universe u

namespace TauCeti.PairGroupoid

variable {M : Type*} {X : Type u} [TopologicalSpace X]

section Monoid

variable [Monoid M] [MulAction M X] [ContinuousConstSMul M X]

/-- A monoid acting on `X` by continuous maps acts on the thin classifying space of the pair
groupoid of `X`, by moving the vertices of each simplex. -/
instance instMulActionThinClassifyingSpace :
    MulAction M (thinClassifyingSpace (Codiscrete X)) where
  smul m p := (ContinuousMap.mk (fun x : X ↦ m • x)).pairThinClassifyingSpaceMap p
  one_smul p := by
    have h : ContinuousMap.mk (fun x : X ↦ (1 : M) • x) = .id X := by ext; simp
    exact (congrArg (fun f : C(X, X) ↦ f.pairThinClassifyingSpaceMap p) h).trans
      (by rw [ContinuousMap.pairThinClassifyingSpaceMap_id, TopCat.id_app])
  mul_smul m m' p := by
    have h : ContinuousMap.mk (fun x : X ↦ (m * m') • x) =
        (ContinuousMap.mk (fun x : X ↦ m • x)).comp (.mk fun x : X ↦ m' • x) := by
      ext; simp [mul_smul]
    exact (congrArg (fun f : C(X, X) ↦ f.pairThinClassifyingSpaceMap p) h).trans
      (by rw [ContinuousMap.pairThinClassifyingSpaceMap_comp, TopCat.comp_app]; rfl)

/-- An element `m` acts as the map induced by `x ↦ m • x`. -/
theorem smul_def (m : M) (p : thinClassifyingSpace (Codiscrete X)) :
    m • p = (ContinuousMap.mk (fun x : X ↦ m • x)).pairThinClassifyingSpaceMap p := (rfl)

-- The type of the points is given explicitly: `ι` takes values in the realization of the nerve,
-- which is the classifying space only after unfolding.
/-- The action moves the vertices of a simplex and keeps its barycentric coordinates. -/
@[simp]
theorem smul_ι (m : M) (n : ℕ) (F : ComposableArrows (Codiscrete X) n)
    (t : toTop.{u}.obj ⦋n⦌) :
    HSMul.hSMul (β := thinClassifyingSpace (Codiscrete X)) m
        (ι (topologicalNerve (Codiscrete X)) n (F, t)) =
      ι (topologicalNerve (Codiscrete X)) n
        (((Codiscrete.functorOfFun (m • · : X → X)).mapComposableArrows n).obj F, t) :=
  ContinuousMap.pairThinClassifyingSpaceMap_ι _ n F t

/-- The action on the classifying space extends the action on vertices. -/
@[simp]
theorem smul_thinClassifyingSpaceVertex (m : M) (x : X) :
    m • thinClassifyingSpaceVertex x = thinClassifyingSpaceVertex (m • x) :=
  ContinuousMap.pairThinClassifyingSpaceMap_thinClassifyingSpaceVertex _ x

instance instContinuousConstSMulThinClassifyingSpace :
    ContinuousConstSMul M (thinClassifyingSpace (Codiscrete X)) where
  continuous_const_smul m :=
    (ContinuousMap.mk (fun x : X ↦ m • x)).pairThinClassifyingSpaceMap.hom.continuous

end Monoid

/-- A jointly continuous action of a locally compact monoid on `X` induces a jointly continuous
action on the thin classifying space of the pair groupoid of `X`. -/
instance instContinuousSMulThinClassifyingSpace [Monoid M] [MulAction M X] [TopologicalSpace M]
    [LocallyCompactSpace M] [ContinuousSMul M X] :
    ContinuousSMul M (thinClassifyingSpace (Codiscrete X)) where
  continuous_smul := (isQuotientMap_sigma
    (topologicalNerve (Codiscrete X))).continuous_lift_prod_right <| by
      -- On strings of vertices the action is jointly continuous.
      have hact (n : ℕ) : Continuous fun p : ComposableArrows (Codiscrete X) n × M ↦
          ((Codiscrete.functorOfFun (p.2 • · : X → X)).mapComposableArrows n).obj p.1 := by
        refine (nerveHomeomorph X n).isInducing.continuous_iff.mpr (continuous_pi fun i ↦ ?_)
        have hi : Continuous fun p : ComposableArrows (Codiscrete X) n × M ↦
            nerveHomeomorph X n p.1 i :=
          (continuous_apply i).comp ((nerveHomeomorph X n).continuous.comp continuous_fst)
        exact (continuous_snd.smul hi).congr fun p ↦ by simp [nerveHomeomorph_apply]
      have h : Continuous fun p : Σ n : ℕ,
          ((topologicalNerve (Codiscrete X)) _⦋n⦌ × toTop.{u}.obj ⦋n⦌) × M ↦
          ι (topologicalNerve (Codiscrete X)) p.1
            (((Codiscrete.functorOfFun (p.2.2 • · : X → X)).mapComposableArrows p.1).obj
              p.2.1.1, p.2.1.2) :=
        continuous_sigma fun n ↦ (ι (topologicalNerve (Codiscrete X)) n).continuous.comp <|
          ((hact n).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
            (continuous_snd.comp continuous_fst)
      exact (h.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)).congr
        fun ⟨m, n, F, t⟩ ↦ (smul_ι m n F t).symm

section Group

variable [Group M] [MulAction M X] [ContinuousConstSMul M X]

/-- A group element carries nondegenerate simplices to nondegenerate simplices. -/
private theorem smul_mem_nonDegenerate (m : M) {n : ℕ}
    {F : (topologicalNerve (Codiscrete X)) _⦋n⦌}
    (hF : F ∈ SSet.nonDegenerate (topologicalNerve (Codiscrete X) ⋙ forget TopCat) n) :
    ((Codiscrete.functorOfFun (m • · : X → X)).mapComposableArrows n).obj F ∈
      SSet.nonDegenerate (topologicalNerve (Codiscrete X) ⋙ forget TopCat) n := by
  let φ := topologicalNerveMap (Codiscrete.functorOfFun (m • · : X → X))
    (continuous_mapTotal_functorOfFun (continuous_const_smul m))
  have hφ (n : ℕ) (F : ComposableArrows (Codiscrete X) n) : φ.app (op ⦋n⦌) F =
      ((Codiscrete.functorOfFun (m • · : X → X)).mapComposableArrows n).obj F :=
    topologicalNerveMap_app_apply (Codiscrete.functorOfFun (m • ·)) _ (op ⦋n⦌) F
  have hinj (n : ℕ) : Function.Injective (φ.app (op ⦋n⦌)) := fun F H h ↦ by
    exact composableArrows_ext fun i ↦ smul_left_cancel m <|
      congrArg (fun K : ComposableArrows (Codiscrete X) n ↦ (K.obj i).as)
        ((hφ n F).symm.trans (h.trans (hφ n H)))
  have : ∀ Δ, Mono ((Functor.whiskerRight φ (forget TopCat)).app Δ) :=
    fun ⟨⟨n⟩⟩ ↦ (CategoryTheory.mono_iff_injective _).mpr (hinj n)
  have : Mono (Functor.whiskerRight φ (forget TopCat)) := NatTrans.mono_of_mono_app _
  exact Set.mem_of_eq_of_mem (hφ n F).symm <|
    (SSet.nonDegenerate_iff_of_mono (Functor.whiskerRight φ (forget TopCat)) F).mpr hF

/-- A free action of a group on `X` induces a free action on the thin classifying space of the
pair groupoid of `X`. -/
instance instIsCancelSMulThinClassifyingSpace [IsCancelSMul M X] :
    IsCancelSMul M (thinClassifyingSpace (Codiscrete X)) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun m p hp ↦ by
    let N := topologicalNerve (Codiscrete X)
    obtain ⟨⟨n, ⟨F, hF⟩, ⟨t, ht⟩⟩, rfl⟩ := (NormalForm.realizationEquiv N).surjective p
    rw [NormalForm.realizationEquiv_apply, NormalForm.toRealization_def] at hp
    have hm := smul_mem_nonDegenerate m hF
    have h : normalForm N (ι N n
        (((Codiscrete.functorOfFun (m • · : X → X)).mapComposableArrows n).obj F, t)) =
          normalForm N (ι N n (F, t)) :=
      congrArg (normalForm N) ((smul_ι m n F t).symm.trans hp)
    rw [normalForm_ι_of_nonDegenerate N hm ht, normalForm_ι_of_nonDegenerate N hF ht] at h
    injection h with _ h _
    have hF' : ((Codiscrete.functorOfFun (m • · : X → X)).mapComposableArrows n).obj F = F :=
      congrArg Subtype.val h
    exact IsCancelSMul.eq_one_of_smul (x := (F.obj 0).as)
      (congrArg (fun H : ComposableArrows (Codiscrete X) n ↦ (H.obj 0).as) hF')

end Group

end TauCeti.PairGroupoid

namespace ContinuousMap

variable {M N : Type*} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [Monoid M] [MulAction M X] [ContinuousConstSMul M X]
  [Monoid N] [MulAction N Y] [ContinuousConstSMul N Y]

/-- If `f (m • x) = n • f x` for every `x`, then the map of classifying spaces induced by `f`
carries the action of `m` to that of `n`. -/
theorem pairThinClassifyingSpaceMap_smul (f : C(X, Y)) {m : M} {n : N}
    (h : ∀ x, f (m • x) = n • f x) (p : TauCeti.thinClassifyingSpace (Codiscrete X)) :
    f.pairThinClassifyingSpaceMap (m • p) = n • f.pairThinClassifyingSpaceMap p := by
  have hcomp : f.comp (.mk fun x : X ↦ m • x) = (ContinuousMap.mk fun y : Y ↦ n • y).comp f :=
    ContinuousMap.ext h
  rw [TauCeti.PairGroupoid.smul_def, TauCeti.PairGroupoid.smul_def, ← TopCat.comp_app,
    ← TopCat.comp_app, ← pairThinClassifyingSpaceMap_comp, ← pairThinClassifyingSpaceMap_comp,
    hcomp]

end ContinuousMap
