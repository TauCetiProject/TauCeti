/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.RingTheory.MilnorSquare.PatchedModule
public import TauCeti.RingTheory.Pullback
public import TauCeti.Topology.Category.TopCat.Pushout

/-!
# Continuous functions on a pushout of topological spaces

Let `P` be the pushout of two maps `i : B ⟶ Y` and `a : B ⟶ Z` of topological spaces. A continuous
function on `P` is a pair of continuous functions on `Y` and `Z` that agree on `B`. So, for a
topological `R`-algebra `A`, the ring `C(P, A)` is the fibre product of `C(Y, A)` and `C(Z, A)` over
`C(B, A)`, formed along the two restriction maps `ContinuousMap.compRightAlgHom R A`
(`CategoryTheory.IsPushout.continuousMapRingEquiv`). No separation or compactness is assumed.

If one of the two restrictions is surjective, for instance for a closed embedding `i` into a normal
space `Y` and `A = ℝ` or `ℂ` (`ContinuousMap.surjective_compRightAlgHom_of_isClosedEmbedding`), then
this fibre product is a Milnor square. An invertible matrix `u` of functions on `B` defines a module
over it, the patched module `RingHom.patchedSubgroup`, and
`ContinuousMap.mem_patchedSubgroup_compRightAlgHom_iff` describes it by values at the points of `B`.

For a pushout of compact Hausdorff spaces formed in `CompHaus`, the corresponding isomorphism is
`CompHaus.continuousMapPushoutRingEquiv`.

## Main definitions

* `CategoryTheory.IsPushout.continuousMapRingEquiv`: the ring `C(P, A)` as a fibre product. For
  commutative `A`, `CategoryTheory.IsPushout.continuousMapOpRingEquiv` is the same map onto the
  opposite of the fibre product, whose left modules are the right modules over the fibre product.

## Main results

* `CategoryTheory.IsPushout.continuousMapRingEquiv_flip`: exchanging the two sides of the square
  exchanges the two factors of the fibre product.
* `ContinuousMap.mem_patchedSubgroup_compRightAlgHom_iff`: the patched module of an invertible
  matrix of functions, by values.
-/

public section

open CategoryTheory

universe u

namespace ContinuousMap

open Matrix in
/-- For maps `f : S → X` and `g : S → Y`, a pair of vectors of functions on `X` and `Y` lies in the
patched module of an invertible matrix `u` of functions on `S` exactly when `u(s)` carries the first
vector at `f s` to the second at `g s`, for every `s ∈ S`. -/
theorem mem_patchedSubgroup_compRightAlgHom_iff {S X Y R A n : Type*} [TopologicalSpace S]
    [TopologicalSpace X] [TopologicalSpace Y] [CommSemiring R] [Ring A] [Algebra R A]
    [TopologicalSpace A] [IsTopologicalRing A] [Fintype n] [DecidableEq n] {f : C(S, X)}
    {g : C(S, Y)} {u : GL n C(S, A)} {p : (n → C(X, A)) × (n → C(Y, A))} :
    p ∈ (compRightAlgHom R A f : C(X, A) →+* C(S, A)).patchedSubgroup (compRightAlgHom R A g) u ↔
      ∀ s, (u : Matrix n n C(S, A)).map (· s) *ᵥ (fun k ↦ p.1 k (f s)) = fun k ↦ p.2 k (g s) := by
  simp only [RingHom.mem_patchedSubgroup, funext_iff, ContinuousMap.ext_iff, mulVec, dotProduct,
    FunLike.coe_sum, Finset.sum_apply, mul_apply, Function.comp_apply, map_apply,
    RingHom.coe_coe, compRightAlgHom_apply, comp_apply]
  exact forall_comm

end ContinuousMap

namespace CategoryTheory.IsPushout

variable {B Y Z P : TopCat.{u}} {i : B ⟶ Y} {a : B ⟶ Z} {j : Y ⟶ P} {k : Z ⟶ P}
  (sq : IsPushout i a j k) (R A : Type*) [CommSemiring R] [Ring A] [Algebra R A]
  [TopologicalSpace A] [IsTopologicalRing A]

/-- **The ring of continuous functions on a pushout** is the fibre product of the rings of functions
on the two sides over the ring of functions on the attaching space: a function corresponds to its
two restrictions. -/
noncomputable def continuousMapRingEquiv :
    C(P, A) ≃+* (ContinuousMap.compRightAlgHom R A i.hom : C(Y, A) →+* C(B, A)).pullback
      (ContinuousMap.compRightAlgHom R A a.hom : C(Z, A) →+* C(B, A)) :=
  .ofBijective
    (RingHom.pullbackLift _ _ (ContinuousMap.compRightAlgHom R A j.hom : C(P, A) →+* C(Y, A))
      (ContinuousMap.compRightAlgHom R A k.hom : C(P, A) →+* C(Z, A))
      (by ext f b; simp [sq.w_apply b]))
    ⟨fun f g h ↦ by
      have h' := congrArg Subtype.val h
      rw [RingHom.coe_pullbackLift_apply, RingHom.coe_pullbackLift_apply, Prod.mk.injEq] at h'
      exact sq.continuousMap_ext (fun y ↦ by simpa using congr($(h'.1) y))
        fun z ↦ by simpa using congr($(h'.2) z),
    fun p ↦ ⟨sq.continuousMapDesc p.val.1 p.val.2 fun b ↦ by
        simpa using congr($(RingHom.pullback_comm_sq_apply _ _ p) b),
      Subtype.ext <| Prod.ext (by ext; simp) (by ext; simp)⟩⟩

/-- `CategoryTheory.IsPushout.continuousMapRingEquiv` sends a function to its restrictions to the
two sides. -/
@[simp]
theorem coe_continuousMapRingEquiv_apply (f : C(P, A)) :
    (sq.continuousMapRingEquiv R A f : C(Y, A) × C(Z, A)) = (f.comp j.hom, f.comp k.hom) :=
  RingHom.coe_pullbackLift_apply ..

/-- On the first side, the function glued from a pair is the first member of the pair. -/
@[simp]
theorem continuousMapRingEquiv_symm_apply_inl
    (p : (ContinuousMap.compRightAlgHom R A i.hom : C(Y, A) →+* C(B, A)).pullback
      (ContinuousMap.compRightAlgHom R A a.hom : C(Z, A) →+* C(B, A))) (y : Y) :
    (sq.continuousMapRingEquiv R A).symm p (j y) = (p : C(Y, A) × C(Z, A)).1 y := by
  obtain ⟨f, rfl⟩ := (sq.continuousMapRingEquiv R A).surjective p
  simp

/-- On the second side, the function glued from a pair is the second member of the pair. -/
@[simp]
theorem continuousMapRingEquiv_symm_apply_inr
    (p : (ContinuousMap.compRightAlgHom R A i.hom : C(Y, A) →+* C(B, A)).pullback
      (ContinuousMap.compRightAlgHom R A a.hom : C(Z, A) →+* C(B, A))) (z : Z) :
    (sq.continuousMapRingEquiv R A).symm p (k z) = (p : C(Y, A) × C(Z, A)).2 z := by
  obtain ⟨f, rfl⟩ := (sq.continuousMapRingEquiv R A).surjective p
  simp

/-- Exchanging the two sides of the pushout square exchanges the two factors of the fibre
product. -/
theorem continuousMapRingEquiv_flip :
    sq.flip.continuousMapRingEquiv R A =
      (sq.continuousMapRingEquiv R A).trans (RingHom.pullbackComm _ _) :=
  RingEquiv.ext fun f ↦ Subtype.ext <| by simp

section CommRing

variable (A : Type*) [CommRing A] [Algebra R A] [TopologicalSpace A] [IsTopologicalRing A]

/-- For a commutative ring `A`, the ring of functions on a pushout is also the opposite of the fibre
product of the rings of functions on the two sides. This is
`CategoryTheory.IsPushout.continuousMapRingEquiv` as an identification of the scalars of left
modules over `C(P, A)` with those of right modules over the fibre product. -/
noncomputable def continuousMapOpRingEquiv :
    C(P, A) ≃+* ((ContinuousMap.compRightAlgHom R A i.hom : C(Y, A) →+* C(B, A)).pullback
      (ContinuousMap.compRightAlgHom R A a.hom : C(Z, A) →+* C(B, A)))ᵐᵒᵖ :=
  (sq.continuousMapRingEquiv R A).trans (RingEquiv.toOpposite _)

@[simp]
theorem continuousMapOpRingEquiv_apply (f : C(P, A)) :
    sq.continuousMapOpRingEquiv R A f = .op (sq.continuousMapRingEquiv R A f) :=
  (rfl)

@[simp]
theorem continuousMapOpRingEquiv_symm_apply
    (d : ((ContinuousMap.compRightAlgHom R A i.hom : C(Y, A) →+* C(B, A)).pullback
      (ContinuousMap.compRightAlgHom R A a.hom : C(Z, A) →+* C(B, A)))ᵐᵒᵖ) :
    (sq.continuousMapOpRingEquiv R A).symm d = (sq.continuousMapRingEquiv R A).symm d.unop :=
  (rfl)

/-- `CategoryTheory.IsPushout.continuousMapOpRingEquiv` and its inverse form an inverse pair of ring
homomorphisms, so that one can speak of semilinear equivalences along it. -/
instance continuousMapOpRingEquivInvPair :
    RingHomInvPair (RingHomClass.toRingHom (sq.continuousMapOpRingEquiv R A))
      (RingHomClass.toRingHom (sq.continuousMapOpRingEquiv R A).symm) :=
  RingHomInvPair.of_ringEquiv _

/-- The inverse of `CategoryTheory.IsPushout.continuousMapOpRingEquiv` and the equivalence itself
form an inverse pair of ring homomorphisms. -/
instance continuousMapOpRingEquivInvPairSymm :
    RingHomInvPair (RingHomClass.toRingHom (sq.continuousMapOpRingEquiv R A).symm)
      (RingHomClass.toRingHom (sq.continuousMapOpRingEquiv R A)) :=
  RingHomInvPair.of_ringEquiv_symm _

end CommRing

end CategoryTheory.IsPushout
