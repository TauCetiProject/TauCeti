/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Maps.Basic
public import TauCeti.Topology.MappingSpace.Based
import TauCeti.Topology.ContinuousMap.CompCurry
import TauCeti.Topology.Homotopy.Contractible

/-!
# Evaluation of mapping spaces

Evaluation at a point is a continuous map from the compact-open mapping space. The continuous
family of constant maps is a section of evaluation, and the fibre over a point is the based
mapping space. This gives the split sequence

`Map_*(B, X) → Map(B, X) → X`

used for mapping spaces out of spheres. No compactness or separation hypothesis is needed on
either space. That the constant maps embed `X` in `Map(B, X)` for nonempty `B` is
`ContinuousMap.isEmbedding_const`.

## Main declarations

* `TauCeti.mappingSpaceEval`: evaluation `Map(B, X) → X` at a chosen point of `B`.
* `TauCeti.mappingSpaceEval_comp_const'`: constant maps form a continuous section.
* `TauCeti.isQuotientMap_mappingSpaceEval`: evaluation is a quotient map.
* `TauCeti.mappingSpaceEvalHomotopyEquiv`: evaluation is a homotopy equivalence when `B` is
  contractible.
* `Path.evalHomotopy`: for maps with jointly continuous evaluation, evaluations at the two
  ends of a path are homotopic.
* `TauCeti.mappingSpaceEval_comp_subtypeVal`: evaluation is constant on the based mapping space,
  the fibre over `x`; its universal lift is `TauCeti.BasedMap.lift`.
* `TauCeti.basedMapHomeomorphPreimage`: the based mapping space is homeomorphic to the fibre of
  evaluation over `x`, as a subspace of the mapping space.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, Chapter I.
-/

public section

open Topology

namespace TauCeti

universe u v w

variable {B : Type u} {X : Type v} [TopologicalSpace B] [TopologicalSpace X]

/-- Evaluation at `b` as a continuous map from the compact-open mapping space. -/
def mappingSpaceEval (b : B) : C(C(B, X), X) :=
  ⟨fun f ↦ f b, continuous_eval_const b⟩

/-- Evaluation at `b` applies a map to `b`. -/
@[simp]
theorem mappingSpaceEval_apply (b : B) (f : C(B, X)) :
    mappingSpaceEval b f = f b :=
  (rfl)

/-- Evaluation at any point is a left inverse of the constant maps. -/
theorem leftInverse_mappingSpaceEval_const (b : B) :
    Function.LeftInverse (mappingSpaceEval (X := X) b) (ContinuousMap.const B) := fun _ ↦ by
  simp

/-- The continuous family of constant maps is a section of evaluation at every point. -/
@[simp]
theorem mappingSpaceEval_comp_const' (b : B) :
    (mappingSpaceEval (X := X) b).comp ContinuousMap.const' = ContinuousMap.id X :=
  ContinuousMap.ext (leftInverse_mappingSpaceEval_const b)

/-- The constant maps send `X ∖ {x}` into the complement of the fibre of evaluation over `x`:
the only constant map with value `x` at `b` is the constant map at `x`. -/
theorem const'_preimage_mappingSpaceEval_preimage_subset (b : B) (x : X) :
    (ContinuousMap.const' : C(X, C(B, X))) ⁻¹' (mappingSpaceEval b ⁻¹' {x}) ⊆ {x} :=
  fun _ h ↦ by simpa using h

/-- Evaluation at a point is a quotient map. Its continuous section by constant maps detects
openness in the target. -/
theorem isQuotientMap_mappingSpaceEval (b : B) :
    IsQuotientMap (mappingSpaceEval (X := X) b) :=
  .of_inverse ContinuousMap.continuous_const' (mappingSpaceEval b).continuous
    (leftInverse_mappingSpaceEval_const b)

/-- Evaluation at `b` is constant with value `x` on the based mapping space, the subspace of maps
sending `b` to `x`. -/
@[simp]
theorem mappingSpaceEval_comp_subtypeVal (b : B) (x : X) :
    (mappingSpaceEval b).comp (ContinuousMap.subtypeVal {f : C(B, X) | f b = x}) =
      ContinuousMap.const _ x := by
  ext f
  simp only [ContinuousMap.comp_apply, mappingSpaceEval_apply, ContinuousMap.subtypeVal_apply,
    ContinuousMap.const_apply]
  exact f.property

/-- The based mapping space `Map_*(B, X)` is the fibre of evaluation at `b` over `x`: the two
subspaces of `C(B, X)` have the same points. -/
def basedMapHomeomorphPreimage (b : B) (x : X) :
    BasedMap B X b x ≃ₜ (mappingSpaceEval b ⁻¹' {x} : Set C(B, X)) where
  toFun f := ⟨f.val, f.property⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The homeomorphism `TauCeti.basedMapHomeomorphPreimage` keeps the underlying map. -/
@[simp]
theorem coe_basedMapHomeomorphPreimage_apply (b : B) (x : X) (f : BasedMap B X b x) :
    (basedMapHomeomorphPreimage b x f : C(B, X)) = f.val :=
  (rfl)

/-- The inverse of `TauCeti.basedMapHomeomorphPreimage` keeps the underlying map. -/
@[simp]
theorem coe_basedMapHomeomorphPreimage_symm_apply (b : B) (x : X)
    (f : (mappingSpaceEval b ⁻¹' {x} : Set C(B, X))) :
    ((basedMapHomeomorphPreimage b x).symm f).val = f :=
  (rfl)

/-- For a contractible space `B`, a map out of `B` is determined up to homotopy by its value at one
point: evaluation at `b` is a homotopy equivalence from the space of maps `B → X` to `X`, with
homotopy inverse the family of constant maps. -/
noncomputable def mappingSpaceEvalHomotopyEquiv [ContractibleSpace B] (b : B) :
    ContinuousMap.HomotopyEquiv C(B, X) X where
  toFun := mappingSpaceEval b
  invFun := ContinuousMap.const'
  left_inv := by
    obtain ⟨F⟩ := (ContinuousMap.const B b).homotopic_of_contractibleSpace (ContinuousMap.id B)
    exact ⟨{ toContinuousMap := ⟨fun x ↦ x.2.comp (F.toContinuousMap.curry x.1),
               ContinuousMap.continuous_comp_curry F.toContinuousMap⟩
             map_zero_left f := by ext; simp
             map_one_left f := by ext; simp }⟩
  right_inv := by rw [mappingSpaceEval_comp_const']

/-- The map underlying `TauCeti.mappingSpaceEvalHomotopyEquiv` is evaluation. -/
@[simp]
theorem mappingSpaceEvalHomotopyEquiv_toFun [ContractibleSpace B] (b : B) :
    (mappingSpaceEvalHomotopyEquiv (X := X) b).toFun = mappingSpaceEval b :=
  (rfl)

/-- The homotopy inverse in `TauCeti.mappingSpaceEvalHomotopyEquiv` is the family of constant
maps. -/
@[simp]
theorem mappingSpaceEvalHomotopyEquiv_invFun [ContractibleSpace B] (b : B) :
    (mappingSpaceEvalHomotopyEquiv (X := X) b).invFun = ContinuousMap.const' :=
  (rfl)

end TauCeti

namespace Path

variable {B : Type*} {X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {F : Type*} [TopologicalSpace F] [FunLike F B X] [ContinuousEval F B X]

/-- **Evaluations at the ends of a path are homotopic**, through evaluation along the path, on any
type `F` of maps `B → X` with jointly continuous evaluation `F × B → X`: any continuous maps
`e₀ e₁ : F → X` evaluating at `b₀` and at `b₁` are homotopic. For `F = C(B, X)` evaluation is
jointly continuous when `(B, X)` is a locally compact pair, for instance when `B` is locally
compact, and the maps `e₀`, `e₁` can be `TauCeti.mappingSpaceEval`. -/
def evalHomotopy {b₀ b₁ : B} (γ : Path b₀ b₁) {e₀ e₁ : C(F, X)} (h₀ : ∀ f, e₀ f = f b₀)
    (h₁ : ∀ f, e₁ f = f b₁) : e₀.Homotopy e₁ where
  toFun q := q.2 (γ q.1)
  continuous_toFun := by fun_prop
  map_zero_left f := by simp [h₀]
  map_one_left f := by simp [h₁]

/-- At time `t`, the homotopy `γ.evalHomotopy h₀ h₁` evaluates at `γ t`. -/
@[simp]
theorem evalHomotopy_apply {b₀ b₁ : B} (γ : Path b₀ b₁) {e₀ e₁ : C(F, X)}
    (h₀ : ∀ f, e₀ f = f b₀) (h₁ : ∀ f, e₁ f = f b₁) (t : unitInterval) (f : F) :
    γ.evalHomotopy h₀ h₁ (t, f) = f (γ t) :=
  (rfl)

end Path
