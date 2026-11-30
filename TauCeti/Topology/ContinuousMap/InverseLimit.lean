/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CodRestrict

/-!
# Continuous maps into inverse limits

`ContinuousMap.inverseLimitEquiv` identifies continuous maps into the subspace of
compatible points with compatible families of continuous maps. The reverse map
uses `ContinuousMap.pi` for componentwise continuity and `ContinuousMap.codRestrict`
for the subtype topology.
-/

public section

namespace ContinuousMap

variable {ι X : Type*} [LE ι] [TopologicalSpace X]
  {T : ι → Type*} [∀ i, TopologicalSpace (T i)]

/-- A continuous map into the compatible-point subspace for `transition` is
equivalent to a family of continuous maps whose compositions with `transition`
agree at the lower indices. No identity or composition laws on `transition`
are needed. -/
def inverseLimitEquiv (transition : ∀ ⦃i j : ι⦄, i ≤ j → C(T j, T i)) :
    C(X, {a : (i : ι) → T i // ∀ ⦃i j⦄ (h : i ≤ j), transition h (a j) = a i}) ≃
      {f : (i : ι) → C(X, T i) // ∀ ⦃i j⦄ (h : i ≤ j), (transition h).comp (f j) = f i} :=
  let s : Set ((i : ι) → T i) := {a | ∀ ⦃i j⦄ (h : i ≤ j), transition h (a j) = a i}
  { toFun := fun f => ⟨fun i => (eval i).comp ((subtypeVal s).comp f), fun i j h =>
      ContinuousMap.ext fun x => (f x).property h⟩
    invFun := fun f => (pi f.val).codRestrict s fun x i j h => by
      have hcomp : (transition h).comp (f.val j) = f.val i := f.property h
      exact DFunLike.congr_fun hcomp x
    left_inv := fun f => ContinuousMap.ext fun x => Subtype.ext (funext fun i =>
      congrFun (coe_codRestrict_apply _ s _ x) i)
    right_inv := fun f => Subtype.ext (funext fun i => ContinuousMap.ext fun x =>
      congrFun (coe_codRestrict_apply (pi f.val) s _ x) i) }

/-- The `i`th map of the family associated to `f` is the `i`th coordinate of `f`. -/
@[simp]
theorem inverseLimitEquiv_apply (transition : ∀ ⦃i j : ι⦄, i ≤ j → C(T j, T i))
    (f : C(X, {a : (i : ι) → T i // ∀ ⦃i j⦄ (h : i ≤ j), transition h (a j) = a i}))
    (i : ι) (x : X) :
    (inverseLimitEquiv transition f).val i x = (f x).val i := by
  rfl

/-- The map assembled from a compatible family `f` evaluates coordinatewise. -/
@[simp]
theorem inverseLimitEquiv_symm_apply (transition : ∀ ⦃i j : ι⦄, i ≤ j → C(T j, T i))
    (f : {f : (i : ι) → C(X, T i) // ∀ ⦃i j⦄ (h : i ≤ j), (transition h).comp (f j) = f i})
    (x : X) (i : ι) :
    ((inverseLimitEquiv transition).symm f x).val i = f.val i x := by
  exact congrFun (coe_codRestrict_apply (pi f.val) _ _ x) i

end ContinuousMap
