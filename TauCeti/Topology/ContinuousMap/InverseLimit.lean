/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CodRestrict

/-!
# Continuous maps into inverse limits

`TauCeti.continuousMapInverseLimitEquiv` identifies continuous maps into the
subspace of compatible points with compatible families of continuous maps. It
restricts the inverse of `ContinuousMap.piEquiv` to compatible points and families,
using `ContinuousMap.codRestrict` for the subtype topology.
-/

public section

namespace TauCeti

variable {ι X : Type*} [LE ι] [TopologicalSpace X]
  {T : ι → Type*} [∀ i, TopologicalSpace (T i)]

/-- Continuous maps into the compatible-point subspace for `transition` are
equivalent to families of continuous maps that are pointwise compatible with
`transition`. The transition functions need not be continuous or satisfy the
identity or composition laws. -/
def continuousMapInverseLimitEquiv (transition : ∀ ⦃i j : ι⦄, i ≤ j → T j → T i) :
    C(X, {a : (i : ι) → T i // ∀ ⦃i j⦄ (h : i ≤ j), transition h (a j) = a i}) ≃
      {f : (i : ι) → C(X, T i) // ∀ ⦃i j⦄ (h : i ≤ j) x, transition h (f j x) = f i x} :=
  let s : Set ((i : ι) → T i) := {a | ∀ ⦃i j⦄ (h : i ≤ j), transition h (a j) = a i}
  let e₁ : C(X, {a : (i : ι) → T i // a ∈ s}) ≃
      {g : C(X, (i : ι) → T i) // ∀ x, g x ∈ s} :=
    { toFun := fun f => ⟨(ContinuousMap.subtypeVal s).comp f, fun x => by
        rw [ContinuousMap.comp_apply, ContinuousMap.subtypeVal_apply]
        exact (f x).property⟩
      invFun := fun g => g.val.codRestrict s g.property
      left_inv := fun f => by
        apply ContinuousMap.ext
        intro x
        apply Subtype.ext
        simp only [ContinuousMap.coe_codRestrict_apply, ContinuousMap.comp_apply,
          ContinuousMap.subtypeVal_apply]
      right_inv := fun g =>
        Subtype.ext (ContinuousMap.subtypeVal_comp_codRestrict g.val s g.property) }
  e₁.trans <| (ContinuousMap.piEquiv X T).symm.subtypeEquiv fun g => by
    simp only [s, Set.mem_ofPred_eq, ContinuousMap.piEquiv_symm_apply,
      ContinuousMap.comp_apply, ContinuousMap.eval_apply]
    constructor
    · intro hg i j h x
      exact hg x h
    · intro hf x i j h
      exact hf h x

/-- The `i`th map of the family associated to `f` is the `i`th coordinate of `f`. -/
@[simp]
theorem continuousMapInverseLimitEquiv_apply (transition : ∀ ⦃i j : ι⦄, i ≤ j → T j → T i)
    (f : C(X, {a : (i : ι) → T i // ∀ ⦃i j⦄ (h : i ≤ j), transition h (a j) = a i}))
    (i : ι) (x : X) :
    (continuousMapInverseLimitEquiv transition f).val i x = (f x).val i := by
  unfold continuousMapInverseLimitEquiv
  simp only [Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    Equiv.coe_fn_mk, ContinuousMap.piEquiv_symm_apply, ContinuousMap.comp_apply]
  rw [ContinuousMap.eval_apply, Function.eval_apply, ContinuousMap.subtypeVal_apply]

/-- The map assembled from a compatible family `f` evaluates coordinatewise. -/
@[simp]
theorem continuousMapInverseLimitEquiv_symm_apply (transition : ∀ ⦃i j : ι⦄, i ≤ j → T j → T i)
    (f : {f : (i : ι) → C(X, T i) // ∀ ⦃i j⦄ (h : i ≤ j) x, transition h (f j x) = f i x})
    (x : X) (i : ι) :
    ((continuousMapInverseLimitEquiv transition).symm f x).val i = f.val i x := by
  unfold continuousMapInverseLimitEquiv
  simp only [Equiv.symm_trans_apply, Equiv.subtypeEquiv_symm,
    Equiv.subtypeEquiv_apply, Equiv.symm_symm, Equiv.coe_fn_symm_mk,
    ContinuousMap.piEquiv_apply]
  rw [ContinuousMap.coe_codRestrict_apply, ContinuousMap.pi_eval]

end TauCeti
