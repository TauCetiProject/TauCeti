/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Constructions

/-!
# Homeomorphisms of products

For `t : Set Y`, the subspace `Prod.snd ⁻¹' t` of `X × Y` is homeomorphic to the product `X × t`
(`Homeomorph.Set.preimageSnd`). Mathlib's `Homeomorph.Set.prod` treats the product set `s ×ˢ t`,
which is not syntactically a preimage.

The file also records the first coordinate of the inverse of Mathlib's `Homeomorph.prodUnique`
(`Homeomorph.prodUnique_symm_apply_fst`), for which Mathlib generates only the second coordinate,
and the values of Mathlib's `Homeomorph.prodAssoc` and of its inverse
(`Homeomorph.prodAssoc_apply`, `Homeomorph.prodAssoc_symm_apply`).

Finally, a family of equivalences `e₂ x : Y ≃ Z` whose evaluation and inverse evaluation are jointly
continuous in `(x, y)` gives the shear homeomorphism `(x, y) ↦ (e₁ x, e₂ x y)`
(`Homeomorph.prodShear`), the topological form of Mathlib's `Equiv.prodShear`.
-/

@[expose] public section

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The subspace `Prod.fst ⁻¹' s` of `X × Y` is homeomorphic to `s × Y`. -/
@[simps]
def Set.preimageFst (s : Set X) : ↥(Prod.fst ⁻¹' s : Set (X × Y)) ≃ₜ s × Y where
  toFun z := (⟨z.val.1, z.property⟩, z.val.2)
  invFun z := ⟨(z.1.val, z.2), z.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The subspace `Prod.snd ⁻¹' t` of `X × Y` is homeomorphic to `X × t`. -/
@[simps]
def Set.preimageSnd (t : Set Y) : ↥(Prod.snd ⁻¹' t : Set (X × Y)) ≃ₜ X × t where
  toFun z := (z.val.1, ⟨z.val.2, z.property⟩)
  invFun z := ⟨(z.1, z.2.val), z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Forgetting the preimage condition after `Set.preimageSnd` in reverse just forgets
membership of the second coordinate in `t`. -/
@[simp]
theorem Set.subtypeVal_comp_preimageSnd_symm {t : Set Y} :
    Subtype.val ∘ (Set.preimageSnd (X := X) t).symm = fun x : X × t ↦ (x.1, x.2.val) := (rfl)

/-- Adding a trivial second factor to a point and reading off its first coordinate is the
identity. -/
@[simp]
theorem prodUnique_symm_apply_fst [Unique Y] (x : X) : ((prodUnique X Y).symm x).1 = x :=
  rfl

/-- The homeomorphism `(X × Y) × Z ≃ₜ X × (Y × Z)` reassociates the coordinates. -/
@[simp]
theorem prodAssoc_apply {Z : Type*} [TopologicalSpace Z] (p : (X × Y) × Z) :
    prodAssoc X Y Z p = (p.1.1, p.1.2, p.2) :=
  rfl

/-- The inverse of `(X × Y) × Z ≃ₜ X × (Y × Z)` reassociates the coordinates. -/
@[simp]
theorem prodAssoc_symm_apply {Z : Type*} [TopologicalSpace Z] (p : X × Y × Z) :
    (prodAssoc X Y Z).symm p = ((p.1, p.2.1), p.2.2) :=
  rfl

section prodShear

variable {X' Z : Type*} [TopologicalSpace X'] [TopologicalSpace Z]

/-- The shear homeomorphism `(x, y) ↦ (e₁ x, e₂ x y)` of products, for a family of equivalences
`e₂ x : Y ≃ Z` whose evaluation and inverse evaluation are jointly continuous. It is the
topological form of `Equiv.prodShear`. -/
def prodShear (e₁ : X ≃ₜ X') (e₂ : X → Y ≃ Z) (he₂ : Continuous fun p : X × Y ↦ e₂ p.1 p.2)
    (he₂' : Continuous fun p : X × Z ↦ (e₂ p.1).symm p.2) : X × Y ≃ₜ X' × Z where
  toEquiv := e₁.toEquiv.prodShear e₂
  continuous_toFun := (e₁.continuous.comp continuous_fst).prodMk he₂
  continuous_invFun := (e₁.symm.continuous.comp continuous_fst).prodMk
    (he₂'.comp ((e₁.symm.continuous.comp continuous_fst).prodMk continuous_snd))

variable (e₁ : X ≃ₜ X') (e₂ : X → Y ≃ Z) (he₂ : Continuous fun p : X × Y ↦ e₂ p.1 p.2)
  (he₂' : Continuous fun p : X × Z ↦ (e₂ p.1).symm p.2)

/-- The shear homeomorphism sends `(x, y)` to `(e₁ x, e₂ x y)`. -/
@[simp]
theorem prodShear_apply (p : X × Y) : prodShear e₁ e₂ he₂ he₂' p = (e₁ p.1, e₂ p.1 p.2) :=
  rfl

/-- The inverse of the shear homeomorphism sends `(x', z)` to `(x, (e₂ x).symm z)`, where
`x = e₁.symm x'`. -/
@[simp]
theorem prodShear_symm_apply (q : X' × Z) :
    (prodShear e₁ e₂ he₂ he₂').symm q = (e₁.symm q.1, (e₂ (e₁.symm q.1)).symm q.2) :=
  rfl

end prodShear

end Homeomorph
