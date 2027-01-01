/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Homeomorph.Lemmas
public import TauCeti.Algebra.Group.Equiv.Pi

/-!
# Isomorphisms between products of topological groups

An equivalence of index types relabels the factors of a dependent product,
preserving pointwise multiplication or addition and the product topology.
This upgrades `MulEquiv.piCongrLeft` and `AddEquiv.piCongrLeft` using
`Homeomorph.piCongrLeft`.

A family of isomorphisms `M i ≃ₜ* N i` between the factors induces an isomorphism between the
products. This upgrades `MulEquiv.piCongrRight` and `AddEquiv.piCongrRight` using
`Homeomorph.piCongrRight`.

## Main definitions

* `ContinuousMulEquiv.piCongrLeft`: relabel the factors along an equivalence of index types.
* `ContinuousMulEquiv.piCongrRight`: apply an isomorphism of topological groups to each factor.

Adapted from the Tau Ceti contributors' formalization of local units in
[Tau Ceti #65190](https://github.com/TauCetiProject/TauCeti/pull/65190).
-/

public section

namespace ContinuousMulEquiv

variable {ι ι' : Type*} (M : ι → Type*) [∀ i, Mul (M i)] [∀ i, TopologicalSpace (M i)]

/-- Relabel the factors of a product along an equivalence of index types. -/
@[to_additive /-- Relabel the factors of a product with pointwise addition. -/]
def piCongrLeft (e : ι' ≃ ι) : (∀ i', M (e i')) ≃ₜ* ∀ i, M i :=
  (MulEquiv.piCongrLeft M e).toContinuousMulEquiv fun _ ↦ by
    rw [MulEquiv.coe_piCongrLeft, ← Homeomorph.toEquiv_piCongrLeft,
      Homeomorph.coe_toEquiv]
    exact (Homeomorph.piCongrLeft (Y := M) e).isOpen_preimage

@[to_additive (attr := simp)]
theorem piCongrLeft_apply_apply (e : ι' ≃ ι) (f : ∀ i', M (e i')) (i' : ι') :
    piCongrLeft M e f (e i') = f i' := by
  rw [piCongrLeft, MulEquiv.toContinuousMulEquiv_apply, MulEquiv.piCongrLeft_apply_apply]

@[to_additive (attr := simp)]
theorem piCongrLeft_symm_apply (e : ι' ≃ ι) (f : ∀ i, M i) (i' : ι') :
    (piCongrLeft M e).symm f i' = f (e i') := by
  rw [piCongrLeft, MulEquiv.toContinuousMulEquiv_symm_apply, MulEquiv.piCongrLeft_symm_apply]

-- Evaluate before piCongrLeft_refl rewrites the equivalence. Otherwise the dependent
-- product instances in the application can prevent simplification of the identity map.
@[to_additive (attr := simp↓)]
theorem piCongrLeft_refl_apply (f : ∀ i, M i) : piCongrLeft M (.refl ι) f = f :=
  funext fun i ↦ piCongrLeft_apply_apply M (.refl ι) f i

@[to_additive (attr := simp↓)]
theorem piCongrLeft_refl_symm_apply (f : ∀ i, M i) : (piCongrLeft M (.refl ι)).symm f = f :=
  funext fun i ↦ piCongrLeft_symm_apply M (.refl ι) f i

-- Give both sides the same product instances before simplifying the index equivalence.
@[to_additive (attr := simp)]
theorem piCongrLeft_refl :
    Eq (α := (∀ i, M i) ≃ₜ* ∀ i, M i) (piCongrLeft M (.refl ι)) (.refl (∀ i, M i)) :=
  ContinuousMulEquiv.ext (piCongrLeft_refl_apply M)

section PiCongrRight

variable {M} {N : ι → Type*} [∀ i, Mul (N i)] [∀ i, TopologicalSpace (N i)]

/-- A family of isomorphisms `M i ≃ₜ* N i` induces an isomorphism between the products, acting on
each coordinate separately. -/
@[to_additive /-- A family of isomorphisms `M i ≃ₜ+ N i` induces an isomorphism between the
products with pointwise addition, acting on each coordinate separately. -/]
def piCongrRight (e : ∀ i, M i ≃ₜ* N i) : (∀ i, M i) ≃ₜ* ∀ i, N i :=
  { MulEquiv.piCongrRight fun i ↦ (e i).toMulEquiv,
    Homeomorph.piCongrRight fun i ↦ (e i).toHomeomorph with }

@[to_additive (attr := simp)]
theorem piCongrRight_apply (e : ∀ i, M i ≃ₜ* N i) (f : ∀ i, M i) (i : ι) :
    piCongrRight e f i = e i (f i) := by
  rfl

@[to_additive (attr := simp)]
theorem piCongrRight_symm (e : ∀ i, M i ≃ₜ* N i) :
    (piCongrRight e).symm = piCongrRight fun i ↦ (e i).symm := by
  rfl

end PiCongrRight

end ContinuousMulEquiv
