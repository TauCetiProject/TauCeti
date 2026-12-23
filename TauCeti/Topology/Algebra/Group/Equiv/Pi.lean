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
# Reindexing products of topological groups

An equivalence of index types relabels the factors of a dependent product,
preserving pointwise multiplication or addition and the product topology.
-/

public section

namespace ContinuousMulEquiv

variable {ι ι' : Type*} (M : ι → Type*) [∀ i, Mul (M i)] [∀ i, TopologicalSpace (M i)]

/-- Relabel the factors of a product along an equivalence of index types. -/
@[to_additive /-- Relabel the factors of a product of additive groups along an equivalence
of index types. -/]
def piCongrLeft (e : ι' ≃ ι) : (∀ i', M (e i')) ≃ₜ* ∀ i, M i :=
  (MulEquiv.piCongrLeft M e).toContinuousMulEquiv fun _ ↦ by
    rw [MulEquiv.coe_piCongrLeft]
    exact (Homeomorph.piCongrLeft (Y := M) e).isOpen_preimage

@[to_additive (attr := simp)]
theorem piCongrLeft_apply_apply (e : ι' ≃ ι) (f : ∀ i', M (e i')) (i' : ι') :
    piCongrLeft M e f (e i') = f i' :=
  MulEquiv.piCongrLeft_apply_apply M e f i'

@[to_additive (attr := simp)]
theorem piCongrLeft_symm_apply (e : ι' ≃ ι) (f : ∀ i, M i) (i' : ι') :
    (piCongrLeft M e).symm f i' = f (e i') :=
  MulEquiv.piCongrLeft_symm_apply M e f i'

@[to_additive (attr := simp)]
theorem piCongrLeft_refl : piCongrLeft M (.refl ι) = .refl (∀ i, M i) :=
  ContinuousMulEquiv.ext fun f ↦ funext fun i ↦ piCongrLeft_apply_apply M (.refl ι) f i

end ContinuousMulEquiv
