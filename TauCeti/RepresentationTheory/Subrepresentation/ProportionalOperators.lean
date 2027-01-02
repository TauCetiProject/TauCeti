/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Representations with proportional operators

Let `ρ` and `σ` be representations of two monoids on the same space, such that every operator of
each is a scalar multiple of an operator of the other. Then `ρ` and `σ` have the same invariant
subspaces, and `ρ` is irreducible exactly when `σ` is.

The main case is restriction to a subgroup that generates the group with its center, when the center
acts by scalars. For finite-dimensional irreducible representations over an algebraically closed
field this is `Representation.isIrreducible_comp_iff_of_forall_exists_mem_center`, in
`TauCeti.RepresentationTheory.Irreducible.CentralRestriction`.

## Main definitions

* `Representation.subrepresentationOrderIsoOfSMul`: two representations whose operators agree up to
  scalars have the same subrepresentations.

## Main results

* `Representation.isIrreducible_iff_of_smul`: two representations whose operators agree up to
  scalars are irreducible together.
-/

public section

namespace Representation

section Semiring

variable {k G H V : Type*} [CommSemiring k] [Monoid G] [Monoid H] [AddCommMonoid V] [Module k V]

/-- **Representations with proportional operators have the same invariant subspaces.** If every
operator of `ρ` is a scalar multiple of an operator of `σ`, and conversely, then the
subrepresentations of `ρ` are those of `σ`. The correspondence keeps the underlying submodule. -/
def subrepresentationOrderIsoOfSMul (ρ : Representation k G V) (σ : Representation k H V)
    (hρ : ∀ g, ∃ h, ∃ c : k, ρ g = c • σ h) (hσ : ∀ h, ∃ g, ∃ c : k, σ h = c • ρ g) :
    Subrepresentation ρ ≃o Subrepresentation σ where
  toFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule h v hv := by
        obtain ⟨g, c, hc⟩ := hσ h
        rw [hc, LinearMap.smul_apply]
        exact S.toSubmodule.smul_mem c (S.apply_mem_toSubmodule g hv) }
  invFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule g v hv := by
        obtain ⟨h, c, hc⟩ := hρ g
        rw [hc, LinearMap.smul_apply]
        exact S.toSubmodule.smul_mem c (S.apply_mem_toSubmodule h hv) }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem toSubmodule_subrepresentationOrderIsoOfSMul (ρ : Representation k G V)
    (σ : Representation k H V) (hρ : ∀ g, ∃ h, ∃ c : k, ρ g = c • σ h)
    (hσ : ∀ h, ∃ g, ∃ c : k, σ h = c • ρ g) (S : Subrepresentation ρ) :
    (subrepresentationOrderIsoOfSMul ρ σ hρ hσ S).toSubmodule = S.toSubmodule :=
  (rfl)

@[simp]
theorem toSubmodule_subrepresentationOrderIsoOfSMul_symm (ρ : Representation k G V)
    (σ : Representation k H V) (hρ : ∀ g, ∃ h, ∃ c : k, ρ g = c • σ h)
    (hσ : ∀ h, ∃ g, ∃ c : k, σ h = c • ρ g) (S : Subrepresentation σ) :
    ((subrepresentationOrderIsoOfSMul ρ σ hρ hσ).symm S).toSubmodule = S.toSubmodule :=
  (rfl)

end Semiring

section Field

variable {k G H V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Two representations whose operators agree up to scalars are irreducible together. -/
theorem isIrreducible_iff_of_smul [Monoid G] [Monoid H] (ρ : Representation k G V)
    (σ : Representation k H V) (hρ : ∀ g, ∃ h, ∃ c : k, ρ g = c • σ h)
    (hσ : ∀ h, ∃ g, ∃ c : k, σ h = c • ρ g) : ρ.IsIrreducible ↔ σ.IsIrreducible :=
  (subrepresentationOrderIsoOfSMul ρ σ hρ hσ).isSimpleOrder_iff

end Field

end Representation
