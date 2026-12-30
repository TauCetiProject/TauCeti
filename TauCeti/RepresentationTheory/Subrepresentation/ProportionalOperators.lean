/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Irreducible

/-!
# Representations with proportional operators

Let `ρ` and `σ` be representations of two monoids on the same space, such that every operator of
each is a scalar multiple of an operator of the other. Then `ρ` and `σ` have the same invariant
subspaces, and `ρ` is irreducible exactly when `σ` is.

The main case is restriction along a homomorphism of groups `f : G →* H` whose range, together with
the center of `H`, generates `H`. Over an algebraically closed field, Schur's lemma says that the
center of `H` acts by scalars on a finite-dimensional irreducible representation, so such a
representation stays irreducible on `G`. For example `f` is the inclusion of the special linear
group into the general linear group.

## Main definitions

* `Representation.subrepresentationOrderIsoOfSMul`: two representations whose operators agree up to
  scalars have the same subrepresentations.

## Main results

* `Representation.isIrreducible_iff_of_smul`: two representations whose operators agree up to
  scalars are irreducible together.
* `Representation.isIrreducible_comp_iff_of_range_sup_center_eq_top`: restriction to a subgroup that
  generates the group with its center preserves and reflects irreducibility.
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

/-- **Restriction to a subgroup that generates the group with its center.** Let `f : G →* H` be a
homomorphism of groups such that the range of `f` and the center of `H` generate `H`. Over an
algebraically closed field, a finite-dimensional representation of `H` is irreducible on `G`
exactly when it is irreducible. -/
theorem isIrreducible_comp_iff_of_range_sup_center_eq_top [IsAlgClosed k] [Group G] [Group H]
    [FiniteDimensional k V] (ρ : Representation k H V) {f : G →* H}
    (hf : f.range ⊔ Subgroup.center H = ⊤) :
    Representation.IsIrreducible (ρ.comp f) ↔ ρ.IsIrreducible := by
  refine ⟨fun _ ↦ IsIrreducible.of_comp f, fun _ ↦ ?_⟩
  refine (isIrreducible_iff_of_smul _ ρ (fun g ↦ ⟨f g, 1, (one_smul k _).symm⟩) fun h ↦ ?_).2 ‹_›
  obtain ⟨_, ⟨g, rfl⟩, z, hz, rfl⟩ :=
    Subgroup.mem_sup_of_normal_right.1 (hf ▸ Subgroup.mem_top h)
  obtain ⟨c, hc⟩ := IsIrreducible.exists_forall_apply_eq_smul_of_mem_center (ρ := ρ) hz
  exact ⟨g, c, LinearMap.ext fun v ↦ by simp [mul_apply_eq_comp, hc]⟩

end Field

end Representation
