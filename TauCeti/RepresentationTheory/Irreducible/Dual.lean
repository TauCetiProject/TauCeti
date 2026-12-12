/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Irreducible

/-!
# Irreducibility of contragredient representations

The contragredient of a finite-dimensional irreducible group representation over a field is
irreducible. The proof uses the annihilator correspondence for subrepresentations. As a
consequence, the translates `ℓ ∘ₗ ρ g` of any nonzero linear form `ℓ` span the dual space
(`Representation.IsIrreducible.span_range_comp_eq_top`).
-/

public section

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- The contragredient of a finite-dimensional irreducible group representation is
irreducible. -/
theorem IsIrreducible.dual {ρ : Representation k G V} (hρ : ρ.IsIrreducible) :
    ρ.dual.IsIrreducible := by
  have : Nontrivial V := hρ.nontrivial
  refine ⟨fun S ↦ ?_⟩
  have hS := Subspace.dualCoannihilator_dualAnnihilator_eq (W := S.toSubmodule)
  rcases eq_bot_or_eq_top S.dualCoannihilator with h | h
  · right
    apply Subrepresentation.toSubmodule_injective
    rw [← hS, ← Subrepresentation.toSubmodule_dualCoannihilator, h]
    simp
  · left
    apply Subrepresentation.toSubmodule_injective
    rw [← hS, ← Subrepresentation.toSubmodule_dualCoannihilator, h]
    simp

/-- **The translates of a nonzero linear form span the dual.** For a finite-dimensional
irreducible group representation `ρ` and a nonzero linear form `ℓ`, the forms `ℓ ∘ₗ ρ g` span
`Module.Dual k V`: these are the translates of `ℓ` under the irreducible contragredient. -/
theorem IsIrreducible.span_range_comp_eq_top {ρ : Representation k G V} (hρ : ρ.IsIrreducible)
    {ℓ : Module.Dual k V} (hℓ : ℓ ≠ 0) :
    Submodule.span k (Set.range fun g ↦ ℓ ∘ₗ ρ g) = ⊤ := by
  have := hρ.dual
  rw [← IsIrreducible.span_range_apply_eq_top (ρ := ρ.dual) hℓ,
    ← (Equiv.inv G).surjective.range_comp fun g ↦ ρ.dual g ℓ]
  congr
  ext g x
  simp [Module.Dual.transpose_apply]

end Representation
