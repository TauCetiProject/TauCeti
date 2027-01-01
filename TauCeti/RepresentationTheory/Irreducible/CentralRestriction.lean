/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Irreducible

/-!
# Restricting an irreducible representation to a subgroup that generates modulo the centre

Over an algebraically closed field the centre acts on a finite-dimensional irreducible
representation of `G` by scalars, so the representation stays irreducible when restricted along any
homomorphism `H → G` whose image generates `G` together with the centre.

## Main results

* `Representation.isIrreducible_comp_iff_of_forall_exists_mem_center`: the restriction along
  `f : H →* G` is irreducible exactly when the representation is, if every element of `G` is a
  central element times a value of `f`.
-/

public section

namespace Representation

variable {k G H V : Type*} [Field k] [IsAlgClosed k] [Monoid G] [Monoid H] [AddCommGroup V]
  [Module k V] [FiniteDimensional k V]

/-- **Restriction to a subgroup that generates modulo the centre preserves and reflects
irreducibility.** The homomorphism `f` is only required to hit every element of `G` up to a central
factor. -/
theorem isIrreducible_comp_iff_of_forall_exists_mem_center (ρ : Representation k G V) (f : H →* G)
    (hf : ∀ g, ∃ z ∈ Submonoid.center G, ∃ h, g = z * f h) :
    IsIrreducible (ρ.comp f) ↔ ρ.IsIrreducible := by
  refine ⟨fun _ ↦ .of_comp f, fun hρ ↦ ?_⟩
  have := hρ.nontrivial
  refine ⟨fun S ↦ ?_⟩
  let T : Subrepresentation ρ :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule g v hv := by
        obtain ⟨z, hz, h, rfl⟩ := hf g
        obtain ⟨c, hc⟩ := IsIrreducible.exists_forall_apply_eq_smul_of_mem_center (ρ := ρ) hz
        rw [map_mul, mul_apply_eq_comp, hc]
        exact S.toSubmodule.smul_mem c (S.apply_mem_toSubmodule h hv) }
  refine (eq_bot_or_eq_top T).imp (fun h ↦ ?_) fun h ↦ ?_ <;>
    apply Subrepresentation.toSubmodule_injective
  · simpa only [T, Subrepresentation.toSubmodule_bot] using
      congrArg Subrepresentation.toSubmodule h
  · simpa only [T, Subrepresentation.toSubmodule_top] using
      congrArg Subrepresentation.toSubmodule h

end Representation
