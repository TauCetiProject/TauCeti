/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.ProportionalOperators

/-!
# Restriction to a subgroup that generates the group with its center

Let `f : G →* H` be a homomorphism of groups whose range, together with the center of `H`, generates
`H`. Over an algebraically closed field, Schur's lemma says that the center of `H` acts by scalars
on a finite-dimensional irreducible representation. So the operators of `H` are scalar multiples of
those of `G`, and such a representation stays irreducible on `G`. For example `f` is the inclusion
of the special linear group into the general linear group.

## Main results

* `Representation.isIrreducible_comp_iff_of_range_sup_center_eq_top`: restriction to a subgroup that
  generates the group with its center preserves and reflects irreducibility.
-/

public section

namespace Representation

variable {k G H V : Type*} [Field k] [AddCommGroup V] [Module k V]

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

end Representation
