/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible

/-!
# Invariants of a normal subgroup in an irreducible representation

The vectors of a representation of a group `G` which are fixed by a normal subgroup `N` form a
subrepresentation. In an irreducible representation it is zero or everything, so as soon as `N`
fixes a nonzero vector it acts trivially, and the representation comes from one of `G ⧸ N`. No
finiteness is assumed, and the field is arbitrary. For `N = G` this is
`Representation.IsIrreducible.eq_trivial_of_invariants_ne_bot`.

This reduces the irreducible representations of `G` to those of a quotient whenever a normal
subgroup is known to have nonzero invariants. In characteristic `p` that is the case for a finite
normal `p`-subgroup (`Representation.IsIrreducible.comp_eq_trivial_of_isPGroup`) and, on smooth
representations, for a compact normal pro-`p` subgroup
(`Representation.IsIrreducible.apply_eq_one_of_isProP`).

## Main results

* `Representation.IsIrreducible.comp_eq_trivial_of_invariants_ne_bot`: a normal subgroup with a
  nonzero invariant vector acts trivially on an irreducible representation.
-/

public section

namespace Representation.IsIrreducible

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- **A normal subgroup with a nonzero invariant vector acts trivially on an irreducible
representation.** The case of the whole group is
`Representation.IsIrreducible.eq_trivial_of_invariants_ne_bot`. -/
theorem comp_eq_trivial_of_invariants_ne_bot {ρ : Representation k G V} (hρ : ρ.IsIrreducible)
    (N : Subgroup G) [N.Normal] (hN : invariants (ρ.comp N.subtype) ≠ ⊥) :
    ρ.comp N.subtype = trivial k N V := by
  let W : Subrepresentation ρ := ⟨invariants (ρ.comp N.subtype), ρ.le_comap_invariants N⟩
  have hW : W = ⊤ := (hρ.eq_bot_or_eq_top W).resolve_left fun h ↦
    hN (congrArg Subrepresentation.toSubmodule h)
  ext g v
  have hv : v ∈ W.toSubmodule := by rw [hW]; exact Submodule.mem_top
  exact hv g

end Representation.IsIrreducible
