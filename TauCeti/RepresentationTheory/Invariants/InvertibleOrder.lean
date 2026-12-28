/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Invariants
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Defs
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# The invariants of a group of invertible order are a direct summand

Let `G` be a group whose order is invertible in a commutative ring `k`, and let `ρ` be a
representation of `G` on a `k`-module `V`. The kernel of the averaging projection is a complement of
the invariants `V^G`. So `V^G` is projective, flat or finite if `V` is. If `k` is a local ring and
`V` is finite and flat, then `V^G` is free.

The group need not be assumed finite. The order `Nat.card G` of an infinite group is `0`, which is
invertible only in the zero ring, and there the statements are trivial.

## Main results

* `Representation.isComplemented_invariants_of_isUnit`: the invariants have a complement.
* `Representation.projective_invariants_of_isUnit`, `Representation.flat_invariants_of_isUnit`,
  `Representation.finite_invariants_of_isUnit`: the invariants of a representation on a projective,
  flat or finite module are projective, flat or finite.
* `Representation.free_invariants_of_isUnit`: over a local ring the invariants of a representation
  on a finite flat module are free.
-/

public section

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- **The invariants are a direct summand** when the order of the group `G` is a unit of `k`: for
finite `G` they are complemented by the kernel of the averaging projection, and for infinite `G` the
ring `k` is zero. -/
theorem isComplemented_invariants_of_isUnit (hG : IsUnit (Nat.card G : k))
    (ρ : Representation k G V) : IsComplemented ρ.invariants := by
  cases finite_or_infinite G
  · let _ := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at hG
    let _ : Invertible (Fintype.card G : k) := hG.invertible
    exact ⟨_, ρ.isProj_averageMap.isCompl⟩
  · have : Subsingleton k := subsingleton_of_zero_eq_one (by simpa using hG)
    have := Module.subsingleton k V
    exact ⟨⊥, Subsingleton.elim ρ.invariants ⊤ ▸ isCompl_top_bot⟩

/-- The invariants of a representation on a projective module are projective if `|G|` is invertible,
since they are a direct summand. -/
theorem projective_invariants_of_isUnit [Module.Projective k V] (hG : IsUnit (Nat.card G : k))
    (ρ : Representation k G V) : Module.Projective k ρ.invariants :=
  have ⟨_, h⟩ := isComplemented_invariants_of_isUnit hG ρ
  .of_isCompl h

/-- The invariants of a representation on a flat module are flat if `|G|` is invertible, since they
are a direct summand. -/
theorem flat_invariants_of_isUnit [Module.Flat k V] (hG : IsUnit (Nat.card G : k))
    (ρ : Representation k G V) : Module.Flat k ρ.invariants :=
  have ⟨T, h⟩ := isComplemented_invariants_of_isUnit hG ρ
  .of_retract ρ.invariants.subtype (ρ.invariants.projectionOnto T h)
    (Submodule.projectionOnto_comp_subtype h)

/-- The invariants of a representation on a finite module are finite if `|G|` is invertible, since
they are a direct summand. The ring need not be Noetherian. -/
theorem finite_invariants_of_isUnit [Module.Finite k V] (hG : IsUnit (Nat.card G : k))
    (ρ : Representation k G V) : Module.Finite k ρ.invariants :=
  have ⟨_, h⟩ := isComplemented_invariants_of_isUnit hG ρ
  .of_isCompl h

/-- **The invariants are free.** Over a local ring in which `|G|` is invertible, the invariants of
a representation on a finite flat module form a direct summand, hence a free module. -/
theorem free_invariants_of_isUnit [IsLocalRing k] [Module.Finite k V] [Module.Flat k V]
    (hG : IsUnit (Nat.card G : k)) (ρ : Representation k G V) : Module.Free k ρ.invariants :=
  have ⟨_, h⟩ := isComplemented_invariants_of_isUnit hG ρ
  (ρ.invariants.finite_free_of_isCompl h).2

end Representation
