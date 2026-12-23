/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.PGroupInvariants

/-!
# Smooth representations of pro-`p` groups in characteristic `p`

A finite `p`-group acting linearly on a nonzero vector space over a field of characteristic `p`
fixes a nonzero vector. This file extends the statement to smooth representations of compact
pro-`p` groups: each vector is fixed by an open normal subgroup `N`, and the finite `p`-group
`G ⧸ N` acts on the invariants of `N`.

It follows that a normal compact pro-`p` subgroup acts trivially on every irreducible smooth
representation in characteristic `p`. This is what reduces the irreducible smooth mod `p`
representations of a compact `p`-adic group, such as `GL_n(ℤ_p)` or an Iwahori subgroup, to those
of a finite group.

## Main results

* `Representation.invariants_ne_bot_of_isProP`: a nonzero smooth representation of a compact
  pro-`p` group in characteristic `p` has a nonzero invariant vector.
* `Representation.IsIrreducible.apply_eq_one_of_isProP`: a normal compact pro-`p` subgroup acts
  trivially on an irreducible smooth representation in characteristic `p`.
-/

public section

open TauCeti

namespace Representation

variable {k G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V]
  {p : ℕ} [Fact p.Prime]

/-- **A nonzero smooth representation of a compact pro-`p` group in characteristic `p` has a
nonzero invariant vector.** No finiteness of the module is assumed. -/
theorem invariants_ne_bot_of_isProP [CommRing k] [CharP k p] [Module k V] [CompactSpace G]
    (hG : IsProP p G) [Nontrivial V] (ρ : Representation k G V) [IsSmooth ρ] :
    ρ.invariants ≠ ⊥ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨N, hN⟩ := ρ.exists_openNormalSubgroup_mem_invariants v
  have : Finite (G ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have : Nontrivial (invariants (ρ.comp N.toSubgroup.subtype)) :=
    ⟨⟨⟨v, hN⟩, 0, fun h ↦ hv (congrArg Subtype.val h)⟩⟩
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp <|
    (ρ.quotientToInvariants N.toSubgroup).invariants_ne_bot_of_forall_pow_eq_one p fun g ↦ by
      obtain ⟨n, hn⟩ := isProP_iff.mp hG N g
      exact ⟨n, by rw [← map_pow, hn, map_one]⟩
  exact (Submodule.ne_bot_iff _).mpr ⟨w, fun g ↦ congrArg Subtype.val (hw (g : G ⧸ N.toSubgroup)),
    fun h ↦ hw0 (Subtype.ext h)⟩

/-- **A normal compact pro-`p` subgroup acts trivially on every irreducible smooth representation
in characteristic `p`.** Its invariants are a nonzero subrepresentation. The finite case is
`Representation.IsIrreducible.comp_eq_trivial_of_isPGroup`. -/
theorem IsIrreducible.apply_eq_one_of_isProP [Field k] [CharP k p] [Module k V]
    {ρ : Representation k G V} [IsSmooth ρ] (hρ : ρ.IsIrreducible) (N : Subgroup G) [N.Normal]
    [CompactSpace N] (hN : IsProP p N) {g : G} (hg : g ∈ N) : ρ g = 1 := by
  have := hρ.nontrivial
  let W : Subrepresentation ρ :=
    ⟨invariants (ρ.comp N.subtype), ρ.le_comap_invariants N⟩
  have hW : W = ⊤ := (hρ.eq_bot_or_eq_top W).resolve_left fun h ↦
    invariants_ne_bot_of_isProP hN (ρ.comp N.subtype) (congrArg Subrepresentation.toSubmodule h)
  refine LinearMap.ext fun v ↦ ?_
  have hv : v ∈ W.toSubmodule := by
    rw [hW]
    exact Submodule.mem_top
  exact hv ⟨g, hg⟩

end Representation
