/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.Order.Essential
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.PGroupInvariants
import TauCeti.RepresentationTheory.Subrepresentation.GeneratedByInvariants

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
* `Representation.isEssential_of_invariants_le`: a subrepresentation containing the invariants of a
  compact pro-`p` subgroup is essential.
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

/-- **A subrepresentation containing the invariants of a pro-`p` subgroup is essential.** Let `ρ` be
a smooth representation in characteristic `p` and `P` a compact pro-`p` subgroup. A
subrepresentation which contains every vector fixed by `P` meets every nonzero subrepresentation,
since the latter has a nonzero vector fixed by `P`. -/
theorem isEssential_of_invariants_le [CommRing k] [CharP k p] [Module k V]
    {P : Subgroup G} [CompactSpace P] (hP : IsProP p P) {ρ : Representation k G V} [IsSmooth ρ]
    {S : Subrepresentation ρ}
    (hS : invariants (ρ.comp P.subtype) ≤ S.toSubmodule) : IsEssential S := by
  refine isEssential_iff.2 fun T hT ↦ ?_
  by_contra hne
  have : Nontrivial T.toSubmodule := Submodule.nontrivial_iff_ne_bot.2 fun h ↦
    hne (Subrepresentation.toSubmodule_injective h)
  refine invariants_ne_bot_of_isProP hP (T.toRepresentation.comp P.subtype)
    ((Submodule.eq_bot_iff _).2 fun t ht ↦ ?_)
  have htS : (t : V) ∈ S := hS fun x ↦
    (T.coe_toRepresentation_apply x t).symm.trans (congrArg Subtype.val (ht x))
  exact Subtype.ext (Subrepresentation.mem_bot.1 (hT.le ⟨htS, t.property⟩))

/-- **A normal compact pro-`p` subgroup acts trivially on every irreducible smooth representation
in characteristic `p`.** The finite case is
`Representation.IsIrreducible.comp_eq_trivial_of_isPGroup`. -/
theorem IsIrreducible.apply_eq_one_of_isProP [Field k] [CharP k p] [Module k V]
    {ρ : Representation k G V} [IsSmooth ρ] (hρ : ρ.IsIrreducible) (N : Subgroup G) [N.Normal]
    [CompactSpace N] (hN : IsProP p N) {g : G} (hg : g ∈ N) : ρ g = 1 := by
  have := hρ.nontrivial
  have := Submodule.nontrivial_iff_ne_bot.2 (invariants_ne_bot_of_isProP hN (ρ.comp N.subtype))
  exact isGeneratedByInvariants_iff_le_ker.1 (ρ.isGeneratedByInvariants_of_isSimpleOrder N) hg

end Representation
