/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.TorsionAdmissible
import TauCeti.RepresentationTheory.PGroupInvariants.FiniteLength
import TauCeti.RepresentationTheory.Invariants

/-!
# Testing torsion admissibility on one pro-`p` subgroup

Let `ρ` be a representation of a topological group `G` on a module `V` over a commutative ring `A`,
and let `P` be a compact open pro-`p` subgroup of `G`. Torsion admissibility asks that `V^U[p^j]`
have finite length for every compact open subgroup `U` and every `j`. This file shows that the
single module `V^P[p]` decides it. No condition on `A` is needed, and `ρ` is neither assumed to be
smooth nor to be `p`-power torsion.

It is enough to treat the open normal subgroups `N` of `P`. The finite `p`-group `P ⧸ N` acts on
`V^N[p]` with invariants `V^P[p]`, so `V^N[p]` has finite length by
`Representation.isFiniteLength_of_isPGroup`. Multiplication by `p` on `V^N` has kernel `V^N[p]`, so
the kernels `V^N[p^j]` of its iterates have finite length too.

Over a field of characteristic `p` this is the theorem of Paškūnas that a smooth representation is
admissible as soon as the invariants of one open pro-`p` subgroup are finite-dimensional. His proof
embeds the representation in a finite sum of copies of an injective envelope instead.

## Main results

* `OpenSubgroup.isTorsionAdmissible_iff_isFiniteLength_invariants_inf_torsionBy`: a representation
  is torsion-admissible with respect to `p` if and only if `V^P[p]` has finite length.

## References

* V. Paškūnas, *Coefficient systems and supersingular representations of GL₂(F)*, Mém. Soc. Math.
  Fr. 99 (2004), Theorem 6.3.2.
-/

public section

open TauCeti

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] {p : ℕ} [Fact p.Prime]

/-- For an open normal subgroup `N` of a compact pro-`p` group `G`, the vectors fixed by `N` and
killed by `p` have finite length as soon as those fixed by `G` and killed by `p` do. -/
private theorem isFiniteLength_invariants_inf_torsionBy_of_isProP [CompactSpace G]
    (hG : IsProP p G) (ρ : Representation A G V)
    (h : IsFiniteLength A ↥(ρ.invariants ⊓ Submodule.torsionBy A V (p : A)))
    (N : OpenNormalSubgroup G) :
    IsFiniteLength A ↥(invariants (ρ.comp N.toSubgroup.subtype) ⊓
      Submodule.torsionBy A V (p : A)) := by
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  -- The quotient `G ⧸ N` acts on the vectors of `V[p]` fixed by `N`, with invariants `V^G[p]`.
  let W := Submodule.torsionBy A V (p : A)
  have hW (g : G) : W ≤ W.comap (ρ g) := fun v hv ↦ by
    rw [Submodule.mem_comap, Submodule.mem_torsionBy_iff, ← map_smul,
      (Submodule.mem_torsionBy_iff _ _).1 hv, map_zero]
  let σ := ρ.subrepresentation W hW
  have hinv : IsFiniteLength A (σ.quotientToInvariants N.toSubgroup).invariants :=
    ((σ.quotientToInvariantsInvariantsEquiv N.toSubgroup).trans
      (ρ.subrepresentationInvariantsEquiv hW)).symm.isFiniteLength h
  have hfin := isFiniteLength_of_isPGroup (isProP_iff.1 hG N) (σ.quotientToInvariants N.toSubgroup)
    (fun v ↦ by
      rw [← Nat.cast_smul_eq_nsmul A]
      exact Subtype.ext (Subtype.ext ((Submodule.mem_torsionBy_iff _ _).1 v.val.property))) hinv
  rw [ρ.subrepresentation_comp hW] at hfin
  exact (subrepresentationInvariantsEquiv (ρ.comp N.toSubgroup.subtype) _).isFiniteLength hfin

/-- **Torsion admissibility can be tested on one pro-`p` subgroup.** Let `P` be a compact open
pro-`p` subgroup of a topological group `G`, and `ρ` any representation of `G` on a module `V` over
any commutative ring. Then `ρ` is torsion-admissible with respect to `p` if and only if the vectors
fixed by `P` and killed by `p` form a module of finite length: neither smaller subgroups nor higher
powers of `p` need to be considered. -/
theorem _root_.OpenSubgroup.isTorsionAdmissible_iff_isFiniteLength_invariants_inf_torsionBy
    {ρ : Representation A G V} (P : OpenSubgroup G) [CompactSpace (P : Subgroup G)]
    (hP : IsProP p (P : Subgroup G)) :
    IsTorsionAdmissible (p : A) ρ ↔ IsFiniteLength A
      ↥(invariants (ρ.comp (P : Subgroup G).subtype) ⊓ Submodule.torsionBy A V (p : A)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.isFiniteLength P (isCompact_iff_compactSpace.2 ‹_›) 1
    rwa [pow_one] at h1
  have := (P : Subgroup G).toSubmonoid.separatelyContinuousMul
  exact P.isTorsionAdmissible_comp_iff.1 <| .of_forall_openNormalSubgroup fun N ↦
    isFiniteLength_invariants_inf_torsionBy_of_isProP hP _ h N

end Representation
