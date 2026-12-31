/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.RepresentationTheory.CentralCharacter
import TauCeti.RepresentationTheory.Irreducible.FiniteIndex
import TauCeti.Topology.Algebra.Group.Quotient.Compact

/-!
# Irreducible representations of groups that are compact modulo their centre

Let `G` be a topological group with `G ⧸ Z(G)` compact, let `K` be an open subgroup of `G` of
countable index, and let `V` be an irreducible representation of `G` over an uncountable
algebraically closed field `k`. If a nonzero vector `v` of `V` is fixed by `K`, the translates of
`v` are indexed by `G ⧸ K`, so `V` has countable dimension. By Schur's lemma
(`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_lift_rank_lt`) the centre
acts by scalars, so `v` spans a line stable under `K Z(G)`. This subgroup has finite index in `G`
because `G ⧸ Z(G)` is compact, and it follows that `dim V ≤ [G : K Z(G)]`. In particular `dim V^K`
is bounded by a constant that does not depend on `V`, and no admissibility is assumed.

This applies to the complex representations of the unit groups of division algebras over
nonarchimedean local fields.

## Main results

* `Representation.IsIrreducible.rank_le_index_sup_center`: the bound `dim V ≤ [G : K Z(G)]`, if
  `V^K ≠ 0`.
* `Representation.IsIrreducible.rank_invariants_le_index_sup_center`: the bound
  `dim V^K ≤ [G : K Z(G)]`.
* `Representation.IsIrreducible.finiteDimensional_of_compactSpace_quotient_center`: if every open
  subgroup of `G` has countable index, the irreducible smooth representations of `G` over `k` are
  finite-dimensional.

## References

* J. Bernstein, *Representations of `p`-adic groups* (lecture notes by K. E. Rumelhart, Harvard
  University, 1992), Chapter I, §4.2, Schur's Lemma.
-/

public section

namespace Representation

variable {k G V : Type*} [Field k] [IsAlgClosed k] [Uncountable k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [CompactSpace (G ⧸ Subgroup.center G)] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- **Irreducible representations of a group that is compact modulo its centre.** Let `G ⧸ Z(G)` be
compact, let `K` be an open subgroup of `G` of countable index, and let `k` be an uncountable
algebraically closed field. If an irreducible representation of `G` over `k` has a nonzero vector
fixed by `K`, then its dimension is at most the index of `K Z(G)`. -/
theorem IsIrreducible.rank_le_index_sup_center (hρ : ρ.IsIrreducible) (K : OpenSubgroup G)
    [Countable (G ⧸ (K : Subgroup G))]
    (hK : invariants (ρ.comp (K : Subgroup G).subtype) ≠ ⊥) :
    Module.rank k V ≤ ((K : Subgroup G) ⊔ Subgroup.center G).index := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hKv {x : G} (hx : x ∈ (K : Subgroup G)) : ρ x v = v :=
    mem_stabilizer.1 (mem_invariants_comp_subtype_iff.1 hv hx)
  -- `V` has countable dimension, so the centre acts by scalars
  have hrank : Module.rank k V ≤ Cardinal.aleph0 := Cardinal.lift_le_aleph0.1 <|
    (hρ.lift_rank_le_mk_quotient_of_forall_apply_mem_span (K : Subgroup G) hv0 fun g hg ↦
      (hKv hg).symm ▸ Submodule.mem_span_singleton_self v).trans
        (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0)
  have hschur := IsIrreducible.algebraMap_intertwiningMap_bijective_of_lift_rank_lt (ρ := ρ) <|
    (Cardinal.lift_le_aleph0.2 hrank).trans_lt
      (Cardinal.aleph0_lt_lift.2 (Cardinal.aleph0_lt_mk_iff.2 inferInstance))
  -- `G ⧸ K Z(G)` is compact and discrete
  have := Subgroup.compactSpace_quotient_of_le
    (le_sup_right : Subgroup.center G ≤ (K : Subgroup G) ⊔ Subgroup.center G)
  have := QuotientGroup.discreteTopology (Subgroup.isOpen_mono
    (le_sup_left : (K : Subgroup G) ≤ (K : Subgroup G) ⊔ Subgroup.center G) K.isOpen)
  have : Finite (G ⧸ ((K : Subgroup G) ⊔ Subgroup.center G)) := finite_of_compact_of_discrete
  have := Subgroup.finiteIndex_of_finite_quotient (H := (K : Subgroup G) ⊔ Subgroup.center G)
  refine hρ.rank_le_index_of_forall_apply_mem_span _ hv0 fun g hg ↦ ?_
  obtain ⟨x, hx, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  rw [map_mul, mul_apply_eq_comp,
    apply_eq_centralCharacterOfBijectiveAlgebraMap_smul hschur ⟨z, hz⟩, Units.smul_def, map_smul,
    hKv hx]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

/-- **Uniform admissibility for a group that is compact modulo its centre.** Let `G ⧸ Z(G)` be
compact, let `K` be an open subgroup of `G` of countable index, and let `k` be an uncountable
algebraically closed field. For every irreducible representation `V` of `G` over `k`, the dimension
of `V^K` is at most the index of `K Z(G)`. -/
theorem IsIrreducible.rank_invariants_le_index_sup_center (hρ : ρ.IsIrreducible)
    (K : OpenSubgroup G) [Countable (G ⧸ (K : Subgroup G))] :
    Module.rank k (invariants (ρ.comp (K : Subgroup G).subtype)) ≤
      ((K : Subgroup G) ⊔ Subgroup.center G).index := by
  by_cases hK : invariants (ρ.comp (K : Subgroup G).subtype) = ⊥
  · rw [hK, rank_bot]
    exact zero_le
  · exact (Submodule.rank_le _).trans (hρ.rank_le_index_sup_center K hK)

/-- **Irreducible smooth representations of a group that is compact modulo its centre are
finite-dimensional**, over an uncountable algebraically closed field, if every open subgroup has
countable index. -/
theorem IsIrreducible.finiteDimensional_of_compactSpace_quotient_center [IsSmooth ρ]
    (hρ : ρ.IsIrreducible) (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U)) :
    FiniteDimensional k V := by
  have := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let K : OpenSubgroup G := ⟨ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩
  have : Countable (G ⧸ (K : Subgroup G)) := hG _ K.isOpen
  refine Module.rank_lt_aleph0_iff.1 <|
    (hρ.rank_le_index_sup_center K ?_).trans_lt Cardinal.natCast_lt_aleph0
  exact (Submodule.ne_bot_iff _).2 ⟨v, mem_invariants_comp_subtype_iff.2 le_rfl, hv⟩

end Representation
