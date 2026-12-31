/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.RepresentationTheory.CentralCharacter
import TauCeti.RepresentationTheory.Irreducible.FiniteIndex
import TauCeti.RepresentationTheory.Smooth.Schur
import TauCeti.Topology.Algebra.Group.Quotient.Compact

/-!
# Irreducible representations of groups that are compact modulo their centre

Let `G` be a topological group with `G ⧸ Z(G)` compact, let `K` be an open subgroup of `G`, and let
`V` be an irreducible representation of `G` over a field `k` on which the centre `Z(G)` acts by
scalars. A nonzero vector fixed by `K` then spans a line stable under `K Z(G)`. This subgroup has
finite index in `G` because `G ⧸ Z(G)` is compact, and it follows that `dim V ≤ [G : K Z(G)]` if
`V^K ≠ 0`. In particular `dim V^K` is bounded by a constant that does not depend on `V`.

The centre acts by scalars whenever the conclusion of Schur's lemma holds, that is, if the only
intertwining endomorphisms of `V` are the scalars
(`Representation.apply_eq_centralCharacterOfBijectiveAlgebraMap_smul`). For a group with a compact
open subgroup this is so for the irreducible admissible representations over any algebraically
closed field (`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible`).
It is also so, without admissibility, if `k` is uncountable and algebraically closed, `K` has
countable index and `V^K ≠ 0`: the translates of a nonzero vector fixed by `K` are indexed by
`G ⧸ K`, so `V` has countable dimension
(`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_lift_rank_lt`). This applies
to the complex representations of the unit groups of division algebras over nonarchimedean local
fields.

## Main results

* `Representation.IsIrreducible.rank_le_index_sup_center`: the bound `dim V ≤ [G : K Z(G)]`, if
  `V^K ≠ 0` and the centre acts by scalars.
* `Representation.IsIrreducible.rank_invariants_le_index_sup_center`: the bound
  `dim V^K ≤ [G : K Z(G)]`, if the centre acts by scalars.
* `Representation.IsIrreducible.finiteDimensional_of_compactSpace_quotient_center`: an irreducible
  smooth representation of `G` on which the centre acts by scalars is finite-dimensional.
* `Representation.IsIrreducible.rank_le_index_sup_center_of_countable`,
  `Representation.IsIrreducible.rank_invariants_le_index_sup_center_of_countable`,
  `Representation.IsIrreducible.finiteDimensional_of_compactSpace_quotient_center_of_countable`: the
  same over an uncountable algebraically closed field, with no hypothesis on the centre, if `K`
  has countable index, respectively if every open subgroup of `G` has countable index.

## References

* J. Bernstein, *Representations of `p`-adic groups* (lecture notes by K. E. Rumelhart, Harvard
  University, 1992), Chapter I, §4.2, Schur's Lemma.
-/

public section

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [CompactSpace (G ⧸ Subgroup.center G)] [AddCommGroup V] [Module k V] {ρ : Representation k G V}

/-- **Irreducible representations of a group that is compact modulo its centre.** Let `G ⧸ Z(G)` be
compact and let `K` be an open subgroup of `G`. If the centre acts by scalars on an irreducible
representation of `G` over a field, and there is a nonzero vector fixed by `K`, then the dimension
of the representation is at most the index of `K Z(G)`. -/
theorem IsIrreducible.rank_le_index_sup_center (hρ : ρ.IsIrreducible)
    (hz : ∀ z ∈ Subgroup.center G, ∃ c : k, ∀ w, ρ z w = c • w) (K : OpenSubgroup G)
    (hK : invariants (ρ.comp (K : Subgroup G).subtype) ≠ ⊥) :
    Module.rank k V ≤ ((K : Subgroup G) ⊔ Subgroup.center G).index := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  -- `G ⧸ K Z(G)` is compact and discrete
  have := Subgroup.compactSpace_quotient_of_le
    (le_sup_right : Subgroup.center G ≤ (K : Subgroup G) ⊔ Subgroup.center G)
  have := QuotientGroup.discreteTopology (Subgroup.isOpen_mono
    (le_sup_left : (K : Subgroup G) ≤ (K : Subgroup G) ⊔ Subgroup.center G) K.isOpen)
  have : Finite (G ⧸ ((K : Subgroup G) ⊔ Subgroup.center G)) := finite_of_compact_of_discrete
  have := Subgroup.finiteIndex_of_finite_quotient (H := (K : Subgroup G) ⊔ Subgroup.center G)
  refine hρ.rank_le_index_of_forall_apply_mem_span _ hv0 fun g hg ↦ ?_
  obtain ⟨x, hx, z, hzG, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  obtain ⟨c, hc⟩ := hz z hzG
  rw [map_mul, mul_apply_eq_comp, hc, map_smul,
    mem_stabilizer.1 (mem_invariants_comp_subtype_iff.1 hv hx)]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

/-- **Uniform admissibility for a group that is compact modulo its centre.** Let `G ⧸ Z(G)` be
compact and let `K` be an open subgroup of `G`. If the centre acts by scalars on an irreducible
representation `V` of `G` over a field, then the dimension of `V^K` is at most the index of
`K Z(G)`. -/
theorem IsIrreducible.rank_invariants_le_index_sup_center (hρ : ρ.IsIrreducible)
    (hz : ∀ z ∈ Subgroup.center G, ∃ c : k, ∀ w, ρ z w = c • w) (K : OpenSubgroup G) :
    Module.rank k (invariants (ρ.comp (K : Subgroup G).subtype)) ≤
      ((K : Subgroup G) ⊔ Subgroup.center G).index := by
  by_cases hK : invariants (ρ.comp (K : Subgroup G).subtype) = ⊥
  · rw [hK, rank_bot]
    exact zero_le
  · exact (Submodule.rank_le _).trans (hρ.rank_le_index_sup_center hz K hK)

/-- **Irreducible smooth representations of a group that is compact modulo its centre are
finite-dimensional**, over any field, if the centre acts by scalars. -/
theorem IsIrreducible.finiteDimensional_of_compactSpace_quotient_center [IsSmooth ρ]
    (hρ : ρ.IsIrreducible) (hz : ∀ z ∈ Subgroup.center G, ∃ c : k, ∀ w, ρ z w = c • w) :
    FiniteDimensional k V := by
  have := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine Module.rank_lt_aleph0_iff.1 <| (hρ.rank_le_index_sup_center hz
    ⟨ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩ ?_).trans_lt Cardinal.natCast_lt_aleph0
  exact (Submodule.ne_bot_iff _).2 ⟨v, mem_invariants_comp_subtype_iff.2 le_rfl, hv⟩

section Countable

variable [IsAlgClosed k] [Uncountable k]

/-- **Irreducible representations of a group that is compact modulo its centre, over a large
field.** Let `G ⧸ Z(G)` be compact, let `K` be an open subgroup of `G` of countable index, and let
`k` be an uncountable algebraically closed field. If an irreducible representation of `G` over `k`
has a nonzero vector fixed by `K`, then its dimension is at most the index of `K Z(G)`. -/
theorem IsIrreducible.rank_le_index_sup_center_of_countable (hρ : ρ.IsIrreducible)
    (K : OpenSubgroup G) [Countable (G ⧸ (K : Subgroup G))]
    (hK : invariants (ρ.comp (K : Subgroup G).subtype) ≠ ⊥) :
    Module.rank k V ≤ ((K : Subgroup G) ⊔ Subgroup.center G).index := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  -- `V` has countable dimension, so Schur's lemma holds and the centre acts by scalars
  have hrank := hρ.lift_rank_le_mk_quotient_of_forall_apply_mem_span (K : Subgroup G) hv0
    fun g hg ↦ (mem_stabilizer.1 (mem_invariants_comp_subtype_iff.1 hv hg)).symm ▸
      Submodule.mem_span_singleton_self v
  have hschur := IsIrreducible.algebraMap_intertwiningMap_bijective_of_lift_rank_lt (ρ := ρ) <|
    (Cardinal.lift_le_aleph0.2 (Cardinal.lift_le_aleph0.1
      (hrank.trans (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0)))).trans_lt
      (Cardinal.aleph0_lt_lift.2 (Cardinal.aleph0_lt_mk_iff.2 inferInstance))
  exact hρ.rank_le_index_sup_center
    (fun z hz ↦ ⟨_, apply_eq_centralCharacterOfBijectiveAlgebraMap_smul hschur ⟨z, hz⟩⟩) K hK

/-- **Uniform admissibility for a group that is compact modulo its centre, over a large field.** Let
`G ⧸ Z(G)` be compact, let `K` be an open subgroup of `G` of countable index, and let `k` be an
uncountable algebraically closed field. For every irreducible representation `V` of `G` over `k`,
the dimension of `V^K` is at most the index of `K Z(G)`. -/
theorem IsIrreducible.rank_invariants_le_index_sup_center_of_countable (hρ : ρ.IsIrreducible)
    (K : OpenSubgroup G) [Countable (G ⧸ (K : Subgroup G))] :
    Module.rank k (invariants (ρ.comp (K : Subgroup G).subtype)) ≤
      ((K : Subgroup G) ⊔ Subgroup.center G).index := by
  by_cases hK : invariants (ρ.comp (K : Subgroup G).subtype) = ⊥
  · rw [hK, rank_bot]
    exact zero_le
  · exact (Submodule.rank_le _).trans (hρ.rank_le_index_sup_center_of_countable K hK)

/-- **Irreducible smooth representations of a group that is compact modulo its centre are
finite-dimensional**, over an uncountable algebraically closed field, if every open subgroup has
countable index. -/
theorem IsIrreducible.finiteDimensional_of_compactSpace_quotient_center_of_countable [IsSmooth ρ]
    (hρ : ρ.IsIrreducible) (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U)) :
    FiniteDimensional k V :=
  hρ.finiteDimensional_of_compactSpace_quotient_center fun z hz ↦
    ⟨_, apply_eq_centralCharacterOfBijectiveAlgebraMap_smul
      (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth hG) ⟨z, hz⟩⟩

end Countable

end Representation
