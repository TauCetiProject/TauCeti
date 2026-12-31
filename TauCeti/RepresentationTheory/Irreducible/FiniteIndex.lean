/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
public import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Induction.Imprimitivity

/-!
# Irreducible representations and commutative subgroups of finite index

Over an algebraically closed field, a finite-dimensional irreducible representation of a group `G`
with a commutative subgroup `A` of finite index has dimension at most the index `[G : A]`. The bound
is stated for `Module.finrank`, which is `0` for an infinite-dimensional representation, so finite
dimension is not a hypothesis.

More generally, over any field, an irreducible representation has dimension at most the cardinality
of `G ⧸ H` as soon as the subgroup `H`, of any index, preserves a line `k v`: the translates of the
line span the representation, and they depend only on the coset
(`Subrepresentation.lift_rank_le_mk_quotient_mul_rank_of_iSup_map_eq_top`). For the commutative
subgroup `A` the vector `v` is a common eigenvector
(`TauCeti.exists_unitHom_jointEigenvector_of_pairwise_commute_of_isAlgClosed`).

## Main results

* `Representation.IsIrreducible.lift_rank_le_mk_quotient_of_forall_apply_mem_span`: an irreducible
  representation in which a subgroup `H` preserves a line has dimension at most the cardinality of
  `G ⧸ H`.
* `Representation.IsIrreducible.rank_le_aleph0_of_forall_apply_mem_span`: if `H` has countable
  index, the dimension is countable.
* `Representation.IsIrreducible.rank_le_index_of_forall_apply_mem_span`: if `H` has finite index,
  the dimension is at most the index of `H`.
* `Representation.IsIrreducible.finrank_le_index`: an irreducible representation over an
  algebraically closed field has `Module.finrank` at most the index of any commutative subgroup of
  finite index.

## References

* J.-P. Serre, *Linear representations of finite groups*, Graduate Texts in Mathematics 42,
  Springer (1977), §3.1, Corollary of Theorem 9.
-/

public section

open Module

universe u w

namespace Representation

variable {k : Type*} {G : Type u} {V : Type w} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- **A line stable under a subgroup bounds an irreducible representation.** If a subgroup `H` maps
a nonzero vector `v` of an irreducible representation of `G` to multiples of `v`, then the
representation has dimension at most the cardinality of `G ⧸ H`. The field and the index of `H` are
arbitrary. -/
theorem IsIrreducible.lift_rank_le_mk_quotient_of_forall_apply_mem_span
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible) (H : Subgroup G) {v : V} (hv : v ≠ 0)
    (h : ∀ g ∈ H, ρ g v ∈ Submodule.span k {v}) :
    Cardinal.lift.{u} (Module.rank k V) ≤ Cardinal.lift.{w} (Cardinal.mk (G ⧸ H)) := by
  let W : Subrepresentation (ρ.comp H.subtype) := .spanSingleton v fun g ↦
    (Submodule.mem_span_singleton.1 (h g g.property)).imp fun _ hc ↦ hc.symm
  have hW : W.toSubmodule = Submodule.span k {v} := Subrepresentation.toSubmodule_spanSingleton v _
  have hrank : Module.rank k W.toSubmodule = 1 := by
    rw [hW, ← finrank_eq_rank, finrank_span_singleton hv, Nat.cast_one]
  have := W.lift_rank_le_mk_quotient_mul_rank_of_iSup_map_eq_top <|
    hρ.iSup_map_eq_top (hW ▸ mt Submodule.span_singleton_eq_bot.1 hv)
  simpa [hrank] using this

/-- If a subgroup `H` of countable index maps a nonzero vector `v` of an irreducible representation
of `G` to multiples of `v`, then the representation has countable dimension. -/
theorem IsIrreducible.rank_le_aleph0_of_forall_apply_mem_span {ρ : Representation k G V}
    (hρ : ρ.IsIrreducible) (H : Subgroup G) [Countable (G ⧸ H)] {v : V} (hv : v ≠ 0)
    (h : ∀ g ∈ H, ρ g v ∈ Submodule.span k {v}) : Module.rank k V ≤ Cardinal.aleph0 :=
  Cardinal.lift_le_aleph0.1 <| (hρ.lift_rank_le_mk_quotient_of_forall_apply_mem_span H hv h).trans
    (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0)

/-- **A line stable under a subgroup of finite index bounds an irreducible representation.** If a
subgroup `H` of finite index maps a nonzero vector `v` of an irreducible representation of `G` to
multiples of `v`, then the representation has dimension at most `[G : H]`. The field is arbitrary,
and the representation is not assumed finite-dimensional. -/
theorem IsIrreducible.rank_le_index_of_forall_apply_mem_span {ρ : Representation k G V}
    (hρ : ρ.IsIrreducible) (H : Subgroup G) [H.FiniteIndex] {v : V} (hv : v ≠ 0)
    (h : ∀ g ∈ H, ρ g v ∈ Submodule.span k {v}) : Module.rank k V ≤ H.index := by
  have := hρ.lift_rank_le_mk_quotient_of_forall_apply_mem_span H hv h
  rwa [← Nat.cast_card, ← H.index_eq_card, Cardinal.lift_natCast,
    Cardinal.lift_le_natCast_iff] at this

/-- **Irreducible representations are no bigger than the index of a commutative subgroup.** Over
an algebraically closed field, a finite-dimensional irreducible representation of `G` has dimension
at most `[G : A]` for every commutative subgroup `A` of finite index: the translates of a common
eigenvector of `A` by representatives of the cosets of `A` span it. For an infinite-dimensional
representation `finrank k V` is `0`. -/
theorem IsIrreducible.finrank_le_index [IsAlgClosed k]
    {ρ : Representation k G V} (h : ρ.IsIrreducible) (A : Subgroup G) [IsMulCommutative A]
    [A.FiniteIndex] : finrank k V ≤ A.index := by
  by_cases hV : FiniteDimensional k V; swap
  · exact (finrank_of_not_finite hV).trans_le (Nat.zero_le _)
  have := h.nontrivial
  obtain ⟨χ, v, hv0, hv⟩ :=
    TauCeti.exists_unitHom_jointEigenvector_of_pairwise_commute_of_isAlgClosed
      (ρ.comp A.subtype) fun a b _ ↦ Commute.map (IsMulCommutative.is_comm.comm a b) _
  refine finrank_le_of_rank_le (h.rank_le_index_of_forall_apply_mem_span A hv0 fun a ha ↦ ?_)
  exact Submodule.mem_span_singleton.2 ⟨χ ⟨a, ha⟩, (hv ⟨a, ha⟩).symm⟩

end Representation
