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

/-!
# Irreducible representations and commutative subgroups of finite index

Over an algebraically closed field, a finite-dimensional irreducible representation of a group `G`
with a commutative subgroup `A` of finite index has dimension at most the index `[G : A]`. The bound
is stated for `Module.finrank`, which is `0` for an infinite-dimensional representation, so finite
dimension is not a hypothesis.

More generally, over any field, an irreducible representation has dimension at most `[G : H]` as
soon as a subgroup `H` of finite index preserves a line `k v`. Writing an element of `G` as
`g = r h` with `r` a chosen representative of the coset `g H` and `h ∈ H`, the vector `g v` is a
multiple of `r v`, so the vectors `r v`, one for each coset, span the representation. For the
commutative subgroup `A` the vector `v` is a common eigenvector
(`TauCeti.exists_unitHom_jointEigenvector_of_pairwise_commute_of_isAlgClosed`).

## Main results

* `Representation.IsIrreducible.rank_le_index_of_forall_apply_mem_span`: an irreducible
  representation in which a subgroup `H` of finite index preserves a line has dimension at most the
  index of `H`.
* `Representation.IsIrreducible.finrank_le_index`: an irreducible representation over an
  algebraically closed field has `Module.finrank` at most the index of any commutative subgroup of
  finite index.

## References

* J.-P. Serre, *Linear representations of finite groups*, Graduate Texts in Mathematics 42,
  Springer (1977), §3.1, Corollary of Theorem 9.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- **A line stable under a subgroup of finite index bounds an irreducible representation.** If a
subgroup `H` of finite index maps a nonzero vector `v` of an irreducible representation of `G` to
multiples of `v`, then the representation has dimension at most `[G : H]`: the translates of `v` by
representatives of the cosets of `H` span it. The field is arbitrary, and the representation is not
assumed finite-dimensional. -/
theorem IsIrreducible.rank_le_index_of_forall_apply_mem_span {ρ : Representation k G V}
    (hρ : ρ.IsIrreducible) (H : Subgroup G) [H.FiniteIndex] {v : V} (hv : v ≠ 0)
    (h : ∀ g ∈ H, ρ g v ∈ Submodule.span k {v}) : Module.rank k V ≤ H.index := by
  have htop : Submodule.span k (Set.range fun q : G ⧸ H ↦ ρ q.out v) = ⊤ := by
    rw [← top_le_iff, ← IsIrreducible.span_range_apply_eq_top (ρ := ρ) hv, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    -- `g` is a representative of its coset times an element of `H`, which scales `v`
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul H g
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h _ (inv_mem a.property))
    have hg : c • ρ (g : G ⧸ H).out v = ρ g v := by
      rw [← map_smul, hc, ← mul_apply_eq_comp, ← map_mul, ha, mul_inv_cancel_right]
    exact Set.mem_of_eq_of_mem hg.symm <|
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(g : G ⧸ H), rfl⟩)
  have := H.fintypeQuotientOfFiniteIndex
  have : FiniteDimensional k V :=
    Module.finite_def.2 (htop ▸ Submodule.fg_span (Set.finite_range _))
  rw [← finrank_eq_rank, ← finrank_top k V, ← htop, H.index_eq_card, Nat.card_eq_fintype_card]
  exact_mod_cast finrank_range_le_card _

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
