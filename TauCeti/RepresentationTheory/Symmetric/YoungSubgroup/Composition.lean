/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Parabolic

/-!
# Sorting the blocks of a Young subgroup

The consecutive blocks of a composition need not have decreasing sizes. Nevertheless,
their stabilizer is conjugate to the Young subgroup of the partition obtained by forgetting
their order. The conjugator can be chosen increasing within every source block, so it is
a minimal parabolic coset representative. Repeated block sizes and the empty composition
are allowed.

This supplies the group-theoretic transport from reordered row blocks to partition labels
in integral Hecke symmetrizer calculations. Two adjacent strands share a block of a composition
exactly when the second one is not a partial sum of the block sizes
(`Composition.mem_levelParabolicSet_index_iff`).

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace Composition

open TauCeti

variable {n : ℕ}

/-- Two adjacent positions lie in the same block of a composition exactly when the second one
does not start a block. -/
theorem mem_levelParabolicSet_index_iff (c : Composition n) (i : Fin (n - 1)) :
    i ∈ levelParabolicSet c.index ↔ ∀ k, c.sizeUpTo k ≠ i + 1 := by
  rw [← levelParabolicSet_comp Fin.val_injective]
  exact mem_levelParabolicSet_iff_forall_ne (fun x k ↦ c.index_lt_iff x k) i

/-- Sorting the blocks of a composition gives a Young subgroup conjugate by a permutation
which is minimal for the source parabolic. The target partition is specified by its parts,
so callers can use an already named partition rather than a new sorted composition. -/
theorem exists_isMinimalCosetRep_conj_youngSubgroup (c : Composition n) (μ : n.Partition)
    (hparts : (c.blocks : Multiset ℕ) = μ.parts) :
    ∃ d : Equiv.Perm (Fin n),
      (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet c.index) d ∧
      ∀ w, d * w * d⁻¹ ∈ youngSubgroup μ ↔ w ∈ fiberSubgroup c.index := by
  classical
  have hp : c.blocks.Perm (μ.parts.sort (· ≥ ·)) :=
    Multiset.coe_eq_coe.mp (hparts.trans (Multiset.sort_eq _ _).symm)
  let e : Fin c.length ≃ Fin (μ.parts.sort (· ≥ ·)).length :=
    Equiv.ofBijective hp.idxBij ⟨hp.idxBij_injective, hp.idxBij_surjective⟩
  have he (i : Fin c.length) : c.blocksFun i = (μ.parts.sort (· ≥ ·)).get (e i) := by
    exact (hp.getElem_idxBij_eq_getElem i).symm
  let d : Equiv.Perm (Fin n) := c.blocksFinEquiv.symm |>.trans
    ((Equiv.sigmaCongr e fun i ↦ finCongr (he i)).trans (youngBlocksEquiv μ))
  have hd (i : Fin c.length) (j : Fin (c.blocksFun i)) :
      d (c.embedding i j) = youngBlocksEquiv μ ⟨e i, Fin.cast (he i) j⟩ := by
    have h := c.blocksFinEquiv.symm_apply_apply ⟨i, j⟩
    simp only [Composition.blocksFinEquiv_apply] at h
    simp only [d, Equiv.trans_apply, h]
    -- Equiv.sigmaCongr unfolds through sigmaCongrRight and sigmaCongrLeft to send
    -- ⟨i, j⟩ to ⟨e i, finCongr (he i) j⟩; finCongr applies Fin.cast definitionally.
    rfl
  have hindex (a : Fin n) : youngBlock μ (d a) = e (c.index a) := by
    conv_lhs => rw [← c.embedding_comp_inv a, hd]
    simp only [youngBlock_youngBlocksEquiv]
  have hconj := fiberSubgroup_map_conj (f := c.index) (g := youngBlock μ) d (fun a b ↦ by
    rw [hindex, hindex, e.injective.eq_iff])
  refine ⟨d, ?_, ?_⟩
  · rw [isMinimalCosetRep_levelParabolicSet_iff c.index_mono]
    intro a b hab hindexab
    have ha := c.embedding_comp_inv a
    have hb := c.embedding_comp_inv b
    have hpos : (c.invEmbedding a : ℕ) < c.invEmbedding b := by
      simp only [Composition.coe_invEmbedding, hindexab]
      exact Nat.sub_lt_sub_right (hindexab ▸ c.sizeUpTo_index_le a) (Fin.lt_def.mp hab)
    rw [← ha, ← hb, hd, hd, youngBlocksEquiv_lt_youngBlocksEquiv_iff]
    exact Or.inr ⟨congrArg e hindexab, hpos⟩
  · intro w
    rw [youngSubgroup_eq_fiberSubgroup, ← hconj, Subgroup.mem_map_equiv]
    simp

end Composition
