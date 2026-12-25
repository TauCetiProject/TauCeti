/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code, Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Finiteness
public import TauCeti.RepresentationTheory.Homological.GroupHomology.InfiniteCyclic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Hall

import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Transfer to cyclic subgroups

The index of a cyclic subgroup kills positive even integral homology, so for finite
groups its order is coprime to every integer coprime to that index. For a normal Hall
subgroup with cyclic quotient, a cyclic complement gives annihilation by the subgroup
order, as required by `TauCeti.groupHomology.coresCoinvariantsEquiv`.

See Löh, *Group Cohomology*, Corollary 1.6.13 and Theorem 1.7.15.
-/

public section

open CategoryTheory _root_.groupHomology

variable {G : Type} [Group G]

namespace Subgroup

open TauCeti.groupHomology

/-- **The index of a cyclic subgroup kills even-degree integral homology**: for a cyclic subgroup
`P` of `G`, `[G : P] • x = 0` for every `x ∈ Hᵢ(G, ℤ)` with `i` positive and even. The transfer
of `x` lands in `Hᵢ(P, ℤ)`, which vanishes. For a subgroup of infinite index the statement is
trivial, as `Subgroup.index` is then `0`. -/
theorem index_nsmul_eq_zero_of_isCyclic (P : Subgroup G) [IsCyclic P] {n : ℕ}
    (hn : Even (n + 1)) (x : groupHomology (Rep.trivial ℤ G ℤ) (n + 1)) :
    P.index • x = 0 := by
  by_cases h : P.index = 0
  · rw [h, zero_nsmul]
  have : P.FiniteIndex := ⟨h⟩
  have : Subsingleton (groupHomology (Rep.res P.subtype (Rep.trivial ℤ G ℤ)) (n + 1)) :=
    subsingleton_groupHomology_trivial_int_of_isCyclic_of_even (G := P) (n + 1) hn
  exact index_nsmul_eq_zero_of_transfer_eq_zero (Subsingleton.elim _ _)

variable {n : ℕ} [NeZero n]

/-- Positive even integral homology has order coprime to every number coprime
to the index of a cyclic subgroup. -/
theorem coprime_natCard_groupHomology_of_isCyclic [Finite G] (C : Subgroup G) [IsCyclic C]
    {m : ℕ} (hc : Nat.Coprime C.index m) (hn : Even n) :
    Nat.Coprime (Nat.card (groupHomology (Rep.trivial ℤ G ℤ) n)) m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact (hc.pow_left _).coprime_dvd_left
    (card_dvd_exponent_nsmul_rank' _ (C.index_nsmul_eq_zero_of_isCyclic hn))

/-- The order of a normal Hall subgroup with cyclic quotient kills positive even
integral homology of the ambient group. -/
theorem natCard_nsmul_groupHomology_eq_zero_of_isCyclic_quotient (H : Subgroup G)
    [H.Normal] [IsCyclic (G ⧸ H)] (hc : Nat.Coprime (Nat.card H) H.index) (hn : Even n)
    (x : groupHomology (Rep.trivial ℤ G ℤ) n) : Nat.card H • x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨K, hK⟩ := exists_right_complement'_of_coprime hc
  have : IsCyclic K := isCyclic_of_surjective _ hK.symm.QuotientMulEquiv.surjective
  rw [← hK.index_eq_card]
  exact K.index_nsmul_eq_zero_of_isCyclic hn x

end Subgroup
