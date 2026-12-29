/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Scale
public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.Combinatorics.Enumerative.PerfectMatching.Pairing
import TauCeti.Data.List.GetD
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Induction.DoubleCosetPairing
import TauCeti.RepresentationTheory.OfMulAction
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.Symmetric.MatchingGelfandPair
import TauCeti.RepresentationTheory.Symmetric.Stable.SetPartition
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Littlewood

/-!
# The permutation representation on perfect matchings

Let `D` be a perfect matching of `2 n` points and let `K` be its centralizer in the symmetric group
`S_{2 n}`, the hyperoctahedral group. This file proves that, over `ℚ` and over `ℂ`, the
representation of `S_{2 n}` induced from the trivial representation of `K`, which is the permutation
representation on the perfect matchings of `2 n` points, is the direct sum of the Specht modules
`S^{2λ}` over the partitions `λ` of `n`, each occurring once. Here `2λ` is obtained from `λ` by
doubling every part. Equivalently, over `ℚ` and over `ℂ`, the `K`-invariants of the Specht module
`S^μ` have dimension `1` if all parts of `μ` are even, and are zero otherwise. Over an arbitrary
field of characteristic zero, both statements are proved for representations that are assumed to
have the characters `χ^{2λ}` and `χ^μ` of these Specht modules.

## The proof

The perfect matchings of `2 n` points are the partitions of these points into pairs. The Frobenius
characteristic of the permutation character on these partitions is the plethysm `h_n[h_2]`
(`TauCeti.of_stableFrobeniusCharacteristic_partCardSubMulAction`), and by Littlewood's identity
this is the sum of the Schur functions `s_μ` over the partitions `μ` of `2 n` with even parts
(`TauCeti.SymmetricFunction.plethysm_stableHsymm_two_of_stableHsymm`). As `s_μ` is the
characteristic of `χ^μ`, the permutation character is `∑_λ χ^{2λ}`. The dimensions of the
`K`-invariants follow by Frobenius reciprocity and the orthogonality of the characters `χ^μ`.

## Main results

* `Equiv.Perm.natCard_perfectMatching_congr_eq_self_eq_sum_spechtChar`: the number of perfect
  matchings fixed by `σ` is `∑_λ χ^{2λ}(σ)`.
* `TauCeti.PerfectMatching.finrank_invariants_spechtModule` and
  `TauCeti.PerfectMatching.finrank_invariants_spechtModuleℂ`: the dimensions of the invariants of
  the rational and of the complex Specht modules, and
  `TauCeti.PerfectMatching.finrank_invariants_of_character_eq` for any representation over a
  field of characteristic zero with the character of a Specht module.
* `TauCeti.PerfectMatching.nonempty_equiv_ind_trivial_directSum_spechtModule` and
  `TauCeti.PerfectMatching.nonempty_equiv_ind_trivial_directSum_spechtModuleℂ`: the representation
  induced from the trivial representation of `K` is `⨁_λ S^{2λ}`, over `ℚ` and over `ℂ`. Over any
  field of characteristic zero,
  `TauCeti.PerfectMatching.nonempty_equiv_ind_trivial_directSum_of_character_eq` applies to
  representations with the characters `χ^{2λ}`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VII.2, (2.4)–(2.6).
-/

public section

open Equiv Finset Module Subgroup
open scoped Nat

namespace TauCeti.PerfectMatching

variable {n : ℕ}

/-! ### The permutation character on perfect matchings -/

/-- A permutation fixes as many partitions into pairs as perfect matchings. -/
private theorem natCard_smul_eq_self_partCardSubMulAction_two {α : Type*} [Fintype α]
    [DecidableEq α] (σ : Perm α) :
    Nat.card {P : Finpartition.partCardSubMulAction α 2 // σ • P = P} =
      Nat.card {E : PerfectMatching α // congr σ E = E} := by
  let e : PerfectMatching α ≃ Finpartition.partCardSubMulAction α 2 :=
    pairingEquiv.trans (Equiv.subtypeEquivRight fun _ ↦
      Finpartition.isPairing_iff.trans Finpartition.mem_partCardSubMulAction.symm)
  have he (E : PerfectMatching α) : (e E).val = E.toFinpartition := pairingEquiv_apply_coe E
  -- a permutation acts on partitions by pulling them back along its inverse
  have hσ (E : PerfectMatching α) : e (congr σ E) = σ • e E := Subtype.ext <| by
    rw [he, toFinpartition_congr, SubMulAction.val_smul, he]
    rfl
  refine (Nat.card_congr (e.subtypeEquiv fun E ↦ ?_)).symm
  rw [← hσ, EmbeddingLike.apply_eq_iff_eq]

/-- All rows of the Young diagram of `μ` have even length exactly when all parts of `μ` are even. -/
private theorem forall_even_rowLen_ofPartition_iff {m : ℕ} (μ : m.Partition) :
    (∀ i, Even ((YoungDiagram.ofPartition μ).rowLen i)) ↔ ∀ r ∈ μ.parts, 2 ∣ r := by
  refine ⟨fun h r hr ↦ ?_, fun h i ↦ ?_⟩
  · rw [← YoungDiagram.map_univ_rowLen_ofPartition μ] at hr
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hr
    exact (h i).two_dvd
  · rw [YoungDiagram.rowLen_ofPartition]
    exact List.getD_of_forall_mem Even.zero
      (fun r hr ↦ even_iff_two_dvd.2 (h r ((Multiset.mem_sort _).1 hr))) i

/-- The permutation character on the partitions of `2 n` points into pairs is `∑_λ χ^{2λ}`. Its
Frobenius characteristic is `h_n[h_2]`, which Littlewood's identity expands in Schur functions. -/
private theorem ofCharacter_partCardSubMulAction_two (n : ℕ) :
    ClassFunction.ofCharacter (Representation.ofMulAction ℂ (Perm (Fin (2 * n)))
        (Finpartition.partCardSubMulAction (Fin (2 * n)) 2)) =
      ∑ l : n.Partition, ClassFunction.ofCharacter (spechtModuleℂ (l.scale 2)).ρ := by
  classical
  apply (stableFrobeniusCharacteristic (2 * n)).injective
  apply DirectSum.of_injective (β := fun m ↦ stableSymmetricSubmodule ℂ m) (2 * n)
  rw [of_stableFrobeniusCharacteristic_partCardSubMulAction two_ne_zero,
    SymmetricFunction.plethysm_stableHsymm_two_of_stableHsymm
      PreLambdaStructure.isLine_binomial_one]
  simp only [map_sum, SymmetricFunction.map_of, stableSymmetricMap_stableSchur,
    stableFrobeniusCharacteristic_spechtCharacter, forall_even_rowLen_ofPartition_iff]
  exact Nat.Partition.sum_filter_forall_dvd_parts two_ne_zero _

/-- **The permutation character on perfect matchings.** The number of perfect matchings of `2 n`
points fixed by a permutation `σ` is the sum of the values `χ^{2λ}(σ)` over the partitions `λ` of
`n`, where `2λ` is obtained from `λ` by doubling every part. -/
theorem _root_.Equiv.Perm.natCard_perfectMatching_congr_eq_self_eq_sum_spechtChar
    (σ : Perm (Fin (2 * n))) :
    (Nat.card {E : PerfectMatching (Fin (2 * n)) // congr σ E = E} : ℤ) =
      ∑ l : n.Partition, spechtChar (l.scale 2) σ := by
  have h := congr($(ofCharacter_partCardSubMulAction_two n).val σ)
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    ClassFunction.ofCharacter_apply] at h
  rw [char_ofMulAction, natCard_smul_eq_self_partCardSubMulAction_two] at h
  refine Int.cast_injective (α := ℂ) ?_
  push_cast
  exact h.trans (sum_congr rfl fun l _ ↦ character_spechtModuleℂ_intCast (l.scale 2) σ)

variable (D : PerfectMatching (Fin (2 * n)))

/-- The number of cosets of the centralizer of a perfect matching fixed by `σ` is
`∑_λ χ^{2λ}(σ)`. -/
private theorem natCard_fixedBy_quotient_centralizer_eq_sum_spechtChar (σ : Perm (Fin (2 * n))) :
    (Nat.card (MulAction.fixedBy (Perm (Fin (2 * n)) ⧸ centralizer {D.val}) σ) : ℤ) =
      ∑ l : n.Partition, spechtChar (l.scale 2) σ := by
  rw [← σ.natCard_perfectMatching_congr_eq_self_eq_sum_spechtChar, Nat.cast_inj]
  refine Nat.card_congr (D.quotientCentralizerEquiv.subtypeEquiv fun q ↦ ?_)
  rw [MulAction.mem_fixedBy, ← quotientCentralizerEquiv_smul, EmbeddingLike.apply_eq_iff_eq]

/-! ### The dimensions of the invariants -/

/-- **The invariants of a representation with a Specht character under the centralizer of a perfect
matching.** Let `K` be the centralizer of a perfect matching of `2 n` points. For a representation
over a field of characteristic zero with the character `χ^μ`, the `K`-invariants have dimension `1`
if all parts of `μ` are even, and are zero otherwise. -/
theorem finrank_invariants_of_character_eq {k V : Type*} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k (Perm (Fin (2 * n))) V)
    {μ : (2 * n).Partition} (hρ : ∀ σ, ρ.character σ = spechtChar μ σ) :
    finrank k (Representation.invariants (ρ.comp (centralizer {D.val}).subtype)) =
      if ∀ r ∈ μ.parts, Even r then 1 else 0 := by
  have h := ρ.natCard_mul_finrank_invariants_of_character_eq hρ (centralizer {D.val})
  simp_rw [D.natCard_fixedBy_quotient_centralizer_eq_sum_spechtChar, sum_mul] at h
  rw [sum_comm] at h
  simp_rw [sum_perm_spechtChar_mul_spechtChar] at h
  rw [← Nat.Partition.sum_filter_forall_dvd_parts two_ne_zero
    fun ν ↦ if ν = μ then ((2 * n)! : ℤ) else 0, sum_ite_eq', Nat.card_perm, Nat.card_fin] at h
  simp only [mem_filter_univ, ← even_iff_two_dvd] at h
  have hn : ((2 * n)! : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  split_ifs at h ⊢
  · exact_mod_cast (mul_eq_left₀ hn).1 h
  · exact_mod_cast (mul_eq_zero.1 h).resolve_left hn

/-- **The invariants of the rational Specht modules under the centralizer of a perfect matching.**
Let `K` be the centralizer of a perfect matching of `2 n` points. The `K`-invariants of `S^μ` have
dimension `1` if all parts of `μ` are even, and are zero otherwise. -/
theorem finrank_invariants_spechtModule (μ : (2 * n).Partition) :
    finrank ℚ (Representation.invariants
        ((spechtModule (R := ℚ) μ).ρ.comp (centralizer {D.val}).subtype)) =
      if ∀ r ∈ μ.parts, Even r then 1 else 0 :=
  D.finrank_invariants_of_character_eq (spechtModule (R := ℚ) μ).ρ
    fun σ ↦ (spechtChar_cast μ σ).symm

/-- **The invariants of the complex Specht modules under the centralizer of a perfect matching.**
Let `K` be the centralizer of a perfect matching of `2 n` points. The `K`-invariants of the complex
Specht module of `μ` have dimension `1` if all parts of `μ` are even, and are zero otherwise. -/
theorem finrank_invariants_spechtModuleℂ (μ : (2 * n).Partition) :
    finrank ℂ (Representation.invariants
        ((spechtModuleℂ μ).ρ.comp (centralizer {D.val}).subtype)) =
      if ∀ r ∈ μ.parts, Even r then 1 else 0 :=
  D.finrank_invariants_of_character_eq (spechtModuleℂ μ).ρ (character_spechtModuleℂ_intCast μ)

/-! ### The induced representation -/

/-- **The representation induced from the centralizer of a perfect matching.** Let `K` be the
centralizer of a perfect matching of `2 n` points, and let `ρ λ` be a representation with the
character `χ^{2λ}` over a field of characteristic zero, for every partition `λ` of `n`. The
representation of `S_{2 n}` induced from the trivial representation of `K` is the direct sum of the
representations `ρ λ`. -/
theorem nonempty_equiv_ind_trivial_directSum_of_character_eq {k : Type*} [Field k]
    [CharZero k] {V : n.Partition → Type*} [∀ l, AddCommGroup (V l)] [∀ l, Module k (V l)]
    [∀ l, FiniteDimensional k (V l)] (ρ : ∀ l, Representation k (Perm (Fin (2 * n))) (V l))
    (hρ : ∀ l σ, (ρ l).character σ = spechtChar (l.scale 2) σ) :
    Nonempty (((Representation.trivial k (centralizer {D.val}) k).ind
      (centralizer {D.val}).subtype).Equiv (Representation.directSum ρ)) := by
  have h : Nonempty ((Representation.ofMulAction k (Perm (Fin (2 * n)))
      (Perm (Fin (2 * n)) ⧸ centralizer {D.val})).Equiv (Representation.directSum ρ)) := by
    apply Representation.nonempty_equiv_of_character_eq
    funext σ
    rw [char_ofMulAction, Representation.char_directSum]
    simp_rw [hρ]
    exact_mod_cast congrArg (Int.cast : ℤ → k)
      (D.natCard_fixedBy_quotient_centralizer_eq_sum_spechtChar σ)
  exact h.map (indTrivialEquiv k (centralizer {D.val})).trans

/-- **The representation induced from the centralizer of a perfect matching, over `ℚ`.** Let `K` be
the centralizer of a perfect matching of `2 n` points. The representation of `S_{2 n}` induced from
the trivial representation of `K` is the direct sum of the Specht modules `S^{2λ}`, each occurring
once, over the partitions `λ` of `n`. -/
theorem nonempty_equiv_ind_trivial_directSum_spechtModule :
    Nonempty (((Representation.trivial ℚ (centralizer {D.val}) ℚ).ind
      (centralizer {D.val}).subtype).Equiv
        (Representation.directSum fun l : n.Partition ↦
          (spechtModule (R := ℚ) (l.scale 2)).ρ)) :=
  D.nonempty_equiv_ind_trivial_directSum_of_character_eq _
    fun l σ ↦ (spechtChar_cast (l.scale 2) σ).symm

/-- **The representation induced from the centralizer of a perfect matching, over `ℂ`.** Let `K` be
the centralizer of a perfect matching of `2 n` points. The complex representation of `S_{2 n}`
induced from the trivial representation of `K` is the direct sum of the Specht modules of the
partitions `2λ`, each occurring once, over the partitions `λ` of `n`. -/
theorem nonempty_equiv_ind_trivial_directSum_spechtModuleℂ :
    Nonempty (((Representation.trivial ℂ (centralizer {D.val}) ℂ).ind
      (centralizer {D.val}).subtype).Equiv
        (Representation.directSum fun l : n.Partition ↦ (spechtModuleℂ (l.scale 2)).ρ)) :=
  D.nonempty_equiv_ind_trivial_directSum_of_character_eq _
    fun l σ ↦ character_spechtModuleℂ_intCast (l.scale 2) σ

end TauCeti.PerfectMatching
