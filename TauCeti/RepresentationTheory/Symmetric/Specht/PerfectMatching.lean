/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Scale
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Transversal
public import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.Combinatorics.Enumerative.PerfectMatching.Union
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.Symmetric.MatchingGelfandPair
import TauCeti.RepresentationTheory.Symmetric.Specht.SubgroupInvariants

/-!
# The permutation representation on perfect matchings

Let `D` be a perfect matching of `2 n` points and let `K` be its centralizer in the symmetric group
`S_{2 n}`, the hyperoctahedral group. This file proves that the representation of `S_{2 n}` induced
from the trivial representation of `K`, which is the permutation representation on the perfect
matchings of `2 n` points, is the direct sum of the Specht modules `S^{2λ}` over the partitions `λ`
of `n`, each occurring once. Here `2λ` is obtained from `λ` by doubling every part. Equivalently,
the `K`-invariants of the Specht module `S^μ` have dimension `1` if all parts of `μ` are even, and
are zero otherwise.

## The proof

*Existence of an invariant vector.* Suppose that all rows of `μ` have even length. Then `D` joins
neighbouring entries of the rows of some tableau `t` of shape `μ`: it exchanges the columns `2 j`
and `2 j + 1`. Consider the linear form on the Young permutation module that adds up the
coefficients of the tabloids fixed by `D`; it is invariant under `K`. If `q` is a column permutation
of `t` such that `D` fixes the tabloid of `q t`, then `q` commutes with `D` and preserves the set of
entries in the columns `2 j`, so `q` is even. Hence every tabloid that is fixed by `D` and occurs in
the polytabloid of `t` has the coefficient `1` there, and the value of the form on this polytabloid
is a positive integer. The sum of the translates of the polytabloid by `K` is therefore a nonzero
invariant vector of `S^μ`.

*Counting.* The squares of the dimensions of the `K`-invariants of all the Specht modules add up to
the number of double cosets of `K`, which is the number of partitions of `n`. This is also the
number of partitions of `2 n` with even parts, and each of these contributes at least `1`. So each
of them contributes exactly `1`, and the other partitions contribute `0`.

## Main results

* `TauCeti.invariants_spechtSubrepresentation_ne_bot`: over every commutative ring of characteristic
  zero, the Specht module of a diagram with rows of even length has a nonzero vector invariant under
  the centralizer of a perfect matching.
* `TauCeti.PerfectMatching.finrank_invariants_spechtModule` and
  `TauCeti.PerfectMatching.finrank_invariants_spechtModuleℂ`: the dimensions of the invariants of
  the rational and of the complex Specht modules, and
  `Representation.finrank_invariants_centralizer_of_character_eq` for any representation with the
  character of a Specht module.
* `TauCeti.PerfectMatching.natCard_congr_eq_self_eq_sum_spechtChar`: the number of perfect matchings
  fixed by `σ` is `∑_λ χ^{2λ}(σ)`.
* `TauCeti.PerfectMatching.nonempty_equiv_ind_trivial_directSum_spechtModule` and
  `TauCeti.PerfectMatching.nonempty_equiv_ind_trivial_directSum_spechtModuleℂ`: the representation
  induced from the trivial representation of `K` is `⨁_λ S^{2λ}`, over `ℚ` and over `ℂ`. Over any
  field of characteristic zero,
  `TauCeti.PerfectMatching.nonempty_equiv_ind_trivial_directSum_of_character_eq` applies to
  representations with the characters `χ^{2λ}`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VII.2, (2.4)–(2.6). The decomposition is proved there through the
  Frobenius characteristic.
-/

public section

open Equiv Finset Module Subgroup

namespace TauCeti

/-! ### A nonzero invariant vector -/

namespace YoungTableau

variable {μ : YoungDiagram}

/-- The involution of `ℕ` that exchanges `2 j` and `2 j + 1`. -/
private def neighbour (j : ℕ) : ℕ := if Even j then j + 1 else j - 1

private theorem neighbour_neighbour (j : ℕ) : neighbour (neighbour j) = j := by
  unfold neighbour; grind

private theorem even_neighbour_iff (j : ℕ) : Even (neighbour j) ↔ ¬ Even j := by
  unfold neighbour; grind

private theorem neighbour_lt {j m : ℕ} (hm : Even m) (hj : j < m) : neighbour j < m := by
  unfold neighbour; grind

/-- The matching `D` joins the entries of `t` in the columns `2 j` and `2 j + 1` of each row. -/
private def JoinsNeighbours (t : YoungTableau μ) (D : PerfectMatching (Fin μ.card)) : Prop :=
  ∀ k, rowIndex t (D.val k) = rowIndex t k ∧ colIndex t (D.val k) = neighbour (colIndex t k)

/-- If all rows of `μ` have even length, every perfect matching joins neighbouring entries of the
rows of some tableau of shape `μ`. -/
private theorem exists_joinsNeighbours (hμ : ∀ i, Even (μ.rowLen i))
    (D : PerfectMatching (Fin μ.card)) : ∃ t : YoungTableau μ, JoinsNeighbours t D := by
  obtain ⟨t⟩ := YoungTableau.nonempty μ
  have hmem (c : ↥μ.cells) : (c.val.1, neighbour c.val.2) ∈ μ.cells := by
    have h := c.prop
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at h ⊢
    exact neighbour_lt (hμ _) h
  have hinv : Function.Involutive fun c : ↥μ.cells ↦
      (⟨(c.val.1, neighbour c.val.2), hmem c⟩ : ↥μ.cells) := fun c ↦
    Subtype.ext (Prod.ext rfl (neighbour_neighbour _))
  have hne (c : ↥μ.cells) : (⟨(c.val.1, neighbour c.val.2), hmem c⟩ : ↥μ.cells) ≠ c := fun h ↦ by
    have h1 : neighbour c.val.2 = c.val.2 := congrArg (fun c : ↥μ.cells ↦ c.val.2) h
    have h2 := even_neighbour_iff c.val.2
    rw [h1] at h2
    tauto
  -- any matching is a relabelling of the one that joins neighbouring cells of a fixed tableau
  obtain ⟨g, hg⟩ := PerfectMatching.exists_congr_eq
    (PerfectMatching.congr t (PerfectMatching.ofInvolutive hinv hne)) D
  refine ⟨relabel g t, fun k ↦ ?_⟩
  obtain ⟨l, rfl⟩ := g.surjective k
  obtain ⟨c, rfl⟩ := t.surjective l
  subst hg
  simp

/-- The entries of `t` in the columns `2 j` form a transversal of a matching that joins neighbouring
entries. -/
private theorem JoinsNeighbours.isInvolutionTransversal {t : YoungTableau μ}
    {D : PerfectMatching (Fin μ.card)} (h : JoinsNeighbours t D) :
    IsInvolutionTransversal D.val univ {k | Even (colIndex t k)} where
  subset := subset_univ _
  mem_iff_notMem k _ := by
    rw [mem_filter_univ, mem_filter_univ, (h k).2, even_neighbour_iff, not_not]

/-- If `D` joins neighbouring entries of `t` and fixes the tabloid of `q t` for a column permutation
`q` of `t`, then `q` is even. -/
private theorem JoinsNeighbours.sign_eq_one {t : YoungTableau μ}
    {D : PerfectMatching (Fin μ.card)} (h : JoinsNeighbours t D) {q : Perm (Fin μ.card)}
    (hq : q ∈ colSubgroup t) (hqD : D.val • q • tabloid t = q • tabloid t) : Perm.sign q = 1 := by
  rw [mem_colSubgroup] at hq
  rw [smul_smul, eq_comm, smul_tabloid_eq_iff, mem_rowSubgroup] at hqD
  -- `q⁻¹ D q` and `D` move every entry to the same row and to the same column
  have hconj : q⁻¹ * (D.val * q) = D.val := Equiv.ext fun k ↦
    t.rowIndex_colIndex_injective <| Prod.ext ((hqD k).trans (h k).1.symm) <| by
      have h1 := hq (q⁻¹ (D.val (q k)))
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, (h _).2, hq k, ← (h k).2] at h1
      exact h1.symm
  exact h.isInvolutionTransversal.sign_eq_one_of_commute (inv_mul_eq_iff_eq_mul.1 hconj).symm
    fun k ↦ by rw [mem_filter_univ, mem_filter_univ, hq k]

variable {R : Type*} [CommRing R]

open scoped Classical in
/-- The sum of the coefficients of the tabloids fixed by `D`, as a linear form on the Young
permutation module. -/
private noncomputable def fixedCoeffSum (D : PerfectMatching (Fin μ.card)) :
    MonoidAlgebra R (Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) →ₗ[R] R :=
  (permutationModuleBasis (R := R) (shapePartition μ)).constr R
    fun T ↦ if D.val • T = T then 1 else 0

open scoped Classical in
private theorem fixedCoeffSum_single (D : PerfectMatching (Fin μ.card))
    (T : Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) :
    fixedCoeffSum (R := R) D (MonoidAlgebra.single T 1) = if D.val • T = T then 1 else 0 := by
  rw [fixedCoeffSum, ← MonoidAlgebra.basis_apply]
  exact Module.Basis.constr_basis ..

/-- The linear form `fixedCoeffSum D` is invariant under the centralizer of `D`. -/
private theorem fixedCoeffSum_ρ {D : PerfectMatching (Fin μ.card)} {g : Perm (Fin μ.card)}
    (hg : g ∈ centralizer {D.val})
    (v : MonoidAlgebra R (Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ))) :
    fixedCoeffSum D ((permutationModule (R := R) (shapePartition μ)).ρ g v) =
      fixedCoeffSum D v := by
  classical
  rw [← LinearMap.comp_apply]
  congr 1
  refine (permutationModuleBasis (R := R) (shapePartition μ)).ext fun T ↦ ?_
  have h : D.val • g • T = g • T ↔ D.val • T = T := by
    rw [smul_smul, ← mem_centralizer_singleton_iff.1 hg, mul_smul, smul_left_cancel_iff]
  simp only [MonoidAlgebra.basis_apply, LinearMap.comp_apply, Representation.ofMulAction_single,
    fixedCoeffSum_single, h]

attribute [local instance] YoungTableau.decidablePredMemColSubgroup

/-- If `D` joins neighbouring entries of `t`, the value of `fixedCoeffSum D` on the polytabloid of
`t` is a positive integer. -/
private theorem JoinsNeighbours.exists_fixedCoeffSum_polytabloid {t : YoungTableau μ}
    {D : PerfectMatching (Fin μ.card)} (h : JoinsNeighbours t D) :
    ∃ m : ℕ, m ≠ 0 ∧ fixedCoeffSum D (polytabloid (R := R) t) = m := by
  classical
  refine ⟨#{q : colSubgroup t | D.val • q.val • tabloid t = q.val • tabloid t}, ?_, ?_⟩
  · refine card_ne_zero_of_mem (a := 1) ((mem_filter_univ _).2 ?_)
    rw [OneMemClass.coe_one, one_smul, smul_tabloid_eq_self_iff, mem_rowSubgroup]
    exact fun k ↦ (h k).1
  · simp only [polytabloid_eq_sum, map_sum, map_smul, fixedCoeffSum_single, card_filter,
      Nat.cast_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    split_ifs with hq
    · simp [h.sign_eq_one q.prop hq]
    · simp

end YoungTableau

open YoungTableau

/-- **An invariant vector in the Specht module of a shape with even rows.** If all rows of the Young
diagram `μ` have even length, then over every commutative ring of characteristic zero the Specht
module of `μ` has a nonzero vector invariant under the centralizer of a given perfect matching of
the entries. -/
theorem invariants_spechtSubrepresentation_ne_bot {R : Type*} [CommRing R] [CharZero R]
    {μ : YoungDiagram} (hμ : ∀ i, Even (μ.rowLen i)) (D : PerfectMatching (Fin μ.card)) :
    Representation.invariants ((spechtSubrepresentation (R := R) μ).toRepresentation.comp
      (centralizer {D.val}).subtype) ≠ ⊥ := by
  classical
  obtain ⟨t, ht⟩ := exists_joinsNeighbours hμ D
  obtain ⟨m, hm, htm⟩ := ht.exists_fixedCoeffSum_polytabloid (R := R)
  set ρ : Representation R (centralizer {D.val}) _ :=
    (spechtSubrepresentation (R := R) μ).toRepresentation.comp (centralizer {D.val}).subtype
  set e : (spechtSubrepresentation (R := R) μ).toSubmodule :=
    ⟨polytabloid t, polytabloid_mem_spechtSubrepresentation t⟩
  -- the invariant vector is the sum of the translates of a polytabloid
  have hval : fixedCoeffSum D (Representation.norm ρ e).val =
      Fintype.card (centralizer {D.val}) • fixedCoeffSum D (polytabloid (R := R) t) := by
    rw [Representation.norm, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, map_sum,
      ← card_univ]
    exact sum_eq_card_nsmul fun g _ ↦ fixedCoeffSum_ρ g.prop _
  rw [Submodule.ne_bot_iff]
  refine ⟨Representation.norm ρ e, fun g ↦ Representation.self_norm_apply ρ g e, fun h ↦ ?_⟩
  rw [h, ZeroMemClass.coe_zero, map_zero, htm, nsmul_eq_mul, ← Nat.cast_mul, eq_comm,
    Nat.cast_eq_zero] at hval
  exact mul_ne_zero Fintype.card_ne_zero hm hval

namespace PerfectMatching

variable {n : ℕ} (D : PerfectMatching (Fin (2 * n)))

/-- The invariants of the Specht module `S^μ` under the centralizer of a perfect matching are
nonzero if all parts of `μ` are even. -/
private theorem finrank_invariants_spechtModule_pos {μ : (2 * n).Partition}
    (hμ : ∀ r ∈ μ.parts, Even r) :
    0 < finrank ℚ (Representation.invariants
      ((spechtModule (R := ℚ) μ).ρ.comp (centralizer {D.val}).subtype)) := by
  let e : Fin (2 * n) ≃ Fin (YoungDiagram.ofPartition μ).card :=
    finCongr (YoungDiagram.card_ofPartition μ).symm
  have hrow (i : ℕ) : Even ((YoungDiagram.ofPartition μ).rowLen i) := by
    rw [YoungDiagram.rowLen_ofPartition]
    rcases lt_or_ge i (μ.parts.sort (· ≥ ·)).length with h | h
    · rw [List.getD_eq_getElem _ _ h]
      exact hμ _ ((Multiset.mem_sort _).1 (List.getElem_mem h))
    · rw [List.getD_eq_default _ _ h]
      exact Even.zero
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1
    (invariants_spechtSubrepresentation_ne_bot (R := ℚ) hrow (congr e D))
  refine finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, fun g ↦ ?_⟩, fun h ↦ hv0 (congrArg Subtype.val h)⟩
  have hg : e.permCongr g.val ∈ centralizer {(congr e D).val} := by
    rw [mem_centralizer_singleton_iff, congr_val]
    exact (mem_centralizer_singleton_iff.1 g.prop).map e.permCongrHom
  exact (spechtModule_ρ_apply μ g.val v).trans (hv ⟨_, hg⟩)

/-! ### The dimensions of the invariants -/

/-- The partitions `2λ` are the partitions of `2 n` into even parts. -/
private theorem image_scale_two_univ :
    univ.image (Nat.Partition.scale 2 : n.Partition → (2 * n).Partition) =
      ({μ | ∀ r ∈ μ.parts, Even r} : Finset (2 * n).Partition) := by
  ext μ
  simp [Nat.Partition.exists_scale_eq_iff, even_iff_two_dvd]

/-- **The invariants of the rational Specht modules under the centralizer of a perfect matching.**
Let `K` be the centralizer of a perfect matching of `2 n` points. The `K`-invariants of `S^μ` have
dimension `1` if all parts of `μ` are even, and are zero otherwise. -/
theorem finrank_invariants_spechtModule (μ : (2 * n).Partition) :
    finrank ℚ (Representation.invariants
        ((spechtModule (R := ℚ) μ).ρ.comp (centralizer {D.val}).subtype)) =
      if ∀ r ∈ μ.parts, Even r then 1 else 0 := by
  set d : (2 * n).Partition → ℕ := fun μ ↦ finrank ℚ (Representation.invariants
    ((spechtModule (R := ℚ) μ).ρ.comp (centralizer {D.val}).subtype))
  have hle (ν : (2 * n).Partition) : (if ∀ r ∈ ν.parts, Even r then 1 else 0) ≤ d ν * d ν := by
    split_ifs with hν
    · exact Nat.mul_pos (D.finrank_invariants_spechtModule_pos hν)
        (D.finrank_invariants_spechtModule_pos hν)
    · exact Nat.zero_le _
  -- both sides of the inequality have the same sum, the number of partitions of `n`
  have hsum : ∑ ν : (2 * n).Partition, (if ∀ r ∈ ν.parts, Even r then 1 else 0) =
      ∑ ν, d ν * d ν := by
    rw [sum_finrank_invariants_spechtModule_mul_finrank_invariants_spechtModule,
      D.card_doubleCosetQuotient_centralizer (Fintype.card_fin _), ← card_filter,
      Nat.card_eq_fintype_card, ← card_univ,
      ← card_image_of_injective univ (Nat.Partition.scale_injective two_ne_zero),
      image_scale_two_univ]
  have h := (sum_eq_sum_iff_of_le fun ν _ ↦ hle ν).1 hsum μ (mem_univ μ)
  split_ifs at h ⊢
  · exact Nat.eq_one_of_mul_eq_one_right h.symm
  · exact mul_self_eq_zero.1 h.symm

end PerfectMatching

end TauCeti

open TauCeti

/-- **The invariants of a representation with a Specht character under the centralizer of a perfect
matching.** Let `K` be the centralizer of a perfect matching of `2 n` points. For a representation
over a field of characteristic zero with the character `χ^μ`, the `K`-invariants have dimension `1`
if all parts of `μ` are even, and are zero otherwise. -/
theorem Representation.finrank_invariants_centralizer_of_character_eq {n : ℕ} {k V : Type*}
    [Field k] [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k (Perm (Fin (2 * n))) V) {μ : (2 * n).Partition}
    (hρ : ∀ σ, ρ.character σ = spechtChar μ σ) (D : PerfectMatching (Fin (2 * n))) :
    finrank k (invariants (ρ.comp (centralizer {D.val}).subtype)) =
      if ∀ r ∈ μ.parts, Even r then 1 else 0 := by
  rw [← D.finrank_invariants_spechtModule μ]
  have h := (ρ.factorial_mul_finrank_invariants_of_character_eq hρ (centralizer {D.val})).trans
    (factorial_mul_finrank_invariants_of_character_eq (spechtModule (R := ℚ) μ).ρ
      (fun σ ↦ (spechtChar_cast μ σ).symm) (centralizer {D.val})).symm
  exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.2 (2 * n).factorial_ne_zero) h

namespace TauCeti.PerfectMatching

variable {n : ℕ} (D : PerfectMatching (Fin (2 * n)))

/-- **The invariants of the complex Specht modules under the centralizer of a perfect matching.**
Let `K` be the centralizer of a perfect matching of `2 n` points. The `K`-invariants of the complex
Specht module of `μ` have dimension `1` if all parts of `μ` are even, and are zero otherwise. -/
theorem finrank_invariants_spechtModuleℂ (μ : (2 * n).Partition) :
    finrank ℂ (Representation.invariants
        ((spechtModuleℂ μ).ρ.comp (centralizer {D.val}).subtype)) =
      if ∀ r ∈ μ.parts, Even r then 1 else 0 :=
  Representation.finrank_invariants_centralizer_of_character_eq (spechtModuleℂ μ).ρ
    (character_spechtModuleℂ_intCast μ) D

/-! ### The permutation representation on perfect matchings -/

/-- The number of cosets of the centralizer of a perfect matching fixed by `σ` is
`∑_λ χ^{2λ}(σ)`. -/
private theorem natCard_fixedBy_quotient_centralizer_eq_sum_spechtChar (σ : Perm (Fin (2 * n))) :
    (Nat.card (MulAction.fixedBy (Perm (Fin (2 * n)) ⧸ centralizer {D.val}) σ) : ℤ) =
      ∑ l : n.Partition, spechtChar (l.scale 2) σ := by
  rw [natCard_fixedBy_quotient_eq_sum_finrank_invariants_mul_spechtChar,
    ← sum_image (s := univ) (g := Nat.Partition.scale 2) (f := fun μ ↦ spechtChar μ σ)
      (Nat.Partition.scale_injective two_ne_zero).injOn, image_scale_two_univ, sum_filter]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [D.finrank_invariants_spechtModule]
  split_ifs <;> simp

/-- **The permutation character on perfect matchings.** The number of perfect matchings of `2 n`
points fixed by a permutation `σ` is the sum of the values `χ^{2λ}(σ)` over the partitions `λ` of
`n`, where `2λ` is obtained from `λ` by doubling every part. -/
theorem natCard_congr_eq_self_eq_sum_spechtChar (σ : Perm (Fin (2 * n))) :
    (Nat.card {E : PerfectMatching (Fin (2 * n)) // congr σ E = E} : ℤ) =
      ∑ l : n.Partition, spechtChar (l.scale 2) σ := by
  obtain ⟨D⟩ : Nonempty (PerfectMatching (Fin (2 * n))) :=
    nonempty_perfectMatching_iff.2 (by simp)
  rw [← D.natCard_fixedBy_quotient_centralizer_eq_sum_spechtChar σ, Nat.cast_inj]
  refine (Nat.card_congr (D.quotientCentralizerEquiv.subtypeEquiv fun q ↦ ?_)).symm
  rw [MulAction.mem_fixedBy, ← quotientCentralizerEquiv_smul, EmbeddingLike.apply_eq_iff_eq]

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
