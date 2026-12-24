/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Parabolic.LastStrand
public import TauCeti.RepresentationTheory.KLR.Concatenation.Spanning
import TauCeti.Data.List.TakeDrop
import Mathlib.Tactic.NoncommRing

/-!
# The last-strand Mackey spanning theorem for quiver Hecke algebras

The algebra is spanned by the image of concatenation and products with one crossing at the
last pair of positions and both coefficients on the initial strands. Cutting by distinct
last-colour idempotents kills the concatenation term, giving the surjectivity calculation for
the distinct-colour Mackey map.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, proof of Theorem 5.1.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open scoped TensorProduct

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- Last-colour idempotents commute with every dot. -/
theorem commute_lastColorIdempotent_y (i : I) (r : Fin (n + 1)) :
    Commute (lastColorIdempotent P n i) (y r) :=
  commute_blockMap_last_of_mem_range_concat (e fun _ ↦ i) (y_mem_range_concat r)

/-- Last-colour idempotents commute with the idempotent selecting equal adjacent colours. -/
theorem commute_lastColorIdempotent_sameColorIdempotent (i : I) (r : Fin (n + 1 - 1)) :
    Commute (lastColorIdempotent P n i) (sameColorIdempotent P r) := by
  rw [sameColorIdempotent_eq_diagonal]
  exact commute_blockMap_last_of_mem_range_concat (e fun _ ↦ i) (diagonal_mem_range_concat _)

local notation "initial" => blockMap P 0 (n + 1) (n + 2) (by omega)
local notation "final" => blockMap P (n + 1) 1 (n + 2) (by omega)
local notation "lastCross" => psi (P := P) (Fin.last n)
local notation "proj" => lastColorIdempotent P (n + 1)

local notation "penultimate" => blockMap P n 1 (n + 1) (by omega)

private theorem initial_mem_concatRange (a : QuiverHeckeAlgebra P (n + 1)) :
    initial a ∈ (concat P (n + 1) 1).range :=
  ⟨a ⊗ₜ[k] 1, by simp⟩

private theorem final_mem_concatRange (a : QuiverHeckeAlgebra P 1) :
    final a ∈ (concat P (n + 1) 1).range :=
  ⟨1 ⊗ₜ[k] a, by simp⟩

private theorem psi_mul_final_e (c : Fin 1 → I) :
    lastCross * final (e c) = initial (penultimate (e c)) * lastCross := by
  apply eq_of_forall_mul_e_eq
  intro s
  simp only [mul_assoc, blockMap_e_mul_e, blockMap_blockMap, Nat.zero_add, psi_mul_e]
  rw [← mul_assoc, blockMap_e_mul_e]
  have hread :
      (fun r : Fin 1 ↦ (s ∘ Equiv.swap (⟨n, by omega⟩ : Fin (n + 2)) ⟨n + 1, by omega⟩)
        ⟨n + r, by omega⟩) = fun r : Fin 1 ↦ s ⟨n + 1 + r, by omega⟩ := by
    funext r
    obtain rfl : r = 0 := Subsingleton.elim _ _
    simp
  simp only [Fin.val_last, hread]
  split_ifs <;> simp_all [psi_mul_e]

/-- Moving a one-strand element left through the last crossing places it on the penultimate
strand, up to a correction in the image of concatenation. In particular, a polynomial in the last
dot becomes the same polynomial in the penultimate dot, modulo that image. -/
theorem psi_mul_blockMap_sub_mem_range_concat (c : QuiverHeckeAlgebra P 1) :
    lastCross * final c - initial (penultimate c) * lastCross ∈ (concat P (n + 1) 1).range := by
  obtain ⟨x, rfl⟩ := (mkAlgHom_surjective (P := P) (n := 1)) c
  induction x using FreeAlgebra.induction with
  | grade0 a =>
    simp only [AlgHom.commutes, Algebra.commutes, sub_self, zero_mem]
  | grade1 g =>
    cases g with
    | idempotent c =>
        rw [mkAlgHom_idempotent]
        rw [psi_mul_final_e, sub_self]
        exact zero_mem _
    | dot r =>
        obtain rfl : r = 0 := Subsingleton.elim _ _
        rw [mkAlgHom_dot]
        simp only [blockMap_y, Fin.val_zero, Nat.add_zero]
        have h := y_mul_psi_eq_sub (P := P) (n := n + 2) (Fin.last n)
        simp only [Fin.val_last] at h
        simp only [Nat.zero_add, h, sub_sub_cancel, sameColorIdempotent_eq_diagonal]
        exact diagonal_mem_range_concat _
    | crossing r => exact r.elim0
  | add a b ha hb =>
      simpa only [map_add, mul_add, add_mul, add_sub_add_comm] using add_mem ha hb
  | mul a b ha hb =>
      simp only [map_mul]
      rw [show lastCross * (final (mkAlgHom a) * final (mkAlgHom b)) -
          (initial (penultimate (mkAlgHom a)) * initial (penultimate (mkAlgHom b))) *
            lastCross =
          (lastCross * final (mkAlgHom a) - initial (penultimate (mkAlgHom a)) * lastCross) *
            final (mkAlgHom b) +
          initial (penultimate (mkAlgHom a)) *
            (lastCross * final (mkAlgHom b) - initial (penultimate (mkAlgHom b)) * lastCross) by
        noncomm_ring]
      exact add_mem (mul_mem ha (final_mem_concatRange _))
        (mul_mem (initial_mem_concatRange _) hb)

private theorem drop_finRange_prefix_mem_initial (r : ℕ) (hr : r ≤ n) :
    ((((List.finRange (n + 2 - 1)).drop r).take (n - r)).map (psi (P := P))).prod ∈
      (initial).range := by
  apply Subalgebra.list_prod_mem
  intro z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  have ht' : (t : ℕ) < n := by
    rw [List.take_drop] at ht
    exact (List.val_lt_of_mem_take_finRange (List.mem_of_mem_drop ht)).trans_le (by omega)
  refine ⟨psi ⟨t, by omega⟩, ?_⟩
  exact (blockMap_psi _).trans (congrArg psi (Fin.ext (by simp)))

private theorem mul_psi_mul_concat_mem_span_sup (a : QuiverHeckeAlgebra P (n + 1))
    (x : QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1) :
    initial a * lastCross * concat P (n + 1) 1 x ∈
      Submodule.span k {z | ∃ b c, initial b * lastCross * initial c = z} ⊔
        (concat P (n + 1) 1).range.toSubmodule := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      simpa only [map_add, mul_add] using add_mem hx hy
  | tmul b c =>
      let d := lastCross * final c - initial (penultimate c) * lastCross
      have hd : d ∈ (concat P (n + 1) 1).range := psi_mul_blockMap_sub_mem_range_concat c
      have hsplit : initial a * lastCross * concat P (n + 1) 1 (b ⊗ₜ[k] c) =
          initial (a * penultimate c) * lastCross * initial b + initial a * d * initial b := by
        rw [concat_tmul, (commute_blockMap _ _ (by omega) b c).eq, map_mul]
        dsimp only [d]
        noncomm_ring
      rw [hsplit]
      have hmem := mul_mem (mul_mem (initial_mem_concatRange a) hd) (initial_mem_concatRange b)
      exact add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨_, b, rfl⟩))
        (Submodule.mem_sup_right hmem)

/-- The algebra on `n + 2` strands is spanned by the concatenated blocks and by products through
the last crossing with both coefficients placed on the initial `n + 1` strands. -/
theorem mem_span_mul_psi_mul_sup_range_concat (z : QuiverHeckeAlgebra P (n + 2)) :
    z ∈
      Submodule.span k {z | ∃ b c, initial b * lastCross * initial c = z} ⊔
        (concat P (n + 1) 1).range.toSubmodule := by
  classical
  let word (w : Equiv.Perm (Fin (n + 2))) :=
    (List.finRange (n + 2 - 1)).drop (w (Fin.last (n + 1)))
  obtain ⟨x, hx⟩ := exists_sum_psi_mul_concat_eq (P := P) (n := n + 1) (m := 1) word
    (fun u _ ↦ permCoxeterSystem_isReduced_finRange.drop (u (Fin.last (n + 1))))
    (fun _ hu ↦ wordProd_drop_finRange_eq_of_isMinimalCosetRep hu) z
  rw [← hx]
  apply Submodule.sum_mem
  intro u _
  let r : ℕ := u.val (Fin.last (n + 1))
  by_cases hr : r ≤ n
  · obtain ⟨a, ha⟩ := drop_finRange_prefix_mem_initial (P := P) (n := n) r hr
    have hword : word u.val =
        ((List.finRange (n + 2 - 1)).drop r).take (n - r) ++ [⟨n, by omega⟩] := by
      have h := List.drop_take_append_drop (List.finRange (n + 2 - 1)) r (n - r)
      have hsum : r + (n - r) = n := by omega
      have hlast : (List.finRange (n + 2 - 1)).drop n = [⟨n, by omega⟩] := by
        rw [List.drop_eq_getElem_cons (by simp), List.getElem_finRange, Fin.cast_mk,
          List.drop_of_length_le (by simp)]
      rw [hsum, hlast] at h
      exact h.symm
    rw [hword, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← ha]
    exact mul_psi_mul_concat_mem_span_sup a (x u)
  · have hnil : word u.val = [] := List.drop_of_length_le (by simp; omega)
    rw [hnil, List.map_nil, List.prod_nil, one_mul]
    exact Submodule.mem_sup_right (AlgHom.mem_range_self _ _)

/-- **Mackey spanning for different last colours.** Between distinct last-colour idempotents
every element of `Rₙ₊₂` is a linear combination of products through the last crossing, with
both coefficients in the image of `Rₙ₊₁` on the initial strands. -/
theorem lastColorIdempotent_mul_mul_mem_span (i j : I) (hij : i ≠ j)
    (z : QuiverHeckeAlgebra P (n + 2)) :
    proj i * z * proj j ∈
      Submodule.span k
        {z | ∃ a b, initial a * (proj i * lastCross * proj j) * initial b = z} := by
  let cut := LinearMap.mulLeftRight k (proj i, proj j)
  change cut z ∈ _
  have h := Submodule.mem_map_of_mem (f := cut) (mem_span_mul_psi_mul_sup_range_concat z)
  rw [Submodule.map_sup, Submodule.map_span] at h
  refine le_iff_mem_imp_mem.mp (sup_le (Submodule.span_le.mpr ?_) ?_) h
  · rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨a, b, ?_⟩
    change initial a * (proj i * lastCross * proj j) * initial b =
      proj i * (initial a * lastCross * initial b) * proj j
    calc
      _ = (initial a * proj i) * lastCross * (proj j * initial b) := by simp only [mul_assoc]
      _ = _ := by
        rw [← (commute_lastColorIdempotent_blockMap i a).eq,
          (commute_lastColorIdempotent_blockMap j b).eq]
        simp only [mul_assoc]
  · rintro _ ⟨w, hw, rfl⟩
    have hc : Commute (proj i) w :=
      commute_blockMap_last_of_mem_range_concat (e fun _ ↦ i) hw
    simp only [cut, LinearMap.mulLeftRight_apply, hc.eq, mul_assoc,
      lastColorIdempotent_mul_lastColorIdempotent, ite_eq_right hij, mul_zero, zero_mem]

end TauCeti.KLR.QuiverHeckeAlgebra
