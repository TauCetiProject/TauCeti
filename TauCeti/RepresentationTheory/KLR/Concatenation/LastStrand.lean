/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Parabolic.LastStrand
public import TauCeti.RepresentationTheory.KLR.Concatenation.Spanning
import TauCeti.Data.List.TakeDrop
import TauCeti.Algebra.Polynomial.Semiconj
import Mathlib.Algebra.Polynomial.Smeval

/-!
# The last-strand Mackey spanning theorem for quiver Hecke algebras

The off-diagonal corner for two different last colours is spanned by products with one
crossing at the last pair of positions and all other factors on the initial strands.
This gives the surjectivity calculation for the distinct-colour Mackey map.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, proof of Theorem 5.1.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open scoped TensorProduct
open Polynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- The idempotent selecting the sequences with last colour `i`. -/
def lastColourIdempotent (P : Parameters A k) (n : ℕ) (i : I) :
    QuiverHeckeAlgebra P (n + 1) :=
  blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i)

/-- The last-colour idempotent is the placement of the one-strand idempotent. -/
theorem lastColourIdempotent_def (i : I) :
    lastColourIdempotent P n i = blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) :=
  (rfl)

/-- Cutting a sequence idempotent by a last-colour idempotent selects its last colour. -/
@[simp]
theorem e_mul_lastColourIdempotent (s : Fin (n + 1) → I) (i : I) :
    e (P := P) s * lastColourIdempotent P n i = if s (Fin.last n) = i then e s else 0 := by
  rw [lastColourIdempotent_def, e_mul_blockMap_e]
  have he : (fun r : Fin 1 ↦ s ⟨n + r, by omega⟩) = (fun _ ↦ i) ↔ s (Fin.last n) = i := by
    refine ⟨fun h ↦ ?_, fun h ↦ funext fun r ↦ ?_⟩
    · simpa [Fin.last] using congrFun h 0
    · simpa [Subsingleton.elim r (0 : Fin 1), Fin.last] using h
  simp only [he]

/-- Last-colour idempotents are pairwise orthogonal and square to themselves. -/
@[simp]
theorem lastColourIdempotent_mul (i j : I) :
    lastColourIdempotent P n i * lastColourIdempotent P n j =
      if i = j then lastColourIdempotent P n i else 0 := by
  rw [lastColourIdempotent_def, lastColourIdempotent_def, ← map_mul, e_mul_e]
  by_cases hij : i = j
  · subst j
    simp
  · have h : (fun _ : Fin 1 ↦ i) ≠ fun _ ↦ j := fun he ↦ hij (congrFun he 0)
    simp [hij, h]

private theorem commute_lastColourIdempotent_dot (i : I) (r : Fin (n + 1)) :
    Commute (lastColourIdempotent P n i) (y r) := by
  rw [lastColourIdempotent_def, blockMap_e]
  exact Commute.sum_left _ _ _ fun s _ ↦ (commute_y_e r s).symm

private theorem commute_lastColourIdempotent_equalColour (i : I) (r : Fin (n + 1 - 1)) :
    Commute (lastColourIdempotent P n i) (sameColorIdempotent P r) := by
  rw [lastColourIdempotent_def, blockMap_e, sameColorIdempotent_def]
  refine Commute.sum_left _ _ _ fun s _ ↦ Commute.sum_right _ _ _ fun t _ ↦ ?_
  split_ifs
  · exact commute_e s t
  · exact Commute.zero_right _

local notation "initial" => blockMap P 0 (n + 1) (n + 2) (by omega)
local notation "final" => blockMap P (n + 1) 1 (n + 2) (by omega)
local notation "lastCross" => psi (P := P) (Fin.last n)
local notation "proj" => lastColourIdempotent P (n + 1)

/-- A polynomial on the last strand moves across the last crossing between different last-colour
idempotents. The equal-colour correction is killed by orthogonality. -/
theorem lastColourIdempotent_cross_aeval (i j : I) (hij : i ≠ j) (p : Polynomial k) :
    proj i * lastCross * aeval (y (Fin.last (n + 1))) p * proj j =
      aeval (y (Fin.castSucc (Fin.last n))) p * (proj i * lastCross * proj j) := by
  have hf : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext (by simp)
  have hi : (⟨n, by omega⟩ : Fin (n + 2)) = Fin.castSucc (Fin.last n) := Fin.ext (by simp)
  have hd : lastCross * y (Fin.last (n + 1)) =
      y (Fin.castSucc (Fin.last n)) * lastCross + sameColorIdempotent P ⟨n, by omega⟩ := by
    have h := y_mul_psi_eq_sub (P := P) (⟨n, by omega⟩ : Fin (n + 2 - 1))
    rw [← hf, ← hi]
    exact (eq_sub_iff_add_eq.mp h).symm
  have hz : proj i * sameColorIdempotent P ⟨n, by omega⟩ * proj j = 0 := by
    rw [(commute_lastColourIdempotent_equalColour i _).eq, mul_assoc, lastColourIdempotent_mul,
      ite_eq_right hij, mul_zero]
  have hmove : SemiconjBy (proj i * lastCross * proj j) (y (Fin.last (n + 1)))
      (y (Fin.castSucc (Fin.last n))) := by
    rw [SemiconjBy]
    calc
      _ = proj i * (lastCross * y (Fin.last (n + 1))) * proj j := by
        simp only [mul_assoc, (commute_lastColourIdempotent_dot j _).eq]
      _ = _ := by
        rw [hd, mul_add, add_mul, hz, add_zero]
        simp only [← mul_assoc, (commute_lastColourIdempotent_dot i _).eq]
  have hc := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (aeval_mem_adjoin_singleton k (y (P := P) (Fin.last (n + 1))) (p := p))
    (commute_lastColourIdempotent_dot j (Fin.last (n + 1)))
  calc
    _ = (proj i * lastCross * proj j) * aeval (y (Fin.last (n + 1))) p := by
      simp only [mul_assoc, hc.eq]
    _ = _ := by simpa only [aeval_eq_smeval] using (hmove.smeval_right p).eq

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

private theorem final_mul_lastColourIdempotent (z : QuiverHeckeAlgebra P 1) (j : I) :
    final z * proj j =
      aeval (y (Fin.last (n + 1))) (oneStrandEquiv P z j) * proj j := by
  classical
  nth_rw 1 [← (oneStrandEquiv P).symm_apply_apply z]
  rw [oneStrandEquiv_symm_apply, map_sum, Finset.sum_mul, Finset.sum_eq_single j]
  · rw [map_mul, ← aeval_algHom_apply, blockMap_y]
    have he : (⟨n + 1 + (0 : Fin 1), by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
      Fin.ext (by simp)
    rw [he]
    simp [mul_assoc, ← lastColourIdempotent_def]
  · intro c _ hc
    rw [map_mul, mul_assoc, ← lastColourIdempotent_def, lastColourIdempotent_mul,
      ite_eq_right hc, mul_zero]
  · simp

private theorem sandwich_mul_concat_mem_span (i j : I) (hij : i ≠ j)
    (a : QuiverHeckeAlgebra P (n + 1))
    (x : QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1) :
    proj i * (initial a * lastCross * concat P (n + 1) 1 x) * proj j ∈
      Submodule.span k {z | ∃ b c, initial b * (proj i * lastCross * proj j) * initial c = z} := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simpa only [map_add, mul_add, add_mul] using add_mem hx hy
  | tmul b c =>
    rw [concat_tmul, (commute_blockMap _ _ (by omega) b c).eq]
    have hcomm (d : I) (t : QuiverHeckeAlgebra P (n + 1)) :
        Commute (proj d) (initial t) :=
      (commute_blockMap _ _ (by omega) t (e fun _ ↦ d)).symm
    have hform :
        proj i * (initial a * lastCross * (final c * initial b)) * proj j =
          initial a * (proj i * lastCross * (final c * proj j)) * initial b := by
      calc
        _ = (proj i * initial a) * (lastCross * (final c * (initial b * proj j))) := by
          simp only [mul_assoc]
        _ = _ := by rw [(hcomm i a).eq, ← (hcomm j b).eq]; simp only [mul_assoc]
    let p := oneStrandEquiv P c j
    have hcross :
        (proj i * lastCross) * (aeval (y (Fin.last (n + 1))) p * proj j) =
          aeval (y (Fin.castSucc (Fin.last n))) p * (proj i * lastCross * proj j) :=
      (mul_assoc _ _ _).symm.trans (lastColourIdempotent_cross_aeval i j hij p)
    rw [hform, final_mul_lastColourIdempotent, hcross]
    have hp : initial (aeval (y (Fin.last n)) p) =
        aeval (y (Fin.castSucc (Fin.last n))) p := by
      rw [← aeval_algHom_apply, blockMap_y]
      exact congrArg (fun (r : Fin (n + 2)) ↦ aeval (y r) p) (Fin.ext (by simp))
    rw [← hp, ← mul_assoc (initial a) (initial (aeval (y (Fin.last n)) p)), ← map_mul]
    exact Submodule.subset_span ⟨_, b, rfl⟩

/-- **Mackey spanning for different last colours.** Between distinct last-colour idempotents
every element of `Rₙ₊₂` is a linear combination of products through the last crossing, with
both coefficients in the image of `Rₙ₊₁` on the initial strands. -/
theorem lastColourIdempotent_mul_mul_mem_span (i j : I) (hij : i ≠ j)
    (z : QuiverHeckeAlgebra P (n + 2)) :
    proj i * z * proj j ∈
      Submodule.span k {z | ∃ a b, initial a * (proj i * lastCross * proj j) * initial b = z} := by
  classical
  let word (w : Equiv.Perm (Fin (n + 2))) :=
    (List.finRange (n + 2 - 1)).drop (w (Fin.last (n + 1)))
  obtain ⟨x, hx⟩ := exists_sum_psi_mul_concat_eq (P := P) (n := n + 1) (m := 1) word
    (fun u _ ↦ permCoxeterSystem_isReduced_finRange.drop (u (Fin.last (n + 1))))
    (fun _ hu ↦ wordProd_drop_finRange_eq_of_isMinimalCosetRep hu) z
  rw [← hx, Finset.mul_sum, Finset.sum_mul]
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
    exact sandwich_mul_concat_mem_span i j hij a (x u)
  · have hnil : word u.val = [] := List.drop_of_length_le (by simp; omega)
    have hc : Commute (proj i) (concat P (n + 1) 1 (x u)) :=
      commute_blockMap_last_of_mem_range_concat (e fun _ ↦ i) (AlgHom.mem_range_self _ _)
    rw [hnil, List.map_nil, List.prod_nil, one_mul, hc.eq, mul_assoc (concat P (n + 1) 1 (x u)),
      lastColourIdempotent_mul, ite_eq_right hij, mul_zero]
    exact Submodule.zero_mem _

end TauCeti.KLR.QuiverHeckeAlgebra
