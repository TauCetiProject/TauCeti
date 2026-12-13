/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Adjacent
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Mk
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# The reverse cyclotomic resolution word

The descending product `g_(t-1) ⋯ g_0` moves strand zero past the next `t` strands.
It intertwines the actions of the initial and final `t`-strand blocks, including their
colour idempotents, dots and crossings, and the actions of the last and first strands.
Polynomials pass through it by cyclic rotation of their variables. These identities give
block linearity of right multiplication in Kang–Kashiwara's reverse cyclotomic resolution
map. They hold over every commutative coefficient ring, without homogeneity assumptions.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Lemma 4.12 and Proposition 4.13.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- The descending product `g_(t-1) ⋯ g_0` on the first `t + 1` strands. -/
def resolutionIntertwinerWord (P : Parameters A k) :
    (t : ℕ) → t < n → QuiverHeckeAlgebra P n
  | 0, _ => 1
  | t + 1, h => resolutionIntertwiner P ⟨t, by omega⟩ *
      resolutionIntertwinerWord P t (by omega)

/-- The empty resolution word is the identity. -/
@[simp]
theorem resolutionIntertwinerWord_zero (h : 0 < n) :
    resolutionIntertwinerWord P 0 h = 1 := (rfl)

/-- Adding a strand adds its intertwiner on the left of the word. -/
theorem resolutionIntertwinerWord_succ (t : ℕ) (h : t + 1 < n) :
    resolutionIntertwinerWord P (t + 1) h =
      resolutionIntertwiner P ⟨t, by omega⟩ * resolutionIntertwinerWord P t (by omega) := (rfl)

/-- The word is the product of the first `t` resolution intertwiners in descending order. -/
theorem resolutionIntertwinerWord_eq_prod (t : ℕ) (h : t < n) :
    resolutionIntertwinerWord P t h =
      ((((List.finRange (n - 1)).take t).reverse).map (resolutionIntertwiner P)).prod := by
  induction t with
  | zero => simp
  | succ t ih =>
    simpa [List.take_add_one, List.reverse_append, show t < n - 1 by omega,
      resolutionIntertwinerWord_succ] using
      congrArg (resolutionIntertwiner P ⟨t, by omega⟩ * ·) (ih (by omega))

/-- On `t + 1` strands, the word uses every adjacent resolution intertwiner once. -/
theorem resolutionIntertwinerWord_eq_prod_finRange (t : ℕ) :
    resolutionIntertwinerWord P t (by omega) =
      (((List.finRange (t + 1 - 1)).reverse).map (resolutionIntertwiner (n := t + 1) P)).prod := by
  rw [resolutionIntertwinerWord_eq_prod, List.take_of_length_le (by simp)]

/-- The permutation of the first `t` adjacent transpositions in descending order sends the first
strand to strand `t` and fixes the strands beyond `t`. -/
private theorem prod_map_transposition_take_reverse_apply (t : ℕ) (ht : t < n + 1) :
    ((((List.finRange (n + 1 - 1)).take t).reverse).map transposition).prod 0 = ⟨t, ht⟩ ∧
      ∀ s : Fin (n + 1), t < (s : ℕ) →
        ((((List.finRange (n + 1 - 1)).take t).reverse).map transposition).prod s = s := by
  induction t with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨h0, hs⟩ := ih (by omega)
    have hl : ((((List.finRange (n + 1 - 1)).take (t + 1)).reverse).map transposition).prod =
        transposition ⟨t, by omega⟩ *
          ((((List.finRange (n + 1 - 1)).take t).reverse).map transposition).prod := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]
      simp [List.reverse_append]
    refine ⟨?_, fun s hst => ?_⟩
    · rw [hl, Equiv.Perm.mul_apply, h0]
      ext
      rw [val_transposition_apply]
      simp
    · rw [hl, Equiv.Perm.mul_apply, hs s (by omega)]
      ext
      rw [val_transposition_apply]
      split_ifs <;> simp only at * <;> omega

/-- The resolution word on the first `t + 1` strands transports polynomials and sequence
idempotents by a permutation sending the first strand to strand `t` and fixing the strands
beyond `t`. -/
theorem exists_perm_resolutionIntertwinerWord (t : ℕ) (ht : t < n + 1) :
    ∃ ρ : Equiv.Perm (Fin (n + 1)), ρ 0 = ⟨t, ht⟩ ∧ (∀ s : Fin (n + 1), t < (s : ℕ) → ρ s = s) ∧
      (∀ p : MvPolynomial (Fin (n + 1)) k,
        orderedProdEval y (MvPolynomial.rename ρ p) * resolutionIntertwinerWord P t ht =
          resolutionIntertwinerWord P t ht * orderedProdEval y p) ∧
      ∀ i, resolutionIntertwinerWord P t ht * e i =
        e (i ∘ ⇑ρ⁻¹) * resolutionIntertwinerWord P t ht := by
  obtain ⟨h0, hs⟩ := prod_map_transposition_take_reverse_apply t ht
  refine ⟨_, h0, hs, fun p => ?_, fun i => ?_⟩
  · rw [resolutionIntertwinerWord_eq_prod, resolutionIntertwiner_prod_mul_orderedProdEval]
  · rw [resolutionIntertwinerWord_eq_prod, e_mul_resolutionIntertwiner_prod, Function.comp_assoc,
      Equiv.Perm.coe_inv, Equiv.symm_comp_self, Function.comp_id]

/-- A crossing beyond the word commutes with every factor of it. -/
theorem commute_psi_resolutionIntertwinerWord (t : ℕ) (h : t < n)
    (r : Fin (n - 1)) (hr : t + 1 ≤ r) :
    Commute (psi (P := P) r) (resolutionIntertwinerWord P t h) := by
  rw [resolutionIntertwinerWord_eq_prod]
  apply commute_psi_resolutionIntertwiner_prod
  intro s hs
  simp only [List.mem_reverse, List.mem_take_iff_getElem] at hs
  obtain ⟨j, hj, hjs⟩ := hs
  simp only [List.getElem_finRange] at hjs
  exact Or.inr (by subst s; dsimp; omega)

/-- A crossing on the initial block moves through the descending resolution word to the
corresponding crossing on the block shifted one strand to the right. -/
theorem psi_mul_resolutionIntertwinerWord (t : ℕ) (h : t < n)
    (r : ℕ) (hr : r + 1 < t) :
    psi (P := P) ⟨r, by omega⟩ * resolutionIntertwinerWord P t h =
      resolutionIntertwinerWord P t h * psi ⟨r + 1, by omega⟩ := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht : r + 1 < t
    · rw [resolutionIntertwinerWord_succ, ← mul_assoc,
        (commute_psi_resolutionIntertwiner (P := P)
          (r := ⟨r, by omega⟩) (s := ⟨t, by omega⟩) (Or.inl (by dsimp; omega))).eq,
        mul_assoc, ih (by omega) ht, ← mul_assoc]
    · have ht : t = r + 1 := by omega
      subst t
      rw [resolutionIntertwinerWord_succ, resolutionIntertwinerWord_succ,
        ← mul_assoc, ← mul_assoc,
        psi_mul_resolutionIntertwiner_mul_resolutionIntertwiner r (by omega), mul_assoc,
        (commute_psi_resolutionIntertwinerWord r (by omega) ⟨r + 1, by omega⟩
          (by dsimp; omega)).eq, ← mul_assoc, ← mul_assoc]

/-- The word moves colour idempotents by the inverse cyclic rotation of strands. -/
theorem e_mul_resolutionIntertwinerWord (t : ℕ) (i : Fin (t + 1) → I) :
    e (P := P) i * resolutionIntertwinerWord P t (by omega) =
      resolutionIntertwinerWord P t (by omega) *
        e (i ∘ ((finRotate (t + 1))⁻¹ : Equiv.Perm (Fin (t + 1)))) := by
  rw [resolutionIntertwinerWord_eq_prod_finRange, e_mul_resolutionIntertwiner_prod,
    ← permCoxeterSystem_wordProd, permCoxeterSystem_wordProd_reverse_finRange]

/-- A polynomial moves through the full word by the inverse cyclic rotation of variables. -/
theorem resolutionIntertwinerWord_mul_orderedProdEval (t : ℕ)
    (p : MvPolynomial (Fin (t + 1)) k) :
    resolutionIntertwinerWord P t (by omega) * orderedProdEval y p =
      orderedProdEval y (MvPolynomial.rename
        ((finRotate (t + 1))⁻¹ : Equiv.Perm (Fin (t + 1))) p) *
          resolutionIntertwinerWord P t (by omega) := by
  rw [resolutionIntertwinerWord_eq_prod_finRange, resolutionIntertwiner_prod_mul_orderedProdEval,
    ← permCoxeterSystem_wordProd, permCoxeterSystem_wordProd_reverse_finRange]

/-- Right multiplication by the full resolution word intertwines the actions of two blocks of
length `l` whenever the inverse cyclic rotation carries the second block onto the first, strand by
strand. -/
theorem blockMap_mul_resolutionIntertwinerWord_of_finRotate (t a b l : ℕ) (ha : a + l ≤ t + 1)
    (hb : b + l ≤ t + 1)
    (hab : ∀ r : Fin l, ((finRotate (t + 1))⁻¹ : Equiv.Perm (Fin (t + 1))) ⟨b + r, by omega⟩ =
      ⟨a + r, by omega⟩)
    (z : QuiverHeckeAlgebra P l) :
    blockMap P a l (t + 1) ha z * resolutionIntertwinerWord P t (by omega) =
      resolutionIntertwinerWord P t (by omega) * blockMap P b l (t + 1) hb z := by
  have hz : z ∈ Algebra.adjoin k
      (Set.range (e (P := P) (n := l)) ∪ Set.range y ∪ Set.range psi) := by
    rw [adjoin_range_e_union_range_y_union_range_psi]
    trivial
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with (⟨i, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩
    · apply eq_of_forall_e_mul_eq
      intro j
      have hs : (fun r : Fin l =>
          (j ∘ ((finRotate (t + 1))⁻¹ : Equiv.Perm (Fin (t + 1)))) ⟨b + r, by omega⟩) =
          (fun r : Fin l => j ⟨a + r, by omega⟩) :=
        funext fun r ↦ congrArg j (hab r)
      rw [← mul_assoc, e_mul_blockMap_e, ite_mul, zero_mul, ← mul_assoc,
        e_mul_resolutionIntertwinerWord, mul_assoc, e_mul_blockMap_e, hs]
      split_ifs <;> simp
    · have he := resolutionIntertwinerWord_mul_orderedProdEval (P := P) t
        (MvPolynomial.X ⟨b + r, by omega⟩)
      simpa only [blockMap_y, MvPolynomial.rename_X, orderedProdEval_X, hab r] using he.symm
    · have h := Equiv.Perm.inv_eq_iff_eq.mp (hab ⟨r, by omega⟩)
      simp only [Fin.finRotate_mk (k := a + r) (n := t + 1) (by omega)] at h
      have hba : b + (r : ℕ) = a + r + 1 := congrArg Fin.val h
      simpa only [blockMap_psi, hba] using
        psi_mul_resolutionIntertwinerWord (P := P) (n := t + 1) t (by omega) (a + r) (by omega)
  | algebraMap a => simp [Algebra.commutes]
  | add a b _ha _hb ia ib => simp [add_mul, mul_add, ia, ib]
  | mul a b _ha _hb ia ib => rw [map_mul, map_mul, mul_assoc, ib, ← mul_assoc, ia, mul_assoc]

/-- Right multiplication by the full resolution word intertwines the two block actions.
This is the block-linearity identity for the reverse cyclotomic resolution map. -/
theorem blockMap_mul_resolutionIntertwinerWord (t : ℕ) (z : QuiverHeckeAlgebra P t) :
    blockMap P 0 t (t + 1) (by omega) z * resolutionIntertwinerWord P t (by omega) =
      resolutionIntertwinerWord P t (by omega) * blockMap P 1 t (t + 1) (by omega) z :=
  blockMap_mul_resolutionIntertwinerWord_of_finRotate t 0 1 t _ _ (fun r ↦ by
    simp only [Nat.zero_add, Nat.add_comm 1]
    exact Fin.finRotate_inv_mk (by omega)) z

/-- A sequence idempotent on the initial block moves through the word to the shifted block. -/
theorem blockMap_e_mul_resolutionIntertwinerWord (t : ℕ) (i : Fin t → I) :
    blockMap P 0 t (t + 1) (by omega) (e i) *
        resolutionIntertwinerWord P t (by omega) =
      resolutionIntertwinerWord P t (by omega) *
        blockMap P 1 t (t + 1) (by omega) (e i) :=
  blockMap_mul_resolutionIntertwinerWord t (e i)

/-- A dot on the initial block moves through the word to the shifted block. -/
theorem y_mul_resolutionIntertwinerWord (t : ℕ) (r : Fin t) :
    y (P := P) (n := t + 1) ⟨r, by omega⟩ *
        resolutionIntertwinerWord P t (by omega) =
      resolutionIntertwinerWord P t (by omega) * y ⟨1 + r, by omega⟩ := by
  simpa only [blockMap_y, Nat.zero_add] using
    blockMap_mul_resolutionIntertwinerWord (P := P) t (y r)

/-- The last strand moves through the word to the first strand: right multiplication by the word
intertwines the one-strand blocks at the two ends. -/
theorem blockMap_last_mul_resolutionIntertwinerWord (t : ℕ) (z : QuiverHeckeAlgebra P 1) :
    blockMap P t 1 (t + 1) (by omega) z * resolutionIntertwinerWord P t (by omega) =
      resolutionIntertwinerWord P t (by omega) * blockMap P 0 1 (t + 1) (by omega) z :=
  blockMap_mul_resolutionIntertwinerWord_of_finRotate t t 0 1 _ _ (fun r ↦ by
    rw [Fin.fin_one_eq_zero r]
    exact Fin.finRotate_symm_zero) z

end TauCeti.KLR.QuiverHeckeAlgebra
