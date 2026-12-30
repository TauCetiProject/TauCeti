/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation
public import Mathlib.LinearAlgebra.TensorProduct.Opposite

import Mathlib.Tactic.NoncommRing
import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

/-!
# Diagram reflections of the quiver Hecke algebra

The quiver Hecke algebra `TauCeti.KLR.QuiverHeckeAlgebra P n` has two commuting involutive
symmetries, both defined for all parameters over every commutative coefficient ring.

* Reflection across a horizontal line fixes every sequence idempotent, dot and crossing and
  reverses multiplication. It is the anti-involution `ω`, bundled as an algebra equivalence
  `QuiverHeckeAlgebra.reverseOpEquiv` with the opposite algebra.
* Reflection across a vertical line reverses the order of the strands: it sends `e i` to
  `e (i ∘ Fin.rev)`, `y r` to `y r.rev`, and `psi r` to `-psi r.rev`. This is the automorphism
  `QuiverHeckeAlgebra.strandRevEquiv`, for the same parameters.

The sign in the strand reversal compensates for the two sign changes caused by reversing the
strands: the two dot–crossing relations are exchanged, with the roles of the dots on either side
of the crossing swapped, and the left side of the braid relation changes sign. The braid defect
is preserved because the divided difference of `Q` is symmetric in its two outer variables
(`MvPolynomial.rename_swap_firstDividedDifference`), and the quadratic relation because
`Q i j (u,v) = Q j i (v,u)`.

Horizontal reflection on a tensor product is bundled as `QuiverHeckeAlgebra.tensorReverseOpEquiv`;
`QuiverHeckeAlgebra.tensorReverse` is its linear view after taking `MulOpposite.unop`.

Both symmetries are first proved at the level of `QuiverHeckeAlgebra.Relations`, for generator
families in any algebra, so they also transport representations.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1, for the two diagram reflections.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for the relations.
* The construction adapts `TauCeti.NilHeckeAlgebra.reverseOpEquiv` and
  `TauCeti.NilHeckeAlgebra.strandRevEquiv` (`TauCeti/Algebra/NilHecke/Symmetries.lean`).
* The opposite-algebra construction follows `TauCeti.InfiniteTypeAHeckeAlgebra.reverseOpEquiv`,
  and the strand reversal follows `TauCeti.TypeAHeckeAlgebra.strandRevEquiv`.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open MulOpposite

variable {I : Type*}

section Indices

variable {n : ℕ}

/-- The mirror of the right strand of crossing `r` is the left strand of the mirror crossing. -/
private theorem rev_mk_succ (r : Fin (n - 1)) (h : (r : ℕ) + 1 < n) :
    (⟨r + 1, h⟩ : Fin n).rev = ⟨r.rev, by have := r.rev.isLt; omega⟩ := by
  simpa only [BraidGroup.mk_eq_strand, BraidGroup.mk_eq_strandSucc] using
    (BraidGroup.strand_rev r).symm

/-- The mirror of the left strand of crossing `r` is the right strand of the mirror crossing. -/
private theorem rev_mk (r : Fin (n - 1)) (h : (r : ℕ) < n) :
    (⟨r, h⟩ : Fin n).rev = ⟨r.rev + 1, by have := r.rev.isLt; omega⟩ := by
  simpa only [BraidGroup.mk_eq_strand, BraidGroup.mk_eq_strandSucc] using
    (BraidGroup.strandSucc_rev r).symm

/-- The mirror of the left strand of the mirror crossing is the right strand of crossing `r`. -/
private theorem rev_mk_rev (r : Fin (n - 1)) (h : (r.rev : ℕ) < n) :
    (⟨r.rev, h⟩ : Fin n).rev = ⟨r + 1, by omega⟩ := by
  simpa only [Fin.rev_rev] using (congrArg Fin.rev (rev_mk_succ r (by omega))).symm

/-- The mirror of the right strand of the mirror crossing is the left strand of crossing `r`. -/
private theorem rev_mk_rev_succ (r : Fin (n - 1)) (h : (r.rev : ℕ) + 1 < n) :
    (⟨r.rev + 1, h⟩ : Fin n).rev = ⟨r, by omega⟩ := by
  simpa only [Fin.rev_rev] using (congrArg Fin.rev (rev_mk r (by omega))).symm

/-- The three transpositions in either braid word compose to the transposition of the
outer strands. -/
private theorem comp_swap_braid (i : Fin n → I) {r s : Fin (n - 1)} (hr : (r : ℕ) + 1 = s) :
    ((i ∘ Equiv.swap ⟨s, by omega⟩ ⟨s + 1, by omega⟩) ∘ Equiv.swap ⟨r, by omega⟩
        ⟨r + 1, by omega⟩) ∘ Equiv.swap ⟨s, by omega⟩ ⟨s + 1, by omega⟩ =
      i ∘ Equiv.swap ⟨r, by omega⟩ ⟨s + 1, by omega⟩ ∧
    ((i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) ∘ Equiv.swap ⟨s, by omega⟩
        ⟨s + 1, by omega⟩) ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩ =
      i ∘ Equiv.swap ⟨r, by omega⟩ ⟨s + 1, by omega⟩ := by
  have hrs : (⟨r + 1, by omega⟩ : Fin n) = ⟨s, by omega⟩ := Fin.ext hr
  simp only [hrs, Function.comp_assoc, ← Equiv.Perm.coe_mul]
  have hfirst :
      Equiv.swap (⟨s, by omega⟩ : Fin n) ⟨s + 1, by omega⟩ *
        Equiv.swap ⟨r, by omega⟩ ⟨s, by omega⟩ *
        Equiv.swap ⟨s, by omega⟩ ⟨s + 1, by omega⟩ =
      Equiv.swap ⟨r, by omega⟩ ⟨s + 1, by omega⟩ := by
    rw [Equiv.swap_mul_swap_mul_swap (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega), Equiv.swap_comm]
  rw [TauCeti.swap_braid (by simp [Fin.ext_iff]; omega)
    (by simp [Fin.ext_iff])]
  exact ⟨congrArg (fun σ : Equiv.Perm (Fin n) => i ∘ σ) hfirst,
    congrArg (fun σ : Equiv.Perm (Fin n) => i ∘ σ) hfirst⟩

/-- Reversing the strands conjugates the transposition of crossing `r` to the mirror one. -/
private theorem comp_rev_comp_swap (i : Fin n → I) (r : Fin (n - 1)) :
    (i ∘ Fin.rev) ∘ Equiv.swap ⟨r.rev, by have := r.rev.isLt; omega⟩
        ⟨r.rev + 1, by have := r.rev.isLt; omega⟩ =
      (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) ∘ Fin.rev := by
  have he := BraidGroup.revPerm_mul_transposition r.rev
  rw [BraidGroup.transposition_eq_swap, BraidGroup.transposition_eq_swap, Fin.rev_rev] at he
  ext t
  simpa only [Equiv.Perm.mul_apply, Fin.revPerm_apply, BraidGroup.mk_eq_strand,
    BraidGroup.mk_eq_strandSucc, Function.comp_apply] using
    congrArg i (DFunLike.congr_fun he t)

end Indices

variable {k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

section Relations

variable {B : Type*} [Ring B] [Algebra k B]
  {E : (Fin n → I) → B} {Y : Fin n → B} {Ψ : Fin (n - 1) → B}

/-- A crossing moves to the left of a sequence idempotent by exchanging two colours. -/
private theorem Relations.e_mul_psi (h : Relations (P := P) E Y Ψ) (r : Fin (n - 1))
    (i : Fin n → I) :
    E i * Ψ r = Ψ r * E (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) := by
  rw [h.crossing_idempotent]
  simp only [Function.comp_def, Equiv.swap_apply_self]

/-- A dot to the left of a crossing moves to the left of a sequence idempotent by exchanging two
colours. -/
private theorem Relations.e_mul_y_mul_psi_comm (h : Relations (P := P) E Y Ψ) (r : Fin (n - 1))
    (a : Fin n) (i : Fin n → I) :
    E i * (Y a * Ψ r) = Y a * Ψ r * E (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) := by
  rw [← mul_assoc, ← h.dot_idempotent, mul_assoc, h.e_mul_psi, mul_assoc]

/-- A dot to the right of a crossing moves to the left of a sequence idempotent by exchanging two
colours. -/
private theorem Relations.e_mul_psi_mul_y_comm (h : Relations (P := P) E Y Ψ) (r : Fin (n - 1))
    (a : Fin n) (i : Fin n → I) :
    E i * (Ψ r * Y a) = Ψ r * Y a * E (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) := by
  rw [← mul_assoc, h.e_mul_psi, mul_assoc, ← h.dot_idempotent, mul_assoc]

omit [Fintype I] in
/-- A dot–crossing relation at the exchanged sequence idempotent, whose two sides both move past
the idempotent, holds with the original idempotent on the left. -/
private theorem e_mul_eq_add_ite (r : Fin (n - 1)) (i : Fin n → I) {a b : B}
    (ha : E i * a = a * E (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩))
    (hb : E i * b = b * E (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩))
    (hab : a * E (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) =
      (b + if i ⟨r + 1, by omega⟩ = i ⟨r, by omega⟩ then 1 else 0) *
        E (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩)) :
    E i * a = E i * (b + if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) := by
  rw [ha, hab, add_mul, mul_add, hb]
  by_cases hc : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩
  · simp [hc, (funext (Equiv.apply_swap_eq_self hc) :
      i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩ = i)]
  · simp [hc, Ne.symm hc]

/-- The first dot–crossing relation with the sequence idempotent on the left. -/
private theorem Relations.e_mul_y_mul_psi (h : Relations (P := P) E Y Ψ) (r : Fin (n - 1))
    (i : Fin n → I) :
    E i * Y ⟨r + 1, by omega⟩ * Ψ r =
      E i * (Ψ r * Y ⟨r, by omega⟩ +
        if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) := by
  have hy := h.y_mul_psi r (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩)
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hy
  rw [mul_assoc]
  exact e_mul_eq_add_ite r i (h.e_mul_y_mul_psi_comm r _ i) (h.e_mul_psi_mul_y_comm r _ i) hy

/-- The second dot–crossing relation with the sequence idempotent on the left. -/
private theorem Relations.e_mul_psi_mul_y (h : Relations (P := P) E Y Ψ) (r : Fin (n - 1))
    (i : Fin n → I) :
    E i * Ψ r * Y ⟨r + 1, by omega⟩ =
      E i * (Y ⟨r, by omega⟩ * Ψ r +
        if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) := by
  have hy := h.psi_mul_y r (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩)
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hy
  rw [mul_assoc]
  exact e_mul_eq_add_ite r i (h.e_mul_psi_mul_y_comm r _ i) (h.e_mul_y_mul_psi_comm r _ i) hy

/-- A crossing moves to the left of a sequence idempotent inside a longer product. -/
private theorem Relations.e_mul_psi_mul (h : Relations (P := P) E Y Ψ) (r : Fin (n - 1))
    (i : Fin n → I) (x : B) :
    E i * (Ψ r * x) = Ψ r * (E (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) * x) := by
  rw [← mul_assoc, h.e_mul_psi, mul_assoc]

/-- A sequence idempotent commutes with every ordered evaluation at dots. -/
private theorem Relations.commute_e_orderedProdEval (h : Relations (P := P) E Y Ψ) {m : ℕ}
    (i : Fin n → I) (a : Fin m → Fin n) (p : MvPolynomial (Fin m) k) :
    Commute (E i) (orderedProdEval (Y ∘ a) p) :=
  commute_orderedProdEval (fun b => (h.dot_idempotent (a b) i).symm) p

/-- The braid words move to the left of a sequence idempotent by exchanging its outer colours. -/
private theorem Relations.e_mul_braid (h : Relations (P := P) E Y Ψ) {r s : Fin (n - 1)}
    (hr : (r : ℕ) + 1 = s) (i : Fin n → I) :
    E i * (Ψ s * Ψ r * Ψ s - Ψ r * Ψ s * Ψ r) =
      (Ψ s * Ψ r * Ψ s - Ψ r * Ψ s * Ψ r) *
        E (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨s + 1, by omega⟩) := by
  obtain ⟨h₁, h₂⟩ := comp_swap_braid i hr
  have k₁ : E i * (Ψ s * Ψ r * Ψ s) = Ψ s * Ψ r * Ψ s *
      E (((i ∘ Equiv.swap ⟨s, by omega⟩ ⟨s + 1, by omega⟩) ∘ Equiv.swap ⟨r, by omega⟩
        ⟨r + 1, by omega⟩) ∘ Equiv.swap ⟨s, by omega⟩ ⟨s + 1, by omega⟩) := by
    simp only [mul_assoc, h.e_mul_psi_mul, h.e_mul_psi]
  have k₂ : E i * (Ψ r * Ψ s * Ψ r) = Ψ r * Ψ s * Ψ r *
      E (((i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) ∘ Equiv.swap ⟨s, by omega⟩
        ⟨s + 1, by omega⟩) ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) := by
    simp only [mul_assoc, h.e_mul_psi_mul, h.e_mul_psi]
  rw [mul_sub, sub_mul, k₁, k₂, h₁, h₂]

/-- The quadratic relation with the sequence idempotent on the left. -/
private theorem Relations.e_mul_psi_mul_psi (h : Relations (P := P) E Y Ψ) (r : Fin (n - 1))
    (i : Fin n → I) :
    E i * Ψ r * Ψ r = E i * orderedProdEval (Y ∘ ![⟨r, by omega⟩, ⟨r + 1, by omega⟩])
      (P.Q (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) := by
  have hY : (Y ∘ ![⟨r, by omega⟩, ⟨r + 1, by omega⟩] : Fin 2 → B) =
      ![Y ⟨r, by omega⟩, Y ⟨r + 1, by omega⟩] :=
    (FinVec.map_eq ..).symm
  rw [h.e_mul_psi, mul_assoc, h.e_mul_psi]
  simp only [Function.comp_assoc,
    Function.Involutive.comp_self (Equiv.swap_apply_self (α := Fin n) _ _), Function.comp_id]
  rw [← mul_assoc, h.quadratic, ← hY, (h.commute_e_orderedProdEval i _ _).eq]

/-- The braid relation with the sequence idempotent on the left. -/
private theorem Relations.e_mul_braid_eq (h : Relations (P := P) E Y Ψ) {r s : Fin (n - 1)}
    (hr : (r : ℕ) + 1 = s) (i : Fin n → I) :
    E i * (Ψ s * Ψ r * Ψ s - Ψ r * Ψ s * Ψ r) =
      if i ⟨r, by omega⟩ = i ⟨s + 1, by omega⟩ then
        E i * orderedProdEval (Y ∘ ![⟨r, by omega⟩, ⟨s + 1, by omega⟩, ⟨s, by omega⟩])
          (P.braidPolynomial (i ⟨r, by omega⟩) (i ⟨s, by omega⟩))
      else 0 := by
  have hY : (Y ∘ ![⟨r, by omega⟩, ⟨s + 1, by omega⟩, ⟨s, by omega⟩] : Fin 3 → B) =
      ![Y ⟨r, by omega⟩, Y ⟨s + 1, by omega⟩, Y ⟨s, by omega⟩] :=
    (FinVec.map_eq ..).symm
  rw [h.e_mul_braid hr, h.braid hr]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  by_cases hc : i ⟨r, by omega⟩ = i ⟨s + 1, by omega⟩
  · have hs : Equiv.swap (⟨r, by omega⟩ : Fin n) ⟨s + 1, by omega⟩ ⟨s, by omega⟩ =
        ⟨s, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff])
    rw [ite_eq_left hc.symm, ite_eq_left hc, hs,
      (funext (Equiv.apply_swap_eq_self hc) : i ∘ Equiv.swap _ _ = i), hc, ← hY,
      (h.commute_e_orderedProdEval i _ _).eq]
  · rw [ite_eq_right (Ne.symm hc), ite_eq_right hc]

/-- Reversing multiplication preserves the quiver Hecke relations, with the same generators.
The two dot–crossing relations are exchanged. -/
theorem Relations.op (h : Relations (P := P) E Y Ψ) :
    Relations (P := P) (fun i => op (E i)) (fun r => op (Y r)) (fun r => op (Ψ r)) where
  idempotents i j := by
    rw [← op_mul, h.idempotents]
    split_ifs with h₁ h₂ h₂ <;> simp_all
  sum_idempotents := by rw [← Finset.op_sum, h.sum_idempotents, op_one]
  dot_idempotent r i := by rw [← op_mul, ← op_mul, h.dot_idempotent]
  crossing_idempotent r i := by
    rw [← op_mul, ← op_mul, h.crossing_idempotent]
    simp only [Function.comp_def, Equiv.swap_apply_self]
  dots r s := by rw [← op_mul, ← op_mul, h.dots]
  distant_dot r s h₀ h₁ := by rw [← op_mul, ← op_mul, h.distant_dot r s h₀ h₁]
  distant_crossing hr := by rw [← op_mul, ← op_mul, h.distant_crossing hr]
  psi_mul_y r i := unop_injective <| by
    simpa [mul_assoc, apply_ite unop] using h.e_mul_y_mul_psi r i
  y_mul_psi r i := unop_injective <| by
    simpa [mul_assoc, apply_ite unop] using h.e_mul_psi_mul_y r i
  quadratic r i := unop_injective <| by
    have hv : (![MulOpposite.op (Y ⟨r, by omega⟩), MulOpposite.op (Y ⟨r + 1, by omega⟩)] :
        Fin 2 → Bᵐᵒᵖ) = fun a => MulOpposite.op ((Y ∘ ![⟨r, by omega⟩, ⟨r + 1, by omega⟩]) a) :=
      FinVec.map_eq (fun c => MulOpposite.op (Y c)) ![_, _]
    rw [hv, orderedProdEval_op_of_pairwise_commute (x := Y ∘ ![⟨r, by omega⟩, ⟨r + 1, by omega⟩])
      (fun a b _ => h.dots _ _)]
    simpa only [unop_mul, unop_op, ← mul_assoc] using h.e_mul_psi_mul_psi r i
  braid {r s} hr i := unop_injective <| by
    have hv : (![MulOpposite.op (Y ⟨r, by omega⟩), MulOpposite.op (Y ⟨s + 1, by omega⟩),
        MulOpposite.op (Y ⟨s, by omega⟩)] : Fin 3 → Bᵐᵒᵖ) =
        fun a => MulOpposite.op ((Y ∘ ![⟨r, by omega⟩, ⟨s + 1, by omega⟩, ⟨s, by omega⟩]) a) :=
      FinVec.map_eq (fun c => MulOpposite.op (Y c)) ![_, _, _]
    rw [hv, orderedProdEval_op_of_pairwise_commute
      (x := Y ∘ ![⟨r, by omega⟩, ⟨s + 1, by omega⟩, ⟨s, by omega⟩]) (fun a b _ => h.dots _ _)]
    simpa only [unop_mul, unop_sub, unop_op, apply_ite unop, unop_zero, ← mul_assoc] using
      h.e_mul_braid_eq hr i

omit [Fintype I] in
/-- Negating the crossing turns a dot–crossing relation at a reversed sequence idempotent into
the opposite dot–crossing relation. -/
private theorem neg_mul_e_rev_eq (r : Fin (n - 1)) (i : Fin n → I) {a b : B}
    (h : a * E (i ∘ Fin.rev) =
      (b + if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) * E (i ∘ Fin.rev)) :
    -b * E (i ∘ Fin.rev) =
      (-a + if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) * E (i ∘ Fin.rev) := by
  rw [add_mul, neg_mul, neg_mul, h, add_mul]
  abel

/-- The first dot–crossing relation for the strand-reversed generators. -/
private theorem Relations.strandRev_psi_mul_y (h : Relations (P := P) E Y Ψ) (r : Fin (n - 1))
    (i : Fin n → I) :
    -Ψ r.rev * Y (⟨r + 1, by omega⟩ : Fin n).rev * E (i ∘ Fin.rev) =
      (Y (⟨r, by omega⟩ : Fin n).rev * -Ψ r.rev +
        if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) * E (i ∘ Fin.rev) := by
  have hy := h.y_mul_psi r.rev (i ∘ Fin.rev)
  simp only [Function.comp_apply, rev_mk_rev, rev_mk_rev_succ,
    @eq_comm _ (i ⟨r + 1, by omega⟩)] at hy
  rw [rev_mk_succ, rev_mk, neg_mul, mul_neg]
  exact neg_mul_e_rev_eq r i hy

/-- The second dot–crossing relation for the strand-reversed generators. -/
private theorem Relations.strandRev_y_mul_psi (h : Relations (P := P) E Y Ψ) (r : Fin (n - 1))
    (i : Fin n → I) :
    Y (⟨r + 1, by omega⟩ : Fin n).rev * -Ψ r.rev * E (i ∘ Fin.rev) =
      (-Ψ r.rev * Y (⟨r, by omega⟩ : Fin n).rev +
        if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) * E (i ∘ Fin.rev) := by
  have hy := h.psi_mul_y r.rev (i ∘ Fin.rev)
  simp only [Function.comp_apply, rev_mk_rev, rev_mk_rev_succ,
    @eq_comm _ (i ⟨r + 1, by omega⟩)] at hy
  rw [rev_mk_succ, rev_mk, neg_mul, mul_neg]
  exact neg_mul_e_rev_eq r i hy

/-- The quadratic relation for the strand-reversed generators. It uses
`Q i j (u,v) = Q j i (v,u)`. -/
private theorem Relations.strandRev_quadratic (h : Relations (P := P) E Y Ψ) (r : Fin (n - 1))
    (i : Fin n → I) :
    -Ψ r.rev * -Ψ r.rev * E (i ∘ Fin.rev) =
      orderedProdEval ![Y (⟨r, by omega⟩ : Fin n).rev, Y (⟨r + 1, by omega⟩ : Fin n).rev]
        (P.Q (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) * E (i ∘ Fin.rev) := by
  rw [neg_mul_neg, h.quadratic, rev_mk, rev_mk_succ]
  simp only [Function.comp_apply, rev_mk_rev, rev_mk_rev_succ]
  let a : Fin 2 → Fin n := ![⟨r.rev, by have := r.rev.isLt; omega⟩,
    ⟨r.rev + 1, by have := r.rev.isLt; omega⟩]
  have hY : Y ∘ a =
      ![Y ⟨r.rev, by have := r.rev.isLt; omega⟩,
        Y ⟨r.rev + 1, by have := r.rev.isLt; omega⟩] := (FinVec.map_eq ..).symm
  rw [← P.rename_swap_Q, ← hY,
    orderedProdEval_rename_of_pairwise_commute (x := Y ∘ a) (fun b c _ => h.dots _ _),
    hY, Matrix.cons_cons_comp_swap_zero_one]

/-- The braid relation for the strand-reversed generators. It uses the symmetry of the braid
polynomial in its two outer variables. -/
private theorem Relations.strandRev_braid (h : Relations (P := P) E Y Ψ) {r s : Fin (n - 1)}
    (hr : (r : ℕ) + 1 = s) (i : Fin n → I) :
    (-Ψ s.rev * -Ψ r.rev * -Ψ s.rev - -Ψ r.rev * -Ψ s.rev * -Ψ r.rev) * E (i ∘ Fin.rev) =
      if i ⟨r, by omega⟩ = i ⟨s + 1, by omega⟩ then
        orderedProdEval ![Y (⟨r, by omega⟩ : Fin n).rev, Y (⟨s + 1, by omega⟩ : Fin n).rev,
          Y (⟨s, by omega⟩ : Fin n).rev]
          (P.braidPolynomial (i ⟨r, by omega⟩) (i ⟨s, by omega⟩)) * E (i ∘ Fin.rev)
      else 0 := by
  have hs : (s.rev : ℕ) + 1 = r.rev := by simp only [Fin.val_rev]; omega
  have hw : -Ψ s.rev * -Ψ r.rev * -Ψ s.rev - -Ψ r.rev * -Ψ s.rev * -Ψ r.rev =
      Ψ r.rev * Ψ s.rev * Ψ r.rev - Ψ s.rev * Ψ r.rev * Ψ s.rev := by
    noncomm_ring
  have h₁ : (⟨s, by omega⟩ : Fin n).rev = ⟨r.rev, by have := r.rev.isLt; omega⟩ := by
    have hrs : (⟨r + 1, by omega⟩ : Fin n) = ⟨s, by omega⟩ := Fin.ext hr
    simpa only [hrs] using rev_mk_succ r (by omega)
  have h₂ : (⟨r.rev, by have := r.rev.isLt; omega⟩ : Fin n).rev = ⟨s, by omega⟩ := by
    simpa only [Fin.rev_rev] using (congrArg Fin.rev h₁).symm
  rw [hw, h.braid hs (i ∘ Fin.rev), rev_mk, rev_mk_succ, h₁]
  simp only [Function.comp_apply, rev_mk_rev, rev_mk_rev_succ, h₂]
  by_cases hc : i ⟨r, by omega⟩ = i ⟨s + 1, by omega⟩
  · let a : Fin 3 → Fin n := ![⟨s.rev, by have := s.rev.isLt; omega⟩,
      ⟨r.rev + 1, by have := r.rev.isLt; omega⟩, ⟨r.rev, by have := r.rev.isLt; omega⟩]
    have hY : Y ∘ a =
        ![Y ⟨s.rev, by have := s.rev.isLt; omega⟩,
          Y ⟨r.rev + 1, by have := r.rev.isLt; omega⟩,
          Y ⟨r.rev, by have := r.rev.isLt; omega⟩] := (FinVec.map_eq ..).symm
    rw [ite_eq_left hc.symm, ite_eq_left hc, ← hc,
      ← Matrix.cons_cons_comp_swap_zero_one (Y ⟨s.rev, by have := s.rev.isLt; omega⟩),
      ← hY,
      ← orderedProdEval_rename_of_pairwise_commute (x := Y ∘ a) (fun b c _ => h.dots _ _),
      P.braidPolynomial_def, MvPolynomial.rename_swap_firstDividedDifference, hY]
  · rw [ite_eq_right (Ne.symm hc), ite_eq_right hc]

/-- Reversing the strands, and negating crossings, preserves the quiver Hecke relations. -/
theorem Relations.strandRev (h : Relations (P := P) E Y Ψ) :
    Relations (P := P) (fun i => E (i ∘ Fin.rev)) (fun a => Y a.rev) (fun r => -Ψ r.rev) where
  idempotents i j := by
    simp only [h.idempotents, (Fin.rev_surjective.injective_comp_right (γ := I)).eq_iff]
  sum_idempotents := by
    rw [← h.sum_idempotents]
    exact Fintype.sum_bijective (· ∘ Fin.rev)
      (Function.Involutive.bijective fun i => by ext; simp) _ _ fun _ => rfl
  dot_idempotent r i := h.dot_idempotent r.rev (i ∘ Fin.rev)
  crossing_idempotent r i := by
    rw [neg_mul, mul_neg, h.crossing_idempotent, comp_rev_comp_swap]
  dots r s := h.dots r.rev s.rev
  distant_dot r s h₀ h₁ := by
    rw [neg_mul, mul_neg, h.distant_dot r.rev s.rev (by simp only [Fin.val_rev]; omega)
      (by simp only [Fin.val_rev]; omega)]
  distant_crossing {r s} hr := by
    rw [neg_mul_neg, neg_mul_neg,
      h.distant_crossing (r := s.rev) (s := r.rev) (by simp only [Fin.val_rev]; omega)]
  psi_mul_y := h.strandRev_psi_mul_y
  y_mul_psi := h.strandRev_y_mul_psi
  quadratic := h.strandRev_quadratic
  braid := h.strandRev_braid

end Relations

section Horizontal

private def reverseOpHom : QuiverHeckeAlgebra P n →ₐ[k] (QuiverHeckeAlgebra P n)ᵐᵒᵖ :=
  lift (fun i => op (e i)) (fun r => op (y r)) (fun r => op (psi r)) relations.op

private theorem reverseOpHom_comp_self :
    (AlgHom.opComm (reverseOpHom (P := P) (n := n))).comp reverseOpHom = AlgHom.id k _ :=
  hom_ext (fun i => by simp [AlgHom.opComm_apply_apply, reverseOpHom])
    (fun r => by simp [AlgHom.opComm_apply_apply, reverseOpHom])
    (fun r => by simp [AlgHom.opComm_apply_apply, reverseOpHom])

variable (P n) in
/-- Horizontal diagram reflection: the anti-involution `ω` fixing every sequence idempotent,
dot and crossing, bundled as an algebra equivalence with the opposite algebra. -/
def reverseOpEquiv : QuiverHeckeAlgebra P n ≃ₐ[k] (QuiverHeckeAlgebra P n)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom reverseOpHom (AlgHom.opComm reverseOpHom)
    (AlgHom.ext fun a => unop_injective <| by
      simpa [AlgHom.opComm_apply_apply] using
        AlgHom.congr_fun (reverseOpHom_comp_self (P := P) (n := n)) (unop a))
    reverseOpHom_comp_self

/-- Horizontal reflection fixes each sequence idempotent. -/
@[simp]
theorem reverseOpEquiv_e (i : Fin n → I) : reverseOpEquiv P n (e i) = op (e i) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_apply, reverseOpHom]

/-- Horizontal reflection fixes each dot. -/
@[simp]
theorem reverseOpEquiv_y (r : Fin n) : reverseOpEquiv P n (y r) = op (y r) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_apply, reverseOpHom]

/-- Horizontal reflection fixes each crossing. -/
@[simp]
theorem reverseOpEquiv_psi (r : Fin (n - 1)) : reverseOpEquiv P n (psi r) = op (psi r) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_apply, reverseOpHom]

/-- Swapping the opposite algebra across horizontal reflection gives its inverse. -/
@[simp]
theorem reverseOpEquiv_opComm :
    AlgEquiv.opComm (reverseOpEquiv P n) = (reverseOpEquiv P n).symm :=
  AlgEquiv.ext fun _ => by
    simp [reverseOpEquiv, AlgEquiv.opComm_apply_apply, AlgEquiv.ofAlgHom_symm,
      AlgEquiv.ofAlgHom_apply, AlgHom.opComm_apply_apply]

/-- The inverse equivalence is horizontal reflection read in the opposite algebra. -/
@[simp]
theorem reverseOpEquiv_symm_apply (a : (QuiverHeckeAlgebra P n)ᵐᵒᵖ) :
    (reverseOpEquiv P n).symm a = unop (reverseOpEquiv P n (unop a)) := by
  rw [← reverseOpEquiv_opComm, AlgEquiv.opComm_apply_apply]

/-- Reflecting twice restores the original element. -/
@[simp]
theorem reverseOpEquiv_unop_reverseOpEquiv (a : QuiverHeckeAlgebra P n) :
    reverseOpEquiv P n (unop (reverseOpEquiv P n a)) = op a := by
  simpa only [reverseOpEquiv_symm_apply, unop_op] using
    (reverseOpEquiv P n).apply_symm_apply (op a)

/-- Horizontal reflection reverses a product of crossings:
`ω(ψ_{r₁} ⋯ ψ_{rₗ}) = ψ_{rₗ} ⋯ ψ_{r₁}`. -/
@[simp]
theorem unop_reverseOpEquiv_psi_prod (w : List (Fin (n - 1))) :
    unop (reverseOpEquiv P n (w.map psi).prod) = (w.map psi).reverse.prod := by
  rw [unop_map_list_prod, List.map_map]
  simp only [Function.comp_def, reverseOpEquiv_psi, unop_op]

/-- Horizontal reflection fixes a power of a dot multiplied by a sequence idempotent. -/
theorem unop_reverseOpEquiv_y_pow_mul_e (r : Fin n) (m : ℕ) (i : Fin n → I) :
    unop (reverseOpEquiv P n (y r ^ m * e i)) = y r ^ m * e i := by
  simp [← ((commute_y_e r i).pow_left m).eq]

open scoped TensorProduct

variable (P) in
/-- Horizontal reflection of both tensor factors, bundled as an algebra equivalence with the
opposite tensor algebra. -/
def tensorReverseOpEquiv (n m : ℕ) :
    QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m ≃ₐ[k]
      (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)ᵐᵒᵖ :=
  (Algebra.TensorProduct.congr (reverseOpEquiv P n) (reverseOpEquiv P m)).trans
    (Algebra.TensorProduct.opAlgEquiv k k _ _)

@[simp]
theorem tensorReverseOpEquiv_tmul {n m : ℕ}
    (z : QuiverHeckeAlgebra P n) (w : QuiverHeckeAlgebra P m) :
    tensorReverseOpEquiv P n m (z ⊗ₜ[k] w) =
      op (unop (reverseOpEquiv P n z) ⊗ₜ[k] unop (reverseOpEquiv P m w)) := by
  simp [tensorReverseOpEquiv]

variable (P) in
/-- Horizontal reflection `x ⊗ x′ ↦ ω(x) ⊗ ω(x′)` of both tensor factors, as a `k`-linear
equivalence of `Rₙ ⊗ Rₘ`. The algebra anti-equivalence is `tensorReverseOpEquiv`. -/
def tensorReverse (n m : ℕ) :
    QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m ≃ₗ[k]
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m :=
  (tensorReverseOpEquiv P n m).toLinearEquiv.trans (opLinearEquiv k).symm

/-- The linear reflection is the algebra anti-equivalence followed by `unop`. -/
theorem tensorReverse_apply {n m : ℕ}
    (x : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    tensorReverse P n m x = unop (tensorReverseOpEquiv P n m x) := by
  rfl

@[simp]
theorem tensorReverse_tmul {n m : ℕ} (z : QuiverHeckeAlgebra P n) (w : QuiverHeckeAlgebra P m) :
    tensorReverse P n m (z ⊗ₜ[k] w) =
      unop (reverseOpEquiv P n z) ⊗ₜ[k] unop (reverseOpEquiv P m w) := by
  simp [tensorReverse]

/-- Horizontal reflection of both tensor factors preserves the unit. -/
@[simp]
theorem tensorReverse_one {n m : ℕ} : tensorReverse P n m 1 = 1 := by
  simp only [tensorReverse_apply, map_one, unop_one]

/-- Horizontal reflection of both tensor factors reverses multiplication. -/
@[simp]
theorem tensorReverse_mul {n m : ℕ}
    (x y : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    tensorReverse P n m (x * y) = tensorReverse P n m y * tensorReverse P n m x := by
  simp only [tensorReverse_apply, map_mul, unop_mul]

/-- Reflecting both tensor factors twice is the identity. -/
@[simp]
theorem tensorReverse_tensorReverse {n m : ℕ}
    (x : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    tensorReverse P n m (tensorReverse P n m x) = x := by
  have h : (tensorReverse P n m).toLinearMap.comp (tensorReverse P n m).toLinearMap =
      LinearMap.id := TensorProduct.ext' fun z w ↦ by simp
  exact LinearMap.congr_fun h x

/-- Horizontal reflection of both tensor factors is its own inverse. -/
@[simp]
theorem tensorReverse_symm {n m : ℕ} :
    (tensorReverse P n m).symm = tensorReverse P n m :=
  LinearEquiv.toEquiv_injective <|
    Function.Involutive.symm_eq_self_of_involutive _ tensorReverse_tensorReverse

end Horizontal

section Vertical

private def strandRevHom : QuiverHeckeAlgebra P n →ₐ[k] QuiverHeckeAlgebra P n :=
  lift (fun i => e (i ∘ Fin.rev)) (fun a => y a.rev) (fun r => -psi r.rev) relations.strandRev

private theorem strandRevHom_comp_self :
    (strandRevHom (P := P) (n := n)).comp strandRevHom = AlgHom.id k _ :=
  hom_ext (fun i => by simp [strandRevHom, Function.comp_def])
    (fun r => by simp [strandRevHom]) (fun r => by simp [strandRevHom])

variable (P n) in
/-- Vertical diagram reflection: reversal of the strand order, with a minus sign on crossings
so that the dot–crossing relations are preserved. -/
def strandRevEquiv : QuiverHeckeAlgebra P n ≃ₐ[k] QuiverHeckeAlgebra P n :=
  AlgEquiv.ofAlgHom strandRevHom strandRevHom strandRevHom_comp_self strandRevHom_comp_self

/-- Strand reversal sends a sequence idempotent to that of the reversed sequence. -/
@[simp]
theorem strandRevEquiv_e (i : Fin n → I) : strandRevEquiv P n (e i) = e (i ∘ Fin.rev) := by
  simp [strandRevEquiv, AlgEquiv.ofAlgHom_apply, strandRevHom]

/-- Strand reversal reverses dot positions. -/
@[simp]
theorem strandRevEquiv_y (r : Fin n) : strandRevEquiv P n (y r) = y r.rev := by
  simp [strandRevEquiv, AlgEquiv.ofAlgHom_apply, strandRevHom]

/-- Strand reversal reverses crossing positions and negates crossings. -/
@[simp]
theorem strandRevEquiv_psi (r : Fin (n - 1)) : strandRevEquiv P n (psi r) = -psi r.rev := by
  simp [strandRevEquiv, AlgEquiv.ofAlgHom_apply, strandRevHom]

/-- Strand reversal is its own inverse. -/
@[simp]
theorem strandRevEquiv_symm : (strandRevEquiv P n).symm = strandRevEquiv P n :=
  AlgEquiv.ofAlgHom_symm ..

/-- Applying strand reversal twice restores the original element. -/
@[simp]
theorem strandRevEquiv_strandRevEquiv (a : QuiverHeckeAlgebra P n) :
    strandRevEquiv P n (strandRevEquiv P n a) = a := by
  simpa only [strandRevEquiv_symm] using (strandRevEquiv P n).symm_apply_apply a

/-- Horizontal reflection commutes with reversal of the strand order. -/
@[simp]
theorem reverseOpEquiv_strandRevEquiv (a : QuiverHeckeAlgebra P n) :
    reverseOpEquiv P n (strandRevEquiv P n a) =
      op (strandRevEquiv P n (unop (reverseOpEquiv P n a))) := by
  have he : (reverseOpEquiv P n).toAlgHom.comp (strandRevEquiv P n).toAlgHom =
      (strandRevEquiv P n).toAlgHom.op.comp (reverseOpEquiv P n).toAlgHom :=
    hom_ext (fun i => by simp) (fun r => by simp) (fun r => by simp)
  simpa only [AlgHom.comp_apply, AlgHom.op_apply_apply, AlgEquiv.toAlgHom_apply] using
    AlgHom.congr_fun he a

end Vertical

end TauCeti.KLR.QuiverHeckeAlgebra
