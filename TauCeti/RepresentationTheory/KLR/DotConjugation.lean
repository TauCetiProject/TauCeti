/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation
public import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.NilHecke.DotConjugation
import TauCeti.Algebra.Polynomial.Semiconj
import Mathlib.Algebra.Polynomial.Smeval
import Mathlib.Tactic.NoncommRing

/-!
# Moving dots across a crossing in a quiver Hecke algebra

On a colour sequence `i` whose colours at strands `r` and `r + 1` agree, the element
`(1 + (yᵣ - yᵣ₊₁) ψᵣ) e(i)` squares to `e(i)` and exchanges the two adjacent dots. Thus the
two dots are conjugate inside the corner algebra `e(i) R e(i)`, and every polynomial relation
satisfied by `yᵣ` on `e(i)` is also satisfied by `yᵣ₊₁`. When the two colours differ, the
crossing itself intertwines the dots: `ψᵣ e(i)` carries `yᵣ` to `yᵣ₊₁`.

These identities hold over every commutative coefficient ring and for all parameters. They
transport polynomial relations from one strand to the next, as in the finiteness argument for
cyclotomic quotients.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Lemma 4.3.
* The equal-colour element is the quiver Hecke form of `TauCeti.NilHeckeAlgebra.reflection`.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open Polynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- The equal-colour reflection `(1 + (yᵣ - yᵣ₊₁) ψᵣ) e(i)`. When strands `r` and `r + 1` of
`i` carry the same colour, it is an involution of the corner at `e(i)` exchanging the two
adjacent dots. -/
def reflection (r : Fin (n - 1)) (i : Fin n → I) : QuiverHeckeAlgebra P n :=
  (1 + (y ⟨r, by omega⟩ - y ⟨r + 1, by omega⟩) * psi r) * e i

theorem reflection_def (r : Fin (n - 1)) (i : Fin n → I) :
    reflection (P := P) r i = (1 + (y ⟨r, by omega⟩ - y ⟨r + 1, by omega⟩) * psi r) * e i :=
  (rfl)

/-- On an equal-colour sequence, the reflection carries the left dot to the right dot. -/
theorem reflection_mul_y {r : Fin (n - 1)} {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) :
    reflection (P := P) r i * y ⟨r, by omega⟩ = y ⟨r + 1, by omega⟩ * reflection r i :=
  semiconjBy_one_add_sub_mul_mul (commute_y _ _).eq (commute_y_e _ i).eq
    (by rw [y_mul_psi, ite_eq_left h])

/-- Multiplying a reflection by the right dot exchanges it with the left dot. -/
theorem reflection_mul_y_succ {r : Fin (n - 1)} {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) :
    reflection (P := P) r i * y ⟨r + 1, by omega⟩ =
      y ⟨r, by omega⟩ * reflection r i := by
  have hy := psi_mul_y (P := P) r i
  simp only [h, ↓reduceIte] at hy
  calc reflection (P := P) r i * y ⟨r + 1, by omega⟩
      = y ⟨r + 1, by omega⟩ * e i + (y ⟨r, by omega⟩ - y ⟨r + 1, by omega⟩) *
          (psi r * y ⟨r + 1, by omega⟩ * e i) := by
        rw [reflection_def]
        noncomm_ring [(commute_y_e (P := P) ⟨r + 1, by omega⟩ i).symm.eq]
    _ = y ⟨r, by omega⟩ * reflection r i := by
        rw [hy, reflection_def]
        noncomm_ring [(commute_y (P := P) (n := n)
          ⟨r + 1, by omega⟩ ⟨r, by omega⟩).left_comm]

/-- On an equal-colour sequence, the reflection squares to the sequence idempotent. -/
@[simp]
theorem reflection_mul_self {r : Fin (n - 1)} {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) :
    reflection (P := P) r i * reflection r i = e i :=
  one_add_sub_mul_mul_mul_self (commute_y_e _ i).eq (commute_y_e _ i).eq
    (commute_psi_e_of_eq r h).eq (by simp) (by rw [y_mul_psi, ite_eq_left h])
    (by rw [psi_mul_y, ite_eq_left h]) (by rw [psi_mul_self_mul_e, ← h, P.Q_self]; simp)

/-- The reflection lies in the right ideal of the sequence idempotent. -/
@[simp]
theorem reflection_mul_e (r : Fin (n - 1)) (i : Fin n → I) :
    reflection (P := P) r i * e i = reflection r i := by
  rw [reflection_def, mul_assoc, e_mul_e, ite_eq_left rfl]

/-- On an equal-colour sequence, the reflection lies in the corner at the sequence idempotent. -/
theorem e_mul_reflection {r : Fin (n - 1)} {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) :
    e i * reflection (P := P) r i = reflection r i := by
  have hc : Commute (e (P := P) i) (1 + (y ⟨r, by omega⟩ - y ⟨r + 1, by omega⟩) * psi r) :=
    (Commute.one_right _).add_right
      (((commute_y_e _ i).symm.sub_right (commute_y_e _ i).symm).mul_right
        (commute_psi_e_of_eq r h).symm)
  rw [reflection_def, ← mul_assoc, hc.eq, mul_assoc, e_mul_e, ite_eq_left rfl]

/-- On equal colours the reflection permutes every dot by the adjacent transposition. -/
theorem reflection_mul_y_swap {r : Fin (n - 1)} {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) (t : Fin n) :
    reflection (P := P) r i * y t =
      y (Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩ t) * reflection r i := by
  by_cases ht : t = ⟨r, by omega⟩
  · subst t
    rw [Equiv.swap_apply_left, reflection_mul_y h]
  · by_cases ht' : t = ⟨r + 1, by omega⟩
    · subst t
      rw [Equiv.swap_apply_right, reflection_mul_y_succ h]
    · rw [Equiv.swap_apply_of_ne_of_ne ht ht']
      have hd : Commute (psi (P := P) r) (y t) :=
        commute_psi_y r t (fun h => ht (Fin.ext h)) (fun h => ht' (Fin.ext h))
      exact (((Commute.one_left _).add_left
        (((commute_y _ _).sub_left (commute_y _ _)).mul_left hd)).mul_left
          (commute_y_e _ i).symm).eq

/-- On an equal-colour sequence, the crossing followed by the reflection is the negative of
the crossing times the sequence idempotent, `ψᵣ (1 + (yᵣ - yᵣ₊₁) ψᵣ) e(i) = -ψᵣ e(i)`. -/
@[simp]
theorem psi_mul_reflection {r : Fin (n - 1)} {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) :
    psi (P := P) r * reflection r i = -(psi r * e i) := by
  rw [reflection_def]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_one, ← mul_assoc]
  rw [psi_mul_y_mul_psi_mul_e_of_eq r h, psi_mul_y_succ_mul_psi_mul_e_of_eq r h]
  abel

/-- On an equal-colour sequence, the crossing times the dot difference, cut by the sequence
idempotent, is the sequence idempotent plus the reflection:
`ψᵣ (yᵣ₊₁ - yᵣ) e(i) = e(i) + (1 + (yᵣ - yᵣ₊₁) ψᵣ) e(i)`. -/
theorem psi_mul_y_sub_mul_e {r : Fin (n - 1)} {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) :
    psi (P := P) r * (y ⟨r + 1, by omega⟩ - y ⟨r, by omega⟩) * e i =
      e i + reflection r i := by
  have h₁ := psi_mul_y (P := P) r i
  have h₂ := y_mul_psi (P := P) r i
  simp only [h, ↓reduceIte, add_mul, one_mul] at h₁ h₂
  rw [reflection_def]
  noncomm_ring [h₁, h₂]

/-- On an equal-colour sequence, a polynomial in the right dot is the reflection conjugate of
the same polynomial in the left dot. -/
theorem aeval_y_succ_mul_e {r : Fin (n - 1)} {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) (p : k[X]) :
    aeval (y (P := P) ⟨r + 1, by omega⟩) p * e i =
      reflection r i * aeval (y ⟨r, by omega⟩) p * reflection r i := by
  have hs : SemiconjBy (reflection (P := P) r i) (y ⟨r, by omega⟩) (y ⟨r + 1, by omega⟩) :=
    reflection_mul_y h
  rw [← reflection_mul_self h, ← mul_assoc, aeval_eq_smeval, aeval_eq_smeval,
    (hs.smeval_right p).eq]

/-- On a sequence whose colours at strands `r` and `r + 1` differ, the crossing carries a
polynomial in the left dot to the same polynomial in the right dot. -/
theorem psi_mul_e_mul_aeval_y {r : Fin (n - 1)} {i : Fin n → I}
    (h : i ⟨r, by omega⟩ ≠ i ⟨r + 1, by omega⟩) (p : k[X]) :
    psi (P := P) r * e i * aeval (y ⟨r, by omega⟩) p =
      aeval (y ⟨r + 1, by omega⟩) p * (psi r * e i) := by
  have hs : SemiconjBy (psi (P := P) r * e i) (y ⟨r, by omega⟩) (y ⟨r + 1, by omega⟩) := by
    rw [SemiconjBy, mul_assoc, ← (commute_y_e _ i).eq, ← mul_assoc, ← mul_assoc, y_mul_psi,
      ite_eq_right h, add_zero]
  rw [aeval_eq_smeval, aeval_eq_smeval, (hs.smeval_right p).eq]

end TauCeti.KLR.QuiverHeckeAlgebra
