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

/-- On a sequence with distinct colours at strands `r` and `r + 1`, the crossing squares to the
parameter polynomial and carries `p(yᵣ)` to `p(yᵣ₊₁)`:
`p(yᵣ₊₁) Q(yᵣ, yᵣ₊₁) e(i) = ψᵣ e(sᵣ i) p(yᵣ) ψᵣ`. -/
theorem aeval_y_succ_mul_orderedProdEval_Q_mul_e {r : Fin (n - 1)} {i : Fin n → I}
    (hi : i ⟨r, by omega⟩ ≠ i ⟨r + 1, by omega⟩) (p : k[X]) :
    aeval (y (P := P) ⟨r + 1, by omega⟩) p *
        orderedProdEval ![y ⟨r, by omega⟩, y ⟨r + 1, by omega⟩]
          (P.Q (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) * e i =
      psi r * e (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) *
        aeval (y ⟨r, by omega⟩) p * psi r := by
  have hj : (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) ⟨r, by omega⟩ ≠
      (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) ⟨r + 1, by omega⟩ := by
    simpa using Ne.symm hi
  calc _ = aeval (y (P := P) ⟨r + 1, by omega⟩) p * (psi r * psi r * e i) := by
        rw [mul_assoc, psi_mul_self_mul_e]
    _ = aeval (y ⟨r + 1, by omega⟩) p *
          (psi r * e (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩)) * psi r := by
        rw [mul_assoc (psi r), psi_mul_e]
        simp only [mul_assoc]
    _ = _ := by rw [← psi_mul_e_mul_aeval_y hj]

end TauCeti.KLR.QuiverHeckeAlgebra
