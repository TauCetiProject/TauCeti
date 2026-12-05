/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation
public import Mathlib.Algebra.Polynomial.AlgebraMap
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

/-- The two reflection identities for abstract elements satisfying the equal-colour nilHecke
relations on an idempotent `ε`. -/
private theorem reflection_identities {B : Type*} [Ring B] {u v ψ ε : B}
    (huv : u * v = v * u) (hue : u * ε = ε * u) (hve : v * ε = ε * v) (hψe : ψ * ε = ε * ψ)
    (hε : ε * ε = ε) (hvψ : v * ψ * ε = (ψ * u + 1) * ε) (hψv : ψ * v * ε = (u * ψ + 1) * ε)
    (hψψ : ψ * ψ * ε = 0) :
    (1 + (u - v) * ψ) * ε * u = v * ((1 + (u - v) * ψ) * ε) ∧
      (1 + (u - v) * ψ) * ε * ((1 + (u - v) * ψ) * ε) = ε := by
  have hψu : ψ * u * ε = v * ψ * ε - ε := by rw [hvψ]; noncomm_ring
  refine ⟨?_, ?_⟩
  · calc (1 + (u - v) * ψ) * ε * u = u * ε + (u - v) * (ψ * u * ε) := by
          rw [mul_assoc _ ε u, ← hue]; noncomm_ring
      _ = v * ε + (u * v - v * v) * ψ * ε := by rw [hψu]; noncomm_ring
      _ = v * ((1 + (u - v) * ψ) * ε) := by rw [huv]; noncomm_ring
  · -- Each crossing–dot–crossing term reduces to `∓ψ ε`, so the cross terms cancel.
    have hψuψ : ψ * u * ψ * ε = -(ψ * ε) := by
      calc ψ * u * ψ * ε = (ψ * u * ε) * ψ := by simp only [mul_assoc, hψe]
        _ = v * (ψ * ψ * ε) - ψ * ε := by rw [hψu]; simp only [sub_mul, mul_assoc, ← hψe]
        _ = -(ψ * ε) := by rw [hψψ]; noncomm_ring
    have hψvψ : ψ * v * ψ * ε = ψ * ε := by
      calc ψ * v * ψ * ε = (ψ * v * ε) * ψ := by simp only [mul_assoc, hψe]
        _ = u * (ψ * ψ * ε) + ψ * ε := by
          rw [hψv]; simp only [add_mul, one_mul, mul_assoc, ← hψe]
        _ = ψ * ε := by rw [hψψ]; noncomm_ring
    -- The idempotent commutes with `1 + (u - v) ψ`.
    have hc : Commute ε (1 + (u - v) * ψ) :=
      (Commute.one_right ε).add_right
        ((show Commute ε (u - v) by rw [commute_iff_eq, mul_sub, sub_mul, hue, hve]).mul_right
          hψe.symm)
    calc (1 + (u - v) * ψ) * ε * ((1 + (u - v) * ψ) * ε)
        = (1 + (u - v) * ψ) * (1 + (u - v) * ψ) * (ε * ε) := by
          rw [show (1 + (u - v) * ψ) * ε * ((1 + (u - v) * ψ) * ε) =
            (1 + (u - v) * ψ) * (ε * (1 + (u - v) * ψ)) * ε by noncomm_ring, hc.eq]
          noncomm_ring
      _ = ε + 2 * ((u - v) * (ψ * ε)) + (u - v) * (ψ * u * ψ * ε - ψ * v * ψ * ε) := by
          rw [hε]; noncomm_ring
      _ = ε := by rw [hψuψ, hψvψ]; noncomm_ring

/-- Both reflection identities on an equal-colour sequence. -/
private theorem reflection_spec {r : Fin (n - 1)} {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) :
    reflection (P := P) r i * y ⟨r, by omega⟩ = y ⟨r + 1, by omega⟩ * reflection r i ∧
      reflection (P := P) r i * reflection r i = e i :=
  reflection_identities (commute_y _ _).eq (commute_y_e _ i).eq (commute_y_e _ i).eq
    (by rw [psi_mul_e, Equiv.comp_swap_eq_update, h, Function.update_eq_self, ← h,
      Function.update_eq_self])
    (by simp) (by rw [y_mul_psi, ite_eq_left h]) (by rw [psi_mul_y, ite_eq_left h])
    (by rw [psi_mul_self_mul_e, ← h, P.Q_self]; simp)

/-- On an equal-colour sequence, the reflection carries the left dot to the right dot. -/
theorem reflection_mul_y {r : Fin (n - 1)} {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) :
    reflection (P := P) r i * y ⟨r, by omega⟩ = y ⟨r + 1, by omega⟩ * reflection r i :=
  (reflection_spec h).1

/-- On an equal-colour sequence, the reflection squares to the sequence idempotent. -/
@[simp]
theorem reflection_mul_self {r : Fin (n - 1)} {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) :
    reflection (P := P) r i * reflection r i = e i :=
  (reflection_spec h).2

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
