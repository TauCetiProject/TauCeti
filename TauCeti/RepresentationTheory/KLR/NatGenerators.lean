/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation

/-!
# Generators of quiver Hecke algebras indexed by natural numbers

The dots and crossings of the quiver Hecke algebra on `m + 1` strands are indexed by finite types.
Computations with products of consecutive crossings shift these indices, so this file extends the
two families by zero to all natural numbers: `TauCeti.KLR.QuiverHeckeAlgebra.dotAt` and
`TauCeti.KLR.QuiverHeckeAlgebra.crossingAt`, together with the equal-colour idempotents
`TauCeti.KLR.QuiverHeckeAlgebra.sameColorAt` of the crossings. The commutation relations and the
relations sliding a dot through a crossing are restated for them.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k)

/-- The crossing `ψ_s` on `m + 1` strands, for a natural number `s`; it is zero unless `s < m`. -/
def crossingAt (m s : ℕ) : QuiverHeckeAlgebra P (m + 1) := if h : s < m then psi ⟨s, h⟩ else 0

@[simp]
theorem crossingAt_of_lt {m s : ℕ} (h : s < m) : crossingAt P m s = psi ⟨s, h⟩ :=
  dite_eq_left h

/-- A crossing at an out-of-range index is zero. -/
@[simp]
theorem crossingAt_of_le {m s : ℕ} (h : m ≤ s) : crossingAt P m s = 0 :=
  dite_eq_right (not_lt.mpr h)

/-- The dot `y_r` on `m + 1` strands, for a natural number `r`; it is zero unless `r < m + 1`. -/
def dotAt (m r : ℕ) : QuiverHeckeAlgebra P (m + 1) := if h : r < m + 1 then y ⟨r, h⟩ else 0

@[simp]
theorem dotAt_of_lt {m r : ℕ} (h : r < m + 1) : dotAt P m r = y ⟨r, h⟩ := dite_eq_left h

/-- A dot at an out-of-range index is zero. -/
@[simp]
theorem dotAt_of_le {m r : ℕ} (h : m + 1 ≤ r) : dotAt P m r = 0 := dite_eq_right (not_lt.mpr h)

/-- The equal-colour idempotent of the crossing `ψ_s` on `m + 1` strands, for a natural number `s`;
it is zero unless `s < m`. -/
def sameColorAt (m s : ℕ) : QuiverHeckeAlgebra P (m + 1) :=
  if h : s < m then sameColorIdempotent P ⟨s, h⟩ else 0

@[simp]
theorem sameColorAt_of_lt {m s : ℕ} (h : s < m) :
    sameColorAt P m s = sameColorIdempotent P ⟨s, h⟩ := dite_eq_left h

/-- The equal-colour idempotent of a crossing at an out-of-range index is zero. -/
@[simp]
theorem sameColorAt_of_le {m s : ℕ} (h : m ≤ s) : sameColorAt P m s = 0 :=
  dite_eq_right (not_lt.mpr h)

variable {P} {m : ℕ}

/-- Dots commute. -/
theorem commute_dotAt (r s : ℕ) : Commute (dotAt P m r) (dotAt P m s) := by
  rw [dotAt, dotAt]
  split_ifs <;> simp [commute_y]

/-- Dots commute with the equal-colour idempotents. -/
theorem commute_dotAt_sameColorAt (r s : ℕ) :
    Commute (dotAt P m r) (sameColorAt P m s) := by
  rw [dotAt, sameColorAt]
  split_ifs
  · rw [sameColorIdempotent_eq_diagonal]
    exact (commute_diagonal_y _ _).symm
  all_goals simp

/-- A dot commutes with the crossings not involving its strand. -/
theorem commute_dotAt_crossingAt (r s : ℕ) (h₀ : r ≠ s) (h₁ : r ≠ s + 1) :
    Commute (dotAt P m r) (crossingAt P m s) := by
  rw [dotAt, crossingAt]
  split_ifs
  · exact (commute_psi_y _ _ h₀ h₁).symm
  all_goals simp

/-- Dots commute with the sequence idempotents. -/
theorem commute_dotAt_e (r : ℕ) (l : Fin (m + 1) → I) :
    Commute (dotAt P m r) (e l) := by
  rw [dotAt]
  split_ifs
  · exact commute_y_e _ _
  · exact Commute.zero_left _

/-- Sliding the dot on the right strand of a crossing through it. -/
theorem dotAt_succ_mul_crossingAt (s : ℕ) :
    dotAt P m (s + 1) * crossingAt P m s =
      crossingAt P m s * dotAt P m s + sameColorAt P m s := by
  rcases le_or_gt m s with hs | hs
  · simp [hs]
  rw [dotAt_of_lt P (by omega), dotAt_of_lt P (by omega), crossingAt_of_lt P hs,
    sameColorAt_of_lt P hs]
  exact y_succ_mul_psi (P := P) (n := m + 1) ⟨s, hs⟩

/-- Sliding the dot on the left strand of a crossing through it. -/
theorem dotAt_mul_crossingAt (s : ℕ) :
    dotAt P m s * crossingAt P m s =
      crossingAt P m s * dotAt P m (s + 1) - sameColorAt P m s := by
  rcases le_or_gt m s with hs | hs
  · simp [hs]
  rw [dotAt_of_lt P (by omega), dotAt_of_lt P (by omega), crossingAt_of_lt P hs,
    sameColorAt_of_lt P hs]
  exact y_mul_psi_eq_sub (P := P) (n := m + 1) ⟨s, hs⟩

/-- Evaluating `Q_ij` between two elements gives its leading coefficient times the surviving
leading dot power, when lower powers vanish and the second dot commutes with the right factor. -/
theorem mul_orderedProdEval_Q_mul_of_commute {i j : I} {m : ℕ}
    {E X z : QuiverHeckeAlgebra P (m + 1)}
    {r s : ℕ} (ha : A.cartan i j = 1 - m) (hc : Commute (dotAt P m s) X)
    (hz : ∀ a ≤ m - 1, E * dotAt P m r ^ a * X = if a = m - 1 then z else 0) :
    E * orderedProdEval (fun t => dotAt P m (![r, s] t)) (P.Q i j) * X =
      (P.t i j (A.ne_of_cartan_eq_one_sub ha) : k) • z := by
  have hΦ := P.map_Q_eq_smul
    (LinearMap.mulLeftRight k (E, X) ∘ₗ orderedProdEval (fun t => dotAt P m (![r, s] t)))
    (fun b => z * dotAt P m s ^ b) ha
    fun a b hab => by
      rw [LinearMap.comp_apply, LinearMap.mulLeftRight_apply,
        orderedProdEval_mul_of_pairwise_commute fun _ _ _ => commute_dotAt _ _]
      simp only [orderedProdEval_X_pow, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← mul_assoc, mul_assoc, (hc.pow_left b).eq, ← mul_assoc, hz a hab, ite_mul, zero_mul]
  simpa only [LinearMap.comp_apply, LinearMap.mulLeftRight_apply, pow_zero, mul_one] using hΦ

end TauCeti.KLR.QuiverHeckeAlgebra
