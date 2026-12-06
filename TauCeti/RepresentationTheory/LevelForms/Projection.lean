/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.GroupTheory.DoubleCoset.Norm
public import TauCeti.RepresentationTheory.GroupAlgebra.ScaledProjection

/-!
# Class-sum bounds after a scaled projection

A scaled central projection followed by a lift can be measured by observing the lift
at the class representatives after a field automorphism. A bound on those observations
for the group orbit of the unprojected input gives a bound for the weighted class sum
of squared norms after projection. The weights are reciprocal stabilizer orders; a
free level is not required.

This is the archimedean bound of `New.Data.normSqAt_goodProjTranslate_le` in
`New/UpperBound/Size/ArchimedeanSize.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

open TauCeti Real

namespace Representation

/-- If the conjugated values on the unprojected orbit have squared norm at most `exp B`, the
stabilizer-weighted class sum after the scaled projection and translation is at most
`exp (D + B)`. The budget `D` pays for the logarithm of the class count and four times the
logarithm of the group order. The semilinear evaluations may include a lift and need not
intertwine the group action. -/
theorem doubleCosetClassSum_norm_sq_natCard_smul_asAlgebraHom_le
    {A H V W : Type*} [Group A] [Group H] [AddCommMonoid V] [Module ℂ V]
    [SeminormedAddCommGroup W] [NormedSpace ℂ W] (ρ : Representation ℂ H V)
    (Γ K : Subgroup A) [Finite (DoubleCoset.Quotient (Γ : Set A) K)]
    {σ : ℂ ≃+* ℂ} (f : A → V →ₛₗ[σ.toRingHom] W)
    {e : MonoidAlgebra ℂ H} (he : e ∈ centralIdempotents (MonoidAlgebra ℂ H))
    {x : V} {B D : ℝ}
    (hB : ∀ (q : DoubleCoset.Quotient (Γ : Set A) K) (g : H), ‖f q.out (ρ g x)‖ ^ 2 ≤ exp B)
    (hD : log (Nat.card (DoubleCoset.Quotient (Γ : Set A) K)) + 4 * log (Nat.card H) ≤ D)
    (s : H) :
    doubleCosetClassSum Γ K (fun a ↦ ‖f a (ρ.asAlgebraHom ((Nat.card H : ℂ) • e) (ρ s x))‖ ^ 2) ≤
      exp (D + B) := by
  let C := DoubleCoset.Quotient (Γ : Set A) K
  let u : A → ℝ := fun a ↦ ‖f a (ρ.asAlgebraHom ((Nat.card H : ℂ) • e) (ρ s x))‖ ^ 2
  have hsq : exp (B / 2) ^ 2 = exp B := by rw [pow_two, ← exp_add, add_halves]
  have hu (q : C) : ‖u q.out‖ ≤ (Nat.card H : ℝ) ^ 4 * exp B := by
    have horbit (g : H) : ‖f q.out (ρ g x)‖ ≤ exp (B / 2) := by
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (exp_pos _).le (by decide : 2 ≠ 0)).mp
      rw [hsq]
      exact hB q g
    have hp := ρ.norm_map_natCard_smul_asAlgebraHom_le (f q.out) he horbit s
    rw [Real.norm_of_nonneg (by dsimp [u]; positivity)]
    calc
      u q.out ≤ ((Nat.card H : ℝ) ^ 2 * exp (B / 2)) ^ 2 := by
        dsimp only [u]
        gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, hsq]
  calc
    _ ≤ ‖doubleCosetClassSum Γ K u‖ := le_abs_self _
    _ ≤ Nat.card C * ((Nat.card H : ℝ) ^ 4 * exp B) := norm_doubleCosetClassSum_le_natCard_mul hu
    _ ≤ exp (D + B) := by
      rcases finite_or_infinite H with hfinite | hinfinite
      · have hC : (0 : ℝ) < Nat.card C := Nat.cast_pos.mpr Nat.card_pos
        have hH : (0 : ℝ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
        have hexp : exp (4 * log (Nat.card H)) = (Nat.card H : ℝ) ^ 4 := by
          simpa only [Nat.cast_ofNat, exp_log hH] using exp_natCast_mul 4 (log (Nat.card H))
        rw [← hexp, ← exp_add, ← exp_log hC, ← exp_add]
        apply exp_le_exp.mpr
        linarith only [hD]
      · simpa using (exp_pos (D + B)).le

end Representation
