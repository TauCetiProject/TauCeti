/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.GroupTheory.DoubleCoset.ClassSum
import TauCeti.GroupTheory.DoubleCoset.Norm
import TauCeti.RepresentationTheory.BoundedCoefficient
import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentCoefficients

/-!
# Class-sum bounds after a scaled central projection

A squared-norm bound on semilinear observations of the unprojected orbit at the chosen
representatives bounds the class sum after the group-order-scaled central projection. There
must be finitely many double cosets. The weights are reciprocal stabilizer orders, with weight
zero for an infinite stabilizer. The projection is zero when the acting group is infinite,
by the convention for `Nat.card`.

This is the archimedean estimate of `New.Data.normSqAt_goodProjTranslate_le` in
[lsernau/grh-lean, `New/UpperBound/Size/ArchimedeanSize.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

open TauCeti Real

namespace Representation

/-- The order-scaled central projector costs at most `|H|⁴` in a squared norm bound.
The weighted class sum costs at most one copy of this bound per double coset. The
observations can transport the scalar coefficients through any automorphism of `ℂ`;
the orbit bound is only needed at the chosen double-coset representatives. -/
theorem doubleCosetClassSum_norm_sq_asAlgebraHom_natCard_smul_le_mul
    {H G V E : Type*} [Group H] [Group G] [AddCommMonoid V] [Module ℂ V]
    [SeminormedAddCommGroup E] [Module ℂ E] [IsBoundedSMul ℂ E]
    (ρ : Representation ℂ H V) (Γ J : Subgroup G) [Finite (DoubleCoset.Quotient (Γ : Set G) J)]
    {e : MonoidAlgebra ℂ H} (he : IsIdempotentElem e) (hc : e ∈ Subring.center (MonoidAlgebra ℂ H))
    (σ : ℂ ≃+* ℂ) (F : G → V →ₛₗ[σ.toRingHom] E) (s : H) (v : V) {B : ℝ}
    (hB : ∀ (q : DoubleCoset.Quotient (Γ : Set G) J) t, ‖F q.out (ρ t v)‖ ^ 2 ≤ B) :
    doubleCosetClassSum Γ J (fun g ↦ ‖F g (ρ.asAlgebraHom ((Nat.card H : ℂ) • e) (ρ s v))‖ ^ 2) ≤
      (Nat.card H : ℝ) ^ 4 * (Nat.card (DoubleCoset.Quotient (Γ : Set G) J) * B) := by
  classical
  rcases finite_or_infinite H with hH | hH
  swap
  · have hproj : ρ.asAlgebraHom ((Nat.card H : ℂ) • e) (ρ s v) = 0 := by
      simp [LinearMap.zero_apply]
    have hzero (g : G) : ‖F g (ρ.asAlgebraHom ((Nat.card H : ℂ) • e) (ρ s v))‖ ^ 2 = 0 := by
      rw [hproj, (F g).map_zero]
      simp
    rw [funext hzero, doubleCosetClassSum_def]
    simp
  let := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  simp only [map_smul, LinearMap.smul_apply]
  simp only [Nat.cast_smul_eq_nsmul]
  have hbound (q : DoubleCoset.Quotient (Γ : Set G) J) :
      ‖‖F q.out (Fintype.card H • ρ.asAlgebraHom e (ρ s v))‖ ^ 2‖ ≤
        (Fintype.card H : ℝ) ^ 4 * B := by
    simpa only [Finset.sum_singleton, one_mul, Real.norm_of_nonneg (sq_nonneg _)] using
      ρ.sum_norm_sq_card_smul_asAlgebraHom_apply_le e v s {q} (fun q ↦ F q.out)
        (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) (he.norm_map_coeff_le_one hc σ)
        (fun q _ t ↦ hB q t)
  refine (le_norm_self _).trans ((norm_doubleCosetClassSum_le_natCard_mul hbound).trans_eq ?_)
  ring

/-- If the conjugated squared values on the orbit are at most `exp B`, the weighted class sum
of the order-scaled central projection is at most `exp (D + B)`, where `D` covers the logarithm
of the class count and four times the logarithm of the group order. -/
theorem doubleCosetClassSum_norm_sq_asAlgebraHom_natCard_smul_le
    {H G V E : Type*} [Group H] [Group G] [AddCommMonoid V] [Module ℂ V]
    [SeminormedAddCommGroup E] [Module ℂ E] [IsBoundedSMul ℂ E]
    (ρ : Representation ℂ H V) (Γ J : Subgroup G) [Finite (DoubleCoset.Quotient (Γ : Set G) J)]
    {e : MonoidAlgebra ℂ H} (he : IsIdempotentElem e) (hc : e ∈ Subring.center (MonoidAlgebra ℂ H))
    (σ : ℂ ≃+* ℂ) (F : G → V →ₛₗ[σ.toRingHom] E) (s : H) (v : V) {B D : ℝ}
    (hB : ∀ (q : DoubleCoset.Quotient (Γ : Set G) J) t, ‖F q.out (ρ t v)‖ ^ 2 ≤ exp B)
    (hD : log (Nat.card (DoubleCoset.Quotient (Γ : Set G) J)) + 4 * log (Nat.card H) ≤ D) :
    doubleCosetClassSum Γ J (fun g ↦ ‖F g (ρ.asAlgebraHom ((Nat.card H : ℂ) • e) (ρ s v))‖ ^ 2) ≤
      exp (D + B) := by
  let C := DoubleCoset.Quotient (Γ : Set G) J
  calc
    _ ≤ (Nat.card H : ℝ) ^ 4 * (Nat.card C * exp B) :=
      ρ.doubleCosetClassSum_norm_sq_asAlgebraHom_natCard_smul_le_mul Γ J he hc σ F s v hB
    _ ≤ exp (log (Nat.card H)) ^ 4 * (exp (log (Nat.card C)) * exp B) := by
      gcongr
      · exact le_exp_log _
      · exact le_exp_log _
    _ = exp (log (Nat.card C) + 4 * log (Nat.card H) + B) := by
      have hpow : exp (4 * log (Nat.card H)) = exp (log (Nat.card H)) ^ 4 := by
        simpa only [Nat.cast_ofNat] using exp_natCast_mul 4 (log (Nat.card H))
      rw [exp_add, exp_add, hpow]
      ring
    _ ≤ exp (D + B) := exp_le_exp.mpr (add_le_add_left hD B)

end Representation
