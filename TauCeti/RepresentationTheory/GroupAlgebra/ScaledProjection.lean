/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentCoefficients
public import TauCeti.RingTheory.CentralIdempotent
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Bounds for scaled central projections

Multiplying a central idempotent of a finite group algebra by the group order gives
algebraic integer coefficients. Its action preserves integrality provided the orbit
of the input is integral. For an infinite group the scaling is zero, by the
convention for `Nat.card`. At an archimedean place, a semilinear observation
of that action is bounded by the square of the group order times a uniform bound
on the observed orbit. The observation need not intertwine the group action.

These are the projection estimates used in `New.Data.goodProjTranslate_mem_integralForms`
and `New.Data.normSqAt_goodProjTranslate_le` in `New/UpperBound/Size/ArchimedeanSize.lean`
of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

open TauCeti MonoidAlgebra

namespace Representation

/-- A central idempotent scaled by the group order sends an integral orbit into the same
submodule over a subring containing the algebraic integers. No stability condition on
the whole submodule is needed. -/
theorem natCard_smul_asAlgebraHom_mem_of_mem_centralIdempotents
    {k H V : Type*} [Field k] [Group H] [AddCommMonoid V] [Module k V]
    (ρ : Representation k H V) {O : Subring k} (L : Submodule O V)
    (hO : ∀ {c : k}, IsIntegral ℤ c → c ∈ O)
    {e : MonoidAlgebra k H} (he : e ∈ centralIdempotents (MonoidAlgebra k H))
    {x : V} (hx : ∀ g, ρ g x ∈ L) (s : H) :
    ρ.asAlgebraHom ((Nat.card H : k) • e) (ρ s x) ∈ L := by
  classical
  rcases finite_or_infinite H with hH | hH
  swap
  · simp
  let := Fintype.ofFinite H
  obtain ⟨hid, hc⟩ := mem_centralIdempotents.mp he
  rw [ρ.asAlgebraHom_eq_sum, LinearMap.sum_apply]
  refine L.sum_mem fun g _ ↦ ?_
  simp only [coeff_smul, Finsupp.smul_apply, LinearMap.smul_apply,
    ← mul_apply_eq_comp (ρ g) (ρ s), ← ρ.map_mul]
  let c : O := ⟨(Nat.card H : k) * e.coeff g, hO (hid.isIntegral_card_mul_coeff hc g)⟩
  exact L.smul_mem c (hx (g * s))

/-- After any complex field automorphism, a central projection scaled by the group order
costs at most the square of the group order in each semilinear observation of its values.
The input bound is on the observed group orbit, not a norm on the representation space. -/
theorem norm_map_natCard_smul_asAlgebraHom_le
    {H V W : Type*} [Group H] [AddCommMonoid V] [Module ℂ V]
    [SeminormedAddCommGroup W] [NormedSpace ℂ W] (ρ : Representation ℂ H V)
    {σ : ℂ ≃+* ℂ} (f : V →ₛₗ[σ.toRingHom] W)
    {e : MonoidAlgebra ℂ H} (he : e ∈ centralIdempotents (MonoidAlgebra ℂ H))
    {x : V} {B : ℝ} (hx : ∀ g, ‖f (ρ g x)‖ ≤ B) (s : H) :
    ‖f (ρ.asAlgebraHom ((Nat.card H : ℂ) • e) (ρ s x))‖ ≤ (Nat.card H : ℝ) ^ 2 * B := by
  classical
  rcases finite_or_infinite H with hH | hH
  swap
  · rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, zero_smul, map_zero, LinearMap.zero_apply,
      f.map_zero, norm_zero]
    simp
  let := Fintype.ofFinite H
  obtain ⟨hid, hc⟩ := mem_centralIdempotents.mp he
  rw [ρ.asAlgebraHom_eq_sum, LinearMap.sum_apply, map_sum]
  simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul, LinearMap.smul_apply,
    ← mul_apply_eq_comp (ρ _) (ρ s), ← ρ.map_mul, f.map_smulₛₗ]
  refine (norm_sum_smul_le_sum_norm_mul (C := B) (fun g _ ↦ hx (g * s))).trans ?_
  have hcoeff (g : H) : ‖σ.toRingHom ((Nat.card H : ℂ) * e.coeff g)‖ ≤ (Nat.card H : ℝ) := by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hid.norm_map_coeff_le_one hc σ g)
  have hsum : (∑ g : H, ‖σ.toRingHom ((Nat.card H : ℂ) * e.coeff g)‖) ≤
      (Nat.card H : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum fun g _ ↦ hcoeff g).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, pow_two]
  exact mul_le_mul_of_nonneg_right hsum ((norm_nonneg _).trans (hx 1))

end Representation
