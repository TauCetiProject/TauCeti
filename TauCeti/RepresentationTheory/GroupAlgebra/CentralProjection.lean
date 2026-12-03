/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Valuation.Integers
public import TauCeti.RingTheory.CentralIdempotent
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentCoefficients

/-!
# Scaled central projections on integral and archimedean orbits

For a finite group, multiplying a central idempotent by the group order gives integral
coefficients. The resulting operator preserves every valuation-ring submodule containing
the orbit of the input. At a complex embedding its value under a semilinear evaluation is
bounded by the square of the group order times a uniform bound on the evaluated orbit.

These are the coefficient arguments in `New.Data.goodProjTranslate_mem_integralForms` and
`New.Data.normSqAt_goodProjTranslate_le` in `New/UpperBound/Size/ArchimedeanSize.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src).
-/

public section

namespace Representation

open TauCeti

variable {G V : Type*} [Group G] [AddCommMonoid V]

/-- The order-scaled action of a central idempotent lies in an integral submodule if the
submodule contains the orbit of the input. The group order need not be a unit in the
valuation ring. For infinite groups the scaling factor `Nat.card G` is zero. -/
theorem card_smul_asAlgebraHom_mem_of_mem_centralIdempotents
    {k : Type*} [Field k] [Module k V]
    (ρ : Representation k G V) {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation k Γ₀} {O : Type*} [CommRing O] [Algebra O k] [Module O V]
    [IsScalarTower O k V] (hv : v.Integers O) (L : Submodule O V)
    {e : MonoidAlgebra k G} (he : e ∈ centralIdempotents (MonoidAlgebra k G))
    {x : V} (hx : ∀ g, ρ g x ∈ L) :
    (Nat.card G : k) • ρ.asAlgebraHom e x ∈ L := by
  obtain ⟨he, hcenter⟩ := mem_centralIdempotents.mp he
  simp only [asAlgebraHom_apply, Finsupp.sum, Finset.smul_sum, smul_smul]
  refine L.sum_mem fun g _ ↦ ?_
  obtain ⟨a, ha⟩ := hv.exists_of_le_one
    (hv.isIntegral_iff_v_le_one.mp (he.isIntegral_card_mul_coeff hcenter g).tower_top)
  rw [← ha, algebraMap_smul]
  exact L.smul_mem a (hx g)

/-- Under a semilinear evaluation, the order-scaled action of a complex central idempotent
has norm at most `|G|² B` if the evaluated orbit has norm at most `B`. The evaluation need
not be continuous or intertwine the group action. -/
theorem norm_map_card_smul_asAlgebraHom_le_of_mem_centralIdempotents
    [Module ℂ V] {W : Type*} [SeminormedAddCommGroup W] [Module ℂ W] [IsBoundedSMul ℂ W]
    (ρ : Representation ℂ G V) (σ : ℂ ≃+* ℂ) (f : V →ₛₗ[σ.toRingHom] W)
    {e : MonoidAlgebra ℂ G} (he : e ∈ centralIdempotents (MonoidAlgebra ℂ G))
    {x : V} {B : ℝ} (hx : ∀ g, ‖f (ρ g x)‖ ≤ B) :
    ‖f ((Nat.card G : ℂ) • ρ.asAlgebraHom e x)‖ ≤ (Nat.card G : ℝ) ^ 2 * B := by
  rcases finite_or_infinite G with hG | hG
  · classical
    let := Fintype.ofFinite G
    obtain ⟨he, hcenter⟩ := mem_centralIdempotents.mp he
    have hB := (norm_nonneg _).trans (hx 1)
    simp only [asAlgebraHom_eq_sum, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul, map_sum, map_smulₛₗ]
    refine (norm_sum_smul_le_sum_norm_mul fun g _ ↦ hx g).trans ?_
    calc
      _ ≤ ∑ _g : G, (Nat.card G : ℝ) * B := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right ?_ hB
        simp only [map_mul, map_natCast, norm_mul, Complex.norm_natCast,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (he.norm_map_coeff_le_one hcenter σ g)
          (Nat.cast_nonneg (Nat.card G) : 0 ≤ (Nat.card G : ℝ))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
        ring
  · simp only [Nat.card_eq_zero_of_infinite, Nat.cast_zero, zero_smul, map_zero, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, le_rfl]

end Representation
