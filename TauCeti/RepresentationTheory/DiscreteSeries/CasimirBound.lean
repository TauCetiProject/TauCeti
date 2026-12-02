/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Unitary
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic Casimir lower bound for `K`-highest vectors in discrete series

Let `ρ : gl n ℂ → End ℂ H` be a representation on a complex inner product space `H`, `ε : n → Bool`
a signature, and `l : n → ℤ` an injective ordering map. The structure
`TauCeti.IsSignatureAdjointWithCasimirLowerBoundAt ρ ε l x` packages two analytic hypotheses:

1. the signed adjoint pairing `TauCeti.IsSignatureAdjointOn ρ ε (fun a b ↦ ε a ≠ ε b ∧ l b < l a)`
   holding for all vectors `v w : H` (restricted to noncompact lowering pairs
   `ε a ≠ ε b ∧ l b < l a`);
2. the full-Casimir lower bound at the vector `x : H`:
   `(∑ a, ((l a : ℝ) ^ 2 - (twoRhoOn l (fun _ _ ↦ True) a : ℝ) ^ 2) / 4) * ‖x‖ ^ 2 ≤
     (⟪x, glRelationCasimir ρ (fun _ _ ↦ True) x⟫_ℂ).re`.

If `Λ : n → ℤ` satisfies the root-count shift identity
`2 * Λ a = l a + twoRhoOn l (fun _ _ ↦ True) a - 2 * twoRhoOn l (fun a b ↦ ε a = ε b) a`
and `x ≠ 0` is a `K`-highest vector of shifted weight `Λ + ν` satisfying
`IsSignatureAdjointWithCasimirLowerBoundAt ρ ε l x`, then
`0 ≤ ∑ a, ((Fintype.card n : ℤ) ^ 2 + ν a * (ν a + l a))`
(`TauCeti.IsKHighest.sum_card_sq_add_mul_nonneg`).

For any `TauCeti.DiscreteSeries.HasGap gap s l` parameter `(s, l)`, specializing `Λ` to
`TauCeti.lowestKType s l` via `TauCeti.DiscreteSeries.HasGap.two_mul_lowestKType` yields
`TauCeti.DiscreteSeries.HasGap.sum_card_sq_add_mul_nonneg`.

## Main definitions

* `TauCeti.IsSignatureAdjointWithCasimirLowerBoundAt`: global signed adjointness on `H` for
  noncompact lowering pairs `ε a ≠ ε b ∧ l b < l a` together with the full-Casimir lower bound at
  `x : H`.

## Main results

* `TauCeti.IsKHighest.sum_card_sq_add_mul_nonneg`: quadratic Casimir lower bound for a nonzero
  `K`-highest vector of shifted weight `Λ + ν` satisfying
  `IsSignatureAdjointWithCasimirLowerBoundAt ρ ε l x`.
* `TauCeti.DiscreteSeries.HasGap.sum_card_sq_add_mul_nonneg`: specialization of the quadratic
  Casimir lower bound to `lowestKType s l + ν` for `HasGap` parameters.

## Provenance

Adapted from `New.IsUnitaryCasimirGe` and `New.HCParam.IsKHighest.sum_card_sq_add_mul_nonneg`
(`src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean`) of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over
TauCeti's `Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H`, `TauCeti.IsKHighest`, `TauCeti.lowestKType`, and
`TauCeti.DiscreteSeries.HasGap`, with signed adjointness on all of `H` restricted to the noncompact
lowering pairs `ε a ≠ ε b ∧ l b < l a` and the full-Casimir lower bound imposed at `x`.
-/

public section

namespace TauCeti

open Finset Matrix
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Signed adjointness on all of `H` for noncompact lowering pairs `ε a ≠ ε b ∧ l b < l a`,
together with the full-Casimir lower bound at the vector `x : H`, for a complex representation
`ρ : gl n ℂ → End ℂ H`, signature `ε : n → Bool`, and ordering `l : n → ℤ`. -/
structure IsSignatureAdjointWithCasimirLowerBoundAt (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (ε : n → Bool) (l : n → ℤ) (x : H) : Prop where
  /-- On noncompact lowering pairs (`ε a ≠ ε b ∧ l b < l a`), `ρ (E a b)` pairs with `ρ (E b a)`
  with sign `-1` for all `v w : H`. -/
  isSignatureAdjointOn : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a ≠ ε b ∧ l b < l a)
  /-- Full-Casimir lower bound at `x` in terms of `l` and the full signed root-count weight
  `twoRhoOn l (fun _ _ ↦ True)`. -/
  casimir_le :
    (∑ a : n, ((l a : ℝ) ^ 2 - (twoRhoOn l (fun _ _ ↦ True) a : ℝ) ^ 2) / 4) * ‖x‖ ^ 2 ≤
      (⟪x, glRelationCasimir ρ (fun _ _ ↦ True) x⟫_ℂ).re

/-- Build `IsSignatureAdjointWithCasimirLowerBoundAt ρ ε l x` from global signature adjointness
`IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)` and the Casimir lower bound at `x`. -/
theorem IsSignatureAdjointWithCasimirLowerBoundAt.of_isSignatureAdjointOn_top
    {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {ε : n → Bool} {l : n → ℤ} {x : H}
    (hinner : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True))
    (hcas : (∑ a : n, ((l a : ℝ) ^ 2 - (twoRhoOn l (fun _ _ ↦ True) a : ℝ) ^ 2) / 4) * ‖x‖ ^ 2 ≤
      (⟪x, glRelationCasimir ρ (fun _ _ ↦ True) x⟫_ℂ).re) :
    IsSignatureAdjointWithCasimirLowerBoundAt ρ ε l x :=
  ⟨hinner.mono fun _ _ _ ↦ trivial, hcas⟩

/-- Decomposition of the full Casimir operator applied to a `K`-highest vector `x` of weight `μ`
into its scalar part plus twice the noncompact lowering Casimir. -/
private theorem IsKHighest.glRelationCasimir_top_apply {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H}
    {ε : n → Bool} {l μ : n → ℤ} (hl : Function.Injective l) {x : H}
    (hx : IsKHighest ρ ε l (fun a ↦ (μ a : ℂ)) x) :
    glRelationCasimir ρ (fun _ _ ↦ True) x =
      ((∑ a : n,
        (twoRhoOn (-l) (fun a b ↦ ε a ≠ ε b) a * μ a +
          μ a * (μ a + twoRhoOn l (fun a b ↦ ε a = ε b) a)) : ℤ) : ℂ) • x +
        (glRelationCasimir ρ (fun a b ↦ ε a ≠ ε b ∧ l b < l a) x +
          glRelationCasimir ρ (fun a b ↦ ε a ≠ ε b ∧ l b < l a) x) := by
  set rem : Module.End ℂ H := glRelationCasimir ρ (fun a b ↦ ε a ≠ ε b ∧ l b < l a) with hrem
  have hnoncompact : glRelationCasimir ρ (fun a b ↦ ε a ≠ ε b) =
      (∑ a : n, twoRhoOn (-l) (fun a b ↦ ε a ≠ ε b) a • ρ (single a a 1)) + 2 • rem := by
    have hhl : ∀ a b, ε a ≠ ε b → (-l) a = (-l) b → a = b :=
      fun _ _ _ h ↦ hl (neg_injective h)
    have h := glRelationCasimir_eq_sum_twoRhoOn_smul_add_two_nsmul_of_irrefl ρ hhl
      (r := fun a b ↦ ε a ≠ ε b) (fun _ _ h ↦ h.symm) (fun _ h ↦ h rfl)
    simpa only [hrem, Pi.neg_apply, neg_lt_neg_iff] using h
  rw [glRelationCasimir_top_eq_noncompact_add_block ρ ε, LinearMap.add_apply, hnoncompact,
    LinearMap.add_apply, hx.glBlockCasimir_apply (fun _ _ _ h ↦ hl h),
    glBlockCasimirEigenvalue_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hx.map_single_self_apply, two_nsmul,
    LinearMap.add_apply, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, ← Finset.sum_smul]
  rw [add_right_comm, ← add_smul, ← Finset.sum_add_distrib]
  push_cast
  simp only [hrem]

/-- Boolean encoding preserves equality of integer-unit signatures. -/
theorem decide_intUnit_eq_one_eq_iff (u v : ℤˣ) : (decide (u = 1) = decide (v = 1)) ↔ u = v := by
  rcases Int.units_eq_one_or u with hu | hu <;>
    rcases Int.units_eq_one_or v with hv | hv <;> simp [hu, hv]

omit [DecidableEq n] in
/-- The compact rho sum is unchanged by encoding the signature as Booleans. -/
theorem twoRhoOn_decide_eq_one (l : n → ℤ) (s : n → ℤˣ) (a : n) :
    twoRhoOn l (fun i j ↦ decide (s i = 1) = decide (s j = 1)) a =
      twoRhoOn l (fun i j ↦ s i = s j) a := by
  simp only [twoRhoOn_def, decide_intUnit_eq_one_eq_iff]

/-- **Casimir lower bound for `K`-highest vectors.** Let `l : n → ℤ` be injective and let
`Λ : n → ℤ` satisfy
`2 * Λ a = l a + twoRhoOn l (fun _ _ ↦ True) a - 2 * twoRhoOn l (fun a b ↦ ε a = ε b) a`.
If `x ≠ 0` is a `K`-highest vector of shifted weight `Λ + ν` satisfying
`IsSignatureAdjointWithCasimirLowerBoundAt ρ ε l x`, then
`0 ≤ ∑ a, ((Fintype.card n : ℤ) ^ 2 + ν a * (ν a + l a))`. -/
theorem IsKHighest.sum_card_sq_add_mul_nonneg {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H}
    {ε : n → Bool} {l Λ ν : n → ℤ} (hl : Function.Injective l)
    (hΛ : ∀ a, 2 * Λ a = l a + twoRhoOn l (fun _ _ ↦ True) a -
      2 * twoRhoOn l (fun a b ↦ ε a = ε b) a)
    {x : H} (hbound : IsSignatureAdjointWithCasimirLowerBoundAt ρ ε l x)
    (hx : IsKHighest ρ ε l (fun a ↦ ((Λ a + ν a : ℤ) : ℂ)) x) (hx_ne : x ≠ 0) :
    0 ≤ ∑ a : n, ((Fintype.card n : ℤ) ^ 2 + ν a * (ν a + l a)) := by
  let μ (a : n) : ℤ := Λ a + ν a
  let c (a : n) : ℤ :=
    twoRhoOn (-l) (fun a b ↦ ε a ≠ ε b) a * μ a + μ a * (μ a + twoRhoOn l (fun a b ↦ ε a = ε b) a)
  let rem : Module.End ℂ H := glRelationCasimir ρ (fun a b ↦ ε a ≠ ε b ∧ l b < l a)
  have hcas_x : glRelationCasimir ρ (fun _ _ ↦ True) x =
      ((∑ a : n, c a : ℤ) : ℂ) • x + (rem x + rem x) :=
    hx.glRelationCasimir_top_apply (μ := μ) hl
  have hrem_nonpos : (⟪x, rem x⟫_ℂ).re ≤ 0 := by
    simpa only [RCLike.re_to_complex] using
      re_inner_glRelationCasimir_nonpos hbound.isSignatureAdjointOn (fun _ _ h ↦ h.1) x
  have hval_le :
      (∑ a : n, ((l a : ℝ) ^ 2 - (twoRhoOn l (fun _ _ ↦ True) a : ℝ) ^ 2) / 4) ≤
        ∑ a : n, (c a : ℝ) := by
    have hinner_eq : (⟪x, glRelationCasimir ρ (fun _ _ ↦ True) x⟫_ℂ).re =
        (∑ a : n, (c a : ℝ)) * ‖x‖ ^ 2 + 2 * (⟪x, rem x⟫_ℂ).re := by
      rw [hcas_x, inner_add_right, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        Complex.add_re, Complex.add_re]
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_intCast,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [Int.cast_sum]; ring
    have hle := hbound.casimir_le
    rw [hinner_eq] at hle
    exact le_of_mul_le_mul_right (by linarith) (pow_pos (norm_pos_iff.mpr hx_ne) 2)
  have hentry : ∀ a : n,
      4 * c a - (l a ^ 2 - twoRhoOn l (fun _ _ ↦ True) a ^ 2) ≤
        4 * ((Fintype.card n : ℤ) ^ 2 + ν a * (ν a + l a)) := fun a ↦ by
    have hc_eq : c a = ν a * (ν a + l a) + Λ a * (l a - Λ a) := by
      simp only [c, μ, twoRhoOn_neg]
      linear_combination (Λ a + ν a) * (hΛ a) + (Λ a + ν a) * (twoRhoOn_top_eq_add l ε a)
    nlinarith [abs_le.mp (abs_twoRhoOn_le l (fun _ _ ↦ True) a), sq_nonneg (l a - 2 * Λ a)]
  have hreal : (0 : ℝ) ≤ ∑ a : n, ((Fintype.card n : ℝ) ^ 2 + (ν a : ℝ) * ((ν a : ℝ) + l a)) := by
    refine le_trans (sub_nonneg.mpr hval_le) ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have h' : (4 * c a - (l a ^ 2 - twoRhoOn l (fun _ _ ↦ True) a ^ 2) : ℝ) ≤
        (4 * ((Fintype.card n : ℤ) ^ 2 + ν a * (ν a + l a)) : ℝ) := by exact_mod_cast hentry a
    push_cast at h'; linarith
  exact_mod_cast hreal

/-- **Casimir lower bound for `HasGap` parameters.** For a `HasGap` parameter `(s, l)` and a
nonzero `K`-highest vector `x` of shifted weight `lowestKType s l + ν` satisfying
`IsSignatureAdjointWithCasimirLowerBoundAt ρ (fun i ↦ decide (s i = 1)) l x`, we have
`0 ≤ ∑ a, ((Fintype.card n : ℤ) ^ 2 + ν a * (ν a + l a))`. -/
theorem DiscreteSeries.HasGap.sum_card_sq_add_mul_nonneg {gap : ℕ} {s : n → ℤˣ} {l ν : n → ℤ}
    (hg : DiscreteSeries.HasGap gap s l) {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {x : H}
    (hbound : IsSignatureAdjointWithCasimirLowerBoundAt ρ (fun i ↦ decide (s i = 1)) l x)
    (hx : IsKHighest ρ (fun i ↦ decide (s i = 1)) l
      (fun a ↦ ((lowestKType s l a + ν a : ℤ) : ℂ)) x)
    (hx_ne : x ≠ 0) :
    0 ≤ ∑ a : n, ((Fintype.card n : ℤ) ^ 2 + ν a * (ν a + l a)) := by
  exact hx.sum_card_sq_add_mul_nonneg hg.injective
    (fun a ↦ by rw [twoRhoOn_decide_eq_one]; exact hg.two_mul_lowestKType a) hbound hx_ne

end TauCeti
