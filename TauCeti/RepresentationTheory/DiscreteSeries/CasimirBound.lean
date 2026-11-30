/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Unitary
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Finset.Basic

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

For any parameter `(s, l)` with `l` injective and `Even (l a + Fintype.card n - 1)` (in particular
any `TauCeti.DiscreteSeries.HasGap gap s l`), the integer lowest `K`-type
`TauCeti.lowestKType s l a = paramAddRho l a - twoRhoOn l (fun i j ↦ s i = s j) a`
satisfies the exact doubled identity (`TauCeti.two_mul_lowestKType`,
`TauCeti.DiscreteSeries.HasGap.two_mul_lowestKType`), yielding the specialized quadratic Casimir
lower bound `TauCeti.DiscreteSeries.HasGap.sum_card_sq_add_mul_nonneg`.

## Main definitions

* `TauCeti.paramAddRho`: the integer shift `(l a + twoRhoOn l (fun _ _ ↦ True) a) / 2`.
* `TauCeti.lowestKType`: the integer lowest `K`-type `paramAddRho l - 2ρ_c`.
* `TauCeti.IsSignatureAdjointWithCasimirLowerBoundAt`: global signed adjointness on `H` for
  noncompact lowering pairs `ε a ≠ ε b ∧ l b < l a` together with the full-Casimir lower bound at
  `x : H`.

## Main results

* `TauCeti.paramAddRho_def`, `TauCeti.lowestKType_def`: unfolding lemmas for `paramAddRho` and
  `lowestKType`.
* `TauCeti.two_mul_paramAddRho`, `TauCeti.two_mul_lowestKType`,
  `TauCeti.DiscreteSeries.HasGap.two_mul_lowestKType`: exact doubled identities for `paramAddRho`
  and `lowestKType` under injectivity and parity (`HasGap`).
* `TauCeti.IsKHighest.sum_card_sq_add_mul_nonneg`: quadratic Casimir lower bound for a nonzero
  `K`-highest vector of shifted weight `Λ + ν` satisfying
  `IsSignatureAdjointWithCasimirLowerBoundAt ρ ε l x`.
* `TauCeti.DiscreteSeries.HasGap.sum_card_sq_add_mul_nonneg`: specialization of the quadratic
  Casimir lower bound to `lowestKType s l + ν` for `HasGap` parameters.

## Provenance

Adapted from `New.paramAddRho`, `New.HCParam.lowestKType`, `New.two_mul_paramAddRho`,
`New.two_mul_lowestKType` (`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`), and
`New.IsUnitaryCasimirGe`, `New.HCParam.IsKHighest.sum_card_sq_add_mul_nonneg`
(`src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean`) of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over
TauCeti's `Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H`, `TauCeti.IsKHighest`, and
`TauCeti.DiscreteSeries.HasGap`, with signed adjointness on all of `H` restricted to the noncompact
lowering pairs `ε a ≠ ε b ∧ l b < l a` and the full-Casimir lower bound imposed at `x`.
-/

public section

namespace TauCeti

open Finset Matrix
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n]

/-- The integer shift `(l a + 2ρ a) / 2`, where `2ρ = twoRhoOn l (fun _ _ ↦ True)` is the sum of
all positive roots for the ordering `l`. When `l` is injective and `l a ≡ card n - 1 [MOD 2]`,
the division by `2` is exact (`TauCeti.two_mul_paramAddRho`). -/
def paramAddRho (l : n → ℤ) (a : n) : ℤ :=
  (l a + twoRhoOn l (fun _ _ ↦ True) a) / 2

/-- Unfolding lemma for `paramAddRho`. -/
theorem paramAddRho_def (l : n → ℤ) (a : n) :
    paramAddRho l a = (l a + twoRhoOn l (fun _ _ ↦ True) a) / 2 :=
  (rfl)

/-- The integer **lowest `K`-type** `Λ = paramAddRho l - 2ρ_c` attached to a signature `s : n → α`
and ordering `l : n → ℤ`, where `2ρ_c = twoRhoOn l (fun i j ↦ s i = s j)` is the sum of the
compact roots positive for `l`. -/
def lowestKType {α : Type*} [DecidableEq α] (s : n → α) (l : n → ℤ) (a : n) : ℤ :=
  paramAddRho l a - twoRhoOn l (fun i j ↦ s i = s j) a

/-- Unfolding lemma for `lowestKType`. -/
theorem lowestKType_def {α : Type*} [DecidableEq α] (s : n → α) (l : n → ℤ) (a : n) :
    lowestKType s l a = paramAddRho l a - twoRhoOn l (fun i j ↦ s i = s j) a :=
  (rfl)

/-- When `l : n → ℤ` is injective and `Even (l a + Fintype.card n - 1)`, the division by `2` in
`paramAddRho l a` is exact: `2 * paramAddRho l a = l a + twoRhoOn l (fun _ _ ↦ True) a`. -/
theorem two_mul_paramAddRho {l : n → ℤ} (hl : Function.Injective l) (a : n)
    (hpar : Even (l a + Fintype.card n - 1)) :
    2 * paramAddRho l a = l a + twoRhoOn l (fun _ _ ↦ True) a := by
  classical
  have hcard : #{b : n | l b < l a} + #{b : n | l a < l b} + 1 = Fintype.card n := by
    have h := Finset.card_filter_lt_add_card_filter_gt_add_one
      (Finset.mem_image_of_mem l (Finset.mem_univ a))
    rwa [Finset.filter_image, Finset.filter_image, Finset.card_image_of_injective _ hl,
      Finset.card_image_of_injective _ hl, Finset.card_image_of_injective _ hl,
      Finset.card_univ] at h
  have heven : Even (l a + twoRhoOn l (fun _ _ ↦ True) a) := by
    obtain ⟨k, hk⟩ := hpar
    refine ⟨k - #{b : n | l a < l b}, ?_⟩
    simp only [twoRhoOn_def, true_and]
    omega
  rw [paramAddRho_def, Int.mul_ediv_cancel' heven.two_dvd]

/-- Exact doubled identity for `lowestKType s l`: when `l` is injective and
`Even (l a + Fintype.card n - 1)`,
`2 * lowestKType s l a = l a + twoRhoOn l (fun _ _ ↦ True) a`
`  - 2 * twoRhoOn l (fun i j ↦ s i = s j) a`. -/
theorem two_mul_lowestKType {α : Type*} [DecidableEq α] (s : n → α) {l : n → ℤ}
    (hl : Function.Injective l) (a : n) (hpar : Even (l a + Fintype.card n - 1)) :
    2 * lowestKType s l a =
      l a + twoRhoOn l (fun _ _ ↦ True) a - 2 * twoRhoOn l (fun i j ↦ s i = s j) a := by
  rw [lowestKType_def, mul_sub, two_mul_paramAddRho hl a hpar]

/-- Exact doubled identity for `lowestKType s l` on any `HasGap` parameter `(s, l)`. -/
theorem DiscreteSeries.HasGap.two_mul_lowestKType {gap : ℕ} {s : n → ℤˣ} {l : n → ℤ}
    (hg : DiscreteSeries.HasGap gap s l) (a : n) :
    2 * lowestKType s l a =
      l a + twoRhoOn l (fun _ _ ↦ True) a - 2 * twoRhoOn l (fun i j ↦ s i = s j) a :=
  TauCeti.two_mul_lowestKType s hg.injective a (hg.parity a)

variable [DecidableEq n] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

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
      (RCLike.ofReal (∑ a : n,
        ((twoRhoOn (-l) (fun a b ↦ ε a ≠ ε b) a * μ a +
          μ a * (μ a + twoRhoOn l (fun a b ↦ ε a = ε b) a) : ℤ) : ℝ)) : ℂ) • x +
        (glRelationCasimir ρ (fun a b ↦ ε a ≠ ε b ∧ l b < l a) x +
          glRelationCasimir ρ (fun a b ↦ ε a ≠ ε b ∧ l b < l a) x) := by
  let rem : Module.End ℂ H := glRelationCasimir ρ (fun a b ↦ ε a ≠ ε b ∧ l b < l a)
  have hnoncompact : glRelationCasimir ρ (fun a b ↦ ε a ≠ ε b) =
      (∑ a : n, twoRhoOn (-l) (fun a b ↦ ε a ≠ ε b) a • ρ (single a a 1)) + 2 • rem := by
    have hhl : ∀ a b, ε a ≠ ε b → (-l) a = (-l) b → a = b :=
      fun _ _ _ h ↦ hl (neg_injective h)
    simpa [rem, Pi.neg_apply] using
      glRelationCasimir_eq_sum_diag_sq_add_sum_twoRhoOn_smul_add_two_nsmul ρ hhl
        (r := fun a b ↦ ε a ≠ ε b) (fun _ _ h ↦ h.symm)
  rw [glRelationCasimir_top_eq_noncompact_add_block ρ ε, LinearMap.add_apply, hnoncompact,
    LinearMap.add_apply, hx.glBlockCasimir_apply (fun _ _ _ h ↦ hl h),
    glBlockCasimirEigenvalue_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hx.map_single_self_apply, two_nsmul,
    LinearMap.add_apply]
  rw [add_right_comm]
  congr 1
  simp only [← Int.cast_smul_eq_zsmul ℂ, smul_smul, ← Finset.sum_smul, ← add_smul,
    ← Finset.sum_add_distrib]
  have hscal : (∑ a : n,
      ((twoRhoOn (-l) (fun a b ↦ ε a ≠ ε b) a : ℂ) * (μ a : ℂ) +
        (μ a : ℂ) * ((μ a : ℂ) + (twoRhoOn l (fun a b ↦ ε a = ε b) a : ℂ)))) =
      (RCLike.ofReal (∑ a : n,
        ((twoRhoOn (-l) (fun a b ↦ ε a ≠ ε b) a * μ a +
          μ a * (μ a + twoRhoOn l (fun a b ↦ ε a = ε b) a) : ℤ) : ℝ)) : ℂ) := by
    simp only [Complex.coe_algebraMap]
    push_cast
    ring
  rw [hscal]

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
      (RCLike.ofReal (∑ a : n, (c a : ℝ)) : ℂ) • x + (rem x + rem x) :=
    hx.glRelationCasimir_top_apply (μ := μ) hl
  have hrem_nonpos : RCLike.re ⟪x, rem x + rem x⟫_ℂ ≤ 0 := by
    have h1 : RCLike.re ⟪x, rem x⟫_ℂ ≤ 0 :=
      re_inner_glRelationCasimir_nonpos hbound.isSignatureAdjointOn (fun _ _ h ↦ h.1) x
    rw [inner_add_right, map_add]
    linarith
  have hval_le :
      (∑ a : n, ((l a : ℝ) ^ 2 - (twoRhoOn l (fun _ _ ↦ True) a : ℝ) ^ 2) / 4) ≤
        ∑ a : n, (c a : ℝ) := by
    have hle := hbound.casimir_le
    rw [hcas_x, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.add_re,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_mul] at hle
    simp only [RCLike.re_to_complex.symm, RCLike.ofReal_re] at hle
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
  have hrel : ∀ i j : n, (decide (s i = 1) = decide (s j = 1)) ↔ s i = s j := fun i j ↦ by
    rcases Int.units_eq_one_or (s i) with hi | hi <;>
      rcases Int.units_eq_one_or (s j) with hj | hj <;> simp [hi, hj]
  have htwoRho : ∀ a : n,
      twoRhoOn l (fun i j ↦ decide (s i = 1) = decide (s j = 1)) a =
        twoRhoOn l (fun i j ↦ s i = s j) a := fun a ↦ by
    simp only [twoRhoOn_def, hrel]
  exact hx.sum_card_sq_add_mul_nonneg hg.injective
    (fun a ↦ by rw [htwoRho a]; exact hg.two_mul_lowestKType a) hbound hx_ne

end TauCeti
