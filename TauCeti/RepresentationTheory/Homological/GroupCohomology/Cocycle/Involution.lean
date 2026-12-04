/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

/-!
# Involutions, even and odd `1`-cocycles, and coboundaries

When a multiplicative endomorphism `σ : G →ₙ* G` preserves the action of `G` on an additive
commutative group `M` (`∀ g (x : M), σ g • x = g • x`), precomposition with `σ` preserves
`1`-cocycles (`groupCohomology.IsCocycle₁`). This file records the resulting algebraic properties
of `σ`-even (`c (σ g) = c g`) and `σ`-odd (`c (σ g) = -c g`) `1`-cocycles:

* `IsCocycle₁.comp_mulHom`, `IsCocycle₁.add_self_comp`, `IsCocycle₁.sub_self_comp`: precomposition
  `c ∘ σ`, `c + c ∘ σ`, and `c - c ∘ σ` preserve `IsCocycle₁`.
* `Function.Involutive.add_comp_apply`, `Function.Involutive.sub_comp_apply`: for an involution
  `σ`, `c + c ∘ σ` is `σ`-even and `c - c ∘ σ` is `σ`-odd.
* `IsCoboundary₁.apply_eq_of_forall_smul_eq`, `IsCoboundary₁.add_self_comp_eq`,
  `IsCoboundary₁.sub_self_comp_eq_zero`: a `1`-coboundary takes the same value at two elements
  acting alike, so it is `σ`-even when `σ` preserves the `G`-action and its odd part vanishes.
* `IsCoboundary₁.two_nsmul_apply_eq_zero`, `IsCoboundary₁.eq_zero_of_isSMulRegular`,
  `two_nsmul_sub_eq_zero_of_isCoboundary₁_sub`, `eq_of_isCoboundary₁_sub_of_apply_comp_eq_neg`:
  odd `1`-coboundaries are `2`-torsion, so two `σ`-odd functions differing by a `1`-coboundary
  coincide when `2` acts regularly on `M`.
* `IsCocycle₁.apply_inv_eq_neg_of_smul_eq_self`, `IsCocycle₁.apply_inv_eq_neg_of_apply_eq`,
  `IsCocycle₁.apply_inv_eq_of_apply_eq_neg`, `IsCocycle₁.apply_mul_of_apply_eq`,
  `IsCocycle₁.apply_mul_of_apply_eq_neg`: inverse and product evaluation formulas at an element
  `g'` with `c g' = ± c g`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/New/Congruences/FirstOrder/TateTwistCocycles.lean`
(`New.Selmer.add_conjGal_mem_evenClasses`, `New.Selmer.apply_withConjInv_false_eq_neg`) and
`grh/src/New/Congruences/FirstOrder/EvenClasses.lean` (`New.Selmer.evenClasses`,
`New.Selmer.withConjInv`), generalized to arbitrary `IsCocycle₁` and `IsCoboundary₁`.
-/

public section

section Involutive

namespace Function.Involutive

/-- For an involution `σ`, the symmetrization `c + c ∘ σ` is `σ`-even. -/
theorem add_comp_apply {G M : Type*} [AddCommSemigroup M] {σ : G → G}
    (hσ : Function.Involutive σ) (c : G → M) (g : G) :
    (c + c ∘ σ) (σ g) = (c + c ∘ σ) g := by
  simp only [Pi.add_apply, Function.comp_apply, hσ g, add_comm]

/-- For an involution `σ`, the antisymmetrization `c - c ∘ σ` is `σ`-odd. -/
theorem sub_comp_apply {G M : Type*} [AddCommGroup M] {σ : G → G}
    (hσ : Function.Involutive σ) (c : G → M) (g : G) :
    (c - c ∘ σ) (σ g) = -((c - c ∘ σ) g) := by
  simp only [Pi.sub_apply, Function.comp_apply, hσ g, neg_sub]

end Function.Involutive

end Involutive

namespace groupCohomology

section Precomposition

/-- Precomposing a `1`-cocycle with a multiplicative homomorphism `σ : H →ₙ* G` compatible with the
scalar multiplications yields a `1`-cocycle. -/
theorem IsCocycle₁.comp_mulHom {H G M : Type*} [Mul H] [Mul G] [AddCommGroup M]
    [SMul H M] [SMul G M] {c : G → M} (hc : IsCocycle₁ c) (σ : H →ₙ* G)
    (hσ : ∀ (h : H) (x : M), σ h • x = h • x) :
    IsCocycle₁ (c ∘ σ) := fun g h ↦ by
  simp only [Function.comp_apply, map_mul, hc (σ g) (σ h), hσ]

/-- If `σ : G →ₙ* G` preserves the action of `G` on `M`, then `c + c ∘ σ` is a `1`-cocycle. -/
theorem IsCocycle₁.add_self_comp {G M : Type*} [Mul G] [AddCommGroup M] [DistribSMul G M]
    {c : G → M} (hc : IsCocycle₁ c) (σ : G →ₙ* G) (hσ : ∀ (g : G) (x : M), σ g • x = g • x) :
    IsCocycle₁ (c + c ∘ σ) :=
  hc.add (hc.comp_mulHom σ hσ)

/-- If `σ : G →ₙ* G` preserves the action of `G` on `M`, then `c - c ∘ σ` is a `1`-cocycle. -/
theorem IsCocycle₁.sub_self_comp {G M : Type*} [Mul G] [AddCommGroup M] [DistribSMul G M]
    {c : G → M} (hc : IsCocycle₁ c) (σ : G →ₙ* G) (hσ : ∀ (g : G) (x : M), σ g • x = g • x) :
    IsCocycle₁ (c - c ∘ σ) :=
  hc.sub (hc.comp_mulHom σ hσ)

end Precomposition

section Coboundary

variable {G M : Type*} [AddCommGroup M] [SMul G M]

/-- A `1`-coboundary takes the same value at two elements `g'` and `g` that act alike on `M`. -/
theorem IsCoboundary₁.apply_eq_of_forall_smul_eq {c : G → M} (hc : IsCoboundary₁ c) {g g' : G}
    (h : ∀ x : M, g' • x = g • x) :
    c g' = c g := by
  obtain ⟨x, hx⟩ := hc
  rw [← hx g', ← hx g, h x]

/-- When `σ` preserves the `G`-action on `M`, the even part `c + c ∘ σ` of a `1`-coboundary is
`2 • c`. -/
theorem IsCoboundary₁.add_self_comp_eq {c : G → M} (hc : IsCoboundary₁ c) {σ : G → G}
    (hσ : ∀ (g : G) (x : M), σ g • x = g • x) : c + c ∘ σ = 2 • c := by
  ext g
  simp [hc.apply_eq_of_forall_smul_eq (hσ g), two_nsmul]

/-- When `σ` preserves the `G`-action on `M`, the odd part `c - c ∘ σ` of a `1`-coboundary
vanishes identically. -/
theorem IsCoboundary₁.sub_self_comp_eq_zero {c : G → M} (hc : IsCoboundary₁ c) {σ : G → G}
    (hσ : ∀ (g : G) (x : M), σ g • x = g • x) : c - c ∘ σ = 0 := by
  ext g
  simp [hc.apply_eq_of_forall_smul_eq (hσ g)]

/-- If a `1`-coboundary `c` satisfies `c g' = -c g` for an element `g'` acting like `g` on `M`,
then `2 • c g = 0`. -/
theorem IsCoboundary₁.two_nsmul_apply_eq_zero {c : G → M} (hc : IsCoboundary₁ c) {g g' : G}
    (h : ∀ x : M, g' • x = g • x) (hneg : c g' = -c g) : 2 • c g = 0 := by
  rw [two_nsmul]
  exact add_eq_zero_iff_eq_neg.2 ((hc.apply_eq_of_forall_smul_eq h).symm.trans hneg)

/-- If `2` acts regularly on `M`, then every `σ`-odd `1`-coboundary for a `σ`-invariant action
vanishes identically. -/
theorem IsCoboundary₁.eq_zero_of_isSMulRegular {c : G → M} (hc : IsCoboundary₁ c) {σ : G → G}
    (hreg : IsSMulRegular M (2 : ℕ)) (hσ : ∀ (g : G) (x : M), σ g • x = g • x)
    (hodd : ∀ g, c (σ g) = -c g) : c = 0 := by
  ext g
  have h := hc.two_nsmul_apply_eq_zero (hσ g) (hodd g)
  rw [← smul_zero (2 : ℕ)] at h
  exact hreg h

/-- If `c₁ g' = -c₁ g`, `c₂ g' = -c₂ g`, `g'` acts like `g` on `M`, and `c₁ - c₂` is a
`1`-coboundary, then `2 • (c₁ g - c₂ g) = 0`. -/
theorem two_nsmul_sub_eq_zero_of_isCoboundary₁_sub {c₁ c₂ : G → M} {g g' : G}
    (h : ∀ x : M, g' • x = g • x) (hc₁ : c₁ g' = -c₁ g) (hc₂ : c₂ g' = -c₂ g)
    (hdiff : IsCoboundary₁ (c₁ - c₂)) : 2 • (c₁ g - c₂ g) = 0 :=
  hdiff.two_nsmul_apply_eq_zero h (by simp only [Pi.sub_apply, hc₁, hc₂, neg_sub_neg, neg_sub])

/-- If `2` acts regularly on `M`, then two `σ`-odd functions differing by a `1`-coboundary for a
`σ`-invariant action are equal. -/
theorem eq_of_isCoboundary₁_sub_of_apply_comp_eq_neg {c₁ c₂ : G → M} {σ : G → G}
    (hreg : IsSMulRegular M (2 : ℕ)) (hσ : ∀ (g : G) (x : M), σ g • x = g • x)
    (hc₁ : ∀ g, c₁ (σ g) = -c₁ g) (hc₂ : ∀ g, c₂ (σ g) = -c₂ g)
    (hdiff : IsCoboundary₁ (c₁ - c₂)) : c₁ = c₂ :=
  sub_eq_zero.1 <| hdiff.eq_zero_of_isSMulRegular hreg hσ fun g ↦ by
    simp only [Pi.sub_apply, hc₁ g, hc₂ g, neg_sub_neg, neg_sub]

end Coboundary

section InvAndMul

/-- If `g` fixes `c g`, then a `1`-cocycle `c` satisfies `c g⁻¹ = -c g`. This is the variant of
`map_inv_of_isCocycle₁` for the case where `g` fixes `c g`, with no `g •` on the left. -/
theorem IsCocycle₁.apply_inv_eq_neg_of_smul_eq_self {G M : Type*} [Group G] [AddCommGroup M]
    [MulAction G M] {c : G → M} (hc : IsCocycle₁ c) {g : G} (hg : g • c g = c g) :
    c g⁻¹ = -c g := by
  have hinv : g⁻¹ • c g = c g := by
    simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) hg.symm
  have h := hc g⁻¹ g
  rw [inv_mul_cancel, map_one_of_isCocycle₁ hc, hinv] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- For a `1`-cocycle `c` with `c g' = c g`, if `g'` fixes `c g`, then `c g'⁻¹ = -c g`. -/
theorem IsCocycle₁.apply_inv_eq_neg_of_apply_eq {G M : Type*} [Group G] [AddCommGroup M]
    [MulAction G M] {c : G → M} (hc : IsCocycle₁ c) {g g' : G}
    (heq : c g' = c g) (hfix : g' • c g = c g) :
    c g'⁻¹ = -c g := by
  rw [hc.apply_inv_eq_neg_of_smul_eq_self (by rw [heq, hfix]), heq]

/-- For a `1`-cocycle `c` with `c g' = -c g`, if `g'` fixes `c g`, then `c g'⁻¹ = c g`. -/
theorem IsCocycle₁.apply_inv_eq_of_apply_eq_neg {G M : Type*} [Group G] [AddCommGroup M]
    [MulAction G M] {c : G → M} (hc : IsCocycle₁ c) {g g' : G}
    (hneg : c g' = -c g) (hfix : g' • c g = c g) :
    c g'⁻¹ = c g := by
  have h := hc g' g'⁻¹
  rw [mul_inv_cancel, map_one_of_isCocycle₁ hc, hneg, ← sub_eq_add_neg, eq_comm, sub_eq_zero,
    ← hfix] at h
  exact MulAction.injective g' h

/-- For a `1`-cocycle `c` with `c g' = c g`, `c (g * g') = c g + g • c g`. -/
theorem IsCocycle₁.apply_mul_of_apply_eq {G M : Type*} [Mul G] [AddCommGroup M] [SMul G M]
    {c : G → M} (hc : IsCocycle₁ c) {g g' : G} (heq : c g' = c g) :
    c (g * g') = c g + g • c g := by
  rw [hc g g', heq, add_comm]

/-- For a `1`-cocycle `c` with `c g' = -c g`, `c (g * g') = c g - g • c g`. -/
theorem IsCocycle₁.apply_mul_of_apply_eq_neg {G M : Type*} [Mul G] [AddCommGroup M]
    [DistribSMul G M] {c : G → M} (hc : IsCocycle₁ c) {g g' : G} (hneg : c g' = -c g) :
    c (g * g') = c g - g • c g := by
  rw [hc g g', hneg, smul_neg, neg_add_eq_sub]

end InvAndMul

end groupCohomology
