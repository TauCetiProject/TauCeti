/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Involutions, even and odd `1`-cocycles, and coboundaries

When a multiplicative endomorphism `σ : G →ₙ* G` preserves the action of `G` on an additive
commutative group `M` (`∀ g (x : M), σ g • x = g • x`), precomposition with `σ` preserves
`1`-cocycles (`groupCohomology.IsCocycle₁`). This file records the resulting algebraic properties
of `σ`-even (`c (σ g) = c g`) and `σ`-odd (`c (σ g) = -c g`) `1`-cocycles:

* `IsCocycle₁.comp_mulHom`, `IsCocycle₁.add_self_comp`, `IsCocycle₁.sub_self_comp`: precomposition
  `c ∘ σ`, `c + c ∘ σ`, and `c - c ∘ σ` preserve `IsCocycle₁`.
* `add_self_comp_apply_of_involutive`, `sub_self_comp_apply_of_involutive`,
  `add_self_comp_add_sub_self_comp`: involutive even/odd invariance and `2 • c` decomposition.
* `IsCoboundary₁.apply_comp_eq`, `IsCoboundary₁.add_self_comp_eq`,
  `IsCoboundary₁.sub_self_comp_eq_zero`: every `1`-coboundary is `σ`-even when `σ` preserves the
  `G`-action, so its odd part vanishes.
* `IsCoboundary₁.two_nsmul_apply_eq_zero`, `IsCoboundary₁.eq_zero_of_isSMulRegular`,
  `two_nsmul_sub_eq_zero_of_isCoboundary₁_sub_of_odd`, `eq_of_isCoboundary₁_sub_of_odd`: odd
  `1`-coboundaries are `2`-torsion, so two `σ`-odd functions differing by a `1`-coboundary coincide
  when `2` acts regularly on `M`.
* `IsCocycle₁.apply_inv_eq_neg_of_smul_eq_self`, `IsCocycle₁.apply_inv_comp_eq_neg_of_even`,
  `IsCocycle₁.apply_inv_comp_eq_of_odd`, `IsCocycle₁.apply_mul_comp_of_even`,
  `IsCocycle₁.apply_mul_comp_of_odd`: inverse and `g * σ g` evaluation formulas.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/New/Congruences/FirstOrder/TateTwistCocycles.lean`
(`New.Selmer.add_conjGal_mem_evenClasses`, `New.Selmer.apply_withConjInv_false_eq_neg`) and
`grh/src/New/Congruences/FirstOrder/EvenClasses.lean` (`New.Selmer.evenClasses`,
`New.Selmer.withConjInv`), generalized to arbitrary `IsCocycle₁` and `IsCoboundary₁`.
-/

public section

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
    IsCocycle₁ (c + c ∘ σ) := fun g h ↦ by
  have hcσ := hc.comp_mulHom σ hσ g h
  simp only [Pi.add_apply, hc g h, hcσ, smul_add]
  ac_rfl

/-- If `σ : G →ₙ* G` preserves the action of `G` on `M`, then `c - c ∘ σ` is a `1`-cocycle. -/
theorem IsCocycle₁.sub_self_comp {G M : Type*} [Mul G] [AddCommGroup M] [DistribSMul G M]
    {c : G → M} (hc : IsCocycle₁ c) (σ : G →ₙ* G) (hσ : ∀ (g : G) (x : M), σ g • x = g • x) :
    IsCocycle₁ (c - c ∘ σ) := fun g h ↦ by
  have hcσ := hc.comp_mulHom σ hσ g h
  simp only [Pi.sub_apply, hc g h, hcσ, smul_sub]
  rw [sub_add_sub_comm]

/-- For an involution `σ`, the symmetrization `c + c ∘ σ` is `σ`-even. -/
theorem add_self_comp_apply_of_involutive {G M : Type*} [AddCommSemigroup M] {σ : G → G}
    (hσ : Function.Involutive σ) (c : G → M) (g : G) :
    (c + c ∘ σ) (σ g) = (c + c ∘ σ) g := by
  simp only [Pi.add_apply, Function.comp_apply, hσ g, add_comm]

/-- For an involution `σ`, the antisymmetrization `c - c ∘ σ` is `σ`-odd. -/
theorem sub_self_comp_apply_of_involutive {G M : Type*} [AddCommGroup M] {σ : G → G}
    (hσ : Function.Involutive σ) (c : G → M) (g : G) :
    (c - c ∘ σ) (σ g) = -((c - c ∘ σ) g) := by
  simp only [Pi.sub_apply, Function.comp_apply, hσ g, neg_sub]

/-- The even and odd parts `c + c ∘ σ` and `c - c ∘ σ` add up to `2 • c`. -/
theorem add_self_comp_add_sub_self_comp {G M : Type*} [AddCommGroup M] (σ : G → G) (c : G → M) :
    (c + c ∘ σ) + (c - c ∘ σ) = 2 • c := by
  ext g
  simp [two_nsmul]

end Precomposition

section Coboundary

variable {G M : Type*} [AddCommGroup M] [SMul G M]

/-- Every `1`-coboundary satisfies `c (σ g) = c g` whenever `σ g` and `g` act alike on `M`. -/
theorem IsCoboundary₁.apply_comp_eq {c : G → M} (hc : IsCoboundary₁ c) {σ : G → G} {g : G}
    (hσ : ∀ x : M, σ g • x = g • x) :
    c (σ g) = c g := by
  obtain ⟨x, hx⟩ := hc
  rw [← hx (σ g), ← hx g, hσ x]

/-- When `σ` preserves the `G`-action on `M`, the even part `c + c ∘ σ` of a `1`-coboundary is
`2 • c`. -/
theorem IsCoboundary₁.add_self_comp_eq {c : G → M} (hc : IsCoboundary₁ c) {σ : G → G}
    (hσ : ∀ (g : G) (x : M), σ g • x = g • x) : c + c ∘ σ = 2 • c := by
  ext g
  simp [hc.apply_comp_eq (hσ g), two_nsmul]

/-- When `σ` preserves the `G`-action on `M`, the odd part `c - c ∘ σ` of a `1`-coboundary
vanishes identically. -/
theorem IsCoboundary₁.sub_self_comp_eq_zero {c : G → M} (hc : IsCoboundary₁ c) {σ : G → G}
    (hσ : ∀ (g : G) (x : M), σ g • x = g • x) : c - c ∘ σ = 0 := by
  ext g
  simp [hc.apply_comp_eq (hσ g)]

/-- If a `1`-coboundary `c` satisfies `c (σ g) = -c g` and `σ g` acts like `g` on `M`, then
`2 • c g = 0`. -/
theorem IsCoboundary₁.two_nsmul_apply_eq_zero {c : G → M} (hc : IsCoboundary₁ c) {σ : G → G}
    {g : G} (hσ : ∀ x : M, σ g • x = g • x) (hodd : c (σ g) = -c g) : 2 • c g = 0 := by
  rw [two_nsmul]
  exact add_eq_zero_iff_eq_neg.2 ((hc.apply_comp_eq hσ).symm.trans hodd)

/-- If `2` acts regularly on `M`, then every `σ`-odd `1`-coboundary for a `σ`-invariant action
vanishes identically. -/
theorem IsCoboundary₁.eq_zero_of_isSMulRegular {c : G → M} (hc : IsCoboundary₁ c) {σ : G → G}
    (hreg : IsSMulRegular M (2 : ℕ)) (hσ : ∀ (g : G) (x : M), σ g • x = g • x)
    (hodd : ∀ g, c (σ g) = -c g) : c = 0 := by
  ext g
  have h := hc.two_nsmul_apply_eq_zero (hσ g) (hodd g)
  rw [← smul_zero (2 : ℕ)] at h
  exact hreg h

/-- If `c₁` and `c₂` are `σ`-odd at `g` and `c₁ - c₂` is a `1`-coboundary with `σ g` acting like
`g` on `M`, then `2 • (c₁ g - c₂ g) = 0`. -/
theorem two_nsmul_sub_eq_zero_of_isCoboundary₁_sub_of_odd {c₁ c₂ : G → M} {σ : G → G} {g : G}
    (hσ : ∀ x : M, σ g • x = g • x) (hc₁ : c₁ (σ g) = -c₁ g) (hc₂ : c₂ (σ g) = -c₂ g)
    (hdiff : IsCoboundary₁ (c₁ - c₂)) : 2 • (c₁ g - c₂ g) = 0 :=
  hdiff.two_nsmul_apply_eq_zero hσ (by simp only [Pi.sub_apply, hc₁, hc₂, neg_sub_neg, neg_sub])

/-- If `2` acts regularly on `M`, then two `σ`-odd functions differing by a `1`-coboundary for a
`σ`-invariant action are equal. -/
theorem eq_of_isCoboundary₁_sub_of_odd {c₁ c₂ : G → M} {σ : G → G}
    (hreg : IsSMulRegular M (2 : ℕ)) (hσ : ∀ (g : G) (x : M), σ g • x = g • x)
    (hc₁ : ∀ g, c₁ (σ g) = -c₁ g) (hc₂ : ∀ g, c₂ (σ g) = -c₂ g)
    (hdiff : IsCoboundary₁ (c₁ - c₂)) : c₁ = c₂ :=
  sub_eq_zero.1 <| hdiff.eq_zero_of_isSMulRegular hreg hσ fun g ↦ by
    simp only [Pi.sub_apply, hc₁ g, hc₂ g, neg_sub_neg, neg_sub]

end Coboundary

section InvAndMul

/-- If `g` fixes `c g`, then a `1`-cocycle `c` satisfies `c g⁻¹ = -c g`. Only `MulAction` is
needed (unlike `map_inv_of_isCocycle₁`, which requires `DistribMulAction`). -/
theorem IsCocycle₁.apply_inv_eq_neg_of_smul_eq_self {G M : Type*} [Group G] [AddCommGroup M]
    [MulAction G M] {c : G → M} (hc : IsCocycle₁ c) {g : G} (hg : g • c g = c g) :
    c g⁻¹ = -c g := by
  have hinv : g⁻¹ • c g = c g := by
    simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) hg.symm
  have h := hc g⁻¹ g
  rw [inv_mul_cancel, map_one_of_isCocycle₁ hc, hinv] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- For a `1`-cocycle `c` with `c (σ g) = c g`, if `σ g` and `g` act alike on `c g` and `g` fixes
`c g`, then `c (σ g)⁻¹ = -c g`. -/
theorem IsCocycle₁.apply_inv_comp_eq_neg_of_even {G M : Type*} [Group G] [AddCommGroup M]
    [MulAction G M] {c : G → M} (hc : IsCocycle₁ c) {σ : G → G} {g : G}
    (heven : c (σ g) = c g) (hσ : σ g • c g = g • c g) (hg : g • c g = c g) :
    c (σ g)⁻¹ = -c g := by
  rw [hc.apply_inv_eq_neg_of_smul_eq_self (by rw [heven, hσ, hg]), heven]

/-- For a `1`-cocycle `c` with `c (σ g) = -c g`, if `σ g` and `g` act alike on `c g` and `g` fixes
`c g`, then `c (σ g)⁻¹ = c g`. -/
theorem IsCocycle₁.apply_inv_comp_eq_of_odd {G M : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] {c : G → M} (hc : IsCocycle₁ c) {σ : G → G} {g : G}
    (hodd : c (σ g) = -c g) (hσ : σ g • c g = g • c g) (hg : g • c g = c g) :
    c (σ g)⁻¹ = c g := by
  have hfix : σ g • c (σ g) = c (σ g) := by
    rw [hodd, smul_neg, hσ, hg]
  rw [hc.apply_inv_eq_neg_of_smul_eq_self hfix, hodd, neg_neg]

/-- For a `1`-cocycle `c` with `c (σ g) = c g`, `c (g * σ g) = c g + g • c g`. -/
theorem IsCocycle₁.apply_mul_comp_of_even {G M : Type*} [Mul G] [AddCommGroup M] [SMul G M]
    {c : G → M} (hc : IsCocycle₁ c) {σ : G → G} {g : G} (heven : c (σ g) = c g) :
    c (g * σ g) = c g + g • c g := by
  rw [hc g (σ g), heven, add_comm]

/-- For a `1`-cocycle `c` with `c (σ g) = -c g`, `c (g * σ g) = c g - g • c g`. -/
theorem IsCocycle₁.apply_mul_comp_of_odd {G M : Type*} [Mul G] [AddCommGroup M] [DistribSMul G M]
    {c : G → M} (hc : IsCocycle₁ c) {σ : G → G} {g : G} (hodd : c (σ g) = -c g) :
    c (g * σ g) = c g - g • c g := by
  rw [hc g (σ g), hodd, smul_neg, neg_add_eq_sub]

end InvAndMul

end groupCohomology
