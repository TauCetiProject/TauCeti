/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import Mathlib.Algebra.Ring.GeomSum

/-!
# Telescope maps of sequences on derived complete modules

Let `M` be a derived `I`-complete module and `a` a sequence of scalars. The telescope map
`TauCeti.seqTelescope M a`, `(xₖ) ↦ (xₖ - aₖ • xₖ₊₁)`, is bijective as soon as some `f ∈ I` divides
the product of every `m` consecutive terms of `a`
(`TauCeti.IsDerivedComplete.bijective_seqTelescope`). For a constant sequence `a = f ∈ I` and
`m = 1` this is the bijectivity of `TauCeti.telescope M f` that defines derived completeness. It
shows for instance that a module that is derived complete along `q ^ m - 1` has vanishing `lim`
and `lim¹` for the tower `M ←(q - 1) M ←(q² - 1) M ← ⋯`, whose transitions are not multiples of
`q ^ m - 1` individually.

## Implementation notes

Write the telescope map as `1 - D`, where `D(x)ₖ = aₖ • xₖ₊₁`. The power `Dᵐ` multiplies `xₖ₊ₘ` by
the product of `m` consecutive terms of `a`, so it is `f` times an endomorphism of `ℕ → M`, and
`1 - Dᵐ` is bijective on the derived `I`-complete module `ℕ → M`
(`TauCeti.IsDerivedComplete.bijective_one_sub_smul`). By the geometric series, `1 - Dᵐ` is
`1 - D` composed on either side with `∑_{i < m} Dⁱ`, so `1 - D` is injective and surjective.

## References

* [Stacks Project, Section 15.93, Tag 091N](https://stacks.math.columbia.edu/tag/091N), in
  particular Lemma 15.93.1 (Tag 091P) for the telescope description of derived completeness.
-/

public section

open Finset Function

namespace TauCeti

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

variable (M) in
/-- The `n`-th power of the map `(xₖ) ↦ (aₖ • xₖ₊₁)` multiplies `xₖ₊ₙ` by the product of the
`n` terms of `a` from `aₖ` on. -/
private lemma pow_pi_smul_proj_apply (a : ℕ → R) (n : ℕ) (x : ℕ → M) (k : ℕ) :
    ((LinearMap.pi fun j ↦ a j • LinearMap.proj (j + 1) : Module.End R (ℕ → M)) ^ n) x k =
      (∏ j ∈ Ico k (k + n), a j) • x (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih =>
    simp [pow_succ, mul_apply_eq_comp, ih, smul_smul, ← Nat.add_assoc,
      prod_Ico_succ_top (Nat.le_add_right k n)]

/-- On a derived `I`-complete module, the telescope map of a sequence `a` of scalars is bijective
if some `f ∈ I` divides the product of every `m` consecutive terms of `a`. -/
theorem IsDerivedComplete.bijective_seqTelescope {I : Ideal R} (hM : IsDerivedComplete I M)
    {f : R} (hf : f ∈ I) {a : ℕ → R} {m : ℕ} (h : ∀ k, f ∣ ∏ j ∈ Ico k (k + m), a j) :
    Bijective (seqTelescope M a) := by
  set D : Module.End R (ℕ → M) := LinearMap.pi fun j ↦ a j • LinearMap.proj (j + 1)
  choose g hg using h
  -- `Dᵐ` is `f` times the endomorphism `(xₖ) ↦ (gₖ • xₖ₊ₘ)`.
  have hDm : D ^ m = f • (LinearMap.pi fun k ↦ g k • LinearMap.proj (k + m)) := by
    ext x k
    simp [D, pow_pi_smul_proj_apply, hg, mul_smul]
  have hbij : Bijective ⇑(1 - D ^ m) :=
    hDm ▸ (IsDerivedComplete.pi fun _ ↦ hM).bijective_one_sub_smul hf _
  have hT : seqTelescope M a = 1 - D := by
    ext x k
    simp [D]
  rw [hT]
  -- `1 - Dᵐ` factors through `1 - D` on both sides.
  refine ⟨?_, ?_⟩
  · rw [← geom_sum_mul_neg, FunLike.coe_mul_eq_comp] at hbij
    exact hbij.1.of_comp
  · rw [← mul_neg_geom_sum, FunLike.coe_mul_eq_comp] at hbij
    exact hbij.2.of_comp

end TauCeti
