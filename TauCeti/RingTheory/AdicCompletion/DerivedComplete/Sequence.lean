/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import TauCeti.Algebra.Module.LinearMap.End

/-!
# Telescope maps of sequences on derived complete modules

Let `M` be a derived `I`-complete module and `a` a sequence of scalars. The telescope map
`TauCeti.seqTelescope M a`, `(xₖ) ↦ (xₖ - aₖ • xₖ₊₁)`, is bijective as soon as some `f ∈ I` divides
the product of every `m` consecutive terms of `a`
(`TauCeti.IsDerivedComplete.bijective_seqTelescope`). For a constant sequence `a = f ∈ I` and
`m = 1` this is the bijectivity of `TauCeti.telescope M f` that defines derived completeness. It
shows for instance that a module that is derived complete along `q ^ m - 1` for some `m ≥ 1` has
vanishing `lim` and `lim¹` for the tower `M ←(q - 1) M ←(q² - 1) M ← ⋯`, although its transitions
are not individually multiples of `q ^ m - 1`. Applied to constant sequences, it also shows that
derived `I`-completeness depends only on the radical of `I` (`TauCeti.isDerivedComplete_radical_iff`).

## Implementation notes

The telescope map is `1 - D` for the weighted shift `D = TauCeti.weightedShift M a`. The power
`Dᵐ` multiplies `xₖ₊ₘ` by the product of `m` consecutive terms of `a`
(`TauCeti.weightedShift_pow_apply`), so it is `f` times an endomorphism of `ℕ → M`, and `1 - Dᵐ` is
bijective on the derived `I`-complete module `ℕ → M`
(`TauCeti.IsDerivedComplete.bijective_one_sub_smul`). By the geometric series, `1 - Dᵐ` is `1 - D`
composed on either side with `∑_{i < m} Dⁱ`, so `1 - D` is injective and surjective.

## References

* [Stacks Project, Section 15.94, Tag 091N](https://stacks.math.columbia.edu/tag/091N), in
  particular Lemma 15.94.1 (Tag 091P) for the telescope description of derived completeness.
-/

public section

open Finset Function

namespace TauCeti

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- On a derived `I`-complete module, the telescope map of a sequence `a` of scalars is bijective
if some `f ∈ I` divides the product of every `m` consecutive terms of `a`. -/
theorem IsDerivedComplete.bijective_seqTelescope {I : Ideal R} (hM : IsDerivedComplete I M)
    {f : R} (hf : f ∈ I) {a : ℕ → R} {m : ℕ} (h : ∀ k, f ∣ ∏ j ∈ Ico k (k + m), a j) :
    Bijective (seqTelescope M a) := by
  choose g hg using h
  -- `Dᵐ` is `f` times the endomorphism `(xₖ) ↦ (gₖ • xₖ₊ₘ)`.
  have hDm : weightedShift M a ^ m = f • (LinearMap.pi fun k ↦ g k • LinearMap.proj (k + m)) := by
    ext x k
    simp [weightedShift_pow_apply, hg, mul_smul]
  have hbij : Bijective ⇑(1 - weightedShift M a ^ m) :=
    hDm ▸ (IsDerivedComplete.pi fun _ ↦ hM).bijective_one_sub_smul hf _
  rw [seqTelescope_eq_one_sub]
  have hpow : IsUnit (weightedShift M a ^ m - 1) := by
    simpa only [neg_sub] using ((Module.End.isUnit_iff _).mpr hbij).neg
  have hsub := (weightedShift M a).sub_one_bijective_of_pow_sub_one_bijective
    ((Module.End.isUnit_iff _).mp hpow)
  apply (Module.End.isUnit_iff _).mp
  simpa only [neg_sub] using ((Module.End.isUnit_iff _).mpr hsub).neg

/-- Derived `I`-completeness of a module only depends on the radical of `I`. -/
@[simp]
theorem isDerivedComplete_radical_iff {I : Ideal R} :
    IsDerivedComplete I.radical M ↔ IsDerivedComplete I M :=
  ⟨fun h ↦ h.of_le Ideal.le_radical, fun h ↦ isDerivedComplete_iff.2 fun f ⟨n, hn⟩ ↦ by
    rw [← seqTelescope_const]
    exact h.bijective_seqTelescope hn (m := n) fun k ↦ by simp⟩

end TauCeti
