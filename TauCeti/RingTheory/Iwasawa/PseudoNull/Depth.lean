/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Depth.Basic
public import TauCeti.RingTheory.Iwasawa.PseudoNull.Basic
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.Ideal.Height

/-!
# Depth and pseudo-null submodules

`TauCeti.Iwasawa.depth_ne_zero_iff_forall_isPseudoNull_eq_bot` characterizes positive depth over a
two-dimensional Noetherian local ring by the absence of nonzero pseudo-null submodules. It combines
`Ideal.FG.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes` with the pseudo-null annihilator
criterion.
-/

public section

open IsLocalRing

namespace TauCeti.Iwasawa

universe u v

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Small.{v} R]

/-- In dimension two, a module over a Noetherian local ring has positive depth exactly when it
has no nonzero pseudo-null submodule. -/
theorem depth_ne_zero_iff_forall_isPseudoNull_eq_bot [IsLocalRing R] [IsNoetherianRing R]
    [Module R M] (hdim : ringKrullDim R = 2) :
    depth (ModuleCat.of R M) ≠ 0 ↔ ∀ N : Submodule R M, IsPseudoNull R N → N = ⊥ := by
  rw [ne_eq,
    Ideal.FG.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes (IsNoetherian.noetherian _)]
  constructor
  · intro h N hN
    by_contra hbot
    have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hbot
    have := hN.finite
    obtain ⟨p, hp⟩ := associatedPrimes.nonempty R N
    have hp' := AssociatedPrimes.mem_iff.mp hp
    have := hp'.isPrime
    have hheight := isPseudoNull_iff_annihilator.mp hN ⟨p, hp'.isPrime⟩
      (Submodule.annihilator_top.symm.trans_le hp'.annihilator_le)
    have hmax := (Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim).mp hheight
    exact h (hmax ▸ associatedPrimes.subset_of_injective N.injective_subtype hp)
  · intro h hass
    obtain ⟨_, f, hf⟩ :=
      (isAssociatedPrime_iff_exists_injective_linearMap (maximalIdeal R) M).mp
        (AssociatedPrimes.mem_iff.mp hass)
    have hres : IsPseudoNull R (R ⧸ maximalIdeal R) :=
      (isPseudoNull_iff_exists_pow_le_annihilator hdim).mpr
        ⟨1, by rw [pow_one, Ideal.annihilator_quotient]⟩
    have hN := hres.of_surjective f.rangeRestrict f.surjective_rangeRestrict
    have : Nontrivial (R ⧸ maximalIdeal R) :=
      Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal R).ne_top
    exact (LinearMap.ne_zero_of_injective hf) (LinearMap.range_eq_bot.mp (h _ hN))

end TauCeti.Iwasawa
