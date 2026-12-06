/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.FinitePresentation
import TauCeti.Algebra.Module.LocalizedModule.Map

/-!
# Trivializing invertible modules on principal opens

If the localization of a ring at a submonoid is a unique factorization domain,
an invertible module becomes free of rank one after inverting an element of that submonoid.
-/

public section

namespace Module.Invertible

/-- When the localization at `S` is a unique factorization domain, an invertible module has
a generator freely spanning it after localization at a single element of `S`. -/
theorem exists_bijective_localized_smuls {R N : Type*}
    [CommRing R] [AddCommGroup N] [Module R N] [Module.Invertible R N]
    (S : Submonoid R) [IsDomain (Localization S)] [UniqueFactorizationMonoid (Localization S)] :
    ∃ r ∈ S, ∃ e : N, Function.Bijective
      (LocalizedModule.map (.powers r) (LinearMap.toSpanSingleton R N e)) := by
  let A := Localization S
  let P := LocalizedModule S N
  let j := LocalizedModule.mkLinearMap S N
  have : IsGCDMonoid A := ⟨UniqueFactorizationMonoid.toGCDMonoid A⟩
  obtain ⟨b⟩ := Module.Invertible.free_iff_linearEquiv.mp (inferInstance : Module.Free A P)
  obtain ⟨⟨e, d⟩, hd⟩ := IsLocalizedModule.surj S j (b.symm 1)
  have hd' : j e = (algebraMap R A d) • b.symm 1 := by
    exact hd.symm.trans (IsScalarTower.algebraMap_smul A (d : R) (b.symm 1)).symm
  have he : j e = b.symm (algebraMap R A d) := by
    rw [hd', ← map_smul, smul_eq_mul, mul_one]
  have hj : Function.Bijective
      (IsLocalizedModule.map S (Algebra.linearMap R A) j (LinearMap.toSpanSingleton R N e)) := by
    rw [IsLocalizedModule.map_toSpanSingleton, LinearMap.coe_restrictScalars, he]
    convert b.symm.bijective.comp (IsLocalization.map_units A d).smul_bijective using 1
    ext a
    simp only [Function.comp_apply, LinearMap.toSpanSingleton_apply, ← map_smul, smul_eq_mul,
      mul_comm]
  have : Module.FinitePresentation R N := Module.finitePresentation_of_projective R N
  obtain ⟨r, hr, h⟩ := exists_bijective_map_powers S (Algebra.linearMap R A) j _ hj
  exact ⟨r, hr, e, h r dvd_rfl⟩

end Module.Invertible
