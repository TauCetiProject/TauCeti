/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.FinitePresentation
import TauCeti.RingTheory.Localization.Module

/-!
# Trivializing invertible modules on principal opens

If an invertible module becomes free upon localization at a submonoid, it becomes free of rank
one after inverting a single element of that submonoid.
-/

public section

namespace Module.Invertible

/-- When an invertible module becomes free after localization at `S`, it has
a generator freely spanning it after localization at a single element of `S`. -/
theorem exists_bijective_localizedModuleMap_toSpanSingleton {R N : Type*}
    [CommRing R] [AddCommGroup N] [Module R N] [Module.Invertible R N]
    (S : Submonoid R) [Module.Free (Localization S) (LocalizedModule S N)] :
    ∃ r ∈ S, ∃ e : N, Function.Bijective
      (LocalizedModule.map (.powers r) (LinearMap.toSpanSingleton R N e)) := by
  let A := Localization S
  let P := LocalizedModule S N
  let j := LocalizedModule.mkLinearMap S N
  obtain ⟨b⟩ := Module.Invertible.free_iff_linearEquiv.mp (inferInstance : Module.Free A P)
  obtain ⟨h, -, -, hh⟩ := Module.FinitePresentation.exists_bijective_map_of_isLocalizedModule
    S (Algebra.linearMap R A) j (b.symm.restrictScalars R)
  have he : h = LinearMap.toSpanSingleton R N (h 1) := by
    exact LinearMap.ext_ring (by simp)
  have : Module.FinitePresentation R N := Module.finitePresentation_of_projective R N
  obtain ⟨r, hr, hr'⟩ := exists_bijective_map_powers S (Algebra.linearMap R A) j h hh
  rw [he] at hr'
  exact ⟨r, hr, h 1, hr' r dvd_rfl⟩

end Module.Invertible
