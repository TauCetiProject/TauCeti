/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.RingTheory.AdicCompletion.BoundedPowerTorsion
import TauCeti.RingTheory.Ideal.Maps

/-!
# Additive maps out of a completion at a natural number

Comparison maps may change the scalar action. For derived `p`-complete targets it suffices
to check equality before completion even for maps which are only known to be additive.
-/

public section

open TauCeti Pointwise

namespace AdicCompletion

variable {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {p : ℕ}

/-- An additive map to a derived `p`-complete module is determined by its values on `M`.
The rings acting on the source and target need not be related. -/
theorem addMonoidHom_ext_of_isDerivedComplete (hN : IsDerivedComplete (Ideal.span {(p : S)}) N)
    {f g : AdicCompletion (Ideal.span {(p : R)}) M →+ N}
    (h : ∀ m, f (of (Ideal.span {(p : R)}) M m) = g (of (Ideal.span {(p : R)}) M m)) :
    f = g := by
  rw [← Ideal.map_span_natCast (algebraMap ℤ S), isDerivedComplete_map_iff] at hN
  let d : AdicCompletion (Ideal.span {(p : R)}) M →ₗ[ℤ] N :=
    { toFun := ⇑(f - g)
      map_add' := map_add (f - g)
      map_smul' := fun n x ↦ map_zsmul (f - g) n x }
  have hz : LinearMap.range d = ⊥ := by
    apply hN.eq_bot_of_le_pointwise_smul (Ideal.mem_span_singleton_self _)
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, y, he⟩ := exists_eq_of_add_pow_smul x 1
    have hd : d (of (Ideal.span {(p : R)}) M a) = 0 := sub_eq_zero.mpr (h a)
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
      ⟨d y, LinearMap.mem_range_self _ _, ?_⟩
    rw [he, map_add, hd, zero_add, pow_one, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      map_nsmul]
  exact AddMonoidHom.ext fun x ↦ sub_eq_zero.mp
    ((Submodule.eq_bot_iff _).mp hz _ (LinearMap.mem_range_self d x))

end AdicCompletion
