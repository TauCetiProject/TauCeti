/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Galois groups of faithfully flat extensions

Let `B` be a faithfully flat `A`-algebra, with total quotient rings `K` of `A` and `L` of `B`.
Suppose `G` acts on `B` and `L` and the map `B → L` is equivariant. If the action on `L`
is faithful with fixed ring `K`, the action on `B` is faithful with fixed ring `A`.
The rings may have zero divisors.

## References

* The restriction of the group action adapts Thomas Browning's
  `IsGaloisGroup.of_isFractionRing` in `Mathlib/RingTheory/IsGaloisGroup/Basic.lean`.
* The divisibility argument is shared with Taylor Dupuy, Thomas Tucker and
  Zhuoran Wang's `TauCeti.IsIntegrallyClosed.of_faithfullyFlat` in
  `TauCeti/RingTheory/Flat/IntegrallyClosed.lean`.
-/

public section

open scoped nonZeroDivisors

/-- Suppose `G` acts on `B` and its total quotient ring `L`, and `B → L` is equivariant.
Let `B` be faithfully flat over `A` with `A → B → L` factoring through the total quotient
ring `K` of `A`. If `G` is a Galois group of `L/K`, then the given action on `B` makes `G`
a Galois group of `B/A`. -/
theorem TauCeti.isGaloisGroup_of_isFractionRing_of_faithfullyFlat (G A B K L : Type*) [Group G]
    [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    [CommSemiring K] [CommSemiring L] [Algebra K L] [Algebra A K] [IsFractionRing A K]
    [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A K L]
    [IsScalarTower A B L] [MulSemiringAction G B] [MulSemiringAction G L]
    [SMulDistribClass G B L] [hG : IsGaloisGroup G K L] : IsGaloisGroup G A B := by
  have hc (a : A) : algebraMap K L (algebraMap A K a) = algebraMap B L (algebraMap A B a) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hinj : Function.Injective (algebraMap B L) :=
    IsLocalization.injectiveₛ L (M := B⁰) fun _ hb ↦ isRegular_iff_mem_nonZeroDivisors.mpr hb
  refine ⟨⟨fun {g g'} h ↦ ?_⟩, ⟨fun g a x ↦ hinj ?_⟩, ⟨fun x hx ↦ ?_⟩⟩
  · have he : MulSemiringAction.toRingHom G L g = MulSemiringAction.toRingHom G L g' := by
      refine IsLocalization.ringHom_ext B⁰ (RingHom.ext fun b ↦ ?_)
      simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, ← algebraMap.coe_smul', h]
    exact hG.faithful.eq_of_smul_eq_smul (fun y ↦ DFunLike.congr_fun he y)
  · simp only [Algebra.smul_def, algebraMap.coe_smul', map_mul, ← hc, smul_mul', smul_algebraMap]
  · obtain ⟨k, hk⟩ := hG.isInvariant.isInvariant (algebraMap B L x)
      (fun g ↦ by rw [← algebraMap.coe_smul', hx])
    -- Write the fixed element as a fraction over A and descend divisibility by its denominator.
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq A⁰ k
    have hab : algebraMap A B (b : A) ∣ algebraMap A B a := by
      refine ⟨x, hinj ?_⟩
      simpa only [map_mul, hc, hk] using
        congrArg (algebraMap K L) (IsLocalization.mk'_spec' K a b).symm
    obtain ⟨c, rfl⟩ := TauCeti.algebraMap_dvd_algebraMap_iff_of_faithfullyFlat.mp hab
    rw [IsLocalization.mk'_mul_cancel_left, hc] at hk
    exact ⟨c, hinj hk⟩
