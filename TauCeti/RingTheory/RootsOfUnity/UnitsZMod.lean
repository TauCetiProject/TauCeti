/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Units modulo `n` and primitive roots of unity

A chosen primitive `n`-th root gives a bijection from the units modulo `n`
to the primitive `n`-th roots. The map raises the chosen root to the least
nonnegative representative of the unit.

## Main results

* `IsPrimitiveRoot.unitsZModEquivPrimitiveRoots`: units modulo `n` index the primitive roots.
* `IsPrimitiveRoot.unitsZModEquivPrimitiveRoots_apply`: the image is the prescribed power.

## References

* `Shtuka.FiniteChecks.frame_bijective` in `FSSpectral/ShtukasOverZ/Shtuka/FiniteChecks.lean`.
-/

public section

namespace IsPrimitiveRoot

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n] {ζ : R}

/-- A chosen primitive root `ζ` gives an equivalence from units modulo `n` to
primitive `n`-th roots by raising `ζ` to the least nonnegative representative.
Mathlib's `primitiveRootsPowEquiv` gives a permutation of the primitive roots
for a fixed unit exponent. -/
noncomputable def unitsZModEquivPrimitiveRoots (hζ : IsPrimitiveRoot ζ n) :
    (ZMod n)ˣ ≃ primitiveRoots n R := by
  refine Equiv.ofBijective (fun u ↦
    ⟨ζ ^ (u : ZMod n).val,
      (mem_primitiveRoots (NeZero.pos n)).2
        (hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime u))⟩) ?_
  constructor
  · intro u v h
    have hp : ζ ^ (u : ZMod n).val = ζ ^ (v : ZMod n).val :=
      congrArg Subtype.val h
    exact Units.ext (ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hp))
  · rintro ⟨ξ, hξ⟩
    have hξ' : IsPrimitiveRoot ξ n := (mem_primitiveRoots (NeZero.pos n)).1 hξ
    obtain ⟨i, hi, hcop, heq⟩ := hζ.isPrimitiveRoot_iff.mp hξ'
    refine ⟨ZMod.unitOfCoprime i hcop, Subtype.ext ?_⟩
    change ζ ^ (↑(ZMod.unitOfCoprime i hcop) : ZMod n).val = ξ
    rwa [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hi]

/-- The value of the primitive root indexed by `u` is the corresponding power of `ζ`. -/
@[simp]
theorem unitsZModEquivPrimitiveRoots_apply (hζ : IsPrimitiveRoot ζ n) (u : (ZMod n)ˣ) :
    (hζ.unitsZModEquivPrimitiveRoots u : R) = ζ ^ (u : ZMod n).val :=
  (rfl)

end IsPrimitiveRoot
