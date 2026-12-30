/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# Descent of linear characters

Suppose a commutative semiring `K` contains a primitive `n`-th root for `n ≠ 0` and embeds
into a commutative semiring `L`. If the `n`-th roots of unity in `L` form a cyclic group
(as in any integral domain), the image of the primitive root generates it. Thus every linear
character over `L` with values in this group comes from a unique linear character over `K`.

The power condition holds whenever the exponent of the source monoid divides `n`, but only
the values of the character need to satisfy it. This gives the coefficient descent used to
realize monomial representations over cyclotomic fields.

## References

* J.-P. Serre, *Linear Representations of Finite Groups* (1977), Section 12.3.
-/

public section

universe u v w

namespace MonoidHom

variable {K : Type u} {L : Type v} [CommSemiring K] [CommSemiring L]
  [Algebra K L] [FaithfulSMul K L]
variable {G : Type w} [MulOne G]

/-- For `n ≠ 0`, a primitive `n`-th root in the base semiring descends any linear character
with values in the cyclic group of `n`-th roots of unity of a faithful algebra. -/
theorem existsUnique_unitsMap_comp_eq_of_isPrimitiveRoot (χ : G →* Lˣ)
    {n : ℕ} [NeZero n] [IsCyclic (rootsOfUnity n L)]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hχ : ∀ g, χ g ^ n = 1) :
    ∃! ψ : G →* Kˣ, (Units.map (algebraMap K L : K →* L)).comp ψ = χ := by
  have hf := FaithfulSMul.algebraMap_injective K L
  have hζL := (hζ.isUnit_unit (NeZero.ne n)).map_of_injective (Units.map_injective hf)
  refine (χ.existsUnique_comp_eq_iff_of_injective _ (Units.map_injective hf)).mpr fun g => ?_
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp
    (hζL.zpowers_eq_of_isCyclic.ge ((mem_rootsOfUnity n (χ g)).mpr (hχ g)))
  refine ⟨(hζ.isUnit (NeZero.ne n)).unit ^ i, ?_⟩
  simpa only [map_zpow] using hi

end MonoidHom
