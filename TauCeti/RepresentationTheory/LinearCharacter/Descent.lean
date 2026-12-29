/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Group.Hom.Lift

/-!
# Descent of linear characters

If a commutative semiring `K` contains a primitive `n`-th root for `n ≠ 0` and embeds into an
integral domain `L`, every linear character over `L` with values in the `n`-th roots of unity
comes from a unique linear character over `K`. The embedding is supplied by a faithful
`K`-algebra structure on `L`.

The power condition holds whenever the exponent of the source monoid divides `n`, but only
the values of the character need to satisfy it. This gives the coefficient descent used to
realize monomial representations over cyclotomic fields.

## References

* J.-P. Serre, *Linear Representations of Finite Groups* (1977), Section 12.3.
-/

public section

universe u v w

namespace MonoidHom

variable {K : Type u} {L : Type v} [CommSemiring K] [CommRing L] [IsDomain L]
  [Algebra K L] [FaithfulSMul K L]
variable {G : Type w} [MulOne G]

/-- For `n ≠ 0`, a primitive `n`-th root in the base semiring descends any linear character
whose values are `n`-th roots of unity, along a faithful algebra into an integral domain. -/
theorem existsUnique_unitsMap_comp_eq_of_isPrimitiveRoot (χ : G →* Lˣ)
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hχ : ∀ g, χ g ^ n = 1) :
    ∃! ψ : G →* Kˣ, (Units.map (algebraMap K L : K →* L)).comp ψ = χ := by
  have hf := FaithfulSMul.algebraMap_injective K L
  have hζL := (hζ.isUnit_unit (NeZero.ne n)).map_of_injective (Units.map_injective hf)
  refine (χ.existsUnique_comp_eq_iff_of_injective _ (Units.map_injective hf)).mpr fun g => ?_
  obtain ⟨i, -, hi⟩ := hζL.eq_pow_of_mem_rootsOfUnity (hχ g)
  refine ⟨(hζ.isUnit (NeZero.ne n)).unit ^ i, ?_⟩
  simpa using hi

end MonoidHom
