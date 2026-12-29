/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.MilnorK.SteinbergPairing
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# The root-symbol map

For a commutative semiring `R` and a natural number `n`, the symbols `{ζ, a}` with `ζ` an `n`-th
root of unity and `a` a unit are killed by `n`. They generate the image of the **root-symbol map**

`γ : μₙ(R) ⊗ Rˣ → SymbolGroup R`, `ζ ⊗ a ↦ {ζ, a}`,

into the symbol group `TauCeti.SymbolGroup R`. For a commutative ring this group is Milnor's
`K₂ᴹ(R)`, and for a field it is Matsumoto's presentation of `K₂(R)`. If `R` has a primitive `n`-th
root of unity `ζ` and `μₙ(R)` is cyclic (as it is for a domain), then every element of the source is
of the form `ζ ⊗ a` (`IsPrimitiveRoot.exists_toRootsOfUnity_tmul_eq`), so the image of `γ`
consists of the symbols `{ζ, a}`.

## Main definitions

* `TauCeti.SymbolGroup.rootSymbol`: the root-symbol map.

## Main results

* `TauCeti.SymbolGroup.nsmul_rootSymbol_eq_zero`: its values are killed by `n`.
* `TauCeti.SymbolGroup.map_rootSymbol`: it is natural in the ring.
* `IsPrimitiveRoot.mem_range_rootSymbol_iff`: the image of `γ` in the presence of a primitive root
  of unity.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §3 and
  §6, for the map `γ`.
-/

public section

open scoped TensorProduct

namespace TauCeti.SymbolGroup

variable {R : Type*} [CommSemiring R] {n : ℕ}

variable (R n) in
/-- **The root-symbol map** `γ : μₙ(R) ⊗ Rˣ → SymbolGroup R`, `ζ ⊗ a ↦ {ζ, a}`. -/
noncomputable def rootSymbol :
    Additive (rootsOfUnity n R) ⊗[ℤ] Additive Rˣ →+ SymbolGroup R :=
  (relations R).mkQ.toAddMonoidHom.comp
    (TensorProduct.map (rootsOfUnity n R).subtype.toAdditive.toIntLinearMap .id).toAddMonoidHom

@[simp]
theorem rootSymbol_tmul (ζ : Additive (rootsOfUnity n R)) (a : Additive Rˣ) :
    rootSymbol R n (ζ ⊗ₜ a) = symbol (ζ.toMul : Rˣ) a.toMul :=
  -- the underlying map of `rootSymbol` is the quotient map after a map of tensor products
  mk_tmul _ _

/-- The values of the root-symbol map are killed by `n`. -/
@[simp]
theorem nsmul_rootSymbol_eq_zero (t : Additive (rootsOfUnity n R) ⊗[ℤ] Additive Rˣ) :
    n • rootSymbol R n t = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul ζ a =>
    rw [rootSymbol_tmul, ← symbol_pow_left, (mem_rootsOfUnity n _).1 ζ.toMul.property,
      symbol_one_left]
  | add s t hs ht => rw [map_add, nsmul_add, hs, ht, add_zero]

/-- The root-symbol map is natural in the ring. -/
theorem map_rootSymbol {S : Type*} [CommSemiring S] (f : R →+* S)
    (t : Additive (rootsOfUnity n R) ⊗[ℤ] Additive Rˣ) :
    map f (rootSymbol R n t) =
      rootSymbol S n (TensorProduct.map (restrictRootsOfUnity f n).toAdditive.toIntLinearMap
        (Units.map f.toMonoidHom).toAdditive.toIntLinearMap t) := by
  induction t using TensorProduct.inductionOn with
  | tmul ζ a =>
    have hζ : (restrictRootsOfUnity f n ζ.toMul : Sˣ) = Units.map f.toMonoidHom ζ.toMul :=
      Units.ext (restrictRootsOfUnity_coe_apply f _)
    simp [hζ]
  | add s t hs ht => simp only [map_add, hs, ht]

section PrimitiveRoot

variable [NeZero n] [IsCyclic (rootsOfUnity n R)] {ζ : R}

/-- **The image of the root-symbol map in the presence of a primitive root** `ζ` consists of the
symbols `{ζ, a}`, if `μₙ(R)` is cyclic, as it is for a domain. -/
theorem _root_.IsPrimitiveRoot.mem_range_rootSymbol_iff (hζ : IsPrimitiveRoot ζ n)
    {x : SymbolGroup R} :
    x ∈ (rootSymbol R n).range ↔ ∃ a : Rˣ, symbol (hζ.toRootsOfUnity : Rˣ) a = x := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨a, rfl⟩ := hζ.exists_toRootsOfUnity_tmul_eq t
    exact ⟨a.toMul, by simp⟩
  · rintro ⟨a, rfl⟩
    exact ⟨.ofMul hζ.toRootsOfUnity ⊗ₜ .ofMul a, by simp⟩

end PrimitiveRoot

end TauCeti.SymbolGroup
