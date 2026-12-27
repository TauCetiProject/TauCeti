/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.MilnorK.SteinbergPairing
import TauCeti.LinearAlgebra.TensorProduct.Cyclic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The root-symbol map

For a commutative semiring `R` and a natural number `n`, the symbols `{ζ, a}` with `ζ` an `n`-th
root of unity and `a` a unit are killed by `n`. They are the values of the **root-symbol map**

`γ : μₙ(R) ⊗ Rˣ → K₂(R)`, `ζ ⊗ a ↦ {ζ, a}`,

on Matsumoto's presentation `TauCeti.SymbolGroup R`. If `R` is a domain with a primitive `n`-th root
of unity `ζ`, then every element of the source is of the form `ζ ⊗ a`, so the image of `γ` consists
of the symbols `{ζ, a}`.

## Main definitions

* `TauCeti.SymbolGroup.rootSymbol`: the root-symbol map.

## Main results

* `TauCeti.SymbolGroup.nsmul_rootSymbol`: its values are killed by `n`.
* `TauCeti.SymbolGroup.map_rootSymbol`: it is natural in the ring.
* `IsPrimitiveRoot.exists_toRootsOfUnity_tmul_eq`,
  `IsPrimitiveRoot.mem_range_rootSymbol_iff`: the source and the image of `γ` in the presence of a
  primitive root of unity.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §3 and
  §6, for the map `γ`.
-/

public section

open scoped TensorProduct

namespace TauCeti.SymbolGroup

variable {R : Type*} [CommSemiring R] {n : ℕ}

variable (R n) in
/-- **The root-symbol map** `γ : μₙ(R) ⊗ Rˣ → K₂(R)`, `ζ ⊗ a ↦ {ζ, a}`. -/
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
theorem nsmul_rootSymbol (t : Additive (rootsOfUnity n R) ⊗[ℤ] Additive Rˣ) :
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
    rw [rootSymbol_tmul, map_symbol, TensorProduct.map_tmul, rootSymbol_tmul]
    -- `restrictRootsOfUnity f n` is `Units.map f` on underlying units, by definition
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

section PrimitiveRoot

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n] {ζ : R}

/-- **The source of the root-symbol map in the presence of a primitive root**: if `ζ` is a primitive
`n`-th root of unity of a domain `R`, then every element of `μₙ(R) ⊗ Rˣ` is of the form `ζ ⊗ a`. -/
theorem _root_.IsPrimitiveRoot.exists_toRootsOfUnity_tmul_eq (hζ : IsPrimitiveRoot ζ n)
    (t : Additive (rootsOfUnity n R) ⊗[ℤ] Additive Rˣ) :
    ∃ a : Rˣ, .ofMul hζ.toRootsOfUnity ⊗ₜ .ofMul a = t := by
  have hgen : Submodule.span ℤ {Additive.ofMul hζ.toRootsOfUnity} = ⊤ :=
    eq_top_iff.2 fun ξ _ ↦ Submodule.mem_span_singleton.2 <|
      (hζ.toRootsOfUnity_zpow_surjective ξ.toMul).imp fun _ ↦ congrArg Additive.ofMul
  obtain ⟨a, rfl⟩ := TensorProduct.exists_eq_tmul_of_span_singleton_eq_top_left hgen t
  exact ⟨a.toMul, rfl⟩

/-- **The image of the root-symbol map in the presence of a primitive root** `ζ` consists of the
symbols `{ζ, a}`. -/
theorem _root_.IsPrimitiveRoot.mem_range_rootSymbol_iff (hζ : IsPrimitiveRoot ζ n)
    {x : SymbolGroup R} :
    x ∈ (rootSymbol R n).range ↔ ∃ a : Rˣ, symbol (hζ.toRootsOfUnity : Rˣ) a = x := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨a, rfl⟩ := hζ.exists_toRootsOfUnity_tmul_eq t
    exact ⟨a, by simp⟩
  · rintro ⟨a, rfl⟩
    exact ⟨.ofMul hζ.toRootsOfUnity ⊗ₜ .ofMul a, by simp⟩

end PrimitiveRoot

end TauCeti.SymbolGroup
