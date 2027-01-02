/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Two identifications of roots of unity through a cyclotomic subring

Let `τ₁` and `τ₂` identify the `m`-th roots of unity of `k` with those of two domains `L₁`, of
characteristic zero, and `L₂`. If `k` contains a primitive `m`-th root of unity `ζ`, then
`τ₁ ζ ↦ τ₂ ζ` extends to a ring homomorphism from the subring `ℤ[τ₁ ζ]` of `L₁` to `L₂`, because the
minimal polynomial of `τ₁ ζ` over `ℤ` is the `m`-th cyclotomic polynomial. So a polynomial identity
between values of `τ₁` with integer coefficients gives the same identity between values of `τ₂`. For
Brauer characters, `L₁` is the valuation ring of a `p`-modular system and `L₂` is `ℂ`.

An identification with the roots of unity of a domain also extends along every injective
homomorphism to another domain, for instance to an algebraic closure.

## Main results

* `TauCeti.exists_subalgebra_rootsOfUnity_mulEquiv`: the subring, its identification with the
  roots of unity of `k`, and the ring homomorphism.
* `TauCeti.exists_rootsOfUnity_mulEquiv_eq_map`: the extension along an injective homomorphism.
-/

public section

open Polynomial

namespace TauCeti

/-- **Identifications of roots of unity extend along injective ring homomorphisms.** If `k` contains
a primitive `m`-th root of unity and `f : L →+* L'` is an injective homomorphism of domains, then
every identification `τ` of the `m`-th roots of unity of `k` with those of `L`, followed by `f`, is
an identification with the `m`-th roots of unity of `L'`. -/
theorem exists_rootsOfUnity_mulEquiv_eq_map {k L L' : Type*} [CommMonoid k] [CommRing L]
    [IsDomain L] [CommRing L'] [IsDomain L'] {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity k m]
    (τ : rootsOfUnity m k ≃* rootsOfUnity m L) {f : L →+* L'} (hf : Function.Injective f) :
    ∃ τ' : rootsOfUnity m k ≃* rootsOfUnity m L',
      ∀ ζ : rootsOfUnity m k, ((τ' ζ : L'ˣ) : L') = f ((τ ζ : Lˣ) : L) := by
  have := τ.hasEnoughRootsOfUnity
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L m
  refine ⟨τ.trans (rootsOfUnityEquivOfPrimitiveRoots hf
    (Finset.nonempty_def.2 ⟨ξ, (mem_primitiveRoots (NeZero.pos m)).2 hξ⟩)), fun ζ ↦ ?_⟩
  rw [MulEquiv.trans_apply, val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe]

/-- **Transfer of identities between roots of unity.** Let `k` contain a primitive `m`-th root of
unity, and let `τ₁` and `τ₂` identify the `m`-th roots of unity of `k` with those of a domain `L₁`
of characteristic zero and of a domain `L₂`. There are a subring `R` of `L₁`, an identification `τ`
of the `m`-th roots of unity of `k` with those of `R`, and a ring homomorphism `f : R → L₂` such
that `τ₁` is `τ` followed by the inclusion and `τ₂` is `τ` followed by `f`. -/
theorem exists_subalgebra_rootsOfUnity_mulEquiv {k L₁ L₂ : Type*} [CommMonoid k] [CommRing L₁]
    [IsDomain L₁] [CharZero L₁] [CommRing L₂] [IsDomain L₂] {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity k m] (τ₁ : rootsOfUnity m k ≃* rootsOfUnity m L₁)
    (τ₂ : rootsOfUnity m k ≃* rootsOfUnity m L₂) :
    ∃ (R : Subalgebra ℤ L₁) (τ : rootsOfUnity m k ≃* rootsOfUnity m R) (f : R →+* L₂),
      (∀ ζ, ((τ₁ ζ : L₁ˣ) : L₁) = ((τ ζ : Rˣ) : R)) ∧
        ∀ ζ, ((τ₂ ζ : L₂ˣ) : L₂) = f ((τ ζ : Rˣ) : R) := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k m
  let ζ := hz.toRootsOfUnity
  have hζ : IsPrimitiveRoot ζ m := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff, ← IsPrimitiveRoot.coe_units_iff]
    exact hz
  have h₁ : IsPrimitiveRoot ((τ₁ ζ : L₁ˣ) : L₁) m := by
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.coe_submonoidClass_iff]
    exact hζ.map_of_injective τ₁.injective
  have h₂ : IsPrimitiveRoot ((τ₂ ζ : L₂ˣ) : L₂) m := by
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.coe_submonoidClass_iff]
    exact hζ.map_of_injective τ₂.injective
  have hm := NeZero.pos m
  have hint : IsIntegral ℤ ((τ₁ ζ : L₁ˣ) : L₁) := h₁.isIntegral hm
  -- `R = ℤ[τ₁ ζ]`, and `f` sends `τ₁ ζ` to `τ₂ ζ`, which is a root of the cyclotomic polynomial.
  let R := Algebra.adjoin ℤ {((τ₁ ζ : L₁ˣ) : L₁)}
  let pb : PowerBasis ℤ R := Algebra.adjoin.powerBasis' hint
  have hgen : (pb.gen : L₁) = ((τ₁ ζ : L₁ˣ) : L₁) :=
    congrArg Subtype.val (Algebra.adjoin.powerBasis'_gen hint)
  let f : R →ₐ[ℤ] L₂ := pb.lift ((τ₂ ζ : L₂ˣ) : L₂) <| by
    rw [← Algebra.adjoin.powerBasis'_minpoly_gen hint, ← cyclotomic_eq_minpoly h₁ hm,
      ← eval_map_algebraMap, map_cyclotomic]
    exact h₂.isRoot_cyclotomic hm
  have hgen' : IsPrimitiveRoot pb.gen m :=
    IsPrimitiveRoot.of_map_of_injective (f := R.val) (by simpa [hgen] using h₁)
      Subtype.val_injective
  have hne : (primitiveRoots m R).Nonempty := ⟨pb.gen, (mem_primitiveRoots hm).mpr hgen'⟩
  let e : rootsOfUnity m R ≃* rootsOfUnity m L₁ :=
    rootsOfUnityEquivOfPrimitiveRoots (f := R.val) Subtype.val_injective hne
  let τ := τ₁.trans e.symm
  have hτ (x : rootsOfUnity m k) : ((τ₁ x : L₁ˣ) : L₁) = ((τ x : Rˣ) : R) :=
    (rootsOfUnityEquivOfPrimitiveRoots_symm_apply (f := R.val) Subtype.val_injective hne
      (τ₁ x)).symm
  refine ⟨R, τ, f, hτ, fun x ↦ ?_⟩
  -- Both sides are multiplicative in `x`, and they agree at the generator `ζ`.
  obtain ⟨i, -, hi⟩ := h₁.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' m _).mp (τ₁ x).property)
  obtain rfl : ζ ^ i = x := τ₁.injective (Subtype.ext (Units.ext (by simpa using hi)))
  have hζgen : ((τ ζ : Rˣ) : R) = pb.gen := Subtype.ext ((hτ ζ).symm.trans hgen.symm)
  have hf : f pb.gen = ((τ₂ ζ : L₂ˣ) : L₂) := pb.lift_gen _ _
  simp [hζgen, hf]

end TauCeti
