/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.RingTheory.MilnorK.Grading
import TauCeti.Algebra.Ring.SubOnePow
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.Restriction

/-!
# The Galois action on Milnor K-theory

The automorphisms of an algebra `E` over `F` act on the Milnor K-groups `K_nᴹ(E)` by functoriality.
This file records the action as a representation over `ℤ`, and that restriction from `F` has values
in its invariants.

## Main definitions

* `TauCeti.MilnorK.degreeRepresentation F E n`: the action of `E ≃ₐ[F] E` on `K_nᴹ(E)`, for an
  algebra `E` over a commutative semiring `F`.

## Main results

* `TauCeti.MilnorK.degreeMap_algebraMap_mem_invariants`: the image of `K_nᴹ(F)` in `K_nᴹ(E)` is
  invariant.
* `TauCeti.MilnorK.degreeMap_algebraMap_degreeMap_restrictRestrictAlgEquivMapHom`: an automorphism
  acts on the image of `K_nᴹ` of a normal extension of a smaller field through its restriction.
* `Nat.Prime.dvd_degreeRepresentation_sub_one_pow`: for an automorphism `σ` of an extension of
  degree `p ^ k`, with `p` prime, `(σ - 1) ^ p ^ k` is divisible by `p` on `K_nᴹ(E)`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Ch. III, §7.
-/

public section

namespace TauCeti.MilnorK

variable (F E : Type*) [CommSemiring F] [CommRing E] [Algebra F E]

/-- **The action of the automorphisms of `E / F` on `K_nᴹ(E)`** by functoriality, as a
representation over `ℤ`. -/
noncomputable def degreeRepresentation (n : ℕ) : Representation ℤ (E ≃ₐ[F] E) (degree E n) where
  toFun σ := degreeMap (σ : E →+* E) n
  map_one' := by
    have h : ((1 : E ≃ₐ[F] E) : E →+* E) = RingHom.id E := by ext; simp
    rw [h, degreeMap_id, Module.End.one_eq_id]
  map_mul' σ τ := by
    rw [AlgEquiv.aut_mul, AlgEquiv.toRingHom_trans, degreeMap_comp, Module.End.mul_eq_comp]

variable {F E}

/-- An automorphism acts on `K_nᴹ(E)` by functoriality. -/
@[simp]
theorem degreeRepresentation_apply {n : ℕ} (σ : E ≃ₐ[F] E) (x : degree E n) :
    degreeRepresentation F E n σ x = degreeMap (σ : E →+* E) n x :=
  (rfl)

/-- **The image of `K_nᴹ(F)` in `K_nᴹ(E)` is invariant** under the automorphisms of `E / F`. -/
theorem degreeMap_algebraMap_mem_invariants {F : Type*} [CommRing F] [Algebra F E] {n : ℕ}
    (x : degree F n) :
    degreeMap (algebraMap F E) n x ∈ (degreeRepresentation F E n).invariants :=
  (Representation.mem_invariants _ _).2 fun σ ↦ by
    rw [degreeRepresentation_apply, degreeMap_degreeMap]
    exact congrArg (degreeMap · n x) (AlgHom.comp_algebraMap (σ : E →ₐ[F] E))

/-- **An automorphism of `L / K` acts on the image of `K_nᴹ(H)` through its restriction to `H`**, if
`H` is a normal extension of a subfield `F` of `K`. -/
theorem degreeMap_algebraMap_degreeMap_restrictRestrictAlgEquivMapHom {F K H L : Type*} [Field F]
    [Field K] [Field H] [Field L] [Algebra F K] [Algebra F H] [Algebra F L] [Algebra K L]
    [Algebra H L] [IsScalarTower F K L] [IsScalarTower F H L] [Normal F H] {n : ℕ}
    (σ : L ≃ₐ[K] L) (x : degree H n) :
    degreeMap (algebraMap H L) n
        (degreeMap (IntermediateField.restrictRestrictAlgEquivMapHom F H K L σ : H →+* H) n x) =
      degreeMap (σ : L →+* L) n (degreeMap (algebraMap H L) n x) := by
  rw [degreeMap_degreeMap, degreeMap_degreeMap]
  exact congrArg (degreeMap · n x) <| RingHom.ext fun c ↦
    IntermediateField.algebraMap_restrictRestrictAlgEquivMapHom_apply (F := F) σ c

end TauCeti.MilnorK

open Module TauCeti TauCeti.MilnorK in
/-- **For an automorphism `σ` of an extension `E / F` of prime power degree `p ^ k`,
`(σ - 1) ^ p ^ k` is divisible by `p`** as an endomorphism of `K_nᴹ(E)`, since it is
`σ ^ p ^ k - 1 = 0` modulo `p`. -/
theorem Nat.Prime.dvd_degreeRepresentation_sub_one_pow {F E : Type*} [Field F] [Field E]
    [Algebra F E] {p k : ℕ} (hp : p.Prime) (h : finrank F E = p ^ k) (σ : E ≃ₐ[F] E) (n : ℕ) :
    (p : Module.End ℤ (degree E n)) ∣ (degreeRepresentation F E n σ - 1) ^ p ^ k := by
  have := Module.finite_of_finrank_pos (h ▸ pow_pos hp.pos k)
  have hσ : σ ^ p ^ k = 1 := orderOf_dvd_iff_pow_eq_one.1 <|
    h ▸ (orderOf_dvd_natCard σ).trans (natCard_algEquiv_dvd_finrank F E)
  exact hp.dvd_sub_one_pow_of_pow_eq_one (by rw [← map_pow, hσ, map_one])
