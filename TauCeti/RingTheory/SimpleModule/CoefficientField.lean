/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Subring
public import Mathlib.Algebra.Field.Equiv
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The coefficient field of a finite simple module

Let `R` be a commutative ring, `A` an `R`-algebra and `S` a finite simple `A`-module killed by a
prime `ℓ`. The ring `R` acts on `S` by `A`-linear endomorphisms, because the image of `R` in `A`
is central. By Schur's lemma those endomorphisms form a division ring, which is finite because
`S` is finite, and the image of `R` in it is a finite domain, hence a field: the *coefficient
field* of `S`. It has characteristic `ℓ`, since `ℓ` kills `S`. Equivalently, some quotient of
`R` is a finite field of characteristic `ℓ` through which the scalar action on `S` factors:
every element of the kernel of the action map annihilates `S`.

The motivating finite-module application is in [ShortProof],
`grh/src/Lib/General/Algebra/CartanMap` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision
`72fead102f663d5c7a407964a13dc0cf9d977207`.

## Main results

* `TauCeti.centralScalarRingHom`: the scalar action of the base ring on a module over an
  algebra, as a ring homomorphism into the endomorphism ring.
* `TauCeti.exists_isField_quotient_forall_algebraMap_smul_eq_zero`: the coefficient field of a
  finite simple module over an algebra, as a quotient of the base ring.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Part III (the coefficient field
  of a simple module in characteristic `ℓ`).
* [ShortProof], `grh/src/Lib/General/Algebra/CartanMap` in
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision
  `72fead102f663d5c7a407964a13dc0cf9d977207` (the motivating finite-module application).
-/

public section

namespace TauCeti

/-- The scalar action of the base ring `R` on a module `S` over an `R`-algebra `A`, as a ring
homomorphism into the endomorphism ring of `S`: the scalar `r` acts through `algebraMap R A r`,
and the resulting endomorphism is `A`-linear because the image of `R` in `A` is central. -/
def centralScalarRingHom (R A S : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid S]
    [Module A S] : R →+* Module.End A S where
  toFun r :=
    { toFun := fun s ↦ (algebraMap R A r) • s
      map_add' := fun s t ↦ smul_add _ _ _
      map_smul' := fun a s ↦ by
        -- The goal is stated through the `LinearMap.coe_mk` and `AddHom.coe_mk` coercions
        -- and the scalar `RingHom.id A a`; `change` unfolds those coercions to the defining
        -- application, which is the content of this field.
        change (algebraMap R A r) • (a • s) = a • ((algebraMap R A r) • s)
        rw [← mul_smul, ← mul_smul, Algebra.commutes] }
  map_one' := by ext s; simp
  map_mul' := fun r₁ r₂ ↦ by
    ext s
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_smul, mul_apply_eq_comp]
  map_zero' := by ext s; simp
  map_add' := fun r₁ r₂ ↦ by ext s; simp [map_add, add_smul]

@[simp]
theorem centralScalarRingHom_apply (R A S : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid S] [Module A S] (r : R) (s : S) :
    centralScalarRingHom R A S r s = (algebraMap R A r) • s := by
  rfl

/-- The scalar action of `r` on `S` is the zero endomorphism if and only if `r` annihilates
every element of `S` through the algebra map. -/
@[simp]
theorem centralScalarRingHom_eq_zero_iff (R A S : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] [AddCommMonoid S] [Module A S] (r : R) :
    centralScalarRingHom R A S r = 0 ↔ ∀ s : S, (algebraMap R A r) • s = 0 := by
  constructor
  · intro h s
    rw [← centralScalarRingHom_apply, h]
    exact LinearMap.zero_apply s
  · intro h
    ext s
    rw [centralScalarRingHom_apply, LinearMap.zero_apply]
    exact h s

/-- A scalar `r` lies in the kernel of the scalar action of `R` on `S` if and only if it
annihilates every element of `S` through the algebra map. -/
theorem mem_ker_centralScalarRingHom_iff (R A S : Type*) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup S] [Module A S] (r : R) :
    r ∈ RingHom.ker (centralScalarRingHom R A S) ↔ ∀ s : S, (algebraMap R A r) • s = 0 := by
  rw [RingHom.mem_ker]
  exact centralScalarRingHom_eq_zero_iff R A S r

/-- The range of the scalar action of `R` on a module `S` over an `R`-algebra `A` has
characteristic `ℓ`, for a prime `ℓ` killing the nontrivial module `S`. -/
theorem charP_range_centralScalarRingHom {R A S : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup S] [Module A S] [Nontrivial S] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hkill : ∀ s : S, ℓ • s = 0) :
    CharP (centralScalarRingHom R A S).range ℓ := by
  have hℓφ : centralScalarRingHom R A S (ℓ : R) = 0 := by
    ext s
    rw [centralScalarRingHom_apply, map_natCast, Nat.cast_smul_eq_nsmul]
    exact hkill s
  have hEnd : CharP (Module.End A S) ℓ := by
    rw [CharP.charP_iff_prime_eq_zero hℓ, ← map_natCast (centralScalarRingHom R A S)]
    exact hℓφ
  exact SubsemiringClass.charP_iff.2 hEnd

/-- **The coefficient field of a finite simple module.** Let `S` be a finite simple module over
an `R`-algebra `A`, killed by a prime `ℓ`. Then some ideal `I` of `R` has `R ⧸ I` a finite
field of characteristic `ℓ`, and every element of `I` annihilates `S` through the algebra map:
the scalar action of `R` on `S` factors through the finite field `R ⧸ I`. -/
theorem exists_isField_quotient_forall_algebraMap_smul_eq_zero {R A S : Type*} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup S] [Module A S] [IsSimpleModule A S] [Finite S]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hkill : ∀ s : S, ℓ • s = 0) :
    ∃ I : Ideal R, IsField (R ⧸ I) ∧ Finite (R ⧸ I) ∧ CharP (R ⧸ I) ℓ ∧
      ∀ r ∈ I, ∀ s : S, (algebraMap R A r) • s = 0 := by
  classical
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  have hfinK : Finite (centralScalarRingHom R A S).range :=
    @Finite.of_injective _ _ (Finite.of_injective _ DFunLike.coe_injective) Subtype.val
      Subtype.val_injective
  have hKfield : IsField (centralScalarRingHom R A S).range := Finite.isDomain_to_isField _
  have hcharK : CharP (centralScalarRingHom R A S).range ℓ :=
    charP_range_centralScalarRingHom hℓ hkill
  -- Transport the field structure, finiteness and characteristic along the first
  -- isomorphism theorem.
  let e : R ⧸ RingHom.ker (centralScalarRingHom R A S) ≃+* (centralScalarRingHom R A S).range :=
    RingHom.quotientKerEquivRange _
  exact ⟨RingHom.ker (centralScalarRingHom R A S), MulEquiv.isField hKfield e.toMulEquiv,
    e.toEquiv.finite_iff.mpr hfinK,
    charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective ℓ,
    fun r hr s ↦ (mem_ker_centralScalarRingHom_iff R A S r).mp hr s⟩

end TauCeti
