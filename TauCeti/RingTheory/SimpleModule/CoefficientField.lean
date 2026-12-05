/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.Equiv
public import Mathlib.Algebra.MonoidAlgebra.Basic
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

Specialised to `A = R[Δ]`, the group algebra of a group `Δ`, this is the coefficient-field
identification for the composition factors of a finite module killed by `ℓ`: each such simple
module is acted on through a finite quotient field of `R` of characteristic `ℓ`, and an element
of `Δ` that acts nontrivially on it keeps doing so.

The application to central group elements occurs in the finite-module dévissage of
[ShortProof], `grh/src/Lib/General/Algebra/CartanMap` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision
`72fead102f663d5c7a407964a13dc0cf9d977207`, whose motivating role is that of a comparison
statement; no code is taken from it.

## Main results

* `TauCeti.centralScalarRingHom`: the scalar action of the base ring on a module over an
  algebra, as a ring homomorphism into the endomorphism ring.
* `TauCeti.exists_isField_quotient_forall_algebraMap_smul_eq_zero`: the coefficient field of a
  finite simple module over an algebra, as a quotient of the base ring.
* `TauCeti.exists_isField_quotient_forall_algebraMap_smul_eq_zero_monoidAlgebra`: the group
  algebra form, carrying a nontrivially acting group element along.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Part III, §12 (the coefficient field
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
def centralScalarRingHom (R A S : Type*) [CommRing R] [Ring A] [Algebra R A] [AddCommGroup S]
    [Module A S] : R →+* Module.End A S where
  toFun r :=
    { toFun := fun s ↦ (algebraMap R A r) • s
      map_add' := fun s t ↦ smul_add _ _ _
      map_smul' := fun a s ↦ by
        -- The goal is the application of the defining linear map; unfolding it is the content.
        change (algebraMap R A r) • (a • s) = a • ((algebraMap R A r) • s)
        rw [← mul_smul, ← mul_smul, Algebra.commutes] }
  map_one' := by ext s; simp
  map_mul' := fun r₁ r₂ ↦ by
    ext s
    -- As above, the goal is the application of the product endomorphism to `s`.
    change (algebraMap R A (r₁ * r₂)) • s = (algebraMap R A r₁) • ((algebraMap R A r₂) • s)
    rw [map_mul, mul_smul]
  map_zero' := by ext s; simp
  map_add' := fun r₁ r₂ ↦ by ext s; simp [map_add, add_smul]

@[simp]
theorem centralScalarRingHom_apply (R A S : Type*) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup S] [Module A S] (r : R) (s : S) :
    centralScalarRingHom R A S r s = (algebraMap R A r) • s := by
  rfl

/-- The range of the scalar action of `R` on a module `S` over an `R`-algebra `A` has
characteristic `ℓ`, for a prime `ℓ` killing the nontrivial module `S`. -/
theorem charP_range_centralScalarRingHom {R A S : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup S] [Module A S] [Nontrivial S] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hkill : ∀ s : S, ℓ • s = 0) :
    CharP (centralScalarRingHom R A S).range ℓ := by
  classical
  have hℓφ : centralScalarRingHom R A S (ℓ : R) = 0 := by
    ext s
    rw [centralScalarRingHom_apply, map_natCast, Nat.cast_smul_eq_nsmul]
    exact hkill s
  have hℓK : (ℓ : (centralScalarRingHom R A S).range) = 0 := by
    have hcast : (ℓ : (centralScalarRingHom R A S).range) =
        ⟨centralScalarRingHom R A S (ℓ : R), (centralScalarRingHom R A S).mem_range_self _⟩ := by
      apply Subtype.ext
      -- The coercion of the cast to the endomorphism ring is the cast there.
      change ((ℓ : (centralScalarRingHom R A S).range) : Module.End A S) =
        centralScalarRingHom R A S (ℓ : R)
      rw [map_natCast]
      rfl
    rw [hcast]
    exact Subtype.ext (by simpa using hℓφ)
  exact (CharP.charP_iff_prime_eq_zero hℓ).mpr hℓK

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
  have hfinEnd : Finite (Module.End A S) := Finite.of_injective _ DFunLike.coe_injective
  have hfinK : Finite (centralScalarRingHom R A S).range :=
    Finite.of_injective _ Subtype.val_injective
  have hKfield : IsField (centralScalarRingHom R A S).range := Finite.isDomain_to_isField _
  have hcharK : CharP (centralScalarRingHom R A S).range ℓ :=
    charP_range_centralScalarRingHom hℓ hkill
  -- Transport the field structure, finiteness and characteristic along the first
  -- isomorphism theorem.
  let e : R ⧸ RingHom.ker (centralScalarRingHom R A S) ≃+* (centralScalarRingHom R A S).range :=
    RingHom.quotientKerEquivRange _
  refine ⟨RingHom.ker (centralScalarRingHom R A S), MulEquiv.isField hKfield e.toMulEquiv,
    e.toEquiv.finite_iff.mpr hfinK,
    charP_of_injective_ringHom (f := e.symm.toRingHom) (fun a b h ↦ e.symm.injective h) ℓ,
    fun r hr s ↦ ?_⟩
  rw [RingHom.mem_ker] at hr
  rw [← centralScalarRingHom_apply, hr]
  rfl

/-- **The coefficient field of a finite simple group-algebra module.** Let `S` be a finite
simple module over the group algebra `R[Δ]`, killed by a prime `ℓ`, and suppose `z : Δ` does
not act as the identity on `S`. Then some ideal `I` of `R` has `R ⧸ I` a finite field of
characteristic `ℓ`, every element of `I` annihilates `S` through the algebra map, and `z`
still does not act as the identity. -/
theorem exists_isField_quotient_forall_algebraMap_smul_eq_zero_monoidAlgebra {R Δ S : Type*}
    [CommRing R] [Monoid Δ] [AddCommGroup S] [Module (MonoidAlgebra R Δ) S]
    [IsSimpleModule (MonoidAlgebra R Δ) S] [Finite S] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hkill : ∀ s : S, ℓ • s = 0) {z : Δ} (hz : ∃ s : S, MonoidAlgebra.of R Δ z • s ≠ s) :
    ∃ I : Ideal R, IsField (R ⧸ I) ∧ Finite (R ⧸ I) ∧ CharP (R ⧸ I) ℓ ∧
      (∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) ∧
      ∃ s : S, MonoidAlgebra.of R Δ z • s ≠ s := by
  obtain ⟨I, hI, hfin, hchar, hann⟩ :=
    exists_isField_quotient_forall_algebraMap_smul_eq_zero (R := R) (A := MonoidAlgebra R Δ)
      (S := S) hℓ hkill
  exact ⟨I, hI, hfin, hchar, hann, hz⟩

end TauCeti
