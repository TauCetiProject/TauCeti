/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.Algebra.Algebra.Prod

/-!
# Operations on product ideals

The ideals of a product of two semirings `R × S` are the products `I.prod J` of an ideal of `R`
and an ideal of `S`. The extension of an ideal of a base ring `A` to a product of two `A`-algebras
is the product of its extensions (`Ideal.map_algebraMap_prod`), and the two projections, as
homomorphisms of `A`-algebras, carry `I.prod J` into `I` and `J` (`Ideal.prod_le_comap_fst`,
`Ideal.prod_le_comap_snd`). For commutative `R` and `S`, multiplication and powers of ideals are
computed componentwise (`Ideal.prod_mul_prod`, `Ideal.prod_pow`).
-/

public section

namespace Ideal

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The first projection, as a homomorphism of `A`-algebras, sends `I.prod J` into `I`. -/
theorem prod_le_comap_fst (A : Type*) [CommSemiring A] [Algebra A R] [Algebra A S] (I : Ideal R)
    (J : Ideal S) : I.prod J ≤ I.comap (AlgHom.fst A R S) :=
  fun _ hx ↦ ((mem_prod I J).1 hx).1

/-- The second projection, as a homomorphism of `A`-algebras, sends `I.prod J` into `J`. -/
theorem prod_le_comap_snd (A : Type*) [CommSemiring A] [Algebra A R] [Algebra A S] (I : Ideal R)
    (J : Ideal S) : I.prod J ≤ J.comap (AlgHom.snd A R S) :=
  fun _ hx ↦ ((mem_prod I J).1 hx).2

/-- The extension of an ideal to a product of two algebras is the product of its extensions. -/
theorem map_algebraMap_prod {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A S] (I : Ideal A) :
    I.map (algebraMap A (R × S)) = (I.map (algebraMap A R)).prod (I.map (algebraMap A S)) := by
  have h₁ : (RingHom.fst R S).comp (algebraMap A (R × S)) = algebraMap A R :=
    RingHom.ext fun a ↦ congrArg Prod.fst (Prod.algebraMap_apply (R := A) (A := R) (B := S) a)
  have h₂ : (RingHom.snd R S).comp (algebraMap A (R × S)) = algebraMap A S :=
    RingHom.ext fun a ↦ congrArg Prod.snd (Prod.algebraMap_apply (R := A) (A := R) (B := S) a)
  rw [ideal_prod_eq (I.map (algebraMap A (R × S))), Ideal.map_map, Ideal.map_map, h₁, h₂]

end Semiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The product of two product ideals is computed componentwise. -/
theorem prod_mul_prod (I I' : Ideal R) (J J' : Ideal S) :
    I.prod J * I'.prod J' = (I * I').prod (J * J') := by
  rw [ideal_prod_eq (I.prod J * I'.prod J')]
  simp only [Ideal.map_mul, map_fst_prod, map_snd_prod]

/-- The powers of a product ideal are computed componentwise. -/
theorem prod_pow (I : Ideal R) (J : Ideal S) (n : ℕ) : I.prod J ^ n = (I ^ n).prod (J ^ n) := by
  induction n with
  | zero => simp only [pow_zero, one_eq_top, prod_top_top]
  | succ n ih => rw [pow_succ, ih, prod_mul_prod, pow_succ, pow_succ]

end Ideal
