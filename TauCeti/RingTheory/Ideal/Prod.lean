/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.Algebra.Algebra.Prod
import TauCeti.RingTheory.Ideal.Maps

/-!
# Operations on product ideals

The ideals of a product of two semirings `R × S` are the products `I.prod J` of an ideal of `R`
and an ideal of `S`. The extension of an ideal along a homomorphism into a product is the product of
its extensions along the components (`Ideal.map_ringHom_prod`); for the structure map of a product
of two `A`-algebras this is `Ideal.map_algebraMap_prod`. The two projections, as homomorphisms of
`A`-algebras, carry `I.prod J` into `I` and `J` (`Ideal.prod_le_comap_fst`,
`Ideal.prod_le_comap_snd`). Multiplication and powers of ideals are computed componentwise
(`Ideal.prod_mul_prod`, `Ideal.prod_pow`), and so are sums (`Ideal.prod_sup_prod`) and the extension
of `I.prod J` along a product of two homomorphisms (`Ideal.map_prodMap_prod`). A proper ideal of
`R × S` generates a proper ideal in one of the two factors
(`Ideal.map_fst_ne_top_or_map_snd_ne_top`).
-/

public section

namespace Ideal

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The first projection, as a homomorphism of `A`-algebras, sends `I.prod J` into `I`. -/
theorem prod_le_comap_fst (A : Type*) [CommSemiring A] [Algebra A R] [Algebra A S] (I : Ideal R)
    (J : Ideal S) : I.prod J ≤ I.comap (AlgHom.fst A R S) :=
  fun _ hx ↦ by simpa using ((mem_prod I J).1 hx).1

/-- The second projection, as a homomorphism of `A`-algebras, sends `I.prod J` into `J`. -/
theorem prod_le_comap_snd (A : Type*) [CommSemiring A] [Algebra A R] [Algebra A S] (I : Ideal R)
    (J : Ideal S) : I.prod J ≤ J.comap (AlgHom.snd A R S) :=
  fun _ hx ↦ by simpa using ((mem_prod I J).1 hx).2

/-- The extension of an ideal along a homomorphism into a product is the product of its extensions
along the two components. -/
theorem map_ringHom_prod {A : Type*} [Semiring A] (f : A →+* R) (g : A →+* S) (I : Ideal A) :
    I.map (f.prod g) = (I.map f).prod (I.map g) := by
  rw [ideal_prod_eq (I.map (f.prod g)), Ideal.map_map, Ideal.map_map, RingHom.fst_comp_prod,
    RingHom.snd_comp_prod]

/-- The extension of an ideal to a product of two algebras is the product of its extensions. -/
theorem map_algebraMap_prod {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A S] (I : Ideal A) :
    I.map (algebraMap A (R × S)) = (I.map (algebraMap A R)).prod (I.map (algebraMap A S)) := by
  have h : algebraMap A (R × S) = (algebraMap A R).prod (algebraMap A S) :=
    RingHom.ext fun a ↦ by simp
  rw [h, map_ringHom_prod]

/-- The product of two product ideals is computed componentwise. -/
theorem prod_mul_prod (I I' : Ideal R) (J J' : Ideal S) :
    I.prod J * I'.prod J' = (I * I').prod (J * J') := by
  rw [ideal_prod_eq (I.prod J * I'.prod J'), map_mul_of_surjective (f := RingHom.fst R S)
    Prod.fst_surjective, map_mul_of_surjective (f := RingHom.snd R S) Prod.snd_surjective]
  simp only [map_fst_prod, map_snd_prod]

/-- The powers of a product ideal are computed componentwise. -/
theorem prod_pow (I : Ideal R) (J : Ideal S) (n : ℕ) : I.prod J ^ n = (I ^ n).prod (J ^ n) := by
  induction n with
  | zero => simp only [Submodule.pow_zero, one_eq_top, prod_top_top]
  | succ n ih => rw [Submodule.pow_succ, ih, prod_mul_prod, Submodule.pow_succ, Submodule.pow_succ]

/-- The sum of two product ideals is computed componentwise. -/
@[simp]
theorem prod_sup_prod (I I' : Ideal R) (J J' : Ideal S) :
    I.prod J ⊔ I'.prod J' = (I ⊔ I').prod (J ⊔ J') := by
  rw [ideal_prod_eq (I.prod J ⊔ I'.prod J')]
  simp only [map_sup, map_fst_prod, map_snd_prod]

/-- The extension of `I.prod J` along a product `f × g` of ring homomorphisms is the product of the
extensions of `I` and of `J`. -/
@[simp]
theorem map_prodMap_prod {R' S' : Type*} [Semiring R'] [Semiring S'] (f : R →+* R') (g : S →+* S')
    (I : Ideal R) (J : Ideal S) :
    (I.prod J).map (f.prodMap g) = (I.map f).prod (J.map g) := by
  rw [RingHom.prodMap_def, map_ringHom_prod, ← map_map, ← map_map, map_fst_prod, map_snd_prod]

/-- A proper ideal of `R × S` generates a proper ideal in one of the two factors. -/
theorem map_fst_ne_top_or_map_snd_ne_top {I : Ideal (R × S)} (hI : I ≠ ⊤) :
    I.map (RingHom.fst R S) ≠ ⊤ ∨ I.map (RingHom.snd R S) ≠ ⊤ := by
  by_contra! h
  exact hI (by rw [ideal_prod_eq I, h.1, h.2, prod_top_top])

end Ideal
