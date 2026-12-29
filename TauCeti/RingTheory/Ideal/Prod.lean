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
and an ideal of `S`. The extension of an ideal along a homomorphism into a product is the product of
its extensions along the components (`Ideal.map_ringHom_prod`); for the structure map of a product
of two `A`-algebras this is `Ideal.map_algebraMap_prod`. The two projections, as homomorphisms of
`A`-algebras, carry `I.prod J` into `I` and `J` (`Ideal.prod_le_comap_fst`,
`Ideal.prod_le_comap_snd`). Multiplication and powers of ideals are computed componentwise
(`Ideal.prod_mul_prod`, `Ideal.prod_pow`).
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
  refine le_antisymm (Ideal.mul_le.2 fun x hx y hy ↦ ?_) fun ⟨a, b⟩ hab ↦ ?_
  · rw [mem_prod] at hx hy ⊢
    exact ⟨mul_mem_mul hx.1 hy.1, mul_mem_mul hx.2 hy.2⟩
  · rw [mem_prod] at hab
    have ha : (a, (0 : S)) ∈ I.prod J * I'.prod J' := by
      refine Submodule.smul_induction_on (p := fun a ↦ (a, (0 : S)) ∈ I.prod J * I'.prod J') hab.1
        (fun i hi j hj ↦ ?_) fun x y hx hy ↦ by simpa using add_mem hx hy
      have hi' : (i, (0 : S)) ∈ I.prod J := by simp [hi]
      have hj' : (j, (0 : S)) ∈ I'.prod J' := by simp [hj]
      simpa using mul_mem_mul hi' hj'
    have hb : ((0 : R), b) ∈ I.prod J * I'.prod J' := by
      refine Submodule.smul_induction_on (p := fun b ↦ ((0 : R), b) ∈ I.prod J * I'.prod J') hab.2
        (fun i hi j hj ↦ ?_) fun x y hx hy ↦ by simpa using add_mem hx hy
      have hi' : ((0 : R), i) ∈ I.prod J := by simp [hi]
      have hj' : ((0 : R), j) ∈ I'.prod J' := by simp [hj]
      simpa using mul_mem_mul hi' hj'
    simpa using add_mem ha hb

/-- The powers of a product ideal are computed componentwise. -/
theorem prod_pow (I : Ideal R) (J : Ideal S) (n : ℕ) : I.prod J ^ n = (I ^ n).prod (J ^ n) := by
  induction n with
  | zero => simp only [Submodule.pow_zero, one_eq_top, prod_top_top]
  | succ n ih => rw [Submodule.pow_succ, ih, prod_mul_prod, Submodule.pow_succ, Submodule.pow_succ]

end Ideal
