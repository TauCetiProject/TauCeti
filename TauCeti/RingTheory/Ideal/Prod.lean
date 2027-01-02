/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.LinearCombination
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

For a homomorphism into an infinite product, a finitely generated ideal extends to the unit ideal if
and only if it does so along every component (`Ideal.map_pi_eq_top_iff`).

Products also arise from covers: let `P` be the product of the rings of functions on the members of
a cover, `C` that of the overlaps, and `R` the ring of functions on the whole space, which is the
equalizer of the two restriction maps `P → C`. If every element of `C` is a difference of the two
restrictions, that is, if the first Čech cohomology vanishes, then an ideal of `R` is the unit ideal
if and only if its extension to `P` is (`Ideal.map_eq_top_iff_of_forall_exists_sub_eq`).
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

/-- A finitely generated ideal extends to the unit ideal of an arbitrary product of rings if and
only if it extends to the unit ideal of every factor. -/
theorem map_pi_eq_top_iff {A ι : Type*} [Semiring A] {B : ι → Type*} [∀ i, Semiring (B i)]
    (g : ∀ i, A →+* B i) {I : Ideal A} (hI : I.FG) :
    I.map (RingHom.pi g) = ⊤ ↔ ∀ i, I.map (g i) = ⊤ := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi : (Pi.evalRingHom B i).comp (RingHom.pi g) = g i := RingHom.ext fun _ ↦ rfl
    rw [← hi, ← map_map, h, map_top]
  · obtain ⟨n, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hI
    simp only [submodule_span_eq, map_span, ← Set.range_comp, eq_top_iff_one,
      mem_span_range_iff_exists_fun] at h ⊢
    choose a ha using h
    exact ⟨fun k i ↦ a i k, funext fun i ↦ by simpa using ha i⟩

/-- **Unit ideals descend along an equalizer without first cohomology.** Let `g : R → P` be the
equalizer of two ring homomorphisms `d₀, d₁ : P → C` whose difference is surjective. Then an ideal
of `R` is the unit ideal if and only if its extension to `P` is. -/
theorem map_eq_top_iff_of_forall_exists_sub_eq {R P C : Type*} [Semiring R] [CommRing P]
    [CommRing C] {g : R →+* P} (hg : Function.Injective g) {d₀ d₁ : P →+* C}
    (h : d₀.comp g = d₁.comp g) (hP : ∀ p, d₀ p = d₁ p → ∃ z, g z = p)
    (hC : ∀ w, ∃ p, d₀ p - d₁ p = w) {I : Ideal R} : I.map g = ⊤ ↔ I = ⊤ := by
  refine ⟨fun hI ↦ ?_, fun hI ↦ by rw [hI, map_top]⟩
  obtain ⟨n, c, x, hc⟩ := Submodule.mem_span_set'.1 ((eq_top_iff_one _).1 hI)
  choose y hy hyx using fun i ↦ (x i).property
  simp only [← hyx, smul_eq_mul] at hc
  have h₀ := congrArg d₀ hc
  have h₁ := congrArg d₁ hc
  have hz (i) : d₀ (g (y i)) = d₁ (g (y i)) := RingHom.congr_fun h (y i)
  simp only [map_sum, map_mul, map_one, hz] at h₀ h₁
  -- Modify the coefficients `c i` by an alternating combination of the `g (y j)`, which does not
  -- change the sum, so that their two images agree.
  choose u hu using fun i j ↦ hC (d₀ (c i) * d₁ (c j))
  have ha (i) : ∃ b, g b = c i - ∑ j, (u i j - u j i) * g (y j) := by
    refine hP _ (sub_eq_zero.1 ?_)
    have hj (j) : (d₀ (u i j) - d₀ (u j i)) * d₁ (g (y j)) - (d₁ (u i j) - d₁ (u j i)) *
        d₁ (g (y j)) = d₀ (c i) * (d₁ (c j) * d₁ (g (y j))) -
          d₁ (c i) * (d₀ (c j) * d₁ (g (y j))) := by
      linear_combination d₁ (g (y j)) * (hu i j - hu j i)
    have hs := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hj j
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, h₀, h₁, mul_one] at hs
    simp only [map_sub, map_sum, map_mul, hz]
    linear_combination -hs
  choose b hb using ha
  have halt : ∑ i, (∑ j, (u i j - u j i) * g (y j)) * g (y i) = 0 := by
    simp only [Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_right_comm _ _ _
  have hone : ∑ i, b i * y i = 1 := hg <| by
    simp only [map_sum, map_mul, hb, sub_mul (c _), Finset.sum_sub_distrib, hc, halt, sub_zero,
      map_one]
  exact (eq_top_iff_one _).2 (hone ▸ sum_mem fun i _ ↦ I.mul_mem_left _ (hy i))

end Ideal
