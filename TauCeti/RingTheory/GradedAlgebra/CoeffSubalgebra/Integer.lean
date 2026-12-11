/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Module.Filtration.Rees

/-!
# The Rees algebra of an integer-indexed multiplicative family

The subalgebra `TauCeti.laurentCoeffSubalgebra F` consists of finite Laurent sums whose
coefficient in degree `p` belongs to `F p`. Its central parameter shifts coefficients by one;
its principal ideal consists exactly of sums whose degree `p` coefficient lies in `F (p - 1)`.
The coefficient algebra and parameter API work over semirings, without subtraction.

This is the integer-indexed counterpart of `TauCeti.coeffSubalgebra`. The quotient by the
parameter, the associated graded algebra, is built in
`TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Rees`.

## Main definitions

* `TauCeti.laurentCoeffSubalgebra F`: the Laurent polynomials with `p`-th coefficient in `F p`.
* `TauCeti.laurentCoeffSubalgebra.single F p`: the monomial `b zᵖ` of `b ∈ F p`.
* `TauCeti.laurentCoeffSubalgebra.T F h1`: the central Rees parameter `z`.

## Main results

* `TauCeti.laurentCoeffSubalgebra.mem_span_T_iff`: an element of the Rees algebra is divisible by
  `z` exactly when each coefficient of `zᵖ` lies in `F (p - 1)`.

## References

* N. Bourbaki, *Commutative Algebra*, Chapter III, §2.3, for the Rees construction.
-/

public section

namespace TauCeti

variable {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  (F : ℤ → Submodule R B) [SetLike.GradedMonoid F]

/-- The `R`-subalgebra of the Laurent polynomials `B[ℤ]` whose coefficient of `zᵖ` lies in
`F p`: the Rees algebra `⨁ₚ Fₚ zᵖ` of an integer-indexed multiplicative family `F`. -/
def laurentCoeffSubalgebra : Subalgebra R (AddMonoidAlgebra B ℤ) where
  carrier := {x | x.coeff ∈ Finsupp.submodule F}
  mul_mem' {x y} hx hy p := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine Submodule.finsuppSum_mem _ _ _ _ fun a _ ↦ ?_
    refine Submodule.finsuppSum_mem _ _ _ _ fun b _ ↦ ?_
    split_ifs with h
    · exact h ▸ SetLike.mul_mem_graded (hx a) (hy b)
    · exact zero_mem _
  add_mem' {x y} hx hy p := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hx p) (hy p)
  algebraMap_mem' r p := by
    classical
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r SetLike.GradedOne.one_mem
    · exact zero_mem _

variable {F}

@[simp]
theorem mem_laurentCoeffSubalgebra_iff {x : AddMonoidAlgebra B ℤ} :
    x ∈ laurentCoeffSubalgebra F ↔ ∀ p, x.coeff p ∈ F p :=
  Iff.rfl

/-- A Laurent monomial `b zᵖ` lies in the Rees algebra exactly when `b ∈ F p`. -/
theorem single_mem_laurentCoeffSubalgebra_iff {p : ℤ} {b : B} :
    AddMonoidAlgebra.single p b ∈ laurentCoeffSubalgebra F ↔ b ∈ F p := by
  simpa only [mem_laurentCoeffSubalgebra_iff, Submodule.mem_comap,
    Finsupp.mem_submodule_iff, Finsupp.lsingle_apply, AddMonoidAlgebra.coeff_single] using
    SetLike.ext_iff.mp (Finsupp.comap_lsingle_submodule F p) b

namespace laurentCoeffSubalgebra

variable (F) in
/-- The coefficient equivalence identifies the Rees algebra with the Rees module. -/
noncomputable def coeffEquiv : laurentCoeffSubalgebra F ≃ₗ[R] Finsupp.submodule F :=
  (AddMonoidAlgebra.coeffLinearEquiv R).ofSubmodule' (Finsupp.submodule F)

@[simp]
theorem coe_coeffEquiv (x : laurentCoeffSubalgebra F) :
    (coeffEquiv F x : ℤ →₀ B) = (x : AddMonoidAlgebra B ℤ).coeff := by
  rfl

variable (F) in
/-- The Laurent monomial `b zᵖ` of the Rees algebra, for `b ∈ F p`. -/
noncomputable def single (p : ℤ) : F p →ₗ[R] laurentCoeffSubalgebra F :=
  (coeffEquiv F).symm.toLinearMap ∘ₗ ReesModule.single F p

@[simp]
theorem coeffEquiv_single (p : ℤ) (b : F p) :
    coeffEquiv F (single F p b) = ReesModule.single F p b :=
  (coeffEquiv F).apply_symm_apply _

@[simp]
theorem coe_single (p : ℤ) (b : F p) :
    (single F p b : AddMonoidAlgebra B ℤ) = AddMonoidAlgebra.single p (b : B) := by
  apply AddMonoidAlgebra.coeff_injective
  simpa only [← coe_coeffEquiv, coeffEquiv_single, AddMonoidAlgebra.coeff_single]
    using ReesModule.coe_single p b

/-- Laurent monomials multiply by multiplying coefficients and adding exponents. -/
@[simp]
theorem single_mul_single {p q : ℤ} (a : F p) (b : F q) :
    single F p a * single F q b =
      single F (p + q) ⟨a * b, SetLike.mul_mem_graded a.property b.property⟩ :=
  Subtype.ext <| by
    simp only [MulMemClass.coe_mul, coe_single, AddMonoidAlgebra.single_mul_single]

/-- The unit of the Rees algebra is the monomial `1 z⁰`. -/
@[simp]
theorem single_zero_one : single F 0 ⟨1, SetLike.GradedOne.one_mem⟩ = 1 :=
  Subtype.ext <| by rw [coe_single, OneMemClass.coe_one, AddMonoidAlgebra.one_def]

/-- Every element of the Rees algebra is the sum of its monomials. -/
theorem sum_single (x : laurentCoeffSubalgebra F) :
    ∑ p ∈ (x : AddMonoidAlgebra B ℤ).coeff.support,
      single F p ⟨_, mem_laurentCoeffSubalgebra_iff.mp x.property p⟩ = x := by
  apply Subtype.ext
  have h := map_sum (laurentCoeffSubalgebra F).val
    (fun p ↦ single F p ⟨_, mem_laurentCoeffSubalgebra_iff.mp x.property p⟩)
    (x : AddMonoidAlgebra B ℤ).coeff.support
  simp only [Subalgebra.coe_val, coe_single] at h
  rw [h]
  exact AddMonoidAlgebra.sum_coeff_single (x : AddMonoidAlgebra B ℤ)

variable (h1 : (1 : B) ∈ F 1)

variable (F) in
/-- The Rees parameter `z = 1 z¹`, an element of the Rees algebra when `1 ∈ F 1`. -/
noncomputable def T : laurentCoeffSubalgebra F := single F 1 ⟨1, h1⟩

@[simp]
theorem coe_T : (T F h1 : AddMonoidAlgebra B ℤ) = AddMonoidAlgebra.single 1 1 :=
  coe_single 1 ⟨1, h1⟩

/-- The Rees parameter commutes with every element of the Rees algebra. -/
theorem commute_T (a : laurentCoeffSubalgebra F) : Commute (T F h1) a := by
  apply Subtype.ext
  simp only [MulMemClass.coe_mul, coe_T]
  exact AddMonoidAlgebra.single_commute (fun _ ↦ AddCommute.all _ _)
    (fun _ ↦ Commute.one_left _) _

/-- The ideal generated by the central Rees parameter is two-sided. -/
instance span_T_isTwoSided : (Ideal.span {T F h1}).IsTwoSided where
  mul_mem_of_left b ha := by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    refine Ideal.mem_span_singleton'.mpr ⟨q * b, ?_⟩
    rw [mul_assoc, mul_assoc, (commute_T h1 b).eq]

/-- Multiplication by the Rees parameter shifts coefficients by one. -/
theorem coeff_mul_T (a : laurentCoeffSubalgebra F) (p : ℤ) :
    ((a * T F h1 : laurentCoeffSubalgebra F) : AddMonoidAlgebra B ℤ).coeff p =
      (a : AddMonoidAlgebra B ℤ).coeff (p - 1) := by
  rw [MulMemClass.coe_mul, coe_T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
    sub_eq_add_neg]

include h1 in
/-- A multiplicative family containing `1` in degree one is increasing. -/
theorem monotone : Monotone F :=
  monotone_int_of_le_succ fun p b hb ↦ by
    simpa only [mul_one] using SetLike.mul_mem_graded hb h1

/-- The coefficient equivalence identifies multiplication by the parameter with Rees shift. -/
theorem coeffEquiv_mul_T (a : laurentCoeffSubalgebra F) :
    coeffEquiv F (a * T F h1) = ReesModule.shift (monotone h1) (coeffEquiv F a) := by
  apply ReesModule.ext
  intro p
  rw [ReesModule.coe_shift_apply]
  exact coeff_mul_T h1 a p

/-- An element of the Rees algebra is a multiple of the Rees parameter exactly when its
coefficient of `zᵖ` lies in `F (p - 1)` for every `p`. -/
theorem mem_span_T_iff {x : laurentCoeffSubalgebra F} :
    x ∈ Ideal.span {T F h1} ↔ ∀ p, (x : AddMonoidAlgebra B ℤ).coeff p ∈ F (p - 1) := by
  -- Express the coefficients through the Rees-module equivalence to apply its range criterion.
  change _ ↔ ∀ p, (coeffEquiv F x : ℤ →₀ B) p ∈ F (p - 1)
  rw [← ReesModule.mem_range_shift_iff (monotone h1), LinearMap.mem_range,
    Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨coeffEquiv F a, (coeffEquiv_mul_T h1 a).symm⟩
  · rintro ⟨a, ha⟩
    refine ⟨(coeffEquiv F).symm a, (coeffEquiv F).injective ?_⟩
    rw [coeffEquiv_mul_T, LinearEquiv.apply_symm_apply, ha]

end laurentCoeffSubalgebra

end TauCeti
