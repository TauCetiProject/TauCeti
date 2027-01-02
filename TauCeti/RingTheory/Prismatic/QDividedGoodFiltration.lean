/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.QDividedCompletion
public import TauCeti.RingTheory.Prismatic.GoodFiltration

/-!
# Failure of the generator ideal to give a good filtration

In the completed root model the filtration by powers of `(Y)` satisfies Frobenius
divisibility. Already in degree zero the map of graded pieces fails to be injective.
The witness is `[p]_(φ⁻¹q) Y^(1/p)`. This illustrates the injectivity requirement
in the recognition of good filtrations in Bhatt and Scholze, §12.3.
-/

public section

namespace TauCeti.Prismatic.QDividedAlgebra

open QCrys Nygaard rootExponents Ideal

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K]
  {q : A} {p : ℕ} {φ : A ≃+* A} {f : K →+* K}
  [IsAdicComplete (span {(p : A), qInteger q p}) A]
  (hp : p.Prime) (hq : φ q = q ^ p) (hd : IsLeftRegular (qInteger q p))
  (hf : ∀ a, f (algebraMap A K a) = algebraMap A K (φ a))

local notation "B" => algebra K q (@weight p)
local notation "C" => AdicCompletion
  (Ideal.map (algebraMap A B) (span {(p : A), qInteger q p})) B
local notation "D" => algebraMap A C (qInteger q p)
local notation "Ψ" => completedFrobenius hp hq hd hf
local notation "c" => completedBasis hp hq hd K
local notation "Y" => algebraMap B C (generator K q weight 1)
local notation "e" => qInteger (φ.symm q) p

/-- Multiplication by a normalized monomial cannot produce terms of lower exponent,
even after completion. -/
theorem coord_mul_eq_zero {i j : rootExponents p} (hij : i < j) (x : C) :
    (c).coord i ((c).b j * x) = 0 := by
  have := (algebraMap A K).domain_nontrivial
  let L := ((c).coord i).comp (LinearMap.mul A C ((c).b j))
  suffices L = 0 from LinearMap.congr_fun this x
  apply (c).linearMap_ext
  intro k
  obtain ⟨a, ha⟩ := qFactorial_mul_dvd q (add_weight_le j k)
  have hm : (c).b j * (c).b k = a • (c).b (j + k) := by
    rw [completedBasis_b, completedBasis_b, completedBasis_b, ← map_mul,
      generator_mul K (qFactorial_ne_zero hp hq hd _) ha, Algebra.smul_def, map_mul,
      Algebra.smul_def, IsScalarTower.algebraMap_apply A B C]
  have hne : i ≠ j + k := (hij.trans_le (show (j : ℚ≥0) ≤ (j : ℚ≥0) + (k : ℚ≥0)
    from le_add_of_nonneg_right zero_le)).ne
  change (c).coord i ((c).b j * (c).b k) = 0
  rw [hm, map_smul, AdicBasis.coord_b_ne _ hne, smul_zero]

/-- A whole family of witnesses to the failure of generation by `Y`. -/
theorem smul_generator_notMem_span {i : rootExponents p} (hi : i < 1) :
    e • (c).b i ∉ span {Y} := by
  have := (algebraMap A K).domain_nontrivial
  intro hx
  obtain ⟨y, hy⟩ := mem_span_singleton.mp hx
  rw [← completedBasis_b hp hq hd] at hy
  have h := congrArg ((c).coord i) hy
  rw [map_smul, AdicBasis.coord_b_self, smul_eq_mul, mul_one,
    coord_mul_eq_zero hp hq hd hi] at h
  exact hd.ne_zero (by rw [← φ.apply_symm_apply (qInteger q p), map_qInteger, h, map_zero])

/-- The inverse Frobenius scalar carries every element into the first Nygaard step. -/
theorem smul_mem_fil_one (x : C) : e • x ∈ fil Ψ (span {D}) 1 := by
  rw [mem_fil_span_singleton_iff, pow_one, Algebra.smul_def, map_mul,
    IsScalarTower.algebraMap_apply A B C e, completedFrobenius_algebraMap,
    rootFrobenius_algebraMap, map_qInteger φ, φ.apply_symm_apply,
    ← IsScalarTower.algebraMap_apply]
  exact dvd_mul_right _ _

/-- The powers of the variable satisfy the divisibility part of the good filtration test. -/
theorem span_pow_le_fil (i : ℕ) : span {Y} ^ i ≤ fil Ψ (span {D}) i := by
  have hy : span {Y} ≤ fil Ψ (span {D}) 1 := by
    rw [span_singleton_le_iff_mem]
    have h := generator_mem_fil_completed hp hq hd hf ((1 : ℕ) : rootExponents p)
    rwa [weight_natCast, Nat.cast_one] at h
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih hy).trans (fil_mul_le i 1)

/-- Degree-zero divided Frobenius on the `(Y)`-adic associated graded has nonzero
kernel. The class of `[p]_(φ⁻¹q) Y^(1/p)` already belongs to this kernel. -/
theorem not_injective_grDividedFrobenius_span_pow :
    ¬Function.Injective (grDividedFrobeniusOfLE Ψ (isRegular_completed hp hq hd K)
      (fun i ↦ span {Y} ^ i) (span_pow_le_fil hp hq hd hf) 0) := by
  rw [grDividedFrobeniusOfLE_injective_iff, pow_zero, Ideal.one_eq_top, top_inf_eq, zero_add,
    pow_one]
  let i := (scale hp.pos).symm 1
  have hi : i < 1 := by
    change (i : ℚ≥0) < ((1 : rootExponents p) : ℚ≥0)
    rw [show i = (scale hp.pos).symm 1 by rfl, coe_scale_symm, Subsemiring.coe_one]
    exact (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt)
  exact fun h ↦ smul_generator_notMem_span hp hq hd hi (h (smul_mem_fil_one hp hq hd hf _))

end TauCeti.Prismatic.QDividedAlgebra
