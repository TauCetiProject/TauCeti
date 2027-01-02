/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Support
public import TauCeti.RingTheory.Prismatic.NygaardGradedBlocks

/-!
# Nygaard layers for scaling the variable of a polynomial

Take the ideal `(d)` of `R[Y]` with `d` regular in `R`, and substitute `dY` for `Y`.
Divided Frobenius in degree `n` has image spanned by `1, Y, …, Yⁿ` modulo `d`.
Consequently `grⁿ` is free of rank `n+1` over the quotient by the first step.
This example uses the translated block calculation with one monomial per block.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal Polynomial AdicBlock

variable {R : Type*} [CommRing R] {d : R} (hd : IsRegular d)

local notation "J" => span {C d}
local notation "φ" => compRingHom (C d * X)
local notation "π" => Ideal.Quotient.mk (span {C d})

include hd in
/-- Regularity of a constant polynomial follows coefficient by coefficient. -/
theorem regular_C : IsRegular (C d) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y h
  ext i
  exact hd.left (by simpa only [coeff_C_mul] using congrArg (fun f : R[X] ↦ f.coeff i) h)

local notation "hD" => regular_C hd
local notation "γ" => grDividedFrobenius φ hD

include hd in
/-- Membership in a step is a divisibility condition only on the lower coefficients. -/
theorem mem_fil_comp_C_mul_X_iff {x : R[X]} {n : ℕ} :
    x ∈ fil φ J n ↔ ∀ i < n, d ^ (n - i) ∣ x.coeff i := by
  rw [mem_fil_span_singleton_iff, coe_compRingHom_apply, ← map_pow, C_dvd_iff_dvd_coeff]
  simp only [comp_C_mul_X_coeff]
  constructor
  · intro hx i hi
    have h := hx i
    rw [← Nat.sub_add_cancel (Nat.le_of_lt hi), pow_add, mul_comm, mul_comm (x.coeff i),
      (hd.pow i).left.dvd_cancel_left] at h
    exact h
  · intro h i
    rcases lt_or_ge i n with hi | hi
    · obtain ⟨a, ha⟩ := h i hi
      rw [ha, mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hi)]
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _

include hd in
private theorem coeff_dvd_of_scaled {n : ℕ} {x y : R[X]}
    (h : C d ^ n * y = φ x) {i : ℕ} (hi : n < i) : d ∣ y.coeff i := by
  have he := congrArg (fun f : R[X] ↦ f.coeff i) h
  simp only [← map_pow, coeff_C_mul, coe_compRingHom_apply, comp_C_mul_X_coeff] at he
  rw [← (hd.pow n).left.dvd_cancel_left, he, ← pow_succ]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _

/-- The divided image for scaling consists of the polynomials of degree at most
`n` modulo `d`, expressed as a span of residue classes. -/
theorem range_grDividedFrobenius_comp_C_mul_X (n : ℕ) :
    Set.range (γ n) = ↑(Submodule.span R ((fun i : ℕ ↦ π (X ^ i)) '' Set.Iic n)) := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [grDividedFrobenius_mk, Ideal.Quotient.mk_eq_mk]
    let b := dividedFrobenius φ hD n a
    change π b ∈ Submodule.span R _
    rw [b.as_sum_support_C_mul_X_pow, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_mul]
    rcases le_or_gt i n with hi | hi
    · rw [← Ideal.Quotient.algebraMap_eq, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have h : d ∣ b.coeff i :=
        coeff_dvd_of_scaled hd (pow_mul_dividedFrobenius hD a) hi
      have hz : π (C (b.coeff i)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr (map_dvd C h))
      rw [hz, zero_mul]
      exact zero_mem _
  · intro hy
    rw [SetLike.mem_coe] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      have he : C d ^ n * X ^ i = φ (C d ^ (n - i) * X ^ i) := by
        rw [map_mul, map_pow, map_pow, coe_compRingHom_apply, coe_compRingHom_apply, C_comp,
          X_comp, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
      have hx : C d ^ (n - i) * X ^ i ∈ fil φ J n := by
        rw [mem_fil_span_singleton_iff, ← he]
        exact dvd_mul_right _ _
      refine ⟨Submodule.Quotient.mk ⟨_, hx⟩, ?_⟩
      rw [grDividedFrobenius_mk, (dividedFrobenius_eq_iff hD).mpr he]
      rfl
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | smul r x _ h =>
      obtain ⟨a, rfl⟩ := h
      refine ⟨C r • a, ?_⟩
      rw [map_smulₛₗ, coe_compRingHom_apply, C_comp]
      change algebraMap R R[X] r • γ n a = _
      rw [IsScalarTower.algebraMap_smul]

/-- The ordinary polynomial basis, regarded as a basis for the discrete topology. -/
private def discreteBasis (R : Type*) [CommRing R] :
    AdicBasis ℕ (⊥ : Ideal R) R[X] where
  b := basisMonomials R
  coord := (basisMonomials R).coord
  dense := (Submodule.mkQ_surjective _).comp fun x ↦
    ⟨(basisMonomials R).repr x, (basisMonomials R).linearCombination_repr x⟩
  dual i f := by rw [Module.Basis.coord_apply, Module.Basis.repr_linearCombination]

private theorem discreteBasis_b (i : ℕ) : (discreteBasis R).b i = X ^ i := by
  change basisMonomials R i = _
  simp only [coe_basisMonomials, ← C_mul_X_pow_eq_monomial, map_one, one_mul]

private theorem range_comp_C_mul_X_step (m : ℕ) :
    Set.range (γ m) = ↑(step (⊥ : Ideal R)
      (fun k j ↦ π ((discreteBasis R).b (Equiv.prodPUnit.{0} ℕ (k, j)))) m) := by
  rw [range_grDividedFrobenius_comp_C_mul_X hd, step, adicSpan]
  simp only [Equiv.prodPUnit_apply, discreteBasis_b]
  have he : ((fun i : ℕ ↦ π (X ^ i)) '' Set.Iic m) =
      {x | ∃ i ≤ m, ∃ _ : PUnit.{1}, π (X ^ i) = x} := by
    ext x
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_ofPred_eq, exists_const]
  rw [he]
  congr 1
  apply le_antisymm
  · exact le_iInf fun _ ↦ le_sup_left
  · refine iInf_le_of_le 1 ?_
    simp

/-- In degree `n`, the block basis lifts exactly the monomials of degrees `0,…,n`. -/
theorem exists_basis_gr_comp_C_mul_X (n : ℕ) :
    ∃ b : Module.Basis (Fin (n + 1)) (R[X] ⧸ fil φ J 1) (gr φ J n),
      ∀ k, γ n (b k) = π (X ^ k.val) := by
  refine exists_basis_gr_of_blocks (d := d) φ hD (discreteBasis R) (Equiv.prodPUnit.{0} ℕ)
    (fun m ↦ X ^ m) (range_comp_C_mul_X_step hd) ?_ n
  intro m j
  exact ⟨1, by simp [discreteBasis_b]⟩

include hd in
/-- Over a nonzero first quotient, the computed rank is strictly increasing. -/
theorem finrank_gr_comp_C_mul_X [Nontrivial (R[X] ⧸ fil φ J 1)] (n : ℕ) :
    Module.finrank (R[X] ⧸ fil φ J 1) (gr φ J n) = n + 1 := by
  obtain ⟨b, -⟩ := exists_basis_gr_comp_C_mul_X hd n
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

include hd in
/-- For this particular endomorphism, the filtration really is the adic
filtration of the two-generator ideal `(d,Y)`. -/
theorem fil_comp_C_mul_X (n : ℕ) :
    fil φ J n = span {C d, X} ^ n := by
  apply le_antisymm
  · intro x hx
    have h := (mem_fil_comp_C_mul_X_iff hd).mp hx
    rw [x.as_sum_support_C_mul_X_pow]
    refine sum_mem fun i _ ↦ ?_
    by_cases hi : i < n
    · obtain ⟨a, ha⟩ := h i hi
      rw [ha, map_mul, map_pow, mul_comm _ (C a), mul_assoc]
      apply Ideal.mul_mem_left
      have he : C d ^ (n - i) * X ^ i ∈ span {C d, X} ^ (n - i) * span {C d, X} ^ i :=
        Ideal.mul_mem_mul (Ideal.pow_mem_pow (subset_span (by simp)) _)
          (Ideal.pow_mem_pow (subset_span (by simp)) _)
      rwa [← pow_add, Nat.sub_add_cancel hi.le] at he
    · exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (le_of_not_gt hi)
        (Ideal.pow_mem_pow (subset_span (by simp)) _))
  · have hle : span {C d, X} ≤ fil φ J 1 := by
      rw [span_le]
      intro x hx
      rcases (by simpa using hx : x = C d ∨ x = X) with rfl | rfl
      · rw [SetLike.mem_coe, mem_fil_span_singleton_iff, pow_one, coe_compRingHom_apply, C_comp]
      · rw [SetLike.mem_coe, mem_fil_span_singleton_iff, pow_one, coe_compRingHom_apply, X_comp]
        exact dvd_mul_right _ _
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (Ideal.mul_mono ih hle).trans (fil_mul_le _ _)

include hd in
/-- The first step is precisely the kernel of the constant term modulo `d`. -/
theorem fil_one_comp_C_mul_X_eq_ker :
    fil φ J 1 = RingHom.ker ((Ideal.Quotient.mk (span {d})).comp constantCoeff) := by
  ext x
  rw [mem_fil_comp_C_mul_X_iff hd, RingHom.mem_ker, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
  change _ ↔ d ∣ x.coeff 0
  simp

/-- The coefficient ring in the scaling calculation is `R/(d)`. -/
def quotientFilOneCompCMulXEquiv (hd' : IsRegular d) :
    (R[X] ⧸ fil φ J 1) ≃+* (R ⧸ span {d}) :=
  (Ideal.quotEquivOfEq (fil_one_comp_C_mul_X_eq_ker hd')).trans
    (RingHom.quotientKerEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp constantCoeff_surjective))

@[simp]
theorem quotientFilOneCompCMulXEquiv_mk (x : R[X]) :
    quotientFilOneCompCMulXEquiv hd (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (constantCoeff x) := by
  rfl

end TauCeti.Prismatic.Nygaard
