/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.FiniteType.GenericPointLifting

/-!
# The Bertini–Noether theorem

Let `A` be a domain contained in an algebraically closed field `L`, and let `F` be a polynomial over
`A`, in any set of variables. If `F` is irreducible over `L`, then there is a nonzero `a : A`
such that `F` stays irreducible over every field `k` receiving a ring homomorphism from `A` that
does not kill `a`. Thus absolute irreducibility spreads out from the generic point of `Spec A`.

For the proof, the coefficients of the two factors of a factorization `F = G H` are the points of an
affine scheme of finite type over `A`: the exponents of `G` and `H` are bounded by the partial
degrees of `F`, and the coefficients satisfy the equations saying that the product is `F`. For
nonzero exponents `d` and `e`, the product of the coefficient of `G` at `d` and that of `H` at `e`
vanishes at every `L`-point, because one of the factors is constant. By the Nullstellensatz over the
generic point it then vanishes at every point over a field in which a suitable nonzero element of
`A` does not vanish.

## Main results

* `MvPolynomial.exists_ne_zero_forall_irreducible_map`: the Bertini–Noether theorem.
* `Polynomial.exists_ne_zero_forall_irreducible_map_map`: the same for polynomials in one variable
  over a polynomial ring.

## References

* M. Fried, M. Jarden, *Field Arithmetic*, 3rd ed., Proposition 9.4.3.
-/

public section

universe w

namespace MvPolynomial

open TauCeti

variable {σ : Type*}

section Factor

variable {A : Type*} [CommRing A] (D : Finset (σ →₀ ℕ))

/-- The polynomial with exponents in `D` whose coefficients are the variables `X (ι d)`. -/
private noncomputable def generic (ι : D → D ⊕ D) : MvPolynomial σ (MvPolynomial (D ⊕ D) A) :=
  ∑ d : D, monomial d.val (X (ι d))

private theorem map_generic {k : Type*} [CommRing k] [Algebra A k] (ι : D → D ⊕ D)
    (φ : MvPolynomial (D ⊕ D) A →ₐ[A] k) :
    map (φ : MvPolynomial (D ⊕ D) A →+* k) (generic D ι) =
      ∑ d : D, monomial d.val (φ (X (ι d))) := by
  simp [generic, map_monomial]

private theorem coeff_sum_monomial {k : Type*} [CommRing k] (c : D → k) (d : D) :
    (∑ e : D, monomial e.val (c e)).coeff d.val = c d := by
  classical
  simp [coeff_monomial]

/-- The equations expressing that the two generic polynomials multiply to `F`. -/
private noncomputable def factorIdeal (F : MvPolynomial σ A) : Ideal (MvPolynomial (D ⊕ D) A) :=
  Ideal.span (Set.range fun m ↦
    (generic D Sum.inl * generic D Sum.inr).coeff m - C (F.coeff m))

private theorem factorIdeal_le_ker_iff {k : Type*} [CommRing k] [Algebra A k]
    (F : MvPolynomial σ A) (φ : MvPolynomial (D ⊕ D) A →ₐ[A] k) :
    factorIdeal D F ≤ RingHom.ker (φ : MvPolynomial (D ⊕ D) A →+* k) ↔
      map (algebraMap A k) F =
        (∑ d : D, monomial d.val (φ (X (Sum.inl d)))) *
          ∑ d : D, monomial d.val (φ (X (Sum.inr d))) := by
  rw [factorIdeal, Ideal.span_le, Set.range_subset_iff, ← map_generic, ← map_generic, ← map_mul,
    MvPolynomial.ext_iff]
  refine forall_congr' fun m ↦ ?_
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero, coeff_map, coeff_map, eq_comm]
  simp [← algebraMap_eq]

/-- If `F` is irreducible over `L`, then every product of nonconstant coefficients of the two
generic factors is nilpotent modulo the factorization equations, up to a nonzero element of `A`. -/
private theorem exists_smul_pow_mem_factorIdeal [IsDomain A] (L : Type*) [Field L] [IsAlgClosed L]
    [Algebra A L] [FaithfulSMul A L] {F : MvPolynomial σ A}
    (hF : Irreducible (map (algebraMap A L) F)) (p : D × D)
    (hp : p.1.val ≠ 0 ∧ p.2.val ≠ 0) : ∃ a : A, a ≠ 0 ∧ ∃ n : ℕ,
      a • (X (Sum.inl p.1) * X (Sum.inr p.2)) ^ n ∈ factorIdeal D F := by
  obtain ⟨a, ha, n, hn⟩ := exists_ne_zero_smul_pow_eq_zero_of_forall_algHom_apply_eq_zero L
    (x := Ideal.Quotient.mkₐ A (factorIdeal D F) (X (Sum.inl p.1) * X (Sum.inr p.2))) fun f ↦ by
      let φ := f.comp (Ideal.Quotient.mkₐ A (factorIdeal D F))
      have hφ : factorIdeal D F ≤ RingHom.ker (φ : MvPolynomial (D ⊕ D) A →+* L) := fun x hx ↦ by
        simp [φ, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      have h := (factorIdeal_le_ker_iff D F φ).mp hφ
      have hφf (x : MvPolynomial (D ⊕ D) A) :
          f (Ideal.Quotient.mkₐ A (factorIdeal D F) x) = φ x := (AlgHom.comp_apply _ _ x).symm
      rw [hφf, map_mul]
      rcases hF.isUnit_or_isUnit h with hu | hu
      · rw [← coeff_sum_monomial D (fun d ↦ φ (X (Sum.inl d))) p.1,
          ((isUnit_iff.mp hu).2 _ hp.1).eq_zero, zero_mul]
      · rw [← coeff_sum_monomial D (fun d ↦ φ (X (Sum.inr d))) p.2,
          ((isUnit_iff.mp hu).2 _ hp.2).eq_zero, mul_zero]
  exact ⟨a, ha, n, Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [← map_pow, ← map_smul] at hn)⟩

/-- A nonzero nonunit whose exponents lie in `D` has a nonzero coefficient at a nonzero exponent. -/
private theorem exists_ne_zero_coeff_ne_zero {k : Type*} [Field k] {P : MvPolynomial σ k}
    (hP : P.support ⊆ D) (h0 : P ≠ 0) (hu : ¬ IsUnit P) :
    ∃ d : D, d.val ≠ 0 ∧ P.coeff d.val ≠ 0 := by
  rw [isUnit_iff_totalDegree_eq_zero h0, totalDegree_eq_zero_iff] at hu
  push Not at hu
  obtain ⟨d, hd, i, hi⟩ := hu
  exact ⟨⟨d, hP hd⟩, fun h ↦ hi (DFunLike.congr_fun h i), mem_support_iff.mp hd⟩

/-- A nontrivial factorization of `F` over a field `k` is a point of the factorization equations at
which some product of nonconstant coefficients of the two factors is nonzero. -/
private theorem exists_apply_ne_zero_of_eq_mul {k : Type*} [Field k] [Algebra A k]
    {F : MvPolynomial σ A} (hD : ∀ m : σ →₀ ℕ, (∀ i, m i ≤ degreeOf i F) → m ∈ D)
    (hF : map (algebraMap A k) F ≠ 0) {G H : MvPolynomial σ k}
    (hGH : map (algebraMap A k) F = G * H) (hG : ¬ IsUnit G) (hH : ¬ IsUnit H) :
    ∃ p : D × D, (p.1.val ≠ 0 ∧ p.2.val ≠ 0) ∧ ∃ φ : MvPolynomial (D ⊕ D) A →ₐ[A] k,
      factorIdeal D F ≤ RingHom.ker (φ : MvPolynomial (D ⊕ D) A →+* k) ∧
        φ (X (Sum.inl p.1) * X (Sum.inr p.2)) ≠ 0 := by
  have hG0 : G ≠ 0 := by rintro rfl; exact hF (by simpa using hGH)
  have hH0 : H ≠ 0 := by rintro rfl; exact hF (by simpa using hGH)
  have hdeg (i : σ) : degreeOf i G + degreeOf i H ≤ degreeOf i F := by
    rw [← degreeOf_mul_eq hG0 hH0, ← hGH, degreeOf_le_iff]
    exact fun m hm ↦ degreeOf_le_iff.mp le_rfl m (support_map_subset _ _ hm)
  have hsupp {P : MvPolynomial σ k} (hP : ∀ i, degreeOf i P ≤ degreeOf i F) : P.support ⊆ D :=
    fun m hm ↦ hD m fun i ↦ degreeOf_le_iff.mp (hP i) m hm
  have hGD := hsupp fun i ↦ (Nat.le_add_right _ _).trans (hdeg i)
  have hHD := hsupp fun i ↦ (Nat.le_add_left _ _).trans (hdeg i)
  have hsum {P : MvPolynomial σ k} (hP : P.support ⊆ D) :
      ∑ d : D, monomial d.val (P.coeff d.val) = P := by
    rw [Finset.sum_coe_sort D fun d ↦ monomial d (P.coeff d),
      ← Finset.sum_subset hP fun m _ hm ↦ by rw [notMem_support_iff.mp hm, map_zero]]
    exact P.support_sum_monomial_coeff
  obtain ⟨d, hd, hGd⟩ := exists_ne_zero_coeff_ne_zero D hGD hG0 hG
  obtain ⟨e, he, hHe⟩ := exists_ne_zero_coeff_ne_zero D hHD hH0 hH
  refine ⟨(d, e), ⟨hd, he⟩,
    aeval (Sum.elim (fun d ↦ G.coeff d.val) (fun d ↦ H.coeff d.val)),
    (factorIdeal_le_ker_iff D F _).mpr ?_, ?_⟩
  · simp only [aeval_X, Sum.elim_inl, Sum.elim_inr, hsum hGD, hsum hHD, hGH]
  · simpa using ⟨hGd, hHe⟩

end Factor

/-- **The Bertini–Noether theorem.** Let `F` be a polynomial over a domain `A`, in any set of
variables, that is irreducible over an algebraically closed field `L` containing `A`. There is a
nonzero element `a` of `A` such that the image of `F` over every field in which `a` is nonzero is
irreducible. -/
theorem exists_ne_zero_forall_irreducible_map {A : Type*} (L : Type*) [CommRing A]
    [IsDomain A] [Field L] [IsAlgClosed L] [Algebra A L] [FaithfulSMul A L] {F : MvPolynomial σ A}
    (hF : Irreducible (map (algebraMap A L) F)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      Irreducible (map (algebraMap A k) F) := by
  classical
  -- The exponents bounded by the partial degrees of `F` are finitely many, as `F` involves only
  -- finitely many variables.
  let D : Finset (σ →₀ ℕ) := Finset.Iic (Multiset.toFinsupp F.degrees)
  have hD (m : σ →₀ ℕ) (hm : ∀ i, m i ≤ degreeOf i F) : m ∈ D := Finset.mem_Iic.mpr fun i ↦ by
    rw [Multiset.toFinsupp_apply, ← degreeOf_def]
    exact hm i
  choose! a ha n hn using exists_smul_pow_mem_factorIdeal D L hF
  obtain ⟨⟨d₀, _⟩, hd₀, hc⟩ := exists_ne_zero_coeff_ne_zero D (fun m hm ↦ hD m fun i ↦
    degreeOf_le_iff.mp le_rfl m (support_map_subset _ _ hm)) hF.ne_zero hF.not_isUnit
  rw [coeff_map] at hc
  refine ⟨F.coeff d₀ * ∏ p : D × D with p.1.val ≠ 0 ∧ p.2.val ≠ 0, a p,
    mul_ne_zero (fun h ↦ hc (by rw [h, map_zero]))
      (Finset.prod_ne_zero_iff.mpr fun p hp ↦ ha p (Finset.mem_filter.mp hp).2), ?_⟩
  intro k _ _ hk
  rw [map_mul, map_prod] at hk
  obtain ⟨hk₀, hk₁⟩ := mul_ne_zero_iff.mp hk
  rw [← coeff_map] at hk₀
  refine ⟨fun hu ↦ hk₀ ((isUnit_iff.mp hu).2 _ hd₀).eq_zero, fun G H hGH ↦ ?_⟩
  by_contra! hu
  obtain ⟨p, hp, φ, hφ, hne⟩ :=
    exists_apply_ne_zero_of_eq_mul D hD (fun h ↦ hk₀ (by simp [h])) hGH hu.1 hu.2
  have hap := Finset.prod_ne_zero_iff.mp hk₁ p (by simp [hp])
  have h := hφ (hn p hp)
  rw [RingHom.mem_ker, AlgHom.coe_toRingHom, map_smul, Algebra.smul_def, map_pow] at h
  exact hap ((mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hne))

end MvPolynomial

namespace Polynomial

/-- **The Bertini–Noether theorem**, for polynomials in one variable whose coefficients are
polynomials in any set of further variables. -/
theorem exists_ne_zero_forall_irreducible_map_map {A σ : Type*} (L : Type*) [CommRing A]
    [IsDomain A] [Field L] [IsAlgClosed L] [Algebra A L] [FaithfulSMul A L]
    {F : (MvPolynomial σ A)[X]} (hF : Irreducible (F.map (MvPolynomial.map (algebraMap A L)))) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      Irreducible (F.map (MvPolynomial.map (algebraMap A k))) := by
  obtain ⟨F, rfl⟩ := (MvPolynomial.optionEquivLeft A σ).surjective F
  rw [← MvPolynomial.optionEquivLeft_map, MulEquiv.irreducible_iff] at hF
  obtain ⟨a, ha, h⟩ := MvPolynomial.exists_ne_zero_forall_irreducible_map.{w} L hF
  refine ⟨a, ha, fun k _ _ hk ↦ ?_⟩
  rw [← MvPolynomial.optionEquivLeft_map, MulEquiv.irreducible_iff]
  exact h k hk

end Polynomial
