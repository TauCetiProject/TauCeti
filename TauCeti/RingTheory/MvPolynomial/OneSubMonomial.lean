/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.MvPolynomial.Nilpotent
import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Algebra.Module.Primitive.Quotient
import TauCeti.Algebra.MonoidAlgebra.Adjoin
import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

/-!
# The polynomials `1 - x^γ`

The factors `1 - x^γ` are the denominators of the generating functions of lattice points in
rational cones. Over a domain, `1 - x^γ` is prime exactly when the exponent `γ` is primitive, that
is, not a proper multiple `m • γ'` of a vector of natural numbers. If `γ = m • γ'` is such a
multiple, then `1 - x^γ'` is a proper factor. If `γ` is primitive, then the quotient of the lattice
`ℤ^σ` by `γ` is torsion-free, so its group ring is a domain, and `1 - x^γ` generates the kernel of
the map from the polynomial ring to this group ring, a toric ideal.

## Main results

* `MvPolynomial.prime_one_sub_monomial_iff`: `1 - x^γ` is prime exactly when `γ` is primitive.
* `MvPolynomial.irreducible_one_sub_monomial_iff`: the same for irreducibility.
* `MvPolynomial.associated_one_sub_monomial_iff`: different exponents give nonassociated
  polynomials.
* `MvPolynomial.constantCoeff_prod_one_sub_monomial`: a product of polynomials `1 - r x^γ` with
  `γ ≠ 0` has constant coefficient `1`.
* `MvPolynomial.prod_one_sub_monomial_ne_zero`: such a product is not zero.
* `MvPolynomial.mem_of_mem_support_prod_one_sub_monomial`: the exponents of a product of
  polynomials `1 - r x^γ` lie in every submonoid containing the `γ`.
* `MvPolynomial.monomial_add_nsmul_sub_monomial_mem_span`: exponents that differ by a multiple of
  `γ` have congruent monomials modulo `1 - x^γ`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5, proof of Theorem 4.5.11.
-/

public section

open TauCeti

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- The constant coefficient of `1 - x^γ` is `1` if `γ ≠ 0`. -/
theorem constantCoeff_one_sub_monomial {γ : σ →₀ ℕ} (hγ : γ ≠ 0) (r : R) :
    constantCoeff (1 - monomial γ r) = 1 := by
  classical
  simp [constantCoeff_monomial, hγ]

/-- A product of polynomials `1 - r x^γ` with `γ ≠ 0` has constant coefficient `1`. -/
theorem constantCoeff_prod_one_sub_monomial {α : Type*} {s : Finset α} {γ : α → σ →₀ ℕ}
    (hγ : ∀ a ∈ s, γ a ≠ 0) (r : α → R) :
    constantCoeff (∏ a ∈ s, (1 - monomial (γ a) (r a))) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun a ha => constantCoeff_one_sub_monomial (hγ a ha) (r a)

/-- Over a nontrivial commutative ring, a product of polynomials `1 - r x^γ` with `γ ≠ 0` is not
zero. -/
theorem prod_one_sub_monomial_ne_zero [Nontrivial R] {α : Type*} {s : Finset α} {γ : α → σ →₀ ℕ}
    (hγ : ∀ a ∈ s, γ a ≠ 0) (r : α → R) : ∏ a ∈ s, (1 - monomial (γ a) (r a)) ≠ 0 := fun h => by
  simpa [h] using constantCoeff_prod_one_sub_monomial hγ r

/-- The exponents of a product of polynomials `1 - r x^γ` lie in every submonoid containing
the `γ`. -/
theorem mem_of_mem_support_prod_one_sub_monomial {α : Type*} {S : AddSubmonoid (σ →₀ ℕ)}
    {s : Finset α} {γ : α → σ →₀ ℕ} (hγ : ∀ a ∈ s, γ a ∈ S) {r : α → R} {d : σ →₀ ℕ}
    (hd : d ∈ (∏ a ∈ s, (1 - monomial (γ a) (r a))).support) : d ∈ S := by
  -- The polynomials with exponents in `S` form a subalgebra, which contains all the factors.
  have hmem {p : MvPolynomial σ R} :
      p ∈ Algebra.adjoin R (AddMonoidAlgebra.of' R _ '' (S : Set (σ →₀ ℕ))) ↔
        (p.support : Set (σ →₀ ℕ)) ⊆ S := by
    rw [AddMonoidAlgebra.mem_adjoin_image_of'_iff, AddSubmonoid.closure_eq,
      finsupp_support_eq_support]
  refine hmem.1 (prod_mem fun a ha => sub_mem (one_mem _) (hmem.2 fun e he => ?_)) hd
  rw [Finset.mem_singleton.1 (support_monomial_subset he)]
  exact hγ a ha

/-- Exponents that differ by a multiple of `γ` have congruent monomials modulo `1 - x^γ`. -/
theorem monomial_add_nsmul_sub_monomial_mem_span (γ v : σ →₀ ℕ) (n : ℕ) :
    monomial (v + n • γ) 1 - monomial v 1 ∈ Ideal.span {1 - monomial γ (1 : R)} := by
  refine Ideal.mem_span_singleton.2 (Dvd.dvd.trans (one_sub_dvd_one_sub_pow _ n)
    ⟨-monomial v 1, ?_⟩)
  rw [monomial_pow, one_pow, sub_mul, one_mul, mul_neg, monomial_mul_monomial, mul_one,
    add_comm v]
  ring

/-- Over a nontrivial commutative ring, `1 - x^γ` and `1 - x^γ'` are associated exactly when
`γ = γ'`. -/
@[simp]
theorem associated_one_sub_monomial_iff [Nontrivial R] {γ γ' : σ →₀ ℕ} :
    Associated (1 - monomial γ (1 : R)) (1 - monomial γ' 1) ↔ γ = γ' := by
  refine ⟨fun h => ?_, fun h => h ▸ Associated.refl _⟩
  -- Pass to a residue field `R ⧸ m`, where the units of the polynomial ring are constants.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  obtain ⟨u, hu⟩ := h.map (map (Ideal.Quotient.mk m))
  simp only [map_sub, map_one, map_monomial] at hu
  have hinj {a b : σ →₀ ℕ} (h : 1 - monomial a (1 : R ⧸ m) = 1 - monomial b 1) : a = b :=
    monomial_left_injective one_ne_zero (sub_right_injective h)
  have hzero {a : σ →₀ ℕ} (h : 1 - monomial a (1 : R ⧸ m) = 0) : a = 0 :=
    hinj (h.trans (by simp))
  by_cases hγ : γ = 0
  · subst hγ
    exact (hzero (by simpa using hu.symm)).symm
  by_cases hγ' : γ' = 0
  · subst hγ'
    exact hzero ((Units.mul_left_eq_zero u).1 (by simpa using hu))
  -- The unit is a constant, and both polynomials have constant coefficient `1`.
  obtain ⟨r, -, hr⟩ := (isUnit_iff_eq_C_of_isReduced (P := (u : MvPolynomial σ (R ⧸ m)))).1 u.isUnit
  have h1 := congrArg constantCoeff hu
  rw [map_mul, constantCoeff_one_sub_monomial hγ, constantCoeff_one_sub_monomial hγ', hr,
    constantCoeff_C, one_mul] at h1
  rw [hr, h1, C_1, mul_one] at hu
  exact hinj hu

variable [IsDomain R]

/-- If `γ = m • γ'` is a proper multiple, then `1 - x^γ` is reducible. -/
private theorem eq_one_of_irreducible_one_sub_monomial {γ : σ →₀ ℕ}
    (h : Irreducible (1 - monomial γ (1 : R))) {m : ℕ} {γ' : σ →₀ ℕ} (hm : γ = m • γ') :
    m = 1 := by
  classical
  subst hm
  have h0 : m • γ' ≠ 0 := fun h0 => h.ne_zero (by simp [h0])
  have hγ' : γ' ≠ 0 := right_ne_zero_of_smul h0
  by_contra hm1
  have hm2 : 1 < m := Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨left_ne_zero_of_smul h0, hm1⟩
  -- Both factors of `1 - y ^ m = (1 - y) * ∑ i < m, y ^ i`, where `y = x^γ'`, involve `y`.
  have hfac : 1 - monomial (m • γ') (1 : R) =
      (1 - monomial γ' 1) * ∑ i ∈ Finset.range m, monomial (i • γ') 1 := by
    simpa [monomial_pow] using (mul_neg_geom_sum (monomial γ' (1 : R)) m).symm
  rcases h.isUnit_or_isUnit hfac with hu | hu
  · have h1 := (isUnit_iff.1 hu).2 γ' hγ'
    simp [coeff_one, eq_comm, hγ'] at h1
  · have hi (i : ℕ) (hi : i ≠ 1) : γ' ≠ i • γ' := fun h =>
      hi (IsAddTorsionFree.nsmul_left_injective (a := ⇑γ') (by simpa using hγ')
        (by simpa using congrArg (⇑) h.symm))
    have h1 := (isUnit_iff.1 hu).2 γ' hγ'
    rw [coeff_sum, Finset.sum_eq_single_of_mem 1 (Finset.mem_range.2 hm2) fun i _ h => by
      rw [coeff_monomial, ite_eq_right (hi i h)], one_nsmul, coeff_monomial, ite_eq_left rfl] at h1
    exact not_isNilpotent_one h1

/-- If `γ` is not a proper multiple, then `1 - x^γ` is prime. -/
private theorem prime_one_sub_monomial {γ : σ →₀ ℕ}
    (hγ : ∀ (m : ℕ) (γ' : σ →₀ ℕ), γ = m • γ' → m = 1) :
    Prime (1 - monomial γ (1 : R)) := by
  have hγ0 : γ ≠ 0 := fun h => zero_ne_one (hγ 0 0 (by simp [h]))
  have hp0 : 1 - monomial γ (1 : R) ≠ 0 := fun h => by
    simpa [h] using constantCoeff_one_sub_monomial hγ0 (1 : R)
  set L := Submodule.span ℤ {γ.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero}
  have : Module.IsTorsionFree ℤ ((σ →₀ ℤ) ⧸ L) :=
    (isPrimitive_mapRange_natCast_iff.2 hγ).isTorsionFree_quotient_span_singleton
  -- The polynomial generates the toric ideal of the classes of the unit vectors modulo `γ`.
  let a : σ → (σ →₀ ℤ) ⧸ L := fun i => L.mkQ (Finsupp.single i 1)
  have ha (u : σ →₀ ℕ) :
      Finsupp.linearCombination ℕ a u = L.mkQ (u.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [map_add, hu, hv, ← map_add, Finsupp.mapRange_add Nat.cast_add]
    | single i n =>
      rw [Finsupp.linearCombination_single, ← map_nsmul, Finsupp.mapRange_single]
      simp
  have hideal : toricIdeal R a = Ideal.span {1 - monomial γ (1 : R)} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    · rw [toricIdeal_eq_span, Ideal.span_le]
      rintro _ ⟨u, v, huv, rfl⟩
      rw [ha, ha, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
        Submodule.mem_span_singleton] at huv
      obtain ⟨k, hk⟩ := huv
      -- The two exponents differ by a multiple of `γ`, in one of the two directions.
      have hk' (i : σ) : k * γ i = u i - v i := by simpa using DFunLike.congr_fun hk i
      obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
      · obtain rfl : u = v + n • γ := Finsupp.ext fun i => by
          have := hk' i
          simp only [add_apply, smul_apply, smul_eq_mul]
          lia
        exact monomial_add_nsmul_sub_monomial_mem_span γ v n
      · obtain rfl : v = u + n • γ := Finsupp.ext fun i => by
          have := hk' i
          simp only [add_apply, smul_apply, smul_eq_mul]
          lia
        rw [SetLike.mem_coe, ← neg_sub (monomial (u + n • γ) 1)]
        exact neg_mem (monomial_add_nsmul_sub_monomial_mem_span γ u n)
    · rw [one_def]
      refine monomial_sub_monomial_mem_toricIdeal ?_
      rw [ha, ha, Finsupp.mapRange_zero, map_zero]
      exact ((Submodule.Quotient.mk_eq_zero L).2 (Submodule.mem_span_singleton_self _)).symm
  have hker : toricIdeal R a =
      RingHom.ker (aeval (R := R) fun i => AddMonoidAlgebra.single (a i) (1 : R)).toRingHom := by
    ext p
    rw [mem_toricIdeal_iff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [← Ideal.span_singleton_prime hp0, ← hideal, hker]
  exact RingHom.ker_isPrime _

/-- Over a domain, `1 - x^γ` is prime exactly when `γ` is primitive: it is not a multiple `m • γ'`
with `m ≠ 1` of a vector of natural numbers. -/
theorem prime_one_sub_monomial_iff {γ : σ →₀ ℕ} :
    Prime (1 - monomial γ (1 : R)) ↔ ∀ (m : ℕ) (γ' : σ →₀ ℕ), γ = m • γ' → m = 1 :=
  ⟨fun h _ _ => eq_one_of_irreducible_one_sub_monomial h.irreducible, prime_one_sub_monomial⟩

/-- Over a domain, `1 - x^γ` is irreducible exactly when `γ` is primitive: it is not a multiple
`m • γ'` with `m ≠ 1` of a vector of natural numbers. -/
theorem irreducible_one_sub_monomial_iff {γ : σ →₀ ℕ} :
    Irreducible (1 - monomial γ (1 : R)) ↔ ∀ (m : ℕ) (γ' : σ →₀ ℕ), γ = m • γ' → m = 1 :=
  ⟨fun h _ _ => eq_one_of_irreducible_one_sub_monomial h,
    fun h => (prime_one_sub_monomial h).irreducible⟩

end MvPolynomial
