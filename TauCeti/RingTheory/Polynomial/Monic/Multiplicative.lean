/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.RingTheory.Polynomial.Monic.Divisors
public import TauCeti.RingTheory.Polynomial.Monic.Factorization
public import TauCeti.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.Data.Finsupp.SumIic

/-!
# Multiplicative functions of a monic polynomial given by local factors

Let `K` be a field. A family `c f k`, for `f` a monic irreducible polynomial over `K` and `k` a
natural number, with `c f 0 = 1`, defines the function `p ↦ ∏_f c f (v_f(p))` on monic polynomials,
where `v_f(p)` is the multiplicity of `f` in `p`. It is multiplicative on coprime pairs, but not on
all pairs: the completely multiplicative functions are the case `c f k = (c f 1) ^ k`, treated in
`TauCeti.NumberTheory.LSeries.MonicPolynomial`.

This file proves the two formulas that make such functions computable.

* **Divisor sums are local**: `∑_{r ∣ p} ∏_f c f (v_f(r)) = ∏_f ∑_{j ≤ v_f(p)} c f j`, the sum over
  the monic divisors `r` of `p`.
* **The Euler product**: over a finite field,
  `∑_{p monic} (∏_f c f (v_f(p))) X ^ deg p = ∏_f ∑_k c f k X ^ (k deg f)`,
  for every topology on the coefficients.

## Main results

* `Finsupp.multiplicity_prod_pow`: the multiplicity of `f` in `∏_g g ^ s(g)` is
  `s(f)`.
* `TauCeti.Polynomial.finsupp_prod_pow_dvd_iff`: `∏_g g ^ s(g)` divides `∏_g g ^ t(g)` exactly when
  `s ≤ t`.
* `Polynomial.Monic.exists_finsupp_prod_pow_eq`: every monic polynomial is a product
  `∏_g g ^ s(g)`.
* `TauCeti.Polynomial.finprod_multiplicity_finsupp_prod_pow`: `∏_f c f (v_f(p))` as a finite
  product, and `TauCeti.Polynomial.hasFiniteMulSupport_multiplicity`: its finite support.
* `Polynomial.Monic.finprod_pow_natDegree_mul_multiplicity`:
  `∏_f a ^ (deg f * v_f(p)) = a ^ deg p`.
* `TauCeti.Polynomial.sum_monic_dvd_finprod_multiplicity`: divisor sums are local.
* `TauCeti.Polynomial.hasProd_expand_monicIrreducible`: the Euler product.
-/

public section

open Finset UniqueFactorizationMonoid

namespace TauCeti.Polynomial

open _root_.Polynomial

variable {K : Type*} [Field K]

/-- A product of powers of monic irreducible polynomials is monic. -/
theorem _root_.Finsupp.monic_prod_pow (s : MonicIrreducible K →₀ ℕ) :
    (s.prod fun g n ↦ g.val ^ n).Monic := by
  rw [← coe_finsuppMonicFactorization_apply]
  exact (finsuppMonicFactorization K s).property

/-- The multiplicity of a monic irreducible polynomial `f` in the product `∏_g g ^ s(g)` of powers
of monic irreducible polynomials is the exponent `s(f)`. -/
@[simp]
theorem _root_.Finsupp.multiplicity_prod_pow (s : MonicIrreducible K →₀ ℕ)
    (f : MonicIrreducible K) :
    multiplicity f.val (s.prod fun g n ↦ g.val ^ n) = s f := by
  classical
  have h := finsuppMonicFactorization_symm_apply K (finsuppMonicFactorization K s) f
  rw [Equiv.symm_apply_apply, coe_finsuppMonicFactorization_apply] at h
  rw [h, multiplicity_eq_count_normalizedFactors f.property.2, f.property.1.normalize_eq_self]

/-- A product `∏_g g ^ s(g)` of powers of monic irreducible polynomials divides `∏_g g ^ t(g)`
exactly when `s ≤ t`. -/
@[simp]
theorem finsupp_prod_pow_dvd_iff {s t : MonicIrreducible K →₀ ℕ} :
    (s.prod fun g n ↦ g.val ^ n) ∣ (t.prod fun g n ↦ g.val ^ n) ↔ s ≤ t := by
  classical
  constructor
  · intro h f
    rw [← s.multiplicity_prod_pow, ← t.multiplicity_prod_pow]
    exact (FiniteMultiplicity.of_not_isUnit f.property.2.not_isUnit
      t.monic_prod_pow.ne_zero).le_multiplicity_of_pow_dvd
        ((pow_multiplicity_dvd _ _).trans h)
  · intro h
    obtain ⟨u, rfl⟩ := exists_add_of_le h
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _]
    exact dvd_mul_right _ _

/-- A product `∏_g g ^ s(g)` of powers of monic irreducible polynomials determines the
exponents. -/
theorem finsupp_prod_pow_injective :
    Function.Injective fun s : MonicIrreducible K →₀ ℕ ↦ s.prod fun g n ↦ g.val ^ n :=
  fun _ _ h ↦ le_antisymm (finsupp_prod_pow_dvd_iff.mp h.dvd)
    (finsupp_prod_pow_dvd_iff.mp h.symm.dvd)

/-- Every monic polynomial is a product `∏_g g ^ s(g)` of powers of monic irreducible
polynomials. -/
theorem _root_.Polynomial.Monic.exists_finsupp_prod_pow_eq {p : K[X]} (hp : p.Monic) :
    ∃ s : MonicIrreducible K →₀ ℕ, (s.prod fun g n ↦ g.val ^ n) = p :=
  ⟨(finsuppMonicFactorization K).symm ⟨p, hp⟩, by
    rw [← coe_finsuppMonicFactorization_apply, Equiv.apply_symm_apply]⟩

section CommMonoid

variable {M : Type*} [CommMonoid M]

/-- The product of local factors `∏_f c f (v_f(p))` at `p = ∏_f f ^ s(f)`, when `c f 0 = 1` for
all `f`, is the finite product `∏_f c f (s(f))`. -/
theorem finprod_multiplicity_finsupp_prod_pow {c : MonicIrreducible K → ℕ → M}
    (hc : ∀ f, c f 0 = 1) (s : MonicIrreducible K →₀ ℕ) :
    ∏ᶠ f : MonicIrreducible K, c f (multiplicity f.val (s.prod fun g n ↦ g.val ^ n)) =
      s.prod c := by
  simp only [Finsupp.multiplicity_prod_pow]
  refine finprod_eq_prod_of_mulSupport_subset _ fun f hf ↦ ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  exact fun h ↦ hf (by simp only [h, hc])

/-- Only finitely many local factors `c f (v_f(p))` of a monic polynomial `p` differ from `1`, when
`c f 0 = 1` for all `f`. -/
theorem hasFiniteMulSupport_multiplicity {c : MonicIrreducible K → ℕ → M}
    (hc : ∀ f, c f 0 = 1) {p : K[X]} (hp : p.Monic) :
    Function.HasFiniteMulSupport fun f : MonicIrreducible K ↦ c f (multiplicity f.val p) := by
  obtain ⟨s, rfl⟩ := hp.exists_finsupp_prod_pow_eq
  refine s.support.finite_toSet.subset fun f hf ↦ Finsupp.mem_support_iff.mpr fun h ↦ hf ?_
  simp only [Finsupp.multiplicity_prod_pow, h, hc]

/-- The degree of a monic polynomial `p` is `∑_f deg f * v_f(p)`, written multiplicatively:
`∏_f a ^ (deg f * v_f(p)) = a ^ deg p`. -/
theorem _root_.Polynomial.Monic.finprod_pow_natDegree_mul_multiplicity {p : K[X]}
    (hp : p.Monic) (a : M) :
    ∏ᶠ f : MonicIrreducible K, a ^ (f.val.natDegree * multiplicity f.val p) =
      a ^ p.natDegree := by
  obtain ⟨s, rfl⟩ := hp.exists_finsupp_prod_pow_eq
  rw [finprod_multiplicity_finsupp_prod_pow (c := fun f k ↦ a ^ (f.val.natDegree * k)) (by simp),
    natDegree_finsuppMonicFactorization, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]

end CommMonoid

variable {R : Type*} [CommSemiring R]

/-- **Divisor sums are local.** If `c f 0 = 1` for every monic irreducible `f`, then the sum of
`∏_f c f (v_f(r))` over the monic divisors `r` of a monic polynomial `p` over a field is
`∏_f ∑_{j ≤ v_f(p)} c f j`. -/
theorem sum_monic_dvd_finprod_multiplicity {c : MonicIrreducible K → ℕ → R}
    (hc : ∀ f, c f 0 = 1) {p : K[X]} (hp : p.Monic) :
    ∑ r ∈ (finite_setOf_monic_dvd hp.ne_zero).toFinset,
        ∏ᶠ f : MonicIrreducible K, c f (multiplicity f.val r) =
      ∏ᶠ f : MonicIrreducible K, ∑ j ∈ range (multiplicity f.val p + 1), c f j := by
  classical
  obtain ⟨s, rfl⟩ := hp.exists_finsupp_prod_pow_eq
  rw [finprod_multiplicity_finsupp_prod_pow (c := fun f k ↦ ∑ j ∈ range (k + 1), c f j)
    (by simp [hc])]
  calc
    _ = ∑ t ∈ Iic s, t.prod c := by
      refine (sum_bij (fun t _ ↦ t.prod fun g n ↦ g.val ^ n) (fun t ht ↦ ?_)
        (fun t _ u _ h ↦ finsupp_prod_pow_injective h) (fun r hr ↦ ?_)
        fun t _ ↦ (finprod_multiplicity_finsupp_prod_pow hc t).symm).symm
      · rw [Set.Finite.mem_toFinset]
        exact ⟨t.monic_prod_pow, finsupp_prod_pow_dvd_iff.mpr (mem_Iic.mp ht)⟩
      · obtain ⟨hr, hdvd⟩ := (Set.Finite.mem_toFinset _).mp hr
        obtain ⟨t, rfl⟩ := hr.exists_finsupp_prod_pow_eq
        exact ⟨t, mem_Iic.mpr (finsupp_prod_pow_dvd_iff.mp hdvd), rfl⟩
    _ = _ := by simp only [Finsupp.sum_Iic_prod _ hc, Nat.range_succ_eq_Iic]

open scoped PowerSeries.WithPiTopology in
/-- **The Euler product of a multiplicative function of monic polynomials.** Over a finite field,
let `G f` be a power series with constant coefficient `1` for every monic irreducible polynomial
`f`. Then `∏_f (G f)(X ^ deg f)` converges coefficientwise, for every topology on the coefficients,
and the coefficient of `X ^ n` in the product is the sum over the monic polynomials `p` of degree
`n` of `∏_f [X ^ v_f(p)] (G f)`, with `v_f(p)` the multiplicity of `f` in `p`. -/
theorem hasProd_expand_monicIrreducible {F R : Type*} [Field F] [Finite F] [CommRing R]
    [TopologicalSpace R] {G : MonicIrreducible F → PowerSeries R}
    (hG : ∀ f, PowerSeries.constantCoeff (G f) = 1) :
    HasProd (fun f : MonicIrreducible F ↦
        PowerSeries.expand f.val.natDegree f.property.2.natDegree_pos.ne' (G f))
      (PowerSeries.mk fun n ↦ ∑ p ∈ monicsOfDegree F n,
        ∏ᶠ f : MonicIrreducible F, PowerSeries.coeff (multiplicity f.val p) (G f)) := by
  classical
  let m (f : MonicIrreducible F) : ℕ+ := ⟨f.val.natDegree, f.property.2.natDegree_pos⟩
  have hm (n : ℕ) : {f | (m f : ℕ) ≤ n}.Finite := finite_monicIrreducible_natDegree_le F n
  have hG0 (f : MonicIrreducible F) : PowerSeries.coeff 0 (G f) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG]
  have hsupp {n : ℕ} {t : MonicIrreducible F →₀ ℕ} :
      t ∈ (hm n).toFinset.weightedFinsuppAntidiag m n ↔
        (t.prod fun g k ↦ g.val ^ k).natDegree = n := by
    rw [mem_weightedFinsuppAntidiag_iff_weight_eq fun f hf ↦ (hm n).mem_toFinset.mpr hf,
      natDegree_finsuppMonicFactorization, Finsupp.weight_apply]
    simp only [smul_eq_mul, mul_comm, m, PNat.mk_coe]
  suffices h : (PowerSeries.mk fun n ↦ ∑ p ∈ monicsOfDegree F n,
      ∏ᶠ f : MonicIrreducible F, PowerSeries.coeff (multiplicity f.val p) (G f)) =
        PowerSeries.mk fun n ↦ PowerSeries.coeff n
          (∏ f ∈ (hm n).toFinset, PowerSeries.expand (m f) (m f).ne_zero (G f)) by
    rw [h]
    exact PowerSeries.hasProd_expand hm hG
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_prod_expand]
  symm
  refine sum_bij (fun t _ ↦ t.prod fun g k ↦ g.val ^ k) (fun t ht ↦ ?_)
    (fun t _ u _ h ↦ finsupp_prod_pow_injective h) (fun p hp ↦ ?_) fun t ht ↦ ?_
  · rw [mem_monicsOfDegree]
    exact ⟨t.monic_prod_pow, hsupp.mp ht⟩
  · obtain ⟨hp, hn⟩ := mem_monicsOfDegree.mp hp
    obtain ⟨t, rfl⟩ := hp.exists_finsupp_prod_pow_eq
    exact ⟨t, hsupp.mpr hn, rfl⟩
  · rw [finprod_multiplicity_finsupp_prod_pow (c := fun f k ↦ PowerSeries.coeff k (G f)) hG0]
    exact (Finsupp.prod_of_support_subset t (mem_weightedFinsuppAntidiag.mp ht).1
      (fun f k ↦ PowerSeries.coeff k (G f)) fun f _ ↦ hG0 f).symm

end TauCeti.Polynomial
