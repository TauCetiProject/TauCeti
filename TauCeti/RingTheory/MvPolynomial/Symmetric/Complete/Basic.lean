/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
import Mathlib.Data.Finset.Sym
import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.Data.Sym.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# Evaluating the complete homogeneous symmetric polynomial

The complete homogeneous symmetric polynomial `h_d` in variables indexed by a finite type `σ` is
the sum of all monomials of degree `d`, one for each unordered `d`-tuple of indices.  Evaluating it
at a family `f : σ → R` therefore sums, over those unordered tuples, the product of the values `f`
takes on the tuple: `TauCeti.eval_hsymm`.

In two variables the unordered `d`-tuples are the `d + 1` splittings counted by
`TauCeti.symFinTwoEquiv`, and the evaluation reads `h_d(x, y) = ∑_{i ≤ d} xⁱ y^{d-i}`:
`TauCeti.eval_hsymm_fin_two`.

Reading the unordered tuples as their multiplicity functions instead writes `h_d` as the sum of the
monomials of degree `d`, indexed by `Finset.piAntidiag`: `TauCeti.hsymm_eq_sum_piAntidiag`.  Summed
over all degrees, this is the generating function `∑ₙ hₙ tⁿ = ∏ᵢ ∑ₙ xᵢⁿ tⁿ`, the product over the
variables of the geometric series `(1 - xᵢ t)⁻¹`: `TauCeti.mk_hsymm_eq_prod_mk_pow`, and
`TauCeti.mk_aeval_hsymm_eq_prod_mk_pow` at an arbitrary family of values.  On the alphabet
`σ × τ`, evaluated at products `fᵢ gⱼ`, the factors with a fixed first index multiply to
`∑ₘ fᵢᵐ hₘ(g) tᵐ`, so `hₙ(fᵢ gⱼ)` is the sum of `∏ᵢ fᵢ^{lᵢ} h_{lᵢ}(g)` over the exponent vectors
`l` on `σ` of total degree `n`: `TauCeti.aeval_hsymm_prod_eq_sum_finsuppAntidiag`.  This is the
first step of the Cauchy identity for Schur polynomials.

Determinantal formulas such as Jacobi--Trudi index `h` by integers, `h_m` being `0` for `m < 0`;
reading a negative index as `0` through a truncated subtraction of natural numbers would silently
give the wrong formula.  `TauCeti.hsymmInt` is this integer-indexed complete homogeneous symmetric
polynomial.

## Main results

* `TauCeti.eval_hsymm` evaluates the complete homogeneous symmetric polynomial as a sum over the
  unordered `d`-tuples of indices.
* `TauCeti.hsymm_ne_zero`: `h_d ≠ 0` in a nonempty alphabet, over a nontrivial semiring.
* `TauCeti.eval_hsymm_fin_two` reads that off in two variables: `h_d(x, y) = ∑_{i ≤ d} xⁱ y^{d-i}`.
* `TauCeti.hsymm_eq_sum_piAntidiag` writes `h_d` as the sum of the monomials of degree `d`.
* `TauCeti.hsymm_eq_sum_monotone` writes `h_d`, over a linearly ordered alphabet, as the sum of
  the monomials of the weakly increasing words of length `d`.
* `TauCeti.hsymm_option_succ` splits off one variable: `h_{n+1}(x, σ) = x h_n(x, σ) + h_{n+1}(σ)`.
* `TauCeti.mk_hsymm_eq_prod_mk_pow`: the generating function of the `h_d`, and
  `TauCeti.mk_aeval_hsymm_eq_prod_mk_pow`, the same evaluated at an arbitrary family.
* `TauCeti.mk_aeval_hsymm_mul_prod_one_sub_C_mul_X`: over a commutative ring, the generating
  function of the values of the `h_d` at a family `ψ` is the inverse of `∏ᵢ (1 - ψᵢ t)`.
* `TauCeti.coeff_eq_ite_aeval_mul_hsymm_of_mul_prod_one_sub_eq_one`: in the inverse of a product of
  factors `1 - fᵢ fⱼ t²`, the coefficient of `t²ⁿ` is `hₙ` evaluated at these products `fᵢ fⱼ`, and
  every odd coefficient is zero.
* `TauCeti.aeval_hsymm_prod_eq_sum_finsuppAntidiag`: `hₙ(fᵢ gⱼ) = ∑_l ∏ᵢ fᵢ^{lᵢ} h_{lᵢ}(g)`.
* `TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule`: a product `h_ν` of complete homogeneous
  symmetric polynomials is symmetric and homogeneous of degree `n` for a partition `ν` of `n`;
  `TauCeti.hsymmPart_isSymmetric` is the symmetry alone.
* `TauCeti.hsymmInt`: the complete homogeneous symmetric polynomial `h_m` of an integer degree `m`,
  which is `0` for `m < 0`.
* `TauCeti.symmetricHsymm`: `h_k` as an element of `MvPolynomial.symmetricSubalgebra`.
-/

public section

namespace TauCeti

/-- **The complete homogeneous symmetric polynomial evaluated**: `h_d(f)` is the sum, over the
unordered `d`-tuples of indices, of the product of the values `f` takes on the tuple. -/
theorem eval_hsymm {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R] (f : σ → R)
    (d : ℕ) : MvPolynomial.eval f (MvPolynomial.hsymm σ R d)
      = ∑ s : Sym σ d, ((s : Multiset σ).map f).prod := by
  rw [MvPolynomial.hsymm, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_multiset_prod, Multiset.map_map]
  simp [Function.comp_def]

/-- **The complete homogeneous symmetric polynomials in a nonempty alphabet are nonzero** over a
nontrivial commutative semiring. -/
theorem hsymm_ne_zero {σ R : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [CommSemiring R]
    [Nontrivial R] (d : ℕ) : MvPolynomial.hsymm σ R d ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty σ›
  -- where `x_i = 1` and the other variables vanish, only the monomial `x_i ^ d` survives
  have h : MvPolynomial.eval (Pi.single i 1) (MvPolynomial.hsymm σ R d) = 1 := by
    rw [eval_hsymm, Finset.sum_eq_single_of_mem (Sym.replicate d i) (Finset.mem_univ _)]
    · simp [Sym.coe_replicate]
    · intro s _ hs
      obtain ⟨j, hj, hji⟩ : ∃ j ∈ s, j ≠ i := by
        by_contra! hs'
        exact hs (Sym.eq_replicate.mpr hs')
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨j, hj, Pi.single_eq_of_ne hji 1⟩)
  exact fun h0 => one_ne_zero (h.symm.trans (by rw [h0, map_zero]))

/-- **The complete homogeneous symmetric polynomial in two variables**: `h_d(x, y)` is the sum of
all `d + 1` monomials `xⁱ y^{d-i}` of degree `d`. -/
theorem eval_hsymm_fin_two {R : Type*} [CommSemiring R] (f : Fin 2 → R) (d : ℕ) :
    MvPolynomial.eval f (MvPolynomial.hsymm (Fin 2) R d)
      = ∑ i ∈ Finset.range (d + 1), f 0 ^ i * f 1 ^ (d - i) := by
  rw [eval_hsymm, ← Fin.sum_univ_eq_sum_range _ (d + 1),
    ← Equiv.sum_comp (symFinTwoEquiv d).symm]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [coe_symFinTwoEquiv_symm_apply]
  simp

/-- **The monomial expansion of the complete homogeneous symmetric polynomial**: `h_d` is the sum of
the monomials `∏ᵢ X_i ^ γ_i` over the exponent vectors `γ` of total degree `d`.  This is the
multiplicity-function form of `MvPolynomial.hsymm`, whose summands are indexed by the unordered
`d`-tuples of variables. -/
theorem hsymm_eq_sum_piAntidiag {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Type*)
    [CommSemiring R] (d : ℕ) :
    MvPolynomial.hsymm σ R d =
      ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset σ) d,
        ∏ i, (MvPolynomial.X i : MvPolynomial σ R) ^ γ i := by
  rw [← Finset.map_sym_eq_piAntidiag, Finset.sum_map, Finset.sym_univ, MvPolynomial.hsymm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_multiset_map_count]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [Multiset.count_eq_zero_of_notMem (by simpa using hi), pow_zero]

/-- **`h_d` as a sum over weakly increasing words**: over a linearly ordered alphabet, `h_d` is the
sum of the monomials `x_(f 0) ⋯ x_(f (d-1))` over the weakly increasing words `f : Fin d → σ`,
which list the unordered `d`-tuples of variables in sorted order (`Sym.monotoneEquiv`). -/
theorem hsymm_eq_sum_monotone (σ : Type*) [Fintype σ] [LinearOrder σ] (R : Type*)
    [CommSemiring R] (d : ℕ) [DecidablePred (Monotone : (Fin d → σ) → Prop)] :
    MvPolynomial.hsymm σ R d = ∑ f : Fin d → σ with Monotone f, ∏ i, MvPolynomial.X (f i) := by
  rw [MvPolynomial.hsymm, Finset.sum_subtype _ (p := Monotone) (F := inferInstance)
      fun f => by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ f)],
    ← (Sym.monotoneEquiv σ d).sum_comp]
  simp only [Sym.monotoneEquiv_apply, Sym.val_eq_coe, Sym.coe_ofFn, Multiset.map_coe,
    Multiset.prod_coe, List.map_ofFn, List.prod_ofFn, Function.comp_apply]

/-- **Splitting off one variable**: a monomial of degree `n + 1` in the variables indexed by
`Option σ` either contains the variable `X none` or involves only the variables of `σ`, so
`h_{n+1}(x, σ) = x h_n(x, σ) + h_{n+1}(σ)`. -/
theorem hsymm_option_succ (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommSemiring R]
    (n : ℕ) :
    MvPolynomial.hsymm (Option σ) R (n + 1) =
      MvPolynomial.X none * MvPolynomial.hsymm (Option σ) R n +
        MvPolynomial.rename some (MvPolynomial.hsymm σ R (n + 1)) := by
  rw [MvPolynomial.hsymm, ← symOptionSuccEquiv.symm.sum_comp, Fintype.sum_sum_type]
  simp [symOptionSuccEquiv, MvPolynomial.hsymm, Finset.mul_sum, map_multiset_prod,
    Sym.coe_cons]

/-- **The generating function of the complete homogeneous symmetric polynomials**:
`∑ₙ hₙ tⁿ = ∏ᵢ ∑ₙ xᵢⁿ tⁿ`, as power series over `MvPolynomial σ R`.  Each factor is the geometric
series `(1 - xᵢ t)⁻¹`, so the coefficient of `tⁿ` collects one monomial of degree `n` for every
exponent vector. -/
theorem mk_hsymm_eq_prod_mk_pow {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Type*)
    [CommSemiring R] :
    PowerSeries.mk (fun n => MvPolynomial.hsymm σ R n) =
      ∏ i, PowerSeries.mk fun n => (MvPolynomial.X i : MvPolynomial σ R) ^ n := by
  ext d
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_prod, hsymm_eq_sum_piAntidiag, Finset.finsuppAntidiag,
    Finset.sum_map, ← Finset.sum_attach (Finset.piAntidiag Finset.univ d)]
  simp

/-- **The generating function of the complete homogeneous symmetric polynomials, evaluated**:
`∑ₙ hₙ(ψ) tⁿ = ∏ᵢ ∑ₙ ψᵢⁿ tⁿ` for a family `ψ` in a commutative `R`-algebra `S`, as power series
over `S`.  This is `TauCeti.mk_hsymm_eq_prod_mk_pow` with the variables evaluated at `ψ`. -/
theorem mk_aeval_hsymm_eq_prod_mk_pow {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] [CommSemiring S] [Algebra R S] (ψ : σ → S) :
    PowerSeries.mk (fun n => MvPolynomial.aeval ψ (MvPolynomial.hsymm σ R n)) =
      ∏ i, PowerSeries.mk fun n => ψ i ^ n := by
  ext d
  have h := congrArg (fun F => MvPolynomial.aeval ψ (PowerSeries.coeff d F))
    (mk_hsymm_eq_prod_mk_pow (σ := σ) R)
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_prod, map_sum, map_prod, map_pow,
    MvPolynomial.aeval_X] using h

/-- **The generating function of the `hₙ` at a family of values is the inverse of `∏ᵢ (1 - ψᵢ t)`**,
for a family `ψ` in a commutative ring `S`. -/
theorem mk_aeval_hsymm_mul_prod_one_sub_C_mul_X {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] [CommRing S] [Algebra R S] (ψ : σ → S) :
    PowerSeries.mk (fun n => MvPolynomial.aeval ψ (MvPolynomial.hsymm σ R n)) *
      ∏ i, (1 - PowerSeries.C (ψ i) * PowerSeries.X) = 1 := by
  rw [mk_aeval_hsymm_eq_prod_mk_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (ψ i)

/-- **The series inverse to a product of factors `1 - fᵢ fⱼ t²`**, over the pairs `(i, j)` with
`rel i j`: its coefficient at `t^m` is the value of `h_(m/2)` at the family of these products
`fᵢ fⱼ` for even `m`, and zero for odd `m`. -/
theorem coeff_eq_ite_aeval_mul_hsymm_of_mul_prod_one_sub_eq_one {σ R S : Type*} [Fintype σ]
    [DecidableEq σ] [CommSemiring R] [CommRing S] [Algebra R S] (rel : σ → σ → Prop)
    [DecidableRel rel] (f : σ → S) {F : PowerSeries S}
    (hF : F * ∏ p : σ × σ with rel p.1 p.2,
      (1 - PowerSeries.C (f p.1 * f p.2) * PowerSeries.X ^ 2) = 1) (m : ℕ) :
    PowerSeries.coeff m F =
      if 2 ∣ m then
        MvPolynomial.aeval (fun p : {p : σ × σ // rel p.1 p.2} => f p.val.1 * f p.val.2)
          (MvPolynomial.hsymm _ R (m / 2))
      else 0 := by
  -- The series of the `hₙ` at the products `fᵢ fⱼ`, in `t²`, has the same inverse.
  have h := congrArg (PowerSeries.expand 2 two_ne_zero)
    (mk_aeval_hsymm_mul_prod_one_sub_C_mul_X (R := R)
      fun p : {p : σ × σ // rel p.1 p.2} => f p.val.1 * f p.val.2)
  have hprod : ∏ p : {p : σ × σ // rel p.1 p.2},
      (1 - PowerSeries.C (f p.val.1 * f p.val.2) * PowerSeries.X ^ 2) =
        ∏ p : σ × σ with rel p.1 p.2,
          (1 - PowerSeries.C (f p.1 * f p.2) * PowerSeries.X ^ 2) := by
    rw [← Finset.prod_subtype_eq_prod_filter, Finset.subtype_univ]
  simp only [map_mul (PowerSeries.expand 2 two_ne_zero), map_prod, map_sub, map_one,
    PowerSeries.expand_C, PowerSeries.expand_X] at h
  rw [hprod, mul_comm] at h
  rw [left_inv_eq_right_inv hF h, PowerSeries.coeff_expand]
  simp only [PowerSeries.coeff_mk]

/-- **`hₙ` of the products `fᵢ gⱼ`, grouped by the first index**: substituting `fᵢ gⱼ` for the
variable indexed by `(i, j)` in `hₙ` on the alphabet `σ × τ` gives `∑_l ∏ᵢ fᵢ^{lᵢ} h_{lᵢ}(g)`,
the sum running over the exponent vectors `l` on `σ` of total degree `n`.  In generating-function
form, the product of the geometric series `(1 - fᵢ gⱼ t)⁻¹` over all pairs is computed one `i` at a
time, the factors with a fixed `i` multiplying to `∑ₘ fᵢᵐ hₘ(g) tᵐ`. -/
theorem aeval_hsymm_prod_eq_sum_finsuppAntidiag {σ τ R S : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [CommSemiring R] [CommSemiring S] [Algebra R S] (f : σ → S)
    (g : τ → S) (n : ℕ) :
    MvPolynomial.aeval (fun p : σ × τ => f p.1 * g p.2) (MvPolynomial.hsymm (σ × τ) R n) =
      ∑ l ∈ Finset.finsuppAntidiag Finset.univ n,
        ∏ i, f i ^ l i * MvPolynomial.aeval g (MvPolynomial.hsymm τ R (l i)) := by
  have hscale (i : σ) (m : ℕ) : f i ^ m * MvPolynomial.aeval g (MvPolynomial.hsymm τ R m) =
      MvPolynomial.aeval (fun j => f i * g j) (MvPolynomial.hsymm τ R m) := by
    simpa only [MvPolynomial.aeval_def] using
      ((MvPolynomial.isHomogeneous_hsymm m).eval₂_const_mul (algebraMap R S) g (f i)).symm
  have h : PowerSeries.mk (fun m => MvPolynomial.aeval (fun p : σ × τ => f p.1 * g p.2)
      (MvPolynomial.hsymm (σ × τ) R m)) =
      ∏ i, PowerSeries.mk fun m => f i ^ m * MvPolynomial.aeval g (MvPolynomial.hsymm τ R m) := by
    simp only [hscale, mk_aeval_hsymm_eq_prod_mk_pow, Fintype.prod_prod_type]
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_prod] using
    congrArg (PowerSeries.coeff n) h

/-- **A product of complete homogeneous symmetric polynomials is symmetric and homogeneous**: for
a partition `ν` of `n`, `h_ν = ∏ᵢ h_{νᵢ}` lies in `TauCeti.symmetricHomogeneousSubmodule σ R n`,
each factor `h_{νᵢ}` being symmetric and homogeneous of degree `νᵢ`. -/
theorem hsymmPart_mem_symmetricHomogeneousSubmodule {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] {n : ℕ} (ν : n.Partition) :
    MvPolynomial.hsymmPart σ R ν ∈ symmetricHomogeneousSubmodule σ R n := by
  rw [MvPolynomial.hsymmPart]
  simpa only [Multiset.map_id, ν.parts_sum] using
    ν.parts.prod_map_mem_symmetricHomogeneousSubmodule id (MvPolynomial.hsymm σ R)
      fun k _ => mem_symmetricHomogeneousSubmodule.mpr
        ⟨MvPolynomial.hsymm_isSymmetric σ R k, MvPolynomial.isHomogeneous_hsymm k⟩

/-- **A product of complete homogeneous symmetric polynomials is a symmetric polynomial.** -/
theorem hsymmPart_isSymmetric {σ : Type*} (R : Type*) [Fintype σ] [DecidableEq σ] [CommSemiring R]
    {n : ℕ} (μ : n.Partition) : (MvPolynomial.hsymmPart σ R μ).IsSymmetric :=
  (mem_symmetricHomogeneousSubmodule.mp (hsymmPart_mem_symmetricHomogeneousSubmodule μ)).1

section hsymmInt

variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommSemiring R]

/-- The **complete homogeneous symmetric polynomial of integer degree** `m`: `h_m` for `m ≥ 0`
and `0` for `m < 0`.  This is the indexing determinantal formulas such as Jacobi--Trudi use. -/
noncomputable def hsymmInt (m : ℤ) : MvPolynomial σ R :=
  if 0 ≤ m then MvPolynomial.hsymm σ R m.toNat else 0

variable {σ R}

/-- In a nonnegative degree, `TauCeti.hsymmInt` is `MvPolynomial.hsymm`. -/
@[simp]
theorem hsymmInt_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    hsymmInt σ R m = MvPolynomial.hsymm σ R m.toNat := by
  simp [hsymmInt, hm]

/-- In a negative degree, `TauCeti.hsymmInt` vanishes. -/
@[simp]
theorem hsymmInt_of_neg {m : ℤ} (hm : m < 0) : hsymmInt σ R m = 0 := by
  simp [hsymmInt, not_le.mpr hm]

/-- In a natural-number degree, `TauCeti.hsymmInt` is `MvPolynomial.hsymm`. -/
theorem hsymmInt_natCast (n : ℕ) : hsymmInt σ R n = MvPolynomial.hsymm σ R n := by
  simp [hsymmInt]

/-- `h_0 = 1`. -/
theorem hsymmInt_zero : hsymmInt σ R 0 = 1 := by
  simp

/-- Changing the coefficients along a ring homomorphism preserves `TauCeti.hsymmInt`. -/
@[simp]
theorem map_hsymmInt {S : Type*} [CommSemiring S] (m : ℤ) (f : R →+* S) :
    MvPolynomial.map f (hsymmInt σ R m) = hsymmInt σ S m := by
  unfold hsymmInt
  split_ifs <;> simp [MvPolynomial.map_hsymm]

/-- Renaming the variables along a bijection preserves `TauCeti.hsymmInt`. -/
@[simp]
theorem rename_hsymmInt {τ : Type*} [Fintype τ] [DecidableEq τ] (m : ℤ) (e : σ ≃ τ) :
    MvPolynomial.rename e (hsymmInt σ R m) = hsymmInt τ R m := by
  unfold hsymmInt
  split_ifs <;> simp [MvPolynomial.rename_hsymm]

/-- `TauCeti.hsymmInt` is symmetric in every degree. -/
theorem hsymmInt_isSymmetric (m : ℤ) : (hsymmInt σ R m).IsSymmetric := by
  unfold hsymmInt
  split_ifs
  · exact MvPolynomial.hsymm_isSymmetric σ R _
  · exact MvPolynomial.IsSymmetric.zero

end hsymmInt

section symmetricHsymm

variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommSemiring R]

/-- The complete homogeneous symmetric polynomial `MvPolynomial.hsymm σ R k`, as an element of
`MvPolynomial.symmetricSubalgebra`. -/
noncomputable def symmetricHsymm (k : ℕ) : MvPolynomial.symmetricSubalgebra σ R :=
  ⟨MvPolynomial.hsymm σ R k, MvPolynomial.hsymm_isSymmetric σ R k⟩

variable {σ R}

@[simp, norm_cast]
theorem coe_symmetricHsymm (k : ℕ) :
    (symmetricHsymm σ R k : MvPolynomial σ R) = MvPolynomial.hsymm σ R k :=
  (rfl)

/-- `h_0 = 1` in the symmetric subalgebra. -/
@[simp]
theorem symmetricHsymm_zero : symmetricHsymm σ R 0 = 1 :=
  Subtype.ext (by simp)

/-- Renaming the variables along a bijection sends `h_k` to `h_k`. -/
@[simp]
theorem renameSymmetricSubalgebra_symmetricHsymm {τ : Type*} [Fintype τ] [DecidableEq τ]
    (e : σ ≃ τ) (k : ℕ) :
    MvPolynomial.renameSymmetricSubalgebra e (symmetricHsymm σ R k) = symmetricHsymm τ R k :=
  Subtype.ext (by simp [MvPolynomial.rename_hsymm])

end symmetricHsymm

end TauCeti
