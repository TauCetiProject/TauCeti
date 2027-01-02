/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import TauCeti.Algebra.MvPolynomial.Equiv
public import TauCeti.Data.Nat.Choose.Monotone
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.LinearCombination

/-!
# Harmonic polynomials and the Fischer decomposition

For finitely many variables `X₁, …, Xₙ`, the Laplacian of a polynomial is `Δ p = ∑ᵢ ∂²p/∂Xᵢ²`
and `r² = ∑ᵢ Xᵢ²` is the polynomial giving the squared Euclidean norm. A polynomial is harmonic
when its Laplacian vanishes. This file develops the finite algebra of harmonic homogeneous
polynomials that underlies spherical harmonics: over `ℝ`, a harmonic homogeneous polynomial of
degree `d` in `n` variables restricts to an eigenfunction of the Laplacian of the unit sphere
`S^(n-1)`, with eigenvalue `d(d + n - 2)`. That restriction is not treated here.

Writing `P_d` for the homogeneous polynomials of degree `d` and `H_d ⊆ P_d` for the harmonic
ones, the Laplacian maps `P_d` to `P_(d-2)`, and for `q ∈ P_e` the product rule and Euler's
identity give

`Δ (r² q) = r² Δ q + (2n + 4e) q`,

and hence, for `h ∈ H_l`, `Δ (r^(2(k+1)) h) = 2(k+1)(2l + n + 2k) r^(2k) h`.
With at least one variable and coefficients in which multiplication by a positive integer is
injective, the operator `q ↦ Δ (r² q)` has trivial kernel (`Δ (r² q) = 0 → q = 0`), so a harmonic
polynomial divisible by `r²` is zero. Over a field of characteristic zero it is injective, hence
bijective on `P_e`, which yields the
**Fischer decomposition**

`P_(e+2) = H_(e+2) ⊕ r² P_e`,

and the dimension formula `dim H_(e+2) = dim P_(e+2) - dim P_e`. Since every polynomial of degree
at most one is harmonic, `H_d = P_d` for `d ≤ 1`. Iterating the decomposition writes every
homogeneous polynomial as a sum of harmonic ones multiplied by powers of `r²`.

The Laplacian is defined as a linear map on polynomials rather than through the analytic
notation class `Laplacian`, so that this file stays purely algebraic.

## Main definitions

* `MvPolynomial.laplacian`: the Laplacian `∑ᵢ ∂²/∂Xᵢ²` on polynomials in finitely many variables.
* `MvPolynomial.normSq`: the polynomial `r² = ∑ᵢ Xᵢ²`.
* `MvPolynomial.harmonicSubmodule σ R d`: the harmonic homogeneous polynomials of degree `d`.
* `MvPolynomial.mapHarmonicSubmodule`: the induced additive map on `harmonicSubmodule` from
  applying an additive monoid homomorphism coefficientwise.
* `MvPolynomial.fischerEquiv σ K d`: the linear equivalence
  `(Π k : Fin (d / 2 + 1), H_(d - 2k)) ≃ₗ[K] P_d` given by the iterated Fischer decomposition.

## Main results

* `MvPolynomial.laplacian_mul`: the product rule `Δ (p q) = Δ p q + 2 ∑ᵢ ∂ᵢp ∂ᵢq + p Δ q`.
* `MvPolynomial.laplacian_rename`: renaming the variables injectively commutes with `Δ`.
* `MvPolynomial.pderiv_pderiv_X_pow`: `∂ᵢ² (Xᵢʲ) = j (j - 1) Xᵢ^(j-2)`.
* `MvPolynomial.laplacian_X_pow_mul`: `Δ (Xᵢʲ h) = j (j - 1) Xᵢ^(j-2) h` for `h` harmonic and
  independent of `Xᵢ`.
* `MvPolynomial.laplacian_addMonoidAlgebra_map`,
  `MvPolynomial.addMonoidAlgebra_map_mem_harmonicSubmodule`, `MvPolynomial.map_laplacian`,
  `MvPolynomial.map_normSq`, and `MvPolynomial.map_mem_harmonicSubmodule`: additive monoid
  homomorphisms commute with `Δ` and preserve `H_d`, and ring homomorphisms also preserve `r²`.
* `MvPolynomial.finSuccEquiv'_normSq`: singling out the variable `Xₚ`, `r²` is `Xₚ²` plus the
  squared norm in the other variables.
* `MvPolynomial.IsHomogeneous.laplacian`: the Laplacian lowers the degree by two.
* `MvPolynomial.laplacian_normSq_mul`: `Δ (r² q) = r² Δ q + (2n + 4e) q` for `q ∈ P_e`.
* `MvPolynomial.IsHomogeneous.laplacian_normSq_pow_mul`:
  `Δ (r^(2a) q) = r^(2a) Δ q + 2a(2e + n + 2(a - 1)) r^(2(a-1)) q` for `q ∈ P_e`, and
  `MvPolynomial.laplacian_normSq_pow_mul`: `Δ (r^(2(k+1)) h) = 2(k+1)(2l + n + 2k) r^(2k) h`
  for `h ∈ H_l`.
* `MvPolynomial.IsHomogeneous.laplacian_normSq_pow_mul_X_pow_mul`: the Laplacian of
  `r^(2a) Xᵢʲ h` for `h ∈ H_k` independent of `Xᵢ`.
* `MvPolynomial.eq_zero_of_normSq_mul_eq_zero`,
  `MvPolynomial.eq_zero_of_laplacian_normSq_mul_eq_zero`, and
  `MvPolynomial.exists_laplacian_normSq_mul_eq`: with at least one variable, `r² q = 0 → q = 0`
  over any commutative semiring, `Δ (r² q) = 0 → q = 0` under `HasUniqueDiv R`, and
  `q ↦ Δ (r² q)` is bijective on `P_e` over a field of characteristic zero.
* `MvPolynomial.laplacian_surjective`: with at least one variable over a field of characteristic
  zero, every polynomial is a Laplacian.
* `MvPolynomial.harmonicSubmodule_sup_map_mulLeft_normSq` and
  `MvPolynomial.disjoint_ker_laplacian_range_mulLeft_normSq`: the Fischer decomposition
  `P_(e+2) = H_(e+2) ⊕ r² P_e`.
* `MvPolynomial.sum_normSq_pow_mul_eq_zero_iff`, `MvPolynomial.eq_of_sum_normSq_pow_mul_eq`:
  linear independence and uniqueness of expansions `∑_{k ≤ n} r^(2k) h_k` with harmonic `h_k`.
* `MvPolynomial.homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow`,
  `MvPolynomial.existsUnique_sum_normSq_pow_mul_eq`: existence and uniqueness of the iterated
  Fischer decomposition `p = ∑_{k ≤ d/2} r^(2k) h_k` with `h_k ∈ H_(d-2k)`.
* `MvPolynomial.finrank_harmonicSubmodule_add_finrank`,
  `MvPolynomial.finrank_harmonicSubmodule_add_two`,
  `MvPolynomial.finrank_harmonicSubmodule_of_le_one`,
  `MvPolynomial.finrank_harmonicSubmodule`,
  `MvPolynomial.finrank_harmonicSubmodule_succ_eq_multichoose_add`, and
  `MvPolynomial.finrank_harmonicSubmodule_eq_choose_sub`: the dimension of `H_d`, in terms of
  multichoose numbers and binomial coefficients `C(m + d, d) - C(m + d - 2, d - 2)`.
* `MvPolynomial.finrank_harmonicSubmodule_mul`: the factorial formula for the dimension of
  `H_d` in at least three variables, after clearing denominators;
  `MvPolynomial.finrank_harmonicSubmodule_mul_of_ne_zero`: the same formula in at least two
  variables, for `d ≠ 0`.
* `MvPolynomial.finrank_harmonicSubmodule_succ`: the branching of dimensions
  `dim H_l(m + 1) = ∑_{k ≤ l} dim H_k(m)` for `m ≥ 1` variables.
* `MvPolynomial.X_add_C_mul_X_pow_mem_harmonicSubmodule`: if `a ^ 2 = -1`, then
  `(X₀ + a X₁)^l` is harmonic.
* `MvPolynomial.harmonicSubmodule_fin_two_eq_span`: over a field of characteristic zero with
  `a ^ 2 = -1`, `H_l` in two variables is spanned by `(X₀ + a X₁)^l` and `(X₀ - a X₁)^l`.
* `MvPolynomial.finrank_harmonicSubmodule_of_card_eq_two`,
  `MvPolynomial.finrank_harmonicSubmodule_pos` and
  `MvPolynomial.strictMono_finrank_harmonicSubmodule`: `dim H_d = 2` in two variables for
  `d ≠ 0`, `dim H_d > 0` in at least two variables, and `dim H_d` is strictly increasing in `d`
  in at least three variables.

## References

* S. Axler, P. Bourdon and W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137
  (2001), Chapter 5 (harmonic polynomials and the decomposition of homogeneous polynomials).
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press (1971), Chapter IV, Section 2 (spherical harmonics).
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer (1993), §9.3.1 (1)–(5), pp. 44–46 (the branching of dimensions).

`MvPolynomial.pderiv_rename_eq_zero_of_notMem_range`, `MvPolynomial.laplacian_rename`,
`MvPolynomial.laplacian_X_pow_mul`, `MvPolynomial.IsHomogeneous.laplacian_normSq_pow_mul`,
`MvPolynomial.IsHomogeneous.laplacian_normSq_pow_mul_X_pow_mul` and
`MvPolynomial.finrank_harmonicSubmodule_succ` are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), file `SFVK/Spheres/Branching.lean`.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

section Laplacian

variable [Fintype σ]

/-- The **Laplacian** `Δ p = ∑ᵢ ∂²p/∂Xᵢ²` of a polynomial in finitely many variables. -/
noncomputable def laplacian : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ∑ i, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

theorem laplacian_apply (p : MvPolynomial σ R) :
    laplacian p = ∑ i, pderiv i (pderiv i p) := by
  simp [laplacian]

@[simp]
theorem laplacian_C (a : R) : laplacian (C a : MvPolynomial σ R) = 0 := by
  simp [laplacian_apply]

/-- The **product rule** for the Laplacian: `Δ (p q) = Δ p q + 2 ∑ᵢ ∂ᵢp ∂ᵢq + p Δ q`. -/
theorem laplacian_mul (p q : MvPolynomial σ R) :
    laplacian (p * q) =
      laplacian p * q + 2 * ∑ i, pderiv i p * pderiv i q + p * laplacian q := by
  simp only [laplacian_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [pderiv_mul, map_add]
  ring

/-- The Laplacian lowers the degree of a homogeneous polynomial by two. -/
protected theorem IsHomogeneous.laplacian {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) : (laplacian p).IsHomogeneous (n - 2) := by
  rw [laplacian_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ ↦ by simpa [Nat.sub_sub] using hp.pderiv.pderiv

/-- A homogeneous polynomial of degree at most one is harmonic. -/
theorem IsHomogeneous.laplacian_eq_zero_of_le_one {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (hn : n ≤ 1) : laplacian p = 0 := by
  rw [laplacian_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h : (pderiv i p).IsHomogeneous 0 := by simpa [Nat.sub_eq_zero_of_le hn] using hp.pderiv
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h, pderiv_C]

@[simp]
theorem laplacian_X (j : σ) : laplacian (X j : MvPolynomial σ R) = 0 :=
  (isHomogeneous_X R j).laplacian_eq_zero_of_le_one le_rfl

/-- Mapping coefficients along an additive monoid homomorphism commutes with the polynomial
Laplacian. -/
theorem laplacian_addMonoidAlgebra_map {S : Type*} [CommSemiring S] (f : R →+ S)
    (p : MvPolynomial σ R) :
    laplacian (AddMonoidAlgebra.map f p : MvPolynomial σ S) =
      AddMonoidAlgebra.map f (laplacian p) := by
  have hpderiv (i : σ) (q : MvPolynomial σ R) :
      pderiv i (AddMonoidAlgebra.map f q : MvPolynomial σ S) =
        AddMonoidAlgebra.map f (pderiv i q) := by
    classical
    ext n
    simp only [coeff_pderiv, AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply,
      ← Nat.cast_add_one, ← nsmul_eq_mul', map_nsmul]
  simp only [laplacian_apply, AddMonoidAlgebra.map_sum, hpderiv]

/-- Mapping coefficients along a ring homomorphism commutes with the polynomial Laplacian. -/
theorem map_laplacian {S : Type*} [CommSemiring S] (f : R →+* S) (p : MvPolynomial σ R) :
    map f (laplacian p) = laplacian (map f p) := by
  rw [map, AddMonoidAlgebra.coe_mapRingHom, laplacian_addMonoidAlgebra_map]

omit [Fintype σ] in
/-- A renamed polynomial does not depend on the variables outside the range of the renaming. -/
theorem pderiv_rename_eq_zero_of_notMem_range {τ : Type*} {f : σ → τ} {t : τ}
    (ht : t ∉ Set.range f) (p : MvPolynomial σ R) : pderiv t (rename f p) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hmem ↦ ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename f p hmem)
  exact ht ⟨i, rfl⟩

/-- Renaming the variables along an injective map commutes with the Laplacian: the variables
outside the range do not occur in `rename f p`. -/
theorem laplacian_rename {τ : Type*} [Fintype τ] {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) : laplacian (rename f p) = rename f (laplacian p) := by
  rw [laplacian_apply, laplacian_apply, map_sum]
  refine (Fintype.sum_of_injective f hf _ _ (fun t ht ↦ ?_) fun i ↦ ?_).symm
  · rw [pderiv_rename_eq_zero_of_notMem_range ht, map_zero]
  · rw [pderiv_rename hf, pderiv_rename hf]

omit [Fintype σ] in
/-- The second partial derivative of a power of the same variable:
`∂ᵢ² (Xᵢʲ) = j (j - 1) Xᵢ^(j-2)`. -/
theorem pderiv_pderiv_X_pow (i : σ) (j : ℕ) :
    pderiv i (pderiv i (X i ^ j : MvPolynomial σ R)) = (j * (j - 1)) • X i ^ (j - 2) := by
  rcases j with _ | _ | j
  · simp
  · simp
  · simp only [pderiv_pow, pderiv_X_self, mul_one, pderiv_mul, Derivation.map_natCast, zero_mul,
      zero_add, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel, Nat.reduceSubDiff, Nat.cast_mul, mul_assoc]

/-- The Laplacian of `Xᵢʲ h` for a harmonic `h` that does not depend on `Xᵢ`:
`Δ (Xᵢʲ h) = j (j - 1) Xᵢ^(j-2) h`. -/
theorem laplacian_X_pow_mul (i : σ) {h : MvPolynomial σ R} (hh : laplacian h = 0)
    (hi : pderiv i h = 0) (j : ℕ) :
    laplacian (X i ^ j * h) = (j * (j - 1)) • (X i ^ (j - 2) * h) := by
  classical
  -- only the variable `Xᵢ` occurs in `Xᵢʲ`
  have hne {x : σ} (hx : x ≠ i) : pderiv x (X i ^ j : MvPolynomial σ R) = 0 := by
    rw [pderiv_pow, pderiv_X_of_ne (Ne.symm hx), mul_zero]
  have cross : ∑ x, pderiv x (X i ^ j) * pderiv x h = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      by_cases hx : x = i
      · rw [hx, hi, mul_zero]
      · rw [hne hx, zero_mul]
  rw [laplacian_mul, hh, cross, laplacian_apply,
    Finset.sum_eq_single i (fun x _ hx ↦ by rw [hne hx, map_zero]) (by simp),
    pderiv_pderiv_X_pow, mul_zero, mul_zero, add_zero, add_zero, smul_mul_assoc]

end Laplacian

section NormSq

variable (σ R)

/-- The polynomial `r² = ∑ᵢ Xᵢ²` giving the squared Euclidean norm. -/
noncomputable def normSq [Fintype σ] : MvPolynomial σ R :=
  ∑ i, X i ^ 2

variable [Fintype σ]

theorem normSq_def : normSq σ R = ∑ i, X i ^ 2 := by
  rw [normSq]

@[simp]
theorem eval_normSq (x : σ → R) : eval x (normSq σ R) = ∑ i, x i ^ 2 := by
  simp [normSq_def]

variable {σ R} in
@[simp]
theorem map_normSq {S : Type*} [CommSemiring S] (f : R →+* S) :
    map f (normSq σ R) = normSq σ S := by
  simp [normSq_def]

theorem isHomogeneous_normSq : (normSq σ R).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X R i).pow 2

variable {R} in
/-- Singling out the variable `Xₚ` of `n + 1` variables, the squared norm is `Xₚ² + r²`, where `r²`
is the squared norm in the remaining `n` variables. -/
theorem finSuccEquiv'_normSq {n : ℕ} (p : Fin (n + 1)) :
    finSuccEquiv' R p (normSq (Fin (n + 1)) R) =
      Polynomial.X ^ 2 + Polynomial.C (normSq (Fin n) R) := by
  simp [normSq_def, Fin.sum_univ_succAbove _ p]

/-- With no variables, `r² = 0`. -/
@[simp]
theorem normSq_eq_zero_of_isEmpty [IsEmpty σ] : normSq σ R = 0 := by
  simp [normSq_def]

/-- `normSq` is a nonzero polynomial as soon as there is a variable. -/
theorem normSq_ne_zero [Nontrivial R] [Nonempty σ] : normSq σ R ≠ 0 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty σ›
  intro h
  have := congrArg (eval (Pi.single i 1)) h
  simp only [normSq, map_sum, map_pow, eval_X, map_zero] at this
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)] at this
  simp at this

variable {σ}

@[simp]
theorem pderiv_normSq (i : σ) : pderiv i (normSq σ R) = 2 * X i := by
  classical
  simp [normSq, pderiv_X, Pi.single_apply]

@[simp]
theorem laplacian_normSq : laplacian (normSq σ R) = 2 * (Fintype.card σ : MvPolynomial σ R) := by
  have h2 (i : σ) : pderiv i (2 : MvPolynomial σ R) = 0 := by
    simpa using (pderiv i).map_natCast 2
  simp [laplacian_apply, h2, mul_comm]

variable {R}

/-- **The Laplacian of `r² q`**: for `q` homogeneous of degree `e` in `n` variables,
`Δ (r² q) = r² Δ q + (2n + 4e) q`. -/
theorem laplacian_normSq_mul {q : MvPolynomial σ R} {e : ℕ} (hq : q.IsHomogeneous e) :
    laplacian (normSq σ R * q) =
      normSq σ R * laplacian q + (2 * Fintype.card σ + 4 * e) • q := by
  have euler := hq.sum_X_mul_pderiv
  rw [laplacian_mul, laplacian_normSq]
  simp only [pderiv_normSq, mul_assoc, ← Finset.mul_sum, euler]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- **The Laplacian of `r^(2a) q`**: for `q` homogeneous of degree `e` in `n` variables,
`Δ (r^(2a) q) = r^(2a) Δ q + 2a(2e + n + 2(a - 1)) r^(2(a-1)) q`. For `a = 0` the second term
vanishes. -/
theorem IsHomogeneous.laplacian_normSq_pow_mul {q : MvPolynomial σ R} {e : ℕ}
    (hq : q.IsHomogeneous e) (a : ℕ) :
    laplacian (normSq σ R ^ a * q) = normSq σ R ^ a * laplacian q +
      (2 * a * (2 * e + Fintype.card σ + 2 * (a - 1))) • (normSq σ R ^ (a - 1) * q) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hdeg : (normSq σ R ^ a * q).IsHomogeneous (2 * a + e) :=
      ((isHomogeneous_normSq σ R).pow a).mul hq
    rw [pow_succ', mul_assoc, laplacian_normSq_mul hdeg, ih]
    rcases a with _ | a
    · simp only [nsmul_eq_mul]
      push_cast
      ring
    · simp only [nsmul_eq_mul, Nat.add_sub_cancel, pow_succ' (normSq σ R) a]
      push_cast
      ring

/-- **The Laplacian of `r^(2a) Xᵢʲ h`**: for `h` harmonic and homogeneous of degree `k` in `n`
variables and independent of `Xᵢ`,
`Δ (r^(2a) Xᵢʲ h) = 2a(2(j + k) + n + 2(a - 1)) r^(2(a-1)) Xᵢʲ h + j(j - 1) r^(2a) Xᵢ^(j-2) h`.
-/
theorem IsHomogeneous.laplacian_normSq_pow_mul_X_pow_mul {h : MvPolynomial σ R} {k : ℕ}
    (hh : h.IsHomogeneous k) (hΔ : laplacian h = 0) {i : σ} (hi : pderiv i h = 0) (a j : ℕ) :
    laplacian (normSq σ R ^ a * X i ^ j * h) =
      (2 * a * (2 * (j + k) + Fintype.card σ + 2 * (a - 1))) •
          (normSq σ R ^ (a - 1) * X i ^ j * h) +
        (j * (j - 1)) • (normSq σ R ^ a * X i ^ (j - 2) * h) := by
  have hdeg : (X i ^ j * h).IsHomogeneous (j + k) := by
    simpa using ((isHomogeneous_X R i).pow j).mul hh
  rw [mul_assoc, hdeg.laplacian_normSq_pow_mul, laplacian_X_pow_mul i hΔ hi, mul_smul_comm,
    add_comm]
  simp only [mul_assoc]

/-- **The Laplacian of `r^(2(k+1)) h`**: for `h` harmonic and homogeneous of degree `l` in `n`
variables, `Δ (r^(2(k+1)) h) = 2(k+1)(2l + n + 2k) r^(2k) h`. -/
theorem laplacian_normSq_pow_mul {h : MvPolynomial σ R} {l : ℕ} (hh : h.IsHomogeneous l)
    (hΔ : laplacian h = 0) (k : ℕ) :
    laplacian (normSq σ R ^ (k + 1) * h) =
      (2 * (k + 1) * (2 * l + Fintype.card σ + 2 * k)) • (normSq σ R ^ k * h) := by
  rw [hh.laplacian_normSq_pow_mul, hΔ, mul_zero, zero_add, Nat.add_sub_cancel]

/-- With at least one variable, `r² = ∑ᵢ Xᵢ²` is a non-zero-divisor over any commutative semiring:
if `r² q = 0`, then `q = 0`. -/
theorem eq_zero_of_normSq_mul_eq_zero [Nonempty σ] {q : MvPolynomial σ R}
    (h : normSq σ R * q = 0) : q = 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  let e := (renameEquiv R (Equiv.optionSubtypeNe i₀).symm).trans
    (optionEquivLeft R {j // j ≠ i₀})
  have he : e (normSq σ R) =
      Polynomial.X ^ 2 + Polynomial.C (normSq {j // j ≠ i₀} R) := by
    rw [normSq_def, map_sum, ← (Equiv.optionSubtypeNe i₀).sum_comp, Fintype.sum_option]
    simp only [e, AlgEquiv.trans_apply, map_pow, renameEquiv_apply, rename_X,
      Equiv.symm_apply_apply, optionEquivLeft_X_none, optionEquivLeft_X_some, normSq_def, map_sum]
  have hmonic : (e (normSq σ R)).Monic := by
    rw [he]
    exact Polynomial.monic_X_pow_add_C _ two_ne_zero
  have hmul : e (normSq σ R) * e q = 0 := by
    rw [← map_mul, h, map_zero]
  exact e.injective ((hmonic.mul_right_eq_zero_iff.1 hmul).trans (map_zero e).symm)

end NormSq

section Harmonic

variable (σ R) [Fintype σ]

/-- The **harmonic homogeneous polynomials** of degree `d`: the homogeneous polynomials of degree
`d` whose Laplacian vanishes. -/
noncomputable def harmonicSubmodule (d : ℕ) : Submodule R (MvPolynomial σ R) :=
  homogeneousSubmodule σ R d ⊓ LinearMap.ker laplacian

variable {σ R}

@[simp]
theorem mem_harmonicSubmodule_iff {d : ℕ} {p : MvPolynomial σ R} :
    p ∈ harmonicSubmodule σ R d ↔ p.IsHomogeneous d ∧ laplacian p = 0 :=
  Iff.rfl

theorem harmonicSubmodule_le_homogeneousSubmodule (d : ℕ) :
    harmonicSubmodule σ R d ≤ homogeneousSubmodule σ R d :=
  inf_le_left

/-- Mapping coefficients along an additive monoid homomorphism preserves harmonic homogeneous
polynomials. -/
theorem addMonoidAlgebra_map_mem_harmonicSubmodule {S : Type*} [CommSemiring S] (f : R →+ S)
    {d : ℕ} {p : MvPolynomial σ R} (hp : p ∈ harmonicSubmodule σ R d) :
    (AddMonoidAlgebra.map f p : MvPolynomial σ S) ∈ harmonicSubmodule σ S d := by
  rw [mem_harmonicSubmodule_iff] at hp ⊢
  exact ⟨hp.1.addMonoidAlgebra_map f, by
    rw [laplacian_addMonoidAlgebra_map, hp.2, AddMonoidAlgebra.map_zero]⟩

/-- Mapping coefficients along a ring homomorphism preserves harmonic homogeneous polynomials. -/
theorem map_mem_harmonicSubmodule {S : Type*} [CommSemiring S] (f : R →+* S) {d : ℕ}
    {p : MvPolynomial σ R} (hp : p ∈ harmonicSubmodule σ R d) :
    map f p ∈ harmonicSubmodule σ S d := by
  rw [map, AddMonoidAlgebra.coe_mapRingHom]
  exact addMonoidAlgebra_map_mem_harmonicSubmodule f.toAddMonoidHom hp

/-- Apply an additive monoid homomorphism coefficientwise to a harmonic homogeneous polynomial. -/
noncomputable def mapHarmonicSubmodule {S : Type*} [CommSemiring S] (f : R →+ S) (d : ℕ) :
    harmonicSubmodule σ R d →+ harmonicSubmodule σ S d where
  toFun p := ⟨AddMonoidAlgebra.map f p.val, addMonoidAlgebra_map_mem_harmonicSubmodule f p.property⟩
  map_zero' := Subtype.ext (AddMonoidAlgebra.map_zero f)
  map_add' p q := Subtype.ext (AddMonoidAlgebra.map_add f p.val q.val)

/-- Coercing `mapHarmonicSubmodule f d p` to a polynomial applies `AddMonoidAlgebra.map f`. -/
@[simp]
theorem coe_mapHarmonicSubmodule_apply {S : Type*} [CommSemiring S] (f : R →+ S) {d : ℕ}
    (p : harmonicSubmodule σ R d) :
    (mapHarmonicSubmodule f d p : MvPolynomial σ S) = AddMonoidAlgebra.map f p.val := by
  rfl

/-- With no variables, every harmonic polynomial of positive degree is zero. -/
@[simp]
theorem harmonicSubmodule_succ_eq_bot_of_isEmpty [IsEmpty σ] (n : ℕ) :
    harmonicSubmodule σ R (n + 1) = ⊥ := by
  simp [harmonicSubmodule]

/-- In degree at most one every homogeneous polynomial is harmonic. -/
theorem harmonicSubmodule_eq_of_le_one {d : ℕ} (hd : d ≤ 1) :
    harmonicSubmodule σ R d = homogeneousSubmodule σ R d :=
  inf_eq_left.2 fun _ hp ↦ IsHomogeneous.laplacian_eq_zero_of_le_one hp hd

/-- **The dimension of the harmonic polynomials** of degree `d ≤ 1` in `n` variables is
`n.multichoose d`, the dimension of all homogeneous polynomials of degree `d`. -/
theorem finrank_harmonicSubmodule_of_le_one [StrongRankCondition R] {d : ℕ} (hd : d ≤ 1) :
    Module.finrank R (harmonicSubmodule σ R d) = (Fintype.card σ).multichoose d := by
  rw [harmonicSubmodule_eq_of_le_one hd, TauCeti.finrank_homogeneousSubmodule_eq_multichoose]

end Harmonic

/-- For a square root `a` of `-1`, the power `(X₀ + a X₁)^l` of the isotropic linear form
`X₀ + a X₁` is a harmonic homogeneous polynomial of degree `l` in two variables. -/
theorem X_add_C_mul_X_pow_mem_harmonicSubmodule {R : Type*} [CommRing R] {a : R}
    (ha : a ^ 2 = -1) (l : ℕ) :
    (X 0 + C a * X 1 : MvPolynomial (Fin 2) R) ^ l ∈ harmonicSubmodule (Fin 2) R l := by
  have h0 (n : ℕ) : pderiv 0 ((X 0 + C a * X 1 : MvPolynomial (Fin 2) R) ^ (n + 1)) =
      C (n + 1 : R) * (X 0 + C a * X 1) ^ n := by
    simp [Derivation.leibniz_pow, pderiv_X, nsmul_eq_mul, mul_comm]
  have h1 (n : ℕ) : pderiv 1 ((X 0 + C a * X 1 : MvPolynomial (Fin 2) R) ^ (n + 1)) =
      C ((n + 1 : R) * a) * (X 0 + C a * X 1) ^ n := by
    simp [Derivation.leibniz_pow, pderiv_X, nsmul_eq_mul, mul_comm, mul_assoc]
  refine mem_harmonicSubmodule_iff.2 ⟨?_, ?_⟩
  · simpa using ((isHomogeneous_X R (0 : Fin 2)).add (isHomogeneous_C_mul_X a (1 : Fin 2))).pow l
  rw [laplacian_apply, Fin.sum_univ_two]
  rcases l with _ | _ | k
  · simp
  · simp
  · rw [h0, h1, pderiv_C_mul, pderiv_C_mul, h0, h1]
    have ha' : (C (1 + a ^ 2) : MvPolynomial (Fin 2) R) = 0 := by rw [ha, add_neg_cancel, map_zero]
    simp only [map_add, map_mul, map_pow, map_one, map_natCast, Nat.cast_add, Nat.cast_one]
      at ha' ⊢
    linear_combination ((k + 1 + 1) * (k + 1) * (X 0 + C a * X 1 : MvPolynomial (Fin 2) R) ^ k) *
      ha'

section Injective

variable [Fintype σ] [HasUniqueDiv R]

/-- If `Δ (r² q) + m q = 0` for `q` homogeneous and `m` a natural number, then `q = 0`: the
operator `q ↦ Δ (r² q)` has no eigenvalue `-m`. -/
private theorem eq_zero_of_laplacian_normSq_mul_add_nsmul_eq_zero [Nonempty σ] {e : ℕ} :
    ∀ {q : MvPolynomial σ R} {m : ℕ}, q.IsHomogeneous e →
      laplacian (normSq σ R * q) + m • q = 0 → q = 0 := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro q m hq h
  rw [laplacian_normSq_mul hq, add_assoc, ← add_smul] at h
  set N := 2 * Fintype.card σ + 4 * e + m
  have hN : N ≠ 0 := by
    have : 0 < Fintype.card σ := Fintype.card_pos
    omega
  -- Once `Δ q = 0`, the equation reads `N q = 0`.
  suffices hΔ : laplacian q = 0 by
    rw [hΔ, mul_zero, zero_add] at h
    exact (smul_eq_zero.1 h).resolve_left hN
  rcases lt_or_ge e 2 with he | he
  · exact hq.laplacian_eq_zero_of_le_one (by omega)
  -- Applying `Δ` gives `Δ (r² Δ q) + N Δ q = 0`, an equation of the same shape in degree `e - 2`.
  exact @ih (e - 2) (by omega) _ N hq.laplacian <| by
    simpa only [map_add, map_nsmul, map_zero] using congrArg laplacian h

/-- **Trivial kernel of `q ↦ Δ (r² q)`**: with at least one variable and coefficients in which
multiplication by a positive integer is injective (for instance a field of characteristic zero),
if `Δ (r² q) = 0`, then `q = 0`. When `R` is a ring this gives injectivity. -/
theorem eq_zero_of_laplacian_normSq_mul_eq_zero [Nonempty σ] {q : MvPolynomial σ R}
    (h : laplacian (normSq σ R * q) = 0) : q = 0 := by
  -- The operator preserves the degree, so it vanishes on each homogeneous component of `q`.
  have ht (i : ℕ) : (laplacian (normSq σ R * homogeneousComponent i q)).IsHomogeneous i := by
    simpa [add_comm] using
      ((isHomogeneous_normSq σ R).mul (homogeneousComponent_isHomogeneous i q)).laplacian
  have hc (d : ℕ) : homogeneousComponent d q = 0 := by
    have hd : laplacian (normSq σ R * homogeneousComponent d q) = 0 := by
      have := congrArg (homogeneousComponent d) h
      conv_lhs at this => rw [← sum_homogeneousComponent q]
      simp only [Finset.mul_sum, map_sum] at this
      rw [Finset.sum_eq_single d (fun i _ hi ↦ by
          rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (ht i))]
          simp [Ne.symm hi]) (fun hd ↦ by
          rw [homogeneousComponent_eq_zero d q (by simpa using hd)]; simp),
        homogeneousComponent_eq_self (ht d)] at this
      simpa using this
    exact eq_zero_of_laplacian_normSq_mul_add_nsmul_eq_zero (m := 0)
      (homogeneousComponent_isHomogeneous d q) (by simpa using hd)
  rw [← sum_homogeneousComponent q]
  exact Finset.sum_eq_zero fun d _ ↦ hc d

/-- **The Fischer decomposition**, disjointness: a harmonic polynomial divisible by `r²` is
zero. -/
theorem disjoint_ker_laplacian_range_mulLeft_normSq :
    Disjoint (LinearMap.ker (laplacian : MvPolynomial σ R →ₗ[R] MvPolynomial σ R))
      (LinearMap.range (LinearMap.mulLeft R (normSq σ R))) := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · simp
  rw [Submodule.disjoint_def]
  rintro _ hΔ ⟨q, rfl⟩
  rw [LinearMap.mulLeft_apply, eq_zero_of_laplacian_normSq_mul_eq_zero hΔ, mul_zero]

/-- **Linear independence of harmonic powers of `r²`**: with at least one variable over a
commutative semiring with `HasUniqueDiv`, if harmonic polynomials `h_k` (`0 ≤ k ≤ n`) satisfy
`∑_{k ≤ n} r^(2k) h_k = 0`, then every `h_k` is zero. With no variables this fails: `r² = 0`, so
for `n ≥ 1` the component `h₁` is unconstrained. -/
theorem sum_normSq_pow_mul_eq_zero_iff [Nonempty σ]
    {n : ℕ} {h : ℕ → MvPolynomial σ R} (hh : ∀ k ≤ n, laplacian (h k) = 0) :
    ∑ k ∈ Finset.Iic n, normSq σ R ^ k * h k = 0 ↔ ∀ k ≤ n, h k = 0 := by
  refine ⟨?_, fun hz ↦ Finset.sum_eq_zero fun k hk ↦ by rw [hz k (Finset.mem_Iic.1 hk), mul_zero]⟩
  induction n generalizing h with
  | zero =>
    simp only [Finset.Iic_zero, Finset.sum_singleton, pow_zero, one_mul, Nat.le_zero, forall_eq,
      imp_self]
  | succ n ih =>
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, pow_succ', mul_assoc, ← Finset.mul_sum, Nat.range_succ_eq_Iic]
    intro hsum
    have hΔ : laplacian (normSq σ R * ∑ x ∈ Finset.Iic n, normSq σ R ^ x * h (x + 1)) = 0 := by
      have := congrArg laplacian hsum
      rwa [map_add, hh 0 (Nat.zero_le _), add_zero, map_zero] at this
    have htail_sum : ∑ x ∈ Finset.Iic n, normSq σ R ^ x * h (x + 1) = 0 :=
      eq_zero_of_laplacian_normSq_mul_eq_zero hΔ
    have hh0 : h 0 = 0 := by
      rwa [htail_sum, mul_zero, zero_add] at hsum
    have htail := ih (fun j hj ↦ hh (j + 1) (Nat.succ_le_succ hj)) htail_sum
    rintro (_ | j) hj
    · exact hh0
    · exact htail j (Nat.le_of_succ_le_succ hj)

/-- **Uniqueness of harmonic expansions in powers of `r²`**: with at least one variable over a
commutative ring with `HasUniqueDiv`, the harmonic components `h_k` (`0 ≤ k ≤ n`) in
`∑_{k ≤ n} r^(2k) h_k` are uniquely determined by the sum. -/
theorem eq_of_sum_normSq_pow_mul_eq {R : Type*} [CommRing R] [HasUniqueDiv R] [Nonempty σ]
    {n : ℕ} {h h' : ℕ → MvPolynomial σ R}
    (hh : ∀ k ≤ n, laplacian (h k) = 0)
    (hh' : ∀ k ≤ n, laplacian (h' k) = 0)
    (heq : ∑ k ∈ Finset.Iic n, normSq σ R ^ k * h k =
      ∑ k ∈ Finset.Iic n, normSq σ R ^ k * h' k) :
    ∀ k ≤ n, h k = h' k := by
  have hzero : ∑ k ∈ Finset.Iic n, normSq σ R ^ k * (h k - h' k) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, heq, sub_self]
  intro k hk
  exact sub_eq_zero.1 <|
    (sum_normSq_pow_mul_eq_zero_iff fun j hj ↦ by rw [map_sub, hh j hj, hh' j hj, sub_self]).1
      hzero k hk

end Injective

section Fischer

variable {K : Type*} [Field K] [Fintype σ]

instance (d : ℕ) : FiniteDimensional K (harmonicSubmodule σ K d) :=
  Submodule.finiteDimensional_of_le (harmonicSubmodule_le_homogeneousSubmodule d)

variable [CharZero K] [Nonempty σ]

/-- **Surjectivity of `q ↦ Δ (r² q)`**: over a field of characteristic zero and with at least one
variable, every homogeneous polynomial `p` of degree `e` is `Δ (r² q)` for a homogeneous
polynomial `q` of degree `e`. -/
theorem exists_laplacian_normSq_mul_eq {p : MvPolynomial σ K} {e : ℕ} (hp : p.IsHomogeneous e) :
    ∃ q : MvPolynomial σ K, q.IsHomogeneous e ∧ laplacian (normSq σ K * q) = p := by
  -- The operator `q ↦ Δ (r² q)` on the finite-dimensional space of homogeneous polynomials of
  -- degree `e` is injective, hence surjective.
  let T : Module.End K (homogeneousSubmodule σ K e) :=
    (laplacian ∘ₗ LinearMap.mulLeft K (normSq σ K)).restrict fun q hq ↦ by
      simpa using ((isHomogeneous_normSq σ K).mul hq).laplacian
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun q hq ↦ Subtype.ext ?_
    exact eq_zero_of_laplacian_normSq_mul_eq_zero (congrArg Subtype.val hq)
  obtain ⟨q, hq⟩ := LinearMap.injective_iff_surjective.1 hT ⟨p, hp⟩
  exact ⟨q, q.property, congrArg Subtype.val hq⟩

/-- **Surjectivity of the Laplacian on polynomials**: over a field of characteristic zero and with
at least one variable, every polynomial is the Laplacian of a polynomial. With no variables the
Laplacian is zero. -/
theorem laplacian_surjective :
    Function.Surjective (laplacian : MvPolynomial σ K →ₗ[K] MvPolynomial σ K) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro p _
  rw [← sum_homogeneousComponent p]
  refine Submodule.sum_mem _ fun e _ ↦ ?_
  obtain ⟨q, -, hq⟩ := exists_laplacian_normSq_mul_eq (homogeneousComponent_isHomogeneous e p)
  exact ⟨_, hq⟩

omit [Nonempty σ] in
/-- **The Fischer decomposition**: every homogeneous polynomial of degree `e + 2` is the sum of a
harmonic one and `r²` times a homogeneous polynomial of degree `e`. The sum is direct by
`MvPolynomial.disjoint_ker_laplacian_range_mulLeft_normSq`. -/
theorem harmonicSubmodule_sup_map_mulLeft_normSq (e : ℕ) :
    harmonicSubmodule σ K (e + 2) ⊔
        (homogeneousSubmodule σ K e).map (LinearMap.mulLeft K (normSq σ K)) =
      homogeneousSubmodule σ K (e + 2) := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · simp
  refine le_antisymm (sup_le (harmonicSubmodule_le_homogeneousSubmodule _) ?_) fun p hp ↦ ?_
  · rintro _ ⟨q, hq, rfl⟩
    simpa [add_comm] using (isHomogeneous_normSq σ K).mul hq
  obtain ⟨q, hq, hΔ⟩ := exists_laplacian_normSq_mul_eq (by simpa using hp.laplacian)
  have hrq : (normSq σ K * q).IsHomogeneous (e + 2) := by
    simpa [add_comm] using (isHomogeneous_normSq σ K).mul hq
  refine Submodule.mem_sup.2 ⟨p - normSq σ K * q, ⟨?_, ?_⟩, normSq σ K * q, ⟨q, hq, rfl⟩,
    sub_add_cancel p _⟩
  · exact Submodule.sub_mem _ hp hrq
  · simp [hΔ]

omit [Nonempty σ] in
/-- **The harmonic decomposition**: every homogeneous polynomial of degree `d` is a sum
`∑_{k ≤ d/2} r^(2k) h_k` with each `h_k` harmonic and homogeneous of degree `d - 2k`. -/
theorem homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow (d : ℕ) :
    homogeneousSubmodule σ K d =
      ⨆ k ≤ d / 2,
        (harmonicSubmodule σ K (d - 2 * k)).map (LinearMap.mulLeft K (normSq σ K ^ k)) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  rcases lt_or_ge d 2 with hd | hd
  · simp [Nat.div_eq_of_lt hd, harmonicSubmodule_eq_of_le_one (show d ≤ 1 by omega)]
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  rw [Nat.add_div_right e two_pos, Nat.iSup_le_succ', ← harmonicSubmodule_sup_map_mulLeft_normSq e,
    ih e (by omega)]
  simp_rw [Submodule.map_iSup, ← Submodule.map_comp, ← LinearMap.mulLeft_mul, ← pow_succ',
    show ∀ k, e + 2 - 2 * (k + 1) = e - 2 * k by omega]
  simp

private noncomputable def fischerLinearMap (σ K : Type*) [Field K] [Fintype σ] (d : ℕ) :
    (Π k : Fin (d / 2 + 1), harmonicSubmodule σ K (d - 2 * k)) →ₗ[K]
      homogeneousSubmodule σ K d where
  toFun h := ⟨∑ k : Fin (d / 2 + 1), normSq σ K ^ (k : ℕ) * (h k : MvPolynomial σ K), by
    refine IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
    have hk : 2 * (k : ℕ) + (d - 2 * (k : ℕ)) = d := by omega
    simpa only [hk] using
      ((isHomogeneous_normSq σ K).pow (k : ℕ)).mul (mem_harmonicSubmodule_iff.1 (h k).property).1⟩
  map_add' g h := Subtype.ext <| by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c h := Subtype.ext <| by simp [Finset.smul_sum]

omit [CharZero K] [Nonempty σ] in
@[simp]
private theorem coe_fischerLinearMap_apply (d : ℕ)
    (h : Π k : Fin (d / 2 + 1), harmonicSubmodule σ K (d - 2 * k)) :
    (fischerLinearMap σ K d h : MvPolynomial σ K) =
      ∑ k : Fin (d / 2 + 1), normSq σ K ^ (k : ℕ) * (h k : MvPolynomial σ K) :=
  rfl

private theorem fischerLinearMap_injective (d : ℕ) :
    Function.Injective (fischerLinearMap σ K d) := by
  refine (injective_iff_map_eq_zero _).2 fun h hh ↦ funext fun k ↦ Subtype.ext ?_
  let h' : ℕ → MvPolynomial σ K := fun j ↦
    if hj : j ≤ d / 2 then (h ⟨j, Nat.lt_succ_of_le hj⟩ : _) else 0
  have hsum : ∑ j ∈ Finset.Iic (d / 2), normSq σ K ^ j * h' j = 0 := by
    rw [← Nat.range_succ_eq_Iic, ← Fin.sum_univ_eq_sum_range]
    have hval : (fischerLinearMap σ K d h : MvPolynomial σ K) = 0 := by
      rw [hh, Submodule.coe_zero]
    rw [coe_fischerLinearMap_apply] at hval
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hval
    simp only [h', dite_eq_left (Nat.le_of_lt_succ j.isLt)]
  have hzero := (sum_normSq_pow_mul_eq_zero_iff (h := h') fun j hj ↦ by
    simp only [h', dite_eq_left hj]
    exact (mem_harmonicSubmodule_iff.1 (h ⟨j, Nat.lt_succ_of_le hj⟩).property).2).1
      hsum k (Nat.le_of_lt_succ k.isLt)
  simpa [h', dite_eq_left (Nat.le_of_lt_succ k.isLt)] using hzero

omit [Nonempty σ] in
private theorem fischerLinearMap_surjective (d : ℕ) :
    Function.Surjective (fischerLinearMap σ K d) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro p _
  have hp : (p : MvPolynomial σ K) ∈
      ⨆ k ≤ d / 2, (harmonicSubmodule σ K (d - 2 * k)).map
        (LinearMap.mulLeft K (normSq σ K ^ k)) := by
    rw [← homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow]; exact p.property
  suffices hle : ⨆ k ≤ d / 2, (harmonicSubmodule σ K (d - 2 * k)).map
      (LinearMap.mulLeft K (normSq σ K ^ k)) ≤
      (LinearMap.range (fischerLinearMap σ K d)).map (homogeneousSubmodule σ K d).subtype by
    rcases hle hp with ⟨q, hq, hqp⟩
    exact Subtype.ext hqp ▸ hq
  refine iSup₂_le fun k hk ↦ ?_
  rintro _ ⟨q, hq, rfl⟩
  let k₀ : Fin (d / 2 + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  refine ⟨fischerLinearMap σ K d (Pi.single k₀ ⟨q, hq⟩), ⟨_, rfl⟩, ?_⟩
  rw [Submodule.subtype_apply, coe_fischerLinearMap_apply, LinearMap.mulLeft_apply,
    Finset.sum_eq_single k₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      fun hk₀ ↦ (hk₀ (Finset.mem_univ k₀)).elim]
  simp [k₀]

private theorem fischerLinearMap_bijective (d : ℕ) :
    Function.Bijective (fischerLinearMap σ K d) :=
  ⟨fischerLinearMap_injective d, fischerLinearMap_surjective d⟩

/-- **The iterated Fischer decomposition as a linear equivalence**: over a field of characteristic
zero and with at least one variable, `(h_k)_{k ≤ d/2} ↦ ∑_{k ≤ d/2} r^(2k) h_k` is a linear
isomorphism from `∏_{k ≤ d/2} H_(d - 2k)` onto `P_d`. -/
noncomputable def fischerEquiv (σ K : Type*) [Field K] [CharZero K] [Fintype σ] [Nonempty σ]
    (d : ℕ) :
    (Π k : Fin (d / 2 + 1), harmonicSubmodule σ K (d - 2 * k)) ≃ₗ[K]
      homogeneousSubmodule σ K d :=
  LinearEquiv.ofBijective (fischerLinearMap σ K d) (fischerLinearMap_bijective d)

@[simp]
theorem coe_fischerEquiv_apply (d : ℕ)
    (h : Π k : Fin (d / 2 + 1), harmonicSubmodule σ K (d - 2 * k)) :
    (fischerEquiv σ K d h : MvPolynomial σ K) =
      ∑ k : Fin (d / 2 + 1), normSq σ K ^ (k : ℕ) * (h k : MvPolynomial σ K) := by
  rw [fischerEquiv, LinearEquiv.ofBijective_apply, coe_fischerLinearMap_apply]

/-- Every homogeneous polynomial of degree `d` over a field of characteristic zero (with at least
one variable) decomposes uniquely as `∑_{k ≤ d/2} r^(2k) h_k` with `h_k ∈ H_(d - 2k)`. -/
theorem existsUnique_sum_normSq_pow_mul_eq {d : ℕ} {p : MvPolynomial σ K}
    (hp : p.IsHomogeneous d) :
    ∃! h : Π k : Fin (d / 2 + 1), harmonicSubmodule σ K (d - 2 * k),
      ∑ k : Fin (d / 2 + 1), normSq σ K ^ (k : ℕ) * (h k : MvPolynomial σ K) = p := by
  simpa only [Subtype.ext_iff, coe_fischerEquiv_apply] using
    (fischerEquiv σ K d).bijective.existsUnique ⟨p, hp⟩

/-- **The dimension of the harmonic polynomials**: `dim H_(e+2) + dim P_e = dim P_(e+2)`. -/
theorem finrank_harmonicSubmodule_add_finrank (e : ℕ) :
    Module.finrank K (harmonicSubmodule σ K (e + 2)) +
        Module.finrank K (homogeneousSubmodule σ K e) =
      Module.finrank K (homogeneousSubmodule σ K (e + 2)) := by
  have hinj : Function.Injective (LinearMap.mulLeft K (normSq σ K)) :=
    mul_right_injective₀ (normSq_ne_zero σ K)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (harmonicSubmodule σ K (e + 2))
    ((homogeneousSubmodule σ K e).map (LinearMap.mulLeft K (normSq σ K)))
  have hdisj : Disjoint (harmonicSubmodule σ K (e + 2))
      ((homogeneousSubmodule σ K e).map (LinearMap.mulLeft K (normSq σ K))) :=
    (disjoint_ker_laplacian_range_mulLeft_normSq.mono_left inf_le_right).mono_right
      LinearMap.map_le_range
  rwa [harmonicSubmodule_sup_map_mulLeft_normSq, hdisj.eq_bot, finrank_bot,
    add_zero, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, eq_comm] at h

omit [Nonempty σ] in
/-- **The dimension of the harmonic polynomials** of degree `e + 2` in `n` variables is
`n.multichoose (e + 2) - n.multichoose e`, that is `C(n + e + 1, e + 2) - C(n + e - 1, e)` for
`n ≥ 1`. With no variables both sides are `0`; for `e = 0` the right side is then `0 - 1`, which
is `0` by truncated subtraction in `ℕ`. -/
theorem finrank_harmonicSubmodule_add_two (e : ℕ) :
    Module.finrank K (harmonicSubmodule σ K (e + 2)) =
      (Fintype.card σ).multichoose (e + 2) - (Fintype.card σ).multichoose e := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · simp
  have h := finrank_harmonicSubmodule_add_finrank (σ := σ) (K := K) e
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose] at h
  omega

omit [Nonempty σ] in
/-- **The dimension of the harmonic polynomials** of any degree `d` in `n` variables is
`n.multichoose d - (if 2 ≤ d then n.multichoose (d - 2) else 0)`. -/
theorem finrank_harmonicSubmodule (d : ℕ) :
    Module.finrank K (harmonicSubmodule σ K d) =
      (Fintype.card σ).multichoose d -
        if 2 ≤ d then (Fintype.card σ).multichoose (d - 2) else 0 := by
  split_ifs with hd
  · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    simpa using finrank_harmonicSubmodule_add_two (σ := σ) (K := K) e
  · rw [Nat.sub_zero, finrank_harmonicSubmodule_of_le_one (by omega)]

omit [Nonempty σ] in
/-- In `m + 1` variables over a characteristic-zero field, the dimension of
`harmonicSubmodule σ K (d + 1)` is the sum of the multichoose numbers in `m` variables
for degrees `d + 1` and `d`. -/
theorem finrank_harmonicSubmodule_succ_eq_multichoose_add {m : ℕ}
    (hσ : Fintype.card σ = m + 1) (d : ℕ) :
    Module.finrank K (harmonicSubmodule σ K (d + 1)) =
      m.multichoose (d + 1) + m.multichoose d := by
  cases d with
  | zero =>
    rw [finrank_harmonicSubmodule_of_le_one (by omega), hσ, Nat.multichoose_succ_succ]
    simp only [Nat.multichoose_zero_right]
  | succ e =>
    rw [finrank_harmonicSubmodule_add_two, hσ]
    -- Apply Pascal’s rule twice to expose the term that is subtracted.
    rw [Nat.multichoose_succ_succ m (e + 1), Nat.multichoose_succ_succ m e,
      ← add_assoc, Nat.add_sub_cancel]

omit [Nonempty σ] in
/-- **Binomial dimension of the harmonic polynomials**: in `m + 1` variables (`m ≥ 0`), the space
`H_d` of harmonic homogeneous polynomials of degree `d` over a field of characteristic zero has
dimension `C(m + d, d) - C(m + d - 2, d - 2)`, where the subtracted term is `0` for `d < 2`. -/
theorem finrank_harmonicSubmodule_eq_choose_sub {m : ℕ} (hσ : Fintype.card σ = m + 1) (d : ℕ) :
    Module.finrank K (harmonicSubmodule σ K d) =
      (m + d).choose d - if 2 ≤ d then (m + d - 2).choose (d - 2) else 0 := by
  rw [finrank_harmonicSubmodule, hσ]
  split_ifs with hd
  · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    have hmul : m + 1 + (e + 1) = m + (e + 2) := by omega
    have hsub : m + (e + 2) - 2 = m + e := by omega
    simp [Nat.multichoose_eq, hmul, hsub]
  · simp [Nat.multichoose_eq]

omit [Nonempty σ] in
open scoped Nat in
/-- In `n ≥ 3` variables over a characteristic-zero field, the dimension of
`harmonicSubmodule σ K l` is `(2l + n - 2)(l + n - 3)! / ((n - 2)! l!)`,
stated after clearing denominators in `ℕ`. -/
theorem finrank_harmonicSubmodule_mul
    (hn : 3 ≤ Fintype.card σ) (l : ℕ) :
    Module.finrank K (harmonicSubmodule σ K l) * ((Fintype.card σ - 2)! * l !) =
      (2 * l + Fintype.card σ - 2) * (l + Fintype.card σ - 3)! := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card σ = m + 3 := ⟨Fintype.card σ - 3, by omega⟩
  have hdenom : m + 3 - 2 = m + 1 := by omega
  rw [hm, hdenom]
  cases l with
  | zero =>
    rw [finrank_harmonicSubmodule_of_le_one (by omega)]
    simp [Nat.factorial_succ]
  | succ d =>
    have hcard : Fintype.card σ = (m + 2) + 1 := by omega
    have hdim := finrank_harmonicSubmodule_succ_eq_multichoose_add (K := K) hcard d
    have htop (k : ℕ) : m + 1 + 1 + k - 1 = m + 1 + k := by omega
    simp only [hdim, Nat.multichoose_eq, htop]
    rw [add_mul, ← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]
    calc
      _ = (m + 1 + (d + 1))! + (d + 1) * (m + 1 + d)! := by
        rw [← Nat.add_choose_mul_factorial_mul_factorial (m + 1) d, Nat.factorial_succ d]
        ring
      _ = _ := by
        have hsucc : m + 1 + (d + 1) = m + 1 + d + 1 := by omega
        have hfactorial : d + 1 + (m + 3) - 3 = m + 1 + d := by omega
        have hcoeff : 2 * (d + 1) + (m + 3) - 2 = 2 * (d + 1) + (m + 1) := by omega
        rw [hsucc, Nat.factorial_succ, hfactorial, hcoeff]
        ring

/-- **Branching of the dimension**: in `m + 1 ≥ 2` variables over a field of characteristic
zero, `dim H_l(m + 1) = ∑_{k ≤ l} dim H_k(m)`, where `H_d(n)` is the space of harmonic
homogeneous polynomials of degree `d` in `n` variables. -/
theorem finrank_harmonicSubmodule_succ {m : ℕ} (hm : 1 ≤ m) (l : ℕ) :
    Module.finrank K (harmonicSubmodule (Fin (m + 1)) K l) =
      ∑ k ∈ Finset.range (l + 1), Module.finrank K (harmonicSubmodule (Fin m) K k) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  induction l with
  | zero => simp [finrank_harmonicSubmodule_of_le_one]
  | succ l ih =>
    rw [Finset.sum_range_succ, ← ih,
      finrank_harmonicSubmodule_succ_eq_multichoose_add (Fintype.card_fin _),
      finrank_harmonicSubmodule (σ := Fin (n + 1)) (l + 1), Fintype.card_fin]
    rcases l with _ | l
    · rw [finrank_harmonicSubmodule_of_le_one zero_le_one, Fintype.card_fin, zero_add,
        Nat.multichoose_one_right, Nat.multichoose_zero_right, Nat.multichoose_zero_right]
      simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.sub_zero]
      omega
    · rw [finrank_harmonicSubmodule_succ_eq_multichoose_add (Fintype.card_fin _)]
      simp only [show 2 ≤ l + 1 + 1 by omega, show l + 1 + 1 - 2 = l by omega, ↓reduceIte]
      have h1 := Nat.multichoose_succ_succ n (l + 1)
      have h2 := Nat.multichoose_succ_succ n l
      omega

omit [Nonempty σ] in
/-- In two variables over a field of characteristic zero, the harmonic homogeneous polynomials of
a positive degree form a plane: `dim H_d = 2` for `d ≠ 0`. -/
theorem finrank_harmonicSubmodule_of_card_eq_two (hσ : Fintype.card σ = 2) {d : ℕ} (hd : d ≠ 0) :
    Module.finrank K (harmonicSubmodule σ K d) = 2 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [finrank_harmonicSubmodule_succ_eq_multichoose_add hσ, Nat.multichoose_one,
    Nat.multichoose_one]

omit [Nonempty σ] in
open scoped Nat in
/-- In `n ≥ 2` variables over a field of characteristic zero and for `l ≠ 0`, the dimension of
`harmonicSubmodule σ K l` is `(2 l + n - 2) (l + n - 3)! / ((n - 2)! l!)`, stated after clearing
denominators in `ℕ`. For `n ≥ 3` the formula also holds for `l = 0`
(`MvPolynomial.finrank_harmonicSubmodule_mul`); for `n = 2` it does not. -/
theorem finrank_harmonicSubmodule_mul_of_ne_zero {l : ℕ} (hn : 2 ≤ Fintype.card σ) (hl : l ≠ 0) :
    Module.finrank K (harmonicSubmodule σ K l) * ((Fintype.card σ - 2)! * l !) =
      (2 * l + Fintype.card σ - 2) * (l + Fintype.card σ - 3)! := by
  rcases hn.eq_or_lt with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
    rw [finrank_harmonicSubmodule_of_card_eq_two h.symm hl, ← h]
    simp [Nat.factorial_succ, mul_assoc]
  · exact finrank_harmonicSubmodule_mul h l

omit [CharZero K] [Nonempty σ] in
/-- In at least two variables over a field, there are nonzero harmonic homogeneous polynomials
of every degree: `0 < dim H_d`. -/
theorem finrank_harmonicSubmodule_pos (hσ : 2 ≤ Fintype.card σ) (d : ℕ) :
    0 < Module.finrank K (harmonicSubmodule σ K d) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card σ = m + 2 := ⟨Fintype.card σ - 2, by omega⟩
  rcases Nat.lt_or_ge d 2 with hd | hd
  · rw [finrank_harmonicSubmodule_of_le_one (by omega), hm, Nat.multichoose_eq]
    exact Nat.choose_pos (by omega)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  -- Rank–nullity for the Laplacian from degree `e + 2` to degree `e`.
  let f := (laplacian : MvPolynomial σ K →ₗ[K] MvPolynomial σ K).domRestrict
    (homogeneousSubmodule σ K (e + 2))
  have hrange : Module.finrank K (LinearMap.range f) ≤
      Module.finrank K (homogeneousSubmodule σ K e) :=
    Submodule.finrank_mono (LinearMap.range_le_iff_comap.2 <| eq_top_iff.2 fun p _ ↦
      p.property.laplacian)
  have hker : Module.finrank K (LinearMap.ker f) ≤
      Module.finrank K (harmonicSubmodule σ K (e + 2)) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype]
    -- `harmonicSubmodule σ K (e + 2)` is `homogeneousSubmodule σ K (e + 2) ⊓ ker laplacian`.
    rfl
  have := f.finrank_range_add_finrank_ker
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, hm] at hrange this
  have : (m + 2).multichoose e < (m + 2).multichoose (e + 2) :=
    (Nat.multichoose_lt_multichoose_succ (by omega) e).trans
      (Nat.multichoose_lt_multichoose_succ (by omega) (e + 1))
  omega

omit [Nonempty σ] in
/-- In at least three variables over a field of characteristic zero, the dimension of the
harmonic homogeneous polynomials of degree `d` is strictly increasing in `d`. -/
theorem strictMono_finrank_harmonicSubmodule (hσ : 3 ≤ Fintype.card σ) :
    StrictMono fun d ↦ Module.finrank K (harmonicSubmodule σ K d) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card σ = m + 2 + 1 := ⟨Fintype.card σ - 3, by omega⟩
  refine strictMono_nat_of_lt_succ fun d ↦ ?_
  cases d with
  | zero =>
    rw [finrank_harmonicSubmodule_of_le_one zero_le_one, finrank_harmonicSubmodule_of_le_one
      le_rfl, Nat.multichoose_zero_right, Nat.multichoose_one_right]
    omega
  | succ e =>
    simp only [finrank_harmonicSubmodule_succ_eq_multichoose_add hm]
    exact Nat.add_lt_add (Nat.multichoose_lt_multichoose_succ (by omega) (e + 1))
      (Nat.multichoose_lt_multichoose_succ (by omega) e)

end Fischer

/-- Over a field of characteristic zero with a square root `a` of `-1`, the harmonic homogeneous
polynomials of degree `l` in two variables are spanned by `(X₀ + a X₁)^l` and `(X₀ - a X₁)^l`.
For `l = 0` both generators are `1`. -/
theorem harmonicSubmodule_fin_two_eq_span
    {K : Type*} [Field K] [CharZero K] {a : K} (ha : a ^ 2 = -1) (l : ℕ) :
    harmonicSubmodule (Fin 2) K l =
      Submodule.span K {(X 0 + C a * X 1) ^ l, (X 0 - C a * X 1) ^ l} := by
  have hle : Submodule.span K {(X 0 + C a * X 1) ^ l, (X 0 - C a * X 1) ^ l} ≤
      harmonicSubmodule (Fin 2) K l := by
    refine Submodule.span_le.2 ?_
    rintro p (rfl | rfl)
    · exact X_add_C_mul_X_pow_mem_harmonicSubmodule ha l
    · simpa only [map_neg, neg_mul, sub_eq_add_neg, SetLike.mem_coe] using
        X_add_C_mul_X_pow_mem_harmonicSubmodule (by rw [neg_sq, ha] : (-a) ^ 2 = -1) l
  refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  rcases eq_or_ne l 0 with rfl | hl
  · rw [finrank_harmonicSubmodule_of_le_one zero_le_one, Nat.multichoose_zero_right, pow_zero,
      pow_zero, Set.pair_eq_singleton, finrank_span_singleton one_ne_zero]
  rw [finrank_harmonicSubmodule_of_card_eq_two (Fintype.card_fin 2) hl,
    ← Matrix.range_cons_cons_empty]
  refine (finrank_span_eq_card (LinearIndependent.pair_iff.2 fun x y hxy ↦ ?_)).ge
  -- Evaluate at the isotropic points `(1, a)` and `(1, -a)`, where one of the two forms vanishes.
  have h1 := congrArg (eval ![1, a]) hxy
  have h2 := congrArg (eval ![1, -a]) hxy
  have ha1 : (1 : K) + a * a = 0 := by linear_combination ha
  have ha2 : (1 : K) - a * a = 2 := by linear_combination -ha
  simp only [smul_eq_C_mul, map_add, map_mul, map_pow, map_sub, eval_C, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, mul_neg,
    sub_neg_eq_add, ← sub_eq_add_neg, ha1, ha2, zero_pow hl, mul_zero, zero_add, add_zero,
    mul_eq_zero, pow_eq_zero_iff hl, OfNat.ofNat_ne_zero, or_false] at h1 h2
  exact ⟨h2, h1⟩

end MvPolynomial
