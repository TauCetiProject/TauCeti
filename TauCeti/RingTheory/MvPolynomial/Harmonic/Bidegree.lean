/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPolynomial.Harmonic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Harmonic polynomials of bidegree `(p, q)`

Polynomials in `z = (z₁, …, zₙ)` and `conj z = (conj z₁, …, conj zₙ)` are modelled as
polynomials in the variables `ι ⊕ ι`, the variable `Sum.inl j` standing for `zⱼ` and `Sum.inr j`
for `conj zⱼ`. A polynomial has **bidegree** `(p, q)` when it is homogeneous of degree `p` in the
`zⱼ` and of degree `q` in the `conj zⱼ`; this is weighted homogeneity for the weight
`bidegreeWeight ι` with values in `ℕ × ℕ`. The **complex Laplacian** is
`L = ∑ⱼ ∂²/∂zⱼ∂(conj zⱼ)`, and `|z|² = ∑ⱼ zⱼ conj zⱼ`. The space
`H^{p,q}` of harmonic polynomials of bidegree `(p, q)` is the kernel of `L` on the polynomials
`P^{p,q}` of bidegree `(p, q)`.

Over `ℂ`, evaluating at `(z, conj z)` turns these polynomials into the polynomial functions on
`ℂⁿ = ℝ^{2n}`; `4L` is then the real Laplacian, and the spaces `H^{p,q}` are the building blocks
of the harmonic analysis of the unit sphere `S^{2n-1} ⊂ ℂⁿ` under the unitary group `U(n)`. This
file develops their algebra over any commutative semiring, and their dimension over a field of
characteristic zero.

For `q` of bidegree `(a, b)` the product rule and Euler's identities give

`L (|z|² q) = |z|² L q + (n + a + b) q`,

so `q ↦ L (|z|² q)` is injective on `P^{a,b}` with at least one variable when multiplication by
positive integers is injective on the coefficients (`HasUniqueDiv R`), and over a field of
characteristic zero it is bijective on `P^{a,b}`. This yields the
**complex Fischer decomposition** `P^{a+1,b+1} = H^{a+1,b+1} ⊕ |z|² P^{a,b}` and the dimension
formula `dim H^{p,q} = dim P^{p,q} - dim P^{p-1,q-1}`.

The argument adapts the real Fischer decomposition of
`TauCeti.RingTheory.MvPolynomial.Harmonic` (`MvPolynomial.laplacian_normSq_mul`,
`MvPolynomial.eq_zero_of_laplacian_normSq_mul_eq_zero`,
`MvPolynomial.exists_laplacian_normSq_mul_eq` and the decomposition
`MvPolynomial.harmonicSubmodule_sup_map_mulLeft_normSq`) to the complex Laplacian and bidegrees.

## Main definitions

* `MvPolynomial.bidegreeWeight ι`: the weight sending `zⱼ` to `(1, 0)` and `conj zⱼ` to
  `(0, 1)`.
* `MvPolynomial.complexLaplacian`: the complex Laplacian `∑ⱼ ∂²/∂zⱼ∂(conj zⱼ)`.
* `MvPolynomial.complexGradientPairing`: the bilinear form
  `Γ(f, g) = ∑ⱼ (∂f/∂zⱼ ∂g/∂(conj zⱼ) + ∂f/∂(conj zⱼ) ∂g/∂zⱼ)`, bundled as an `R`-bilinear map.
* `MvPolynomial.complexNormSq ι R`: the polynomial `|z|² = ∑ⱼ zⱼ conj zⱼ`.
* `MvPolynomial.bidegreeHarmonic ι R p q`: the harmonic polynomials `H^{p,q}` of bidegree
  `(p, q)`.

## Main results

* `MvPolynomial.IsWeightedHomogeneous.sum_X_inl_mul_pderiv_inl`,
  `MvPolynomial.IsWeightedHomogeneous.sum_X_inr_mul_pderiv_inr`: Euler's identities in `z` and
  in `conj z`.
* `MvPolynomial.IsWeightedHomogeneous.complexLaplacian`: the complex Laplacian lowers the bidegree
  by `(1, 1)`.
* `MvPolynomial.complexLaplacian_mul`: the product rule
  `L (f g) = L f · g + f · L g + Γ(f, g)`, with `Γ = MvPolynomial.complexGradientPairing`.
* `MvPolynomial.complexLaplacian_complexNormSq_mul`: `L (|z|² q) = |z|² L q + (n + a + b) q`.
* `MvPolynomial.eq_zero_of_complexLaplacian_complexNormSq_mul_eq_zero`: with at least one variable
  and over coefficients without additive torsion (`HasUniqueDiv R`), `L (|z|² q) = 0` forces
  `q = 0` for `q` of a fixed bidegree.
* `MvPolynomial.bidegreeHarmonic_sup_map_mulLeft_complexNormSq` and
  `MvPolynomial.disjoint_bidegreeHarmonic_map_mulLeft_complexNormSq`: the complex Fischer
  decomposition `P^{a+1,b+1} = H^{a+1,b+1} ⊕ |z|² P^{a,b}`.
* `MvPolynomial.finrank_weightedHomogeneousSubmodule_bidegreeWeight`:
  `dim P^{p,q} = multichoose n p · multichoose n q`.
* `MvPolynomial.bidegreeHarmonic_zero_left` and `MvPolynomial.bidegreeHarmonic_zero_right`:
  `H^{0,q} = P^{0,q}` and `H^{p,0} = P^{p,0}`.
* `MvPolynomial.finrank_bidegreeHarmonic_add_finrank` and
  `MvPolynomial.finrank_bidegreeHarmonic_succ_succ`: `dim H^{p+1,q+1} + dim P^{p,q} =
  dim P^{p+1,q+1}`, in terms of multichoose numbers.
* `MvPolynomial.finrank_bidegreeHarmonic_mul`: for `n ≥ 2` variables `zⱼ`,
  `dim H^{p,q} = (p + n - 2)! (q + n - 2)! (p + q + n - 1) / ((n - 1)! (n - 2)! p! q!)`, stated
  after clearing denominators in `ℕ`.
* `MvPolynomial.finrank_harmonicSubmodule_eq_sum_finrank_bidegreeHarmonic`: the harmonic
  polynomials of degree `m` in any `2n` real variables `σ` (over any field of characteristic zero)
  have dimension `∑_{p + q = m} dim H^{p,q}`.
* `MvPolynomial.finrank_bidegreeHarmonic_succ`: the branching of dimensions
  `dim H^{p,q}(n + 1) = ∑_{a ≤ p, b ≤ q} dim H^{a,b}(n)` for `n ≥ 1`, the dimension count of the
  restriction from `U(n + 1)` to `U(n)`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer (1993), §11.2.1 (13) and (18)–(20), pp. 293–295 (the harmonics of bidegree `(p, q)`, their
  dimension and the decomposition of the real harmonics).
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie Groups and Special Functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of Mathematical
  Sciences 59, Springer (1995), Part II, Chapter 2, §2.8, p. 182.
-/

public section

namespace MvPolynomial

variable {ι R : Type*} [CommSemiring R]

section Bidegree

variable (ι) in
/-- The **bidegree weight** on the variables `zⱼ = X (Sum.inl j)` and
`conj zⱼ = X (Sum.inr j)`: `zⱼ` has bidegree `(1, 0)` and `conj zⱼ` has bidegree `(0, 1)`. A
polynomial is weighted homogeneous of weight `(p, q)` for it when it is homogeneous of degree `p`
in the `zⱼ` and of degree `q` in the `conj zⱼ`. -/
def bidegreeWeight : ι ⊕ ι → ℕ × ℕ :=
  Sum.elim (fun _ ↦ (1, 0)) (fun _ ↦ (0, 1))

@[simp]
theorem bidegreeWeight_inl (j : ι) : bidegreeWeight ι (.inl j) = (1, 0) :=
  (rfl)

@[simp]
theorem bidegreeWeight_inr (j : ι) : bidegreeWeight ι (.inr j) = (0, 1) :=
  (rfl)

/-- The bidegree of an exponent vector is the pair of its degrees in the `zⱼ` and in the
`conj zⱼ`. -/
theorem weight_bidegreeWeight [Fintype ι] (d : ι ⊕ ι →₀ ℕ) :
    Finsupp.weight (bidegreeWeight ι) d = (∑ j, d (.inl j), ∑ j, d (.inr j)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- A polynomial of bidegree `(0, b)` does not involve the `zⱼ`. -/
theorem IsWeightedHomogeneous.pderiv_inl_eq_zero {φ : MvPolynomial (ι ⊕ ι) R} {b : ℕ}
    (hφ : φ.IsWeightedHomogeneous (bidegreeWeight ι) (0, b)) (j : ι) :
    pderiv (.inl j) φ = 0 := by
  let r : ℕ × ℕ →+ ℤ := (Nat.castAddMonoidHom ℤ).comp (AddMonoidHom.fst ℕ ℕ)
  have h := (hφ.comp_weight r).pderiv (i := .inl j) (n' := -1) (by simp [r])
  exact h.eq_zero_of_neg (fun i ↦ by cases i <;> simp [r]) (by norm_num)

/-- A polynomial of bidegree `(a, 0)` does not involve the `conj zⱼ`. -/
theorem IsWeightedHomogeneous.pderiv_inr_eq_zero {φ : MvPolynomial (ι ⊕ ι) R} {a : ℕ}
    (hφ : φ.IsWeightedHomogeneous (bidegreeWeight ι) (a, 0)) (j : ι) :
    pderiv (.inr j) φ = 0 := by
  let r : ℕ × ℕ →+ ℤ := (Nat.castAddMonoidHom ℤ).comp (AddMonoidHom.snd ℕ ℕ)
  have h := (hφ.comp_weight r).pderiv (i := .inr j) (n' := -1) (by simp [r])
  exact h.eq_zero_of_neg (fun i ↦ by cases i <;> simp [r]) (by norm_num)

variable [Fintype ι]

/-- **Euler's identity in `z`**: for `φ` of bidegree `(a, b)`, `∑ⱼ zⱼ ∂φ/∂zⱼ = a φ`. -/
theorem IsWeightedHomogeneous.sum_X_inl_mul_pderiv_inl {φ : MvPolynomial (ι ⊕ ι) R} {a b : ℕ}
    (hφ : φ.IsWeightedHomogeneous (bidegreeWeight ι) (a, b)) :
    ∑ j, X (.inl j) * pderiv (.inl j) φ = a • φ := by
  simpa [Fintype.sum_sum_type] using
    (hφ.comp_weight (AddMonoidHom.fst ℕ ℕ)).sum_weight_X_mul_pderiv

/-- **Euler's identity in `conj z`**: for `φ` of bidegree `(a, b)`,
`∑ⱼ conj zⱼ ∂φ/∂(conj zⱼ) = b φ`. -/
theorem IsWeightedHomogeneous.sum_X_inr_mul_pderiv_inr {φ : MvPolynomial (ι ⊕ ι) R} {a b : ℕ}
    (hφ : φ.IsWeightedHomogeneous (bidegreeWeight ι) (a, b)) :
    ∑ j, X (.inr j) * pderiv (.inr j) φ = b • φ := by
  simpa [Fintype.sum_sum_type] using
    (hφ.comp_weight (AddMonoidHom.snd ℕ ℕ)).sum_weight_X_mul_pderiv

end Bidegree

section ComplexLaplacian

variable [Fintype ι]

/-- The **complex Laplacian** `∑ⱼ ∂²/∂zⱼ∂(conj zⱼ)` on polynomials in `z` and `conj z`. -/
noncomputable def complexLaplacian : MvPolynomial (ι ⊕ ι) R →ₗ[R] MvPolynomial (ι ⊕ ι) R :=
  ∑ j, (pderiv (.inl j)).toLinearMap ∘ₗ (pderiv (.inr j)).toLinearMap

theorem complexLaplacian_apply (p : MvPolynomial (ι ⊕ ι) R) :
    complexLaplacian p = ∑ j, pderiv (.inl j) (pderiv (.inr j) p) := by
  simp [complexLaplacian]

@[simp]
theorem complexLaplacian_C (a : R) : complexLaplacian (C a : MvPolynomial (ι ⊕ ι) R) = 0 := by
  simp [complexLaplacian_apply]

@[simp]
theorem complexLaplacian_X (i : ι ⊕ ι) : complexLaplacian (X i : MvPolynomial (ι ⊕ ι) R) = 0 := by
  classical
  simp [complexLaplacian_apply, pderiv_X, Pi.single_apply, apply_ite]

/-- The bilinear form `Γ(f, g) = ∑ⱼ (∂f/∂zⱼ ∂g/∂(conj zⱼ) + ∂f/∂(conj zⱼ) ∂g/∂zⱼ)` that measures
the failure of the complex Laplacian to be a derivation:
`L (f g) = L f · g + f · L g + Γ(f, g)` (`MvPolynomial.complexLaplacian_mul`). It is bundled as
an `R`-bilinear map, so additivity and homogeneity in each argument come from the `LinearMap` API
(`map_add`, `map_smul`, `map_sum`, `LinearMap.add_apply`, `LinearMap.smul_apply`, ...). -/
noncomputable def complexGradientPairing :
    MvPolynomial (ι ⊕ ι) R →ₗ[R] MvPolynomial (ι ⊕ ι) R →ₗ[R] MvPolynomial (ι ⊕ ι) R :=
  LinearMap.mk₂ R
    (fun f g ↦ ∑ j, (pderiv (.inl j) f * pderiv (.inr j) g + pderiv (.inr j) f * pderiv (.inl j) g))
    (fun f₁ f₂ g ↦ by
      simp only [map_add, add_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun c f g ↦ by simp only [Derivation.map_smul, Finset.smul_sum, smul_add, smul_mul_assoc])
    (fun f g₁ g₂ ↦ by
      simp only [map_add, mul_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun c f g ↦ by simp only [Derivation.map_smul, Finset.smul_sum, smul_add, mul_smul_comm])

/-- The definition of `Γ(f, g)` as a sum over the variables. -/
theorem complexGradientPairing_def (f g : MvPolynomial (ι ⊕ ι) R) :
    complexGradientPairing f g =
      ∑ j, (pderiv (.inl j) f * pderiv (.inr j) g + pderiv (.inr j) f * pderiv (.inl j) g) :=
  (rfl)

/-- Pairing with the coordinate `zⱼ` differentiates in the opposite variable. -/
@[simp]
theorem complexGradientPairing_X_inl (f : MvPolynomial (ι ⊕ ι) R) (j : ι) :
    complexGradientPairing f (X (Sum.inl j)) = pderiv (Sum.inr j) f := by
  classical
  simp [complexGradientPairing_def, pderiv_X, Pi.single_apply]

/-- Pairing with the coordinate `conj zⱼ` differentiates in the opposite variable. -/
@[simp]
theorem complexGradientPairing_X_inr (f : MvPolynomial (ι ⊕ ι) R) (j : ι) :
    complexGradientPairing f (X (Sum.inr j)) = pderiv (Sum.inl j) f := by
  classical
  simp [complexGradientPairing_def, pderiv_X, Pi.single_apply]

/-- **The product rule of the complex Laplacian**: `L (f g) = L f · g + f · L g + Γ(f, g)`. -/
theorem complexLaplacian_mul (f g : MvPolynomial (ι ⊕ ι) R) :
    complexLaplacian (f * g) =
      complexLaplacian f * g + f * complexLaplacian g + complexGradientPairing f g := by
  simp only [complexLaplacian_apply, complexGradientPairing_def, pderiv_mul, map_add,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The form `Γ` is symmetric. -/
theorem complexGradientPairing_comm (f g : MvPolynomial (ι ⊕ ι) R) :
    complexGradientPairing f g = complexGradientPairing g f := by
  simp only [complexGradientPairing_def]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `Γ(f, C a) = 0`: constants pair to zero. -/
@[simp]
theorem complexGradientPairing_C_right (f : MvPolynomial (ι ⊕ ι) R) (a : R) :
    complexGradientPairing f (C a) = 0 := by
  simp [complexGradientPairing_def]

/-- `Γ(C a, g) = 0`: constants pair to zero. -/
@[simp]
theorem complexGradientPairing_C_left (a : R) (g : MvPolynomial (ι ⊕ ι) R) :
    complexGradientPairing (C a) g = 0 := by
  simp [complexGradientPairing_def]

/-- `Γ(f, ·)` is a derivation: `Γ(f, g h) = g Γ(f, h) + h Γ(f, g)`. -/
theorem complexGradientPairing_mul_right (f g h : MvPolynomial (ι ⊕ ι) R) :
    complexGradientPairing f (g * h) =
      g * complexGradientPairing f h + h * complexGradientPairing f g := by
  simp only [complexGradientPairing_def, pderiv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `Γ(f, gᵏ) = k gᵏ⁻¹ Γ(f, g)`. -/
theorem complexGradientPairing_pow_right (f g : MvPolynomial (ι ⊕ ι) R) (k : ℕ) :
    complexGradientPairing f (g ^ k) = k * g ^ (k - 1) * complexGradientPairing f g := by
  simp only [complexGradientPairing_def, pderiv_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The complex Laplacian lowers the bidegree by `(1, 1)`, with truncated subtraction. On the
bidegrees `(0, b)` and `(a, 0)` it vanishes
(`MvPolynomial.IsWeightedHomogeneous.complexLaplacian_eq_zero_left` and
`MvPolynomial.IsWeightedHomogeneous.complexLaplacian_eq_zero_right`). -/
theorem IsWeightedHomogeneous.complexLaplacian {φ : MvPolynomial (ι ⊕ ι) R} {a b : ℕ}
    (hφ : φ.IsWeightedHomogeneous (bidegreeWeight ι) (a, b)) :
    (complexLaplacian φ).IsWeightedHomogeneous (bidegreeWeight ι) (a - 1, b - 1) := by
  rw [complexLaplacian_apply, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rcases Nat.eq_zero_or_eq_succ_pred b with rfl | hb
  · rw [hφ.pderiv_inr_eq_zero, map_zero]
    exact Submodule.zero_mem _
  have hr : (pderiv (.inr j) φ).IsWeightedHomogeneous (bidegreeWeight ι) (a, b - 1) :=
    hφ.pderiv (by ext <;> simp; omega)
  rcases Nat.eq_zero_or_eq_succ_pred a with rfl | ha
  · rw [hr.pderiv_inl_eq_zero]
    exact Submodule.zero_mem _
  exact hr.pderiv (by ext <;> simp; omega)

/-- The complex Laplacian vanishes on polynomials of bidegree `(0, b)`. -/
theorem IsWeightedHomogeneous.complexLaplacian_eq_zero_left {φ : MvPolynomial (ι ⊕ ι) R}
    {b : ℕ} (hφ : φ.IsWeightedHomogeneous (bidegreeWeight ι) (0, b)) :
    MvPolynomial.complexLaplacian φ = 0 := by
  rw [complexLaplacian_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [pderiv_comm, hφ.pderiv_inl_eq_zero, map_zero]

/-- The complex Laplacian vanishes on polynomials of bidegree `(a, 0)`. -/
theorem IsWeightedHomogeneous.complexLaplacian_eq_zero_right {φ : MvPolynomial (ι ⊕ ι) R}
    {a : ℕ} (hφ : φ.IsWeightedHomogeneous (bidegreeWeight ι) (a, 0)) :
    MvPolynomial.complexLaplacian φ = 0 := by
  rw [complexLaplacian_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hφ.pderiv_inr_eq_zero, map_zero]

variable (ι R) in
/-- The space `H^{p,q}` of **harmonic polynomials of bidegree `(p, q)`**: the polynomials of
bidegree `(p, q)` in `z` and `conj z` whose complex Laplacian vanishes. -/
noncomputable def bidegreeHarmonic (p q : ℕ) : Submodule R (MvPolynomial (ι ⊕ ι) R) :=
  weightedHomogeneousSubmodule R (bidegreeWeight ι) (p, q) ⊓ LinearMap.ker complexLaplacian

@[simp]
theorem mem_bidegreeHarmonic_iff {p q : ℕ} {φ : MvPolynomial (ι ⊕ ι) R} :
    φ ∈ bidegreeHarmonic ι R p q ↔
      φ.IsWeightedHomogeneous (bidegreeWeight ι) (p, q) ∧ complexLaplacian φ = 0 :=
  Iff.rfl

theorem bidegreeHarmonic_le_weightedHomogeneousSubmodule (p q : ℕ) :
    bidegreeHarmonic ι R p q ≤ weightedHomogeneousSubmodule R (bidegreeWeight ι) (p, q) :=
  inf_le_left

/-- Every polynomial of bidegree `(0, q)` is harmonic. -/
theorem bidegreeHarmonic_zero_left (q : ℕ) :
    bidegreeHarmonic ι R 0 q = weightedHomogeneousSubmodule R (bidegreeWeight ι) (0, q) :=
  inf_eq_left.2 fun _ hφ ↦ IsWeightedHomogeneous.complexLaplacian_eq_zero_left hφ

/-- Every polynomial of bidegree `(p, 0)` is harmonic. -/
theorem bidegreeHarmonic_zero_right (p : ℕ) :
    bidegreeHarmonic ι R p 0 = weightedHomogeneousSubmodule R (bidegreeWeight ι) (p, 0) :=
  inf_eq_left.2 fun _ hφ ↦ IsWeightedHomogeneous.complexLaplacian_eq_zero_right hφ

end ComplexLaplacian

section ComplexNormSq

variable (ι R) [Fintype ι]

/-- The polynomial `|z|² = ∑ⱼ zⱼ conj zⱼ`. -/
noncomputable def complexNormSq : MvPolynomial (ι ⊕ ι) R :=
  ∑ j, X (.inl j) * X (.inr j)

theorem complexNormSq_def : complexNormSq ι R = ∑ j, X (.inl j) * X (.inr j) :=
  (rfl)

variable {ι R}

/-- Evaluating `|z|²` at `x` gives `∑ⱼ x (Sum.inl j) * x (Sum.inr j)`. -/
@[simp]
theorem eval_complexNormSq (x : ι ⊕ ι → R) :
    eval x (complexNormSq ι R) = ∑ j, x (.inl j) * x (.inr j) := by
  simp [complexNormSq_def]

variable (ι R) in
/-- `|z|²` has bidegree `(1, 1)`. -/
theorem isWeightedHomogeneous_complexNormSq :
    (complexNormSq ι R).IsWeightedHomogeneous (bidegreeWeight ι) (1, 1) := by
  rw [complexNormSq_def, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  simpa only [mem_weightedHomogeneousSubmodule, bidegreeWeight_inl, bidegreeWeight_inr,
    Prod.mk_add_mk, add_zero, zero_add] using
    (isWeightedHomogeneous_X R (bidegreeWeight ι) (.inl j)).mul
      (isWeightedHomogeneous_X R (bidegreeWeight ι) (.inr j))

@[simp]
theorem pderiv_inl_complexNormSq (j : ι) :
    pderiv (.inl j) (complexNormSq ι R) = X (.inr j) := by
  classical
  simp [complexNormSq_def, pderiv_X, Pi.single_apply]

@[simp]
theorem pderiv_inr_complexNormSq (j : ι) :
    pderiv (.inr j) (complexNormSq ι R) = X (.inl j) := by
  classical
  simp [complexNormSq_def, pderiv_X, Pi.single_apply]

/-- With no variables, `|z|² = 0`. -/
@[simp]
theorem complexNormSq_eq_zero_of_isEmpty [IsEmpty ι] : complexNormSq ι R = 0 := by
  simp [complexNormSq_def]

variable (ι R) in
/-- With at least one variable `zⱼ`, `|z|²` is nonzero. -/
theorem complexNormSq_ne_zero [Nontrivial R] [Nonempty ι] : complexNormSq ι R ≠ 0 := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  intro h
  have := congrArg (eval (Sum.elim (Pi.single j₀ 1) (Pi.single j₀ 1))) h
  simp [Pi.single_apply] at this

/-- The complex Laplacian of `|z|²` is the number `n` of variables `zⱼ`. -/
@[simp]
theorem complexLaplacian_complexNormSq :
    complexLaplacian (complexNormSq ι R) = (Fintype.card ι : MvPolynomial (ι ⊕ ι) R) := by
  simp [complexLaplacian_apply]

/-- **The complex Laplacian of `|z|² q`**: for `q` of bidegree `(a, b)` in `n` variables `zⱼ`,
`L (|z|² q) = |z|² L q + (n + a + b) q`. -/
theorem complexLaplacian_complexNormSq_mul {q : MvPolynomial (ι ⊕ ι) R} {a b : ℕ}
    (hq : q.IsWeightedHomogeneous (bidegreeWeight ι) (a, b)) :
    complexLaplacian (complexNormSq ι R * q) =
      complexNormSq ι R * complexLaplacian q + (Fintype.card ι + a + b) • q := by
  have key (j : ι) : pderiv (.inl j) (pderiv (.inr j) (complexNormSq ι R * q)) =
      q + X (.inl j) * pderiv (.inl j) q + X (.inr j) * pderiv (.inr j) q +
        complexNormSq ι R * pderiv (.inl j) (pderiv (.inr j) q) := by
    simp only [pderiv_mul, pderiv_inl_complexNormSq, pderiv_inr_complexNormSq, pderiv_X_self,
      map_add]
    ring
  simp only [complexLaplacian_apply, key, Finset.sum_add_distrib, ← Finset.mul_sum,
    hq.sum_X_inl_mul_pderiv_inl, hq.sum_X_inr_mul_pderiv_inr, Finset.sum_const, Finset.card_univ]
  module

end ComplexNormSq

section Injective

variable [HasUniqueDiv R]

variable [Fintype ι]

/-- If `L (|z|² q) + m q = 0` for `q` of a fixed bidegree and `m` a natural number, then
`q = 0`. -/
private theorem eq_zero_of_complexLaplacian_complexNormSq_mul_add_nsmul_eq_zero [Nonempty ι]
    {a : ℕ} :
    ∀ {q : MvPolynomial (ι ⊕ ι) R} {b m : ℕ},
      q.IsWeightedHomogeneous (bidegreeWeight ι) (a, b) →
      complexLaplacian (complexNormSq ι R * q) + m • q = 0 → q = 0 := by
  induction a with
  | zero =>
    intro q b m hq h
    rw [complexLaplacian_complexNormSq_mul hq, hq.complexLaplacian_eq_zero_left, mul_zero,
      zero_add, ← add_smul] at h
    have hN : Fintype.card ι + 0 + b + m ≠ 0 := by
      have : 0 < Fintype.card ι := Fintype.card_pos
      omega
    exact (smul_eq_zero.1 h).resolve_left hN
  | succ a ih =>
    intro q b m hq h
    rw [complexLaplacian_complexNormSq_mul hq, add_assoc, ← add_smul] at h
    set N := Fintype.card ι + (a + 1) + b + m
    have hN : N ≠ 0 := by omega
    -- Once `L q = 0`, the equation reads `N q = 0`.
    suffices hL : complexLaplacian q = 0 by
      rw [hL, mul_zero, zero_add] at h
      exact (smul_eq_zero.1 h).resolve_left hN
    rcases Nat.eq_zero_or_eq_succ_pred b with rfl | _
    · exact hq.complexLaplacian_eq_zero_right
    -- Applying `L` gives `L (|z|² L q) + N L q = 0`, an equation of the same shape in bidegree
    -- `(a, b - 1)`.
    exact ih (b := b - 1) (m := N) (by simpa using hq.complexLaplacian) <| by
      simpa only [map_add, map_nsmul, map_zero] using congrArg complexLaplacian h

/-- **Trivial kernel of `q ↦ L (|z|² q)`**: with at least one variable `zⱼ` and coefficients in
which multiplication by a positive integer is injective (for instance a field of characteristic
zero), if `q` has a fixed bidegree and `L (|z|² q) = 0`, then `q = 0`. -/
theorem eq_zero_of_complexLaplacian_complexNormSq_mul_eq_zero [Nonempty ι]
    {q : MvPolynomial (ι ⊕ ι) R} {a b : ℕ} (hq : q.IsWeightedHomogeneous (bidegreeWeight ι) (a, b))
    (h : complexLaplacian (complexNormSq ι R * q) = 0) : q = 0 :=
  eq_zero_of_complexLaplacian_complexNormSq_mul_add_nsmul_eq_zero (m := 0) hq (by simpa using h)

/-- **The complex Fischer decomposition**, disjointness: a harmonic polynomial of bidegree
`(a + 1, b + 1)` divisible by `|z|²` is zero. -/
theorem disjoint_bidegreeHarmonic_map_mulLeft_complexNormSq (a b : ℕ) :
    Disjoint (bidegreeHarmonic ι R (a + 1) (b + 1))
      ((weightedHomogeneousSubmodule R (bidegreeWeight ι) (a, b)).map
        (LinearMap.mulLeft R (complexNormSq ι R))) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨-, hL⟩ ⟨q, hq, rfl⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  rw [LinearMap.mulLeft_apply, eq_zero_of_complexLaplacian_complexNormSq_mul_eq_zero hq hL,
    mul_zero]

end Injective

section Fischer

/-- Exponent vectors of bidegree `(p, q)` are pairs of exponent vectors of degrees `p` and `q`. -/
private noncomputable def bidegreeExponentEquiv [Fintype ι] (p q : ℕ) :
    {d : ι ⊕ ι →₀ ℕ | Finsupp.weight (bidegreeWeight ι) d = (p, q)} ≃
      {a : ι →₀ ℕ | a.degree = p} × {b : ι →₀ ℕ | b.degree = q} :=
  (Finsupp.sumFinsuppEquivProdFinsupp.subtypeEquiv fun d ↦ by
    simp [weight_bidegreeWeight, Finsupp.degree_eq_sum, Prod.ext_iff]).trans
    Equiv.subtypeProdEquivProd

instance [Finite ι] (p q : ℕ) :
    Module.Finite R (weightedHomogeneousSubmodule R (bidegreeWeight ι) (p, q)) := by
  have := Fintype.ofFinite ι
  have := (Finsupp.finite_of_degree_eq (σ := ι) p).to_subtype
  have := (Finsupp.finite_of_degree_eq (σ := ι) q).to_subtype
  have := Finite.of_equiv _ (bidegreeExponentEquiv (ι := ι) p q).symm
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact Module.Finite.of_basis (basisRestrictSupport R _)

/-- **The dimension of the polynomials of bidegree `(p, q)`** in `n` variables `zⱼ` is
`multichoose n p · multichoose n q`. -/
theorem finrank_weightedHomogeneousSubmodule_bidegreeWeight [Fintype ι] [StrongRankCondition R]
    (p q : ℕ) :
    Module.finrank R (weightedHomogeneousSubmodule R (bidegreeWeight ι) (p, q)) =
      (Fintype.card ι).multichoose p * (Fintype.card ι).multichoose q := by
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  refine (Module.finrank_eq_nat_card_basis (basisRestrictSupport R _)).trans ?_
  rw [Nat.card_congr (bidegreeExponentEquiv p q), Nat.card_prod, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, Finsupp.ncard_setOf_degree_eq, Finsupp.ncard_setOf_degree_eq]

/-- The dimension of `H^{0,q}` is `multichoose n q`. -/
theorem finrank_bidegreeHarmonic_zero_left [Fintype ι] [StrongRankCondition R] (q : ℕ) :
    Module.finrank R (bidegreeHarmonic ι R 0 q) = (Fintype.card ι).multichoose q := by
  rw [bidegreeHarmonic_zero_left, finrank_weightedHomogeneousSubmodule_bidegreeWeight,
    Nat.multichoose_zero_right, one_mul]

/-- The dimension of `H^{p,0}` is `multichoose n p`. -/
theorem finrank_bidegreeHarmonic_zero_right [Fintype ι] [StrongRankCondition R] (p : ℕ) :
    Module.finrank R (bidegreeHarmonic ι R p 0) = (Fintype.card ι).multichoose p := by
  rw [bidegreeHarmonic_zero_right, finrank_weightedHomogeneousSubmodule_bidegreeWeight,
    Nat.multichoose_zero_right, mul_one]

variable {K : Type*} [Field K] [Fintype ι]

instance (p q : ℕ) : FiniteDimensional K (bidegreeHarmonic ι K p q) :=
  Submodule.finiteDimensional_of_le (bidegreeHarmonic_le_weightedHomogeneousSubmodule p q)

variable [CharZero K]

/-- **Surjectivity of `q ↦ L (|z|² q)`**: over a field of characteristic zero and with at least
one variable `zⱼ`, every polynomial `p` of bidegree `(a, b)` is `L (|z|² q)` for a polynomial `q`
of bidegree `(a, b)`. -/
theorem exists_complexLaplacian_complexNormSq_mul_eq [Nonempty ι] {p : MvPolynomial (ι ⊕ ι) K}
    {a b : ℕ} (hp : p.IsWeightedHomogeneous (bidegreeWeight ι) (a, b)) :
    ∃ q : MvPolynomial (ι ⊕ ι) K, q.IsWeightedHomogeneous (bidegreeWeight ι) (a, b) ∧
      complexLaplacian (complexNormSq ι K * q) = p := by
  -- The operator `q ↦ L (|z|² q)` on the finite-dimensional space of polynomials of bidegree
  -- `(a, b)` is injective, hence surjective.
  let T : Module.End K (weightedHomogeneousSubmodule K (bidegreeWeight ι) (a, b)) :=
    (complexLaplacian ∘ₗ LinearMap.mulLeft K (complexNormSq ι K)).restrict fun q hq ↦ by
      simpa using ((isWeightedHomogeneous_complexNormSq ι K).mul hq).complexLaplacian
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun q hq ↦ Subtype.ext ?_
    exact eq_zero_of_complexLaplacian_complexNormSq_mul_eq_zero q.property
      (congrArg Subtype.val hq)
  obtain ⟨q, hq⟩ := LinearMap.injective_iff_surjective.1 hT ⟨p, hp⟩
  exact ⟨q, q.property, congrArg Subtype.val hq⟩

/-- **The complex Fischer decomposition**: every polynomial of bidegree `(a + 1, b + 1)` is the
sum of a harmonic one and `|z|²` times a polynomial of bidegree `(a, b)`. The sum is direct by
`MvPolynomial.disjoint_bidegreeHarmonic_map_mulLeft_complexNormSq`. -/
theorem bidegreeHarmonic_sup_map_mulLeft_complexNormSq (a b : ℕ) :
    bidegreeHarmonic ι K (a + 1) (b + 1) ⊔
        (weightedHomogeneousSubmodule K (bidegreeWeight ι) (a, b)).map
          (LinearMap.mulLeft K (complexNormSq ι K)) =
      weightedHomogeneousSubmodule K (bidegreeWeight ι) (a + 1, b + 1) := by
  have hρ {q : MvPolynomial (ι ⊕ ι) K}
      (hq : q.IsWeightedHomogeneous (bidegreeWeight ι) (a, b)) :
      (complexNormSq ι K * q).IsWeightedHomogeneous (bidegreeWeight ι) (a + 1, b + 1) := by
    simpa [add_comm] using (isWeightedHomogeneous_complexNormSq ι K).mul hq
  refine le_antisymm (sup_le (bidegreeHarmonic_le_weightedHomogeneousSubmodule _ _) ?_)
    fun p hp ↦ ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact hρ hq
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- With no variables only the zero polynomial has a nonzero bidegree.
    have hp0 : p = 0 := by
      by_contra h
      simpa using hp.inj_right h (isWeightedHomogeneous_of_isEmpty K (bidegreeWeight ι) p)
    rw [hp0]
    exact Submodule.zero_mem _
  obtain ⟨q, hq, hL⟩ := exists_complexLaplacian_complexNormSq_mul_eq
    (by simpa using ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hp).complexLaplacian)
  refine Submodule.mem_sup.2 ⟨p - complexNormSq ι K * q, ⟨?_, ?_⟩, complexNormSq ι K * q,
    ⟨q, hq, rfl⟩, sub_add_cancel p _⟩
  · exact Submodule.sub_mem _ hp (hρ hq)
  · simp [hL]

/-- **The dimension of the harmonic polynomials of bidegree `(a + 1, b + 1)`**:
`dim H^{a+1,b+1} + dim P^{a,b} = dim P^{a+1,b+1}`. -/
theorem finrank_bidegreeHarmonic_add_finrank [Nonempty ι] (a b : ℕ) :
    Module.finrank K (bidegreeHarmonic ι K (a + 1) (b + 1)) +
        Module.finrank K (weightedHomogeneousSubmodule K (bidegreeWeight ι) (a, b)) =
      Module.finrank K (weightedHomogeneousSubmodule K (bidegreeWeight ι) (a + 1, b + 1)) := by
  have hinj : Function.Injective (LinearMap.mulLeft K (complexNormSq ι K)) :=
    mul_right_injective₀ (complexNormSq_ne_zero ι K)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (bidegreeHarmonic ι K (a + 1) (b + 1))
    ((weightedHomogeneousSubmodule K (bidegreeWeight ι) (a, b)).map
      (LinearMap.mulLeft K (complexNormSq ι K)))
  rwa [bidegreeHarmonic_sup_map_mulLeft_complexNormSq,
    (disjoint_bidegreeHarmonic_map_mulLeft_complexNormSq a b).eq_bot, finrank_bot, add_zero,
    ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, eq_comm] at h

/-- **The dimension of the harmonic polynomials of bidegree `(a + 1, b + 1)`** in `n` variables
`zⱼ` is `multichoose n (a + 1) · multichoose n (b + 1) - multichoose n a · multichoose n b`. -/
theorem finrank_bidegreeHarmonic_succ_succ (a b : ℕ) :
    Module.finrank K (bidegreeHarmonic ι K (a + 1) (b + 1)) =
      (Fintype.card ι).multichoose (a + 1) * (Fintype.card ι).multichoose (b + 1) -
        (Fintype.card ι).multichoose a * (Fintype.card ι).multichoose b := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h := Submodule.finrank_mono (R := K)
      (bidegreeHarmonic_le_weightedHomogeneousSubmodule (ι := ι) (a + 1) (b + 1))
    rw [finrank_weightedHomogeneousSubmodule_bidegreeWeight] at h
    simp_all
  have h := finrank_bidegreeHarmonic_add_finrank (ι := ι) (K := K) a b
  rw [finrank_weightedHomogeneousSubmodule_bidegreeWeight,
    finrank_weightedHomogeneousSubmodule_bidegreeWeight] at h
  omega

/-- With at least one variable `zⱼ`, `dim H^{a,b}` plus `dim P^{a-1,b-1}` (read as `0` when
`a = 0` or `b = 0`) is `dim P^{a,b}`. -/
private theorem finrank_bidegreeHarmonic_add_ite [Nonempty ι] (a b : ℕ) :
    Module.finrank K (bidegreeHarmonic ι K a b) +
        (if 1 ≤ a ∧ 1 ≤ b then
          (Fintype.card ι).multichoose (a - 1) * (Fintype.card ι).multichoose (b - 1) else 0) =
      (Fintype.card ι).multichoose a * (Fintype.card ι).multichoose b := by
  rcases a with _ | a
  · simp [finrank_bidegreeHarmonic_zero_left]
  rcases b with _ | b
  · simp [finrank_bidegreeHarmonic_zero_right]
  have h := finrank_bidegreeHarmonic_add_finrank (ι := ι) (K := K) a b
  rw [finrank_weightedHomogeneousSubmodule_bidegreeWeight,
    finrank_weightedHomogeneousSubmodule_bidegreeWeight] at h
  simpa using h

open scoped Nat in
/-- **The dimension of the harmonic polynomials of bidegree `(p, q)`**: in `n ≥ 2` variables
`zⱼ` over a field of characteristic zero, `dim H^{p,q}` is
`(p + n - 2)! (q + n - 2)! (p + q + n - 1) / ((n - 1)! (n - 2)! p! q!)`, stated after clearing
denominators in `ℕ`. -/
theorem finrank_bidegreeHarmonic_mul (hn : 2 ≤ Fintype.card ι) (p q : ℕ) :
    Module.finrank K (bidegreeHarmonic ι K p q) *
        ((Fintype.card ι - 1)! * (Fintype.card ι - 2)! * p ! * q !) =
      (p + Fintype.card ι - 2)! * (q + Fintype.card ι - 2)! * (p + q + Fintype.card ι - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 + 1 := ⟨Fintype.card ι - 2, by omega⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  -- `hM k`: `multichoose (m + 2) k = (m + k + 1)! / ((m + 1)! k!)`, denominators cleared.
  have hM (k : ℕ) : (m + 1 + 1).multichoose k * ((m + 1)! * k !) = (m + k + 1)! := by
    rw [Nat.multichoose_mul_factorial_mul_factorial, Nat.add_right_comm]
  rw [hm, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega,
    show p + (m + 1 + 1) - 2 = m + p by omega, show q + (m + 1 + 1) - 2 = m + q by omega,
    show p + q + (m + 1 + 1) - 1 = m + 1 + p + q by omega]
  -- On the bidegrees `(0, k)` and `(k, 0)`, `dim H = multichoose (m + 2) k`.
  have hE (k : ℕ) :
      (m + 1 + 1).multichoose k * ((m + 1)! * m ! * k !) = m ! * (m + k)! * (m + 1 + k) := by
    calc _ = (m + 1 + 1).multichoose k * ((m + 1)! * k !) * m ! := by ring
      _ = _ := by rw [hM, Nat.factorial_succ]; ring
  rcases p with _ | p
  · rw [finrank_bidegreeHarmonic_zero_left, hm]
    simp only [Nat.factorial_zero, mul_one, add_zero]
    exact hE q
  rcases q with _ | q
  · rw [finrank_bidegreeHarmonic_zero_right, hm]
    simp only [Nat.factorial_zero, mul_one, add_zero]
    rw [hE (p + 1)]
    ring
  have h := finrank_bidegreeHarmonic_add_ite (ι := ι) (K := K) (p + 1) (q + 1)
  simp only [le_add_iff_nonneg_left, zero_le, and_self, ↓reduceIte, Nat.add_sub_cancel, hm] at h
  -- `hU` and `hV` express `multichoose (m + 2) (k + 1)` through `multichoose (m + 2) k` by
  -- `(m + k + 2)! = (m + k + 2) (m + k + 1)!` and `(k + 1)! = (k + 1) k!`, for `k = p, q`.
  have hU := hM (p + 1)
  have hV := hM (q + 1)
  rw [show m + (p + 1) + 1 = m + p + 1 + 1 by omega, Nat.factorial_succ (m + p + 1), ← hM p,
    Nat.factorial_succ p] at hU
  rw [show m + (q + 1) + 1 = m + q + 1 + 1 by omega, Nat.factorial_succ (m + q + 1), ← hM q,
    Nat.factorial_succ q] at hV
  rw [show m + (p + 1) = m + p + 1 by omega, show m + (q + 1) = m + q + 1 by omega, ← hM p, ← hM q]
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m)
  rw [Nat.factorial_succ m, Nat.factorial_succ p, Nat.factorial_succ q] at *
  zify at h hU hV ⊢
  -- Write `A k = multichoose (m + 2) k` and `F = (m + 1)!`. Multiplied by `F² (p + 1)! (q + 1)!`,
  -- `h` says `dim H^{p+1,q+1} F² (p + 1)! (q + 1)!` is
  -- `A (p + 1) A (q + 1) F² (p + 1)! (q + 1)! - A p A q F² (p + 1)! (q + 1)!`. By `hU` and `hV`
  -- this is `(A p F p!) (A q F q!) ((m + p + 2) (m + q + 2) - (p + 1) (q + 1))`, and the last
  -- factor is `(m + 1) (m + p + q + 3)`: this is the goal multiplied by `m + 1`.
  linear_combination
    ((m + 1 + 1).multichoose (q + 1) * ((m + 1) * m ! * ((q + 1) * q !)) : ℤ) * hU +
      ((m + p + 1 + 1) * ((m + 1 + 1).multichoose p * ((m + 1) * m ! * p !)) : ℤ) * hV +
      ((m + 1) * m ! * ((p + 1) * p !) * ((m + 1) * m ! * ((q + 1) * q !)) : ℤ) * h

/-- **Real and complex harmonics**: the harmonic polynomials of degree `m` in `2n` real variables
have dimension `∑_{p + q = m} dim H^{p,q}`, where `H^{p,q}` is taken in `n` variables `zⱼ`. The
two sides may be taken over different fields of characteristic zero, for instance `ℝ` for the
real harmonics on `ℝ^{2n}` and `ℂ` for the harmonics of bidegree `(p, q)` on `ℂⁿ`. -/
theorem finrank_harmonicSubmodule_eq_sum_finrank_bidegreeHarmonic {σ : Type*} [Fintype σ]
    (K' : Type*) [Field K'] [CharZero K'] (hσ : Fintype.card σ = 2 * Fintype.card ι) (m : ℕ) :
    Module.finrank K' (harmonicSubmodule σ K' m) =
      ∑ p ∈ Finset.range (m + 1), Module.finrank K (bidegreeHarmonic ι K p (m - p)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- With no variables only the constants survive, in bidegree `(0, 0)`.
    have hσ' : IsEmpty σ := Fintype.card_eq_zero_iff.1 (by simpa using hσ)
    rcases m with _ | m
    · simp [finrank_bidegreeHarmonic_zero_left, finrank_harmonicSubmodule_of_le_one]
    rw [harmonicSubmodule_succ_eq_bot_of_isEmpty, finrank_bot, eq_comm]
    refine Finset.sum_eq_zero fun p hp ↦ Nat.eq_zero_of_le_zero ?_
    have h := Submodule.finrank_mono (R := K)
      (bidegreeHarmonic_le_weightedHomogeneousSubmodule (ι := ι) p (m + 1 - p))
    rw [finrank_weightedHomogeneousSubmodule_bidegreeWeight, Fintype.card_eq_zero] at h
    rcases p with _ | p
    · simpa using h
    · simpa using h
  set n := Fintype.card ι
  -- The polynomials `P^{p,m-p}` fill out the polynomials of degree `m` in `2n` variables.
  have hV (e : ℕ) : ∑ p ∈ Finset.range (e + 1), n.multichoose p * n.multichoose (e - p) =
      (2 * n).multichoose e := by
    rw [two_mul, Nat.add_multichoose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hG : ∑ p ∈ Finset.range (m + 1),
      (if 1 ≤ p ∧ 1 ≤ m - p then n.multichoose (p - 1) * n.multichoose (m - p - 1) else 0) =
        if 2 ≤ m then (2 * n).multichoose (m - 2) else 0 := by
    split_ifs with hm
    · obtain ⟨e, rfl⟩ : ∃ e, m = e + 2 := ⟨m - 2, by omega⟩
      -- The terms `p = 0` and `p = e + 2` vanish; shift the others down by one.
      rw [Finset.sum_range_succ', Finset.sum_range_succ, show e + 2 - 2 = e by omega, ← hV e]
      simp only [show ¬(1 ≤ e + 1 + 1 ∧ 1 ≤ e + 2 - (e + 1 + 1)) by omega,
        show ¬(1 ≤ 0 ∧ 1 ≤ e + 2 - 0) by omega, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_range] at hp
      simp only [show 1 ≤ p + 1 ∧ 1 ≤ e + 2 - (p + 1) by omega, and_self, ↓reduceIte,
        show p + 1 - 1 = p by omega, show e + 2 - (p + 1) - 1 = e - p by omega]
    · refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_range] at hp
      simp only [show ¬(1 ≤ p ∧ 1 ≤ m - p) by omega, ↓reduceIte]
  have hsum : ∑ p ∈ Finset.range (m + 1), Module.finrank K (bidegreeHarmonic ι K p (m - p)) +
      ∑ p ∈ Finset.range (m + 1), (if 1 ≤ p ∧ 1 ≤ m - p then
        n.multichoose (p - 1) * n.multichoose (m - p - 1) else 0) = (2 * n).multichoose m := by
    rw [← Finset.sum_add_distrib, ← hV]
    exact Finset.sum_congr rfl fun p _ ↦ finrank_bidegreeHarmonic_add_ite p (m - p)
  rw [hG] at hsum
  rw [finrank_harmonicSubmodule, hσ]
  omega

/-- **Branching of the dimension for `U(n + 1) ↓ U(n)`**: for `n ≥ 1`,
`dim H^{p,q}(n + 1) = ∑_{a ≤ p, b ≤ q} dim H^{a,b}(n)`, where `H^{p,q}(n)` is the space of
harmonic polynomials of bidegree `(p, q)` in `n` variables `zⱼ`. Here the `n` variables are
indexed by `ι` and the `n + 1` variables by any `ι'` with one more element. -/
theorem finrank_bidegreeHarmonic_succ [Nonempty ι] {ι' : Type*} [Fintype ι']
    (hι : Fintype.card ι' = Fintype.card ι + 1) (p q : ℕ) :
    Module.finrank K (bidegreeHarmonic ι' K p q) =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        Module.finrank K (bidegreeHarmonic ι K a b) := by
  have : Nonempty ι' := Fintype.card_pos_iff.1 (by omega)
  set n := Fintype.card ι
  -- The multichoose numbers in `n + 1` variables are partial sums of those in `n` variables.
  have hM (k : ℕ) : ∑ a ∈ Finset.range (k + 1), n.multichoose a = (n + 1).multichoose k := by
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq, show n + 1 + k - 1 = k + n by omega,
      Nat.choose_symm_add]
  have hMM (p q : ℕ) : ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
      n.multichoose a * n.multichoose b = (n + 1).multichoose p * (n + 1).multichoose q := by
    rw [← hM, ← hM, Finset.sum_mul_sum]
  have hG : ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
      (if 1 ≤ a ∧ 1 ≤ b then n.multichoose (a - 1) * n.multichoose (b - 1) else 0) =
        if 1 ≤ p ∧ 1 ≤ q then (n + 1).multichoose (p - 1) * (n + 1).multichoose (q - 1)
          else 0 := by
    split_ifs with hpq
    · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      -- The terms with `a = 0` or `b = 0` vanish; shift the others down by one.
      rw [Finset.sum_range_succ', Nat.add_sub_cancel, Nat.add_sub_cancel, ← hMM]
      simp only [show ∀ b, ¬(1 ≤ 0 ∧ 1 ≤ b) by omega, ↓reduceIte, Finset.sum_const_zero,
        add_zero]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_range_succ']
      simp
    · refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      rw [Finset.mem_range] at ha hb
      simp only [show ¬(1 ≤ a ∧ 1 ≤ b) by omega, ↓reduceIte]
  have hsum : ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        Module.finrank K (bidegreeHarmonic ι K a b) +
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (if 1 ≤ a ∧ 1 ≤ b then n.multichoose (a - 1) * n.multichoose (b - 1) else 0) =
      (n + 1).multichoose p * (n + 1).multichoose q := by
    rw [← Finset.sum_add_distrib, ← hMM]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simpa using finrank_bidegreeHarmonic_add_ite (ι := ι) (K := K) a b
  rw [hG] at hsum
  have h := finrank_bidegreeHarmonic_add_ite (ι := ι') (K := K) p q
  rw [hι] at h
  omega

end Fischer

end MvPolynomial
