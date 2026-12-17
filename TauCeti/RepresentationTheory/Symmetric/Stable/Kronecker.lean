/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Kronecker

/-!
# The symmetry of the internal product, its unit and the Kronecker coefficients

This file continues `TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Kronecker` with the
properties of the internal product `f ∗ g` (`TauCeti.SymmetricFunction.internalMul`) that rest on
the orthogonality of the power sums, `⟨p_μ, p_ν⟩ = δ_(μν) z_μ`, which comes from the character
table of the symmetric group.

The power sums are group-like for the internal coproduct, so over a `ℚ`-algebra, where they form a
basis, the power-sum products are orthogonal idempotents up to scalars, and `⟨f ∗ g, h⟩` is
symmetric in its three arguments. This symmetry passes to `ℤ`, since changing the coefficients
along the injection `ℤ → ℚ` is injective, and then to every commutative ring `R`, along `ℤ → R`,
since the Schur functions are defined over `ℤ`. Rotating the pairing then evaluates the internal
product directly over every commutative ring: `p_μ ∗ p_ν = δ_(μν) z_μ p_μ`, since
`δ(p_ν) = p_ν ⊗ p_ν`; `hₙ` is the unit of the internal product on `Λⁿ`, since `δ(hₙ)` is the Cauchy
element; and `eₙ ∗ f = ω f` on `Λⁿ`.

The Kronecker coefficients `g(μ, ν, ρ) = ⟨s_μ ∗ s_ν, s_ρ⟩` (`Nat.Partition.kroneckerCoeff`) are
therefore symmetric in their three arguments, `g(μ, ν, (n)) = δ_(μν)` and
`g(μ, ν, (1ⁿ)) = δ_(μ νᵗ)`, and they expand the internal coproduct of a Schur function,
`δ(s_μ) = ∑_(ν, ρ) g(μ, ν, ρ) s_ν ⊗ s_ρ`.

Under the Frobenius characteristic, which sends the class function of cycle type `μ` to
`p_μ / z_μ`, the internal product over `ℂ` corresponds to the pointwise product of class functions;
for two characters this is the character of the inner tensor product of the representations of the
symmetric group. This comparison is not formalized here.

## Main results

* `TauCeti.SymmetricFunction.hallInner_internalMul_right`: `⟨f, g ∗ h⟩ = ⟨f ∗ g, h⟩`.
* `TauCeti.SymmetricFunction.internalMul_of_stablePsumPart_of_stablePsumPart`:
  `p_μ ∗ p_ν = δ_(μν) z_μ p_μ`.
* `TauCeti.SymmetricFunction.internalMul_of_stableHsymm`: `hₙ ∗ f` is the component of `f` of
  degree `n`; `TauCeti.SymmetricFunction.internalMul_of_stableEsymm`: `eₙ ∗ f` is its image
  under `ω`.
* `Nat.Partition.kroneckerCoeff_rotate`: with `Nat.Partition.kroneckerCoeff_comm`, the Kronecker
  coefficients are symmetric in their three arguments;
  `Nat.Partition.kroneckerCoeff_indiscrete`, `Nat.Partition.kroneckerCoeff_ones`: their values at
  `(n)` and `(1ⁿ)`.
* `TauCeti.SymmetricFunction.internalComul_of_stableSchur`: `δ(s_μ) = ∑ g(μ, ν, ρ) s_ν ⊗ s_ρ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 7: the internal product (7.12), its value on the power sums and the Kronecker
  coefficients; Example 7.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Exercise 2.9.4 and Remark 2.9.5.
-/

public section

open DirectSum TensorProduct

namespace TauCeti

namespace SymmetricFunction

variable {R : Type*} [CommRing R]

/-- A trilinear identity between pairings with internal products holds once it holds on a
basis. -/
private theorem hallInner_internalMul_right_of_basis {T ι : Type*} [CommRing T]
    (b : Module.Basis ι T (SymmetricFunction T))
    (h : ∀ i j k, hallInner T (b i) (internalMul T (b j) (b k)) =
      hallInner T (internalMul T (b i) (b j)) (b k))
    (x y z : SymmetricFunction T) :
    hallInner T x (internalMul T y z) = hallInner T (internalMul T x y) z := by
  have h2 (i : ι) (z : SymmetricFunction T) : hallInner T (b i) ∘ₗ (internalMul T).flip z =
      (hallInner T).flip z ∘ₗ internalMul T (b i) :=
    b.ext fun j => by
      have h3 : hallInner T (b i) ∘ₗ internalMul T (b j) =
          hallInner T (internalMul T (b i) (b j)) :=
        b.ext fun k => h i j k
      simpa using LinearMap.congr_fun h3 z
  have h1 : (hallInner T).flip (internalMul T y z) =
      (hallInner T).flip z ∘ₗ (internalMul T).flip y :=
    b.ext fun i => by simpa using LinearMap.congr_fun (h2 i z) y
  simpa using LinearMap.congr_fun h1 x

/-- Changing the coefficients along `ℤ → R` carries the integral Schur basis to the Schur basis. -/
private theorem map_intCast_schurBasis (μ : Σ n : ℕ, n.Partition) :
    map (Int.castRingHom R) (schurBasis ℤ μ) = schurBasis R μ := by
  simp

section Rat

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- Over a `ℚ`-algebra, `p_μ ∗ p_ν = δ_(μν) z_μ p_μ`, read off the power-sum basis. -/
private theorem internalMul_psumPartBasis (μ ν : Σ n : ℕ, n.Partition) :
    internalMul K (psumPartBasis K μ) (psumPartBasis K ν) =
      if μ = ν then (zPart μ.2 : K) • psumPartBasis K μ else 0 := by
  refine hallInner_injective ((psumPartBasis K).ext fun γ => ?_)
  have hδ : internalComul K (psumPartBasis K γ) = psumPartBasis K γ ⊗ₜ psumPartBasis K γ := by
    simp
  rw [hallInner_internalMul, hδ, LinearMap.BilinForm.tensorDistrib_tmul, hallInner_psumPartBasis,
    hallInner_psumPartBasis]
  by_cases hμν : μ = ν
  · subst hμν
    by_cases hμγ : μ = γ
    · subst hμγ
      simp [-psumPartBasis_apply, hallInner_psumPartBasis]
    · simp [-psumPartBasis_apply, hallInner_psumPartBasis, hμγ]
  · by_cases hνγ : ν = γ
    · subst hνγ
      simp [hμν]
    · simp [hμν, hνγ]

/-- Over `ℚ`, `⟨f, g ∗ h⟩ = ⟨f ∗ g, h⟩`, checked on the power-sum basis. -/
private theorem hallInner_internalMul_right_rat (x y z : SymmetricFunction ℚ) :
    hallInner ℚ x (internalMul ℚ y z) = hallInner ℚ (internalMul ℚ x y) z :=
  hallInner_internalMul_right_of_basis (psumPartBasis ℚ) (fun i j k => by
    rw [internalMul_psumPartBasis, internalMul_psumPartBasis]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik
        simp [-psumPartBasis_apply, hallInner_psumPartBasis]
      · simp [-psumPartBasis_apply, hallInner_psumPartBasis, hik]
    · by_cases hjk : j = k
      · subst hjk
        simp [-psumPartBasis_apply, hallInner_psumPartBasis, hij]
      · simp [hij, hjk]) x y z

end Rat

/-- **The pairing `⟨f ∗ g, h⟩` is symmetric in its three arguments**: `⟨f, g ∗ h⟩ = ⟨f ∗ g, h⟩`,
which with the commutativity of `∗` and of the Hall inner product gives every permutation. -/
theorem hallInner_internalMul_right (x y z : SymmetricFunction R) :
    hallInner R x (internalMul R y z) = hallInner R (internalMul R x y) z :=
  hallInner_internalMul_right_of_basis (schurBasis R) (fun i j k => by
    have hℤ : hallInner ℤ (schurBasis ℤ i) (internalMul ℤ (schurBasis ℤ j) (schurBasis ℤ k)) =
        hallInner ℤ (internalMul ℤ (schurBasis ℤ i) (schurBasis ℤ j)) (schurBasis ℤ k) :=
      (Int.castRingHom ℚ).injective_int <| by
        rw [← hallInner_map, ← hallInner_map, map_internalMul, map_internalMul,
          hallInner_internalMul_right_rat]
    rw [← map_intCast_schurBasis, ← map_intCast_schurBasis j, ← map_intCast_schurBasis k,
      ← map_internalMul, ← map_internalMul, hallInner_map, hallInner_map, hℤ]) x y z

/-- **The power-sum products are orthogonal idempotents up to scalars for the internal product**:
`p_μ ∗ p_ν = δ_(μν) z_μ p_μ`, over every commutative ring, since `δ(p_ν) = p_ν ⊗ p_ν`. Over `𝔽₂`
it gives `p_((2)) ∗ p_((2)) = 0`, as `z_((2)) = 2`. -/
@[simp]
theorem internalMul_of_stablePsumPart_of_stablePsumPart {n : ℕ} (μ ν : n.Partition) :
    internalMul R (of _ n (stablePsumPart R μ)) (of _ n (stablePsumPart R ν)) =
      if μ = ν then (zPart μ : R) • of _ n (stablePsumPart R μ) else 0 := by
  refine hallInner_injective (LinearMap.ext fun z => ?_)
  rw [internalMul_comm, ← hallInner_internalMul_right, hallInner_comm, hallInner_internalMul,
    internalComul_of_stablePsumPart, LinearMap.BilinForm.tensorDistrib_tmul, hallInner_of_of,
    stableHallInner_stablePsumPart]
  split_ifs with h
  · subst h
    simp [hallInner_comm z, mul_comm]
  · simp

/-- **`hₙ` is the unit of the internal product in degree `n`**: `hₙ ∗ f` is the homogeneous
component of `f` of degree `n`, since `δ(hₙ)` is the Cauchy element. -/
@[simp]
theorem internalMul_of_stableHsymm (n : ℕ) (x : SymmetricFunction R) :
    internalMul R (of _ n (stableHsymm R n)) x = of _ n (x n) := by
  refine hallInner_injective (LinearMap.ext fun z => ?_)
  rw [internalMul_comm, ← hallInner_internalMul_right, internalMul_comm,
    hallInner_internalMul_right, hallInner_internalMul, internalComul_of_stableHsymm,
    stableCauchy_def, map_sum, map_sum, hallInner_of_left, stableHallInner_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [TensorProduct.map_tmul, LinearMap.BilinForm.tensorDistrib_tmul, lof_eq_of,
    hallInner_of_stableSchur_right, hallInner_of_stableSchur_right, smul_eq_mul, mul_comm]

/-- **`eₙ ∗ f` is `ω` of the component of `f` of degree `n`.** On `Λⁿ`, the internal product with
`eₙ` is the involution `ω`. -/
@[simp]
theorem internalMul_of_stableEsymm (n : ℕ) (x : SymmetricFunction R) :
    internalMul R (of _ n (stableEsymm R n)) x = omega R (of _ n (x n)) := by
  rw [← omega_of_stableHsymm, ← omega_internalMul, internalMul_of_stableHsymm]

end SymmetricFunction

end TauCeti

namespace Nat.Partition

open TauCeti TauCeti.SymmetricFunction

variable {n : ℕ}

/-- **The Kronecker coefficients are invariant under rotating their arguments**:
`g(μ, ν, ρ) = g(ν, ρ, μ)`. With `Nat.Partition.kroneckerCoeff_comm` this makes them symmetric in
all three arguments. -/
theorem kroneckerCoeff_rotate (μ ν ρ : n.Partition) :
    μ.kroneckerCoeff ν ρ = ν.kroneckerCoeff ρ μ := by
  rw [kroneckerCoeff_def, kroneckerCoeff_def, ← hallInner_internalMul_right,
    SymmetricFunction.hallInner_comm]

/-- **The Kronecker coefficients with the trivial partition**: `g(μ, ν, (n))` is `1` when `μ = ν`
and `0` otherwise, as `hₙ = s_((n))` is the unit of the internal product. -/
@[simp]
theorem kroneckerCoeff_indiscrete (μ ν : n.Partition) :
    μ.kroneckerCoeff ν (Nat.Partition.indiscrete n) = if μ = ν then 1 else 0 := by
  rw [kroneckerCoeff_def, stableSchur_indiscrete, ← hallInner_internalMul_right, internalMul_comm,
    internalMul_of_stableHsymm, of_eq_same, hallInner_of_of, stableHallInner_stableSchur]

/-- **The Kronecker coefficients with the sign partition**: `g(μ, ν, (1ⁿ))` is `1` when `μ = νᵗ`
and `0` otherwise, as `eₙ = s_((1ⁿ))` acts on `Λⁿ` by the involution `ω`, which sends `s_ν` to
`s_(νᵗ)`. -/
@[simp]
theorem kroneckerCoeff_ones (μ ν : n.Partition) :
    μ.kroneckerCoeff ν (Nat.Partition.ones n) = if μ = ν.conjugate then 1 else 0 := by
  rw [kroneckerCoeff_def, stableSchur_ones, ← hallInner_internalMul_right, internalMul_comm,
    internalMul_of_stableEsymm, of_eq_same, omega_of_stableSchur, hallInner_of_of,
    stableHallInner_stableSchur]

end Nat.Partition

namespace TauCeti

namespace SymmetricFunction

variable {R : Type*} [CommRing R]

/-- **The internal coproduct of a Schur function**: `δ(s_μ) = ∑_(ν, ρ) g(μ, ν, ρ) s_ν ⊗ s_ρ`, the
sum over the partitions `ν` and `ρ` of `n`. -/
theorem internalComul_of_stableSchur {n : ℕ} (μ : n.Partition) :
    internalComul R (of _ n (stableSchur R μ)) = ∑ ν : n.Partition, ∑ ρ : n.Partition,
      (μ.kroneckerCoeff ν ρ : R) • (of _ n (stableSchur R ν) ⊗ₜ[R] of _ n (stableSchur R ρ)) := by
  refine ((schurBasis R).tensorProduct (schurBasis R)).ext_elem fun ⟨α, β⟩ => ?_
  rw [tensorProduct_schurBasis_repr, tensorProduct_schurBasis_repr]
  obtain ⟨k, α⟩ := α
  obtain ⟨l, β⟩ := β
  simp only [schurBasis_apply, map_sum, map_smul, LinearMap.BilinForm.tensorDistrib_tmul,
    smul_eq_mul]
  by_cases hk : k = n
  · subst hk
    by_cases hl : l = k
    · subst hl
      rw [← hallInner_internalMul, hallInner_internalMul_of_stableSchur,
        Nat.Partition.kroneckerCoeff_rotate, Nat.Partition.kroneckerCoeff_rotate β]
      simp [Finsupp.single_apply]
    · rw [tmul_hallInner_internalComul_eq_zero (Or.inr hl)]
      simp [hallInner_of_of_of_ne hl]
  · rw [tmul_hallInner_internalComul_eq_zero (Or.inl hk)]
    simp [hallInner_of_of_of_ne hk]

end SymmetricFunction

end TauCeti
