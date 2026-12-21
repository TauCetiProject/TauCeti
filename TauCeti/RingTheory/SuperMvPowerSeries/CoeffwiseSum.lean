/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.RingTheory.SuperMvPowerSeries.Parity
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Coefficientwise sums of families of power series in supercommuting variables

A family `x : ι → SuperMvPowerSeries par σ` is *coefficientwise summable*
(`TauCeti.SuperMvPowerSeries.CoeffwiseSummable`) when at each monomial `p^J` only finitely many of
its members have a nonzero coefficient. Its *coefficientwise sum*
`TauCeti.SuperMvPowerSeries.coeffwiseSum x` is then the power series whose coefficient at `p^J` is
the finite sum `∑ᶠ i, (x i).coeff J`.

Every coefficient of a product is a finite sum over the splittings of a monomial
(`TauCeti.SuperMvPowerSeries.coeff_mul`), so a product with a fixed power series on either side
preserves coefficientwise summability and distributes over coefficientwise sums
(`TauCeti.SuperMvPowerSeries.coeffwiseSum_mul`, `TauCeti.SuperMvPowerSeries.mul_coeffwiseSum`).

In symplectic field theory the variables are indexed by the good Reeb orbits, of which there may be
infinitely many, and the Poisson bracket sums over all orbits `γ` the products of the derivatives in
`p_γ` and in `q_γ` (Eliashberg–Givental–Hofer, §2.2; Latschev, §2.1). That sum is a coefficientwise
sum: at each monomial only finitely many orbits contribute.

## Main definitions

* `TauCeti.SuperMvPowerSeries.CoeffwiseSummable x`: at each monomial, only finitely many members
  of `x` have a nonzero coefficient.
* `TauCeti.SuperMvPowerSeries.coeffwiseSum x`: the coefficientwise sum of `x`.

## Main results

* `TauCeti.SuperMvPowerSeries.coeffwiseSum_add`, `TauCeti.SuperMvPowerSeries.coeffwiseSum_smul`:
  linearity of the coefficientwise sum.
* `TauCeti.SuperMvPowerSeries.coeffwiseSum_eq_sum`,
  `TauCeti.SuperMvPowerSeries.coeffwiseSum_eq_single`:
  a family with finitely many nonzero members sums to their ordinary sum.
* `TauCeti.SuperMvPowerSeries.coeffwiseSum_mul`, `TauCeti.SuperMvPowerSeries.mul_coeffwiseSum`:
  coefficientwise sums distribute over products.
* `TauCeti.SuperMvPowerSeries.pderiv_coeffwiseSum`, `TauCeti.SuperMvPowerSeries.twist_coeffwiseSum`:
  coefficientwise sums commute with the derivatives in the variables and with the parity twist.
* `TauCeti.SuperMvPowerSeries.coeffwiseSum_mem_parityPiece`: a sum of power series of parity `i`
  has parity `i`.

## References

* Y. Eliashberg, A. Givental and H. Hofer, *Introduction to symplectic field theory*, Geom. Funct.
  Anal. (2000), Special Volume, Part II, 560–673, §2.2.
* J. Latschev, *Remarks on the rational SFT formalism*, arXiv:2212.01814, §2.1.
-/

public section

noncomputable section

open Finset Function

namespace TauCeti

namespace SuperMvPowerSeries

variable {Γ : Type*} {par : Γ → ZMod 2} {R Q : Type*} [CommSemiring R] [Ring Q] [Algebra R Q]
  {σ : Q →ₐ[R] Q} {ι : Type*}

/-- A family of power series is **coefficientwise summable** when at each monomial only finitely
many of its members have a nonzero coefficient. -/
def CoeffwiseSummable (x : ι → SuperMvPowerSeries par σ) : Prop :=
  ∀ J, HasFiniteSupport fun i => (x i).coeff J

theorem coeffwiseSummable_iff {x : ι → SuperMvPowerSeries par σ} :
    CoeffwiseSummable x ↔ ∀ J, HasFiniteSupport fun i => (x i).coeff J :=
  Iff.rfl

/-- The **coefficientwise sum** of a family of power series: its coefficient at `p^J` is
`∑ᶠ i, (x i).coeff J`. This is the sum of the family when it is coefficientwise summable. -/
def coeffwiseSum (x : ι → SuperMvPowerSeries par σ) : SuperMvPowerSeries par σ :=
  ⟨fun J => ∑ᶠ i, (x i).coeff J, fun hJ => by simp [coeff_eq_zero_of_not_oddSquarefree _ hJ]⟩

@[simp]
theorem coeff_coeffwiseSum (x : ι → SuperMvPowerSeries par σ) (J : Γ →₀ ℕ) :
    (coeffwiseSum x).coeff J = ∑ᶠ i, (x i).coeff J :=
  (rfl)

/-! ### Summable families -/

namespace CoeffwiseSummable

variable {x y : ι → SuperMvPowerSeries par σ}

theorem add (hx : CoeffwiseSummable x) (hy : CoeffwiseSummable y) :
    CoeffwiseSummable (x + y) := fun J => by
  simpa only [Pi.add_apply, coeff_add] using (hx J).fun_add (hy J)

theorem neg (hx : CoeffwiseSummable x) : CoeffwiseSummable (-x) := fun J => by
  simpa only [Pi.neg_apply, coeff_neg] using (hx J).fun_neg

theorem sub (hx : CoeffwiseSummable x) (hy : CoeffwiseSummable y) :
    CoeffwiseSummable (x - y) := fun J => by
  simpa only [Pi.sub_apply, coeff_sub] using (hx J).fun_sub (hy J)

theorem smul {S : Type*} [Zero S] [SMulWithZero S Q] (c : ι → S) (hx : CoeffwiseSummable x) :
    CoeffwiseSummable fun i => c i • x i := fun J => by
  simpa only [coeff_smul] using (hx J).fun_smul_right c

theorem const_smul {S : Type*} [SMulZeroClass S Q] (c : S) (hx : CoeffwiseSummable x) :
    CoeffwiseSummable fun i => c • x i := fun J => by
  simpa only [coeff_smul] using (hx J).fun_comp (smul_zero c)

variable [LinearOrder Γ]

/-- A coefficientwise summable family stays summable under the derivative in a variable. -/
protected theorem pderiv (hx : CoeffwiseSummable x) (γ : Γ) :
    CoeffwiseSummable fun i => pderiv par σ γ (x i) := fun J => by
  simpa only [coeff_pderiv] using ((hx _).fun_smul_right fun _ => _).fun_mul_right fun _ => _

/-- A coefficientwise summable family stays summable under the parity twist. -/
protected theorem twist (hx : CoeffwiseSummable x) :
    CoeffwiseSummable fun i => twist par σ (x i) := fun J => by
  simpa only [coeff_twist] using ((hx J).fun_comp (map_zero σ)).fun_smul_right fun _ => _

/-- The coefficient at `J` of a product of two families is summable as soon as the product of the
coefficients of each splitting `(K, L)` of `J` is. -/
private theorem hasFiniteSupport_coeff_mul (J : Γ →₀ ℕ)
    (h : ∀ p : (Γ →₀ ℕ) × (Γ →₀ ℕ),
      HasFiniteSupport fun i => (x i).coeff p.1 * (σ ^ oddDegree par p.1) ((y i).coeff p.2)) :
    HasFiniteSupport fun i => (x i * y i).coeff J := by
  by_cases hJ : OddSquarefree par J
  · simpa only [coeff_mul _ _ hJ] using
      HasFiniteSupport.sum (fun p => (h p).fun_smul_right fun _ => _) (antidiagonal J)
  · simp [HasFiniteSupport, coeff_eq_zero_of_not_oddSquarefree _ hJ]

/-- A coefficientwise summable family stays summable after multiplying it on the left by any
family. -/
theorem mul_left (hy : CoeffwiseSummable y) (x : ι → SuperMvPowerSeries par σ) :
    CoeffwiseSummable fun i => x i * y i := fun J =>
  hasFiniteSupport_coeff_mul J fun p => ((hy p.2).fun_comp (map_zero _)).fun_mul_right fun _ => _

/-- A coefficientwise summable family stays summable after multiplying it on the right by any
family. -/
theorem mul_right (hx : CoeffwiseSummable x) (y : ι → SuperMvPowerSeries par σ) :
    CoeffwiseSummable fun i => x i * y i := fun J =>
  hasFiniteSupport_coeff_mul J fun p => (hx p.1).fun_mul_left fun _ => _

end CoeffwiseSummable

/-! ### Coefficientwise sums -/

section Sum

variable {x y : ι → SuperMvPowerSeries par σ}

theorem coeffwiseSum_add (hx : CoeffwiseSummable x) (hy : CoeffwiseSummable y) :
    coeffwiseSum (fun i => x i + y i) = coeffwiseSum x + coeffwiseSum y := by
  ext J
  exact finsum_add_distrib (hx J) (hy J)

theorem coeffwiseSum_neg (x : ι → SuperMvPowerSeries par σ) :
    coeffwiseSum (fun i => -x i) = -coeffwiseSum x := by
  ext J
  exact finsum_neg_distrib _

theorem coeffwiseSum_sub (hx : CoeffwiseSummable x) (hy : CoeffwiseSummable y) :
    coeffwiseSum (fun i => x i - y i) = coeffwiseSum x - coeffwiseSum y := by
  ext J
  exact finsum_sub_distrib (hx J) (hy J)

theorem coeffwiseSum_smul {S : Type*} [DistribSMul S Q] (c : S) (hx : CoeffwiseSummable x) :
    coeffwiseSum (fun i => c • x i) = c • coeffwiseSum x := by
  ext J
  exact (smul_finsum' c (hx J)).symm

@[simp]
theorem coeffwiseSum_zero : coeffwiseSum (fun _ : ι => (0 : SuperMvPowerSeries par σ)) = 0 := by
  ext J
  simp

/-- A family with finitely many nonzero members sums to their ordinary sum. -/
theorem coeffwiseSum_eq_sum (s : Finset ι) (h : ∀ i ∉ s, x i = 0) :
    coeffwiseSum x = ∑ i ∈ s, x i := by
  ext J
  rw [coeff_coeffwiseSum, coeff_sum, finsum_eq_sum_of_support_subset]
  intro i hi
  by_contra his
  exact mem_support.mp hi (by rw [h i his, coeff_zero])

/-- A family with at most one nonzero member sums to that member. -/
theorem coeffwiseSum_eq_single (i₀ : ι) (h : ∀ i, i ≠ i₀ → x i = 0) : coeffwiseSum x = x i₀ := by
  classical
  rw [coeffwiseSum_eq_sum {i₀} fun i hi => h i (by simpa using hi), sum_singleton]

variable [LinearOrder Γ]

/-- **Coefficientwise sums commute with the derivatives in the variables.** -/
theorem pderiv_coeffwiseSum (hx : CoeffwiseSummable x) (γ : Γ) :
    pderiv par σ γ (coeffwiseSum x) = coeffwiseSum fun i => pderiv par σ γ (x i) := by
  ext J
  rw [coeff_pderiv, coeff_coeffwiseSum, coeff_coeffwiseSum, smul_finsum' _ (hx _),
    mul_finsum' _ _ ((hx _).fun_smul_right fun _ => _)]
  simp only [coeff_pderiv]

/-- **Coefficientwise sums commute with the parity twist.** -/
theorem twist_coeffwiseSum (hx : CoeffwiseSummable x) :
    twist par σ (coeffwiseSum x) = coeffwiseSum fun i => twist par σ (x i) := by
  ext J
  rw [coeff_twist, coeff_coeffwiseSum, coeff_coeffwiseSum, map_finsum σ (hx J),
    smul_finsum' _ ((hx J).fun_comp (map_zero σ))]
  simp only [coeff_twist]

/-- Additive maps of the coefficients, applied after a coefficientwise sum and summed over the
splittings `p` of a monomial, can be applied to each member of the sum first. -/
private theorem sum_antidiagonal_map_finsum (J : Γ →₀ ℕ)
    (φ : (Γ →₀ ℕ) × (Γ →₀ ℕ) → Q →+ Q) {c : (Γ →₀ ℕ) × (Γ →₀ ℕ) → ι → Q}
    (hc : ∀ p, HasFiniteSupport (c p)) :
    ∑ p ∈ antidiagonal J, φ p (∑ᶠ i, c p i) = ∑ᶠ i, ∑ p ∈ antidiagonal J, φ p (c p i) :=
  (sum_congr rfl fun p _ => (φ p).map_finsum (hc p)).trans
    (sum_finsum_comm _ _ fun p _ => (hc p).fun_comp (map_zero (φ p)))

/-- **Coefficientwise sums distribute over products on the right.** -/
theorem coeffwiseSum_mul (hx : CoeffwiseSummable x) (y : SuperMvPowerSeries par σ) :
    coeffwiseSum x * y = coeffwiseSum fun i => x i * y := by
  refine ext_of_oddSquarefree fun J hJ => ?_
  simp only [coeff_mul _ _ hJ, coeff_coeffwiseSum]
  exact sum_antidiagonal_map_finsum J
    (fun p => (DistribSMul.toAddMonoidHom Q ((-1 : ℤˣ) ^ koszulExponent par p.1 p.2)).comp
      (AddMonoidHom.mulRight ((σ ^ oddDegree par p.1) (y.coeff p.2))))
    fun p => hx p.1

/-- **Coefficientwise sums distribute over products on the left.** -/
theorem mul_coeffwiseSum (hx : CoeffwiseSummable x) (y : SuperMvPowerSeries par σ) :
    y * coeffwiseSum x = coeffwiseSum fun i => y * x i := by
  refine ext_of_oddSquarefree fun J hJ => ?_
  simp only [coeff_mul _ _ hJ, coeff_coeffwiseSum]
  exact sum_antidiagonal_map_finsum J
    (fun p => (DistribSMul.toAddMonoidHom Q ((-1 : ℤˣ) ^ koszulExponent par p.1 p.2)).comp
      ((AddMonoidHom.mulLeft (y.coeff p.1)).comp ((σ ^ oddDegree par p.1 : Q →ₐ[R] Q) : Q →+ Q)))
    fun p => hx p.2

end Sum

/-! ### Parity -/

/-- A coefficientwise sum of power series of parity `i` has parity `i`. -/
theorem coeffwiseSum_mem_parityPiece {𝒬 : ZMod 2 → Submodule R Q} [GradedAlgebra 𝒬]
    {x : ι → SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)} {i : ZMod 2}
    (hx : ∀ j, x j ∈ parityPiece par 𝒬 i) : coeffwiseSum x ∈ parityPiece par 𝒬 i :=
  (mem_parityPiece_iff (𝒬 := 𝒬)).mpr fun J =>
    finsum_induction (· ∈ 𝒬 (i - oddDegree par J)) (zero_mem _) (fun _ _ => add_mem)
      fun j => (mem_parityPiece_iff (𝒬 := 𝒬)).mp (hx j) J

end SuperMvPowerSeries

end TauCeti
