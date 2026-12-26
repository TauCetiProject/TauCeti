/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Homogeneous
public import TauCeti.RepresentationTheory.KLR.Parameters.Rescale
public import TauCeti.RingTheory.MvPolynomial.DividedDifference

/-!
# The polynomial in the quiver Hecke braid relation

`TauCeti.KLR.Parameters.braidPolynomial i j` is the polynomial
`(Q i j (u',v) - Q i j (u,v))/(u' - u)` in the three independent variables `u,u',v`.
It is defined without division, over every commutative ring. To use it on three adjacent
strands, substitute `u = y_r`, `u' = y_(r+2)`, and `v = y_(r+1)`.
The construction does not require `Q` to be homogeneous. For homogeneous parameters,
`IsHomogeneous.braidPolynomial` gives the weighted degree of the defect.

The polynomial vanishes for equal or disconnected colours. If the Cartan entry is `-1`,
it is the leading scalar `t i j`. In particular this gives braid defects `1` and `-1` for
the oriented type `A₂` parameters `Q i j = u-v`, `Q j i = v-u`.

Rescaling dot and crossing coordinates gives the corresponding braid-relation identity.
The braid polynomial acquires the additional inverse dot scale of the outside colour,
since its denominator uses a difference of two dots of that colour.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
-/

public section

namespace TauCeti.KLR.Parameters

open _root_.MvPolynomial

variable {I k k' : Type*} [CommRing k] [CommRing k']
  {A : SymmetrizableDatum I} (P : Parameters A k)

/-- The divided difference of `Q i j` entering the braid defect, in variables `u,u',v`. -/
noncomputable def braidPolynomial (i j : I) : MvPolynomial (Fin 3) k :=
  firstDividedDifference (P.Q i j)

/-- The braid polynomial is the first divided difference of the parameter polynomial. -/
theorem braidPolynomial_def (i j : I) :
    P.braidPolynomial i j = firstDividedDifference (P.Q i j) := (rfl)

/-- The braid polynomial is characterized by its exact-quotient identity. -/
theorem braidPolynomial_eq_iff (i j : I) {D : MvPolynomial (Fin 3) k} :
    P.braidPolynomial i j = D ↔
      (X 1 - X 0) * D = rename ![1, 2] (P.Q i j) - rename ![0, 2] (P.Q i j) := by
  rw [braidPolynomial_def]
  exact firstDividedDifference_eq_iff

/-- The defining exact-quotient identity for the braid polynomial. -/
theorem sub_mul_braidPolynomial (i j : I) :
    (X 1 - X 0) * P.braidPolynomial i j =
      rename ![1, 2] (P.Q i j) - rename ![0, 2] (P.Q i j) :=
  sub_mul_firstDividedDifference _

/-- Evaluation at the three strand variables gives the numerator of the braid defect. -/
theorem sub_mul_eval₂_braidPolynomial (i j : I) (f : k →+* k') (u u' v : k') :
    (u' - u) * eval₂ f ![u, u', v] (P.braidPolynomial i j) =
      eval₂ f ![u', v] (P.Q i j) - eval₂ f ![u, v] (P.Q i j) :=
  sub_mul_eval₂_firstDividedDifference _ _ _ _ _

@[simp]
theorem braidPolynomial_self (i : I) : P.braidPolynomial i i = 0 := by
  simp [braidPolynomial]

/-- A pair of disconnected colours has no braid defect. -/
@[simp]
theorem braidPolynomial_of_cartan_eq_zero {i j : I} (h : i ≠ j)
    (hz : A.cartan i j = 0) : P.braidPolynomial i j = 0 := by
  simp [braidPolynomial, Q_of_cartan_eq_zero P h hz]

/-- The monomial formula for the braid polynomial of connected colours. Only the first
leading unit contributes; the second leading term is independent of the first variable. -/
theorem braidPolynomial_of_cartan_ne_zero {i j : I} (h : i ≠ j)
    (hne : A.cartan i j ≠ 0) :
    P.braidPolynomial i j =
      C (P.t i j h : k) *
        (∑ a ∈ Finset.range (edgeDegree A i j), X 1 ^ a * X 0 ^ (edgeDegree A i j - 1 - a)) +
      ∑ p : Fin (edgeDegree A i j), ∑ q : Fin (edgeDegree A j i),
        C (P.s i j h p q) * X 2 ^ (q : ℕ) *
          ∑ a ∈ Finset.range (p : ℕ), X 1 ^ a * X 0 ^ ((p : ℕ) - 1 - a) := by
  classical
  simp [braidPolynomial, Q_of_cartan_ne_zero P h hne, ← monomial_add_single,
    C_mul_X_pow_eq_monomial, firstDividedDifference_monomial]

/-- A linear map on three-variable polynomials which sees only the monomials `X₁ ^ c * X₀ ^ b`
with `b + c = m - 2`, among those with `b + c ≤ m - 2`, picks out the leading unit of the braid
polynomial for `a_ij = 1 - m`. -/
theorem map_braidPolynomial_eq_smul {M : Type*} [AddCommGroup M] [Module k M]
    (Φ : MvPolynomial (Fin 3) k →ₗ[k] M) (z : ℕ → M)
    {i j : I} {m l : ℕ} (hl : l + 2 ≤ m) (ha : A.cartan i j = 1 - m)
    (hΦ : ∀ q c b, b + c + 2 ≤ m →
      Φ (X 2 ^ q * (X 1 ^ c * X 0 ^ b)) = if b = l ∧ c = m - (l + 2) then z q else 0) :
    Φ (P.braidPolynomial i j) = (P.t i j (A.ne_of_cartan_eq_one_sub ha) : k) • z 0 := by
  have hij := A.ne_of_cartan_eq_one_sub ha
  have hdeg := edgeDegree_eq_sub_one_of_cartan_eq_one_sub A ha
  rw [P.braidPolynomial_of_cartan_ne_zero hij (by omega)]
  simp only [← smul_eq_C_mul, smul_mul_assoc, map_add, map_sum, map_smul, hdeg, Finset.mul_sum]
  refine (congrArg₂ (· + ·) ?_ (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
    Finset.sum_eq_zero fun c hc => ?_)).trans (add_zero _)
  · rw [← Finset.smul_sum]
    congr 1
    rw [Finset.sum_eq_single_of_mem (m - (l + 2)) (Finset.mem_range.mpr (by omega))]
    · simpa [show m - 1 - 1 - (m - (l + 2)) = l by omega] using
        hΦ 0 (m - (l + 2)) l (by omega)
    · intro c hc hcl
      have hc := Finset.mem_range.mp hc
      simpa [hcl] using hΦ 0 c (m - 1 - 1 - c) (by omega)
  · have := p.isLt
    have hc := Finset.mem_range.mp hc
    rw [hΦ _ _ _ (by omega), ite_eq_right (by omega), smul_zero]

/-- When `a i j = -1`, the braid polynomial is the first leading unit. -/
@[simp]
theorem braidPolynomial_of_cartan_eq_neg_one {i j : I} (hij : A.cartan i j = -1) :
    P.braidPolynomial i j = C (P.t i j (by rintro rfl; simp at hij) : k) := by
  have h : i ≠ j := by rintro rfl; simp at hij
  rw [braidPolynomial_of_cartan_ne_zero P h (by omega)]
  have hdeg : edgeDegree A i j = 1 := by
    have := natCast_edgeDegree A h
    omega
  have hp (p : Fin (edgeDegree A i j)) : (p : ℕ) = 0 := by
    have := lt_of_lt_of_eq p.isLt hdeg
    omega
  simp [hdeg, hp]

/-- Braid polynomials commute with change of coefficient ring. -/
@[simp]
theorem braidPolynomial_map (f : k →+* k') (i j : I) :
    (P.map f).braidPolynomial i j = MvPolynomial.map f (P.braidPolynomial i j) := by
  simp [braidPolynomial]

/-- The braid polynomial in inverse dot coordinates. Its extra inverse dot scale comes
from dividing by a difference of two variables of colour `i`. -/
theorem braidPolynomial_rescale (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)
    {i j : I} (h : i ≠ j) :
    (P.rescale μ κ).braidPolynomial i j =
      C ((κ i j h : k) * (κ j i h.symm : k) * ↑((μ i)⁻¹)) *
        MvPolynomial.rescale ![(↑((μ i)⁻¹) : k), ↑((μ i)⁻¹), ↑((μ j)⁻¹)]
          (P.braidPolynomial i j) := by
  rw [braidPolynomial_def, Q_rescale P μ κ h,
    firstDividedDifference_C_mul, firstDividedDifference_rescale, ← braidPolynomial_def]
  simp only [map_mul, mul_assoc]

/-- The braid-relation identity in the new dot coordinates, with the necessary
inverse scale of the outside colour. -/
theorem mvPolynomialRescale_braidPolynomial_rescale (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)
    {i j : I} (h : i ≠ j) :
    MvPolynomial.rescale ![(μ i : k), (μ i : k), (μ j : k)]
        ((P.rescale μ κ).braidPolynomial i j) =
      C ((κ i j h : k) * (κ j i h.symm : k) * ↑((μ i)⁻¹)) * P.braidPolynomial i j := by
  rw [braidPolynomial_rescale P μ κ h, map_mul, algHom_C]
  congr 1
  apply MvPolynomial.rescale_rescale_of_mul_eq_one
  intro r
  fin_cases r <;> simp

/-- For homogeneous parameters and connected colours the braid defect has degree
`2dᵢ(-aᵢⱼ - 1)`. For equal or disconnected colours it vanishes.
Variables `u,u',v` have dot degrees `2dᵢ,2dᵢ,2dⱼ`, respectively. -/
theorem IsHomogeneous.braidPolynomial {P : Parameters A k} (hP : P.IsHomogeneous) (i j : I) :
    (P.braidPolynomial i j).IsWeightedHomogeneous
      ![2 * A.symmetrizer i, 2 * A.symmetrizer i, 2 * A.symmetrizer j]
      (2 * (A.symmetrizer i * (edgeDegree A i j - 1))) := by
  by_cases hij : i = j
  · subst j
    simp only [braidPolynomial_self]
    exact isWeightedHomogeneous_zero _ _ _
  by_cases hz : A.cartan i j = 0
  · rw [braidPolynomial_of_cartan_eq_zero P hij hz]
    exact isWeightedHomogeneous_zero _ _ _
  have he := edgeDegree_pos A hij hz
  have hd := two_mul_symmetrizer_mul_edgeDegree A he
  have hQ := hP.Q i j
  rw [hd] at hQ
  exact hQ.firstDividedDifference

/-- The braid polynomial of the homogeneous part of the parameters is the component of the
braid polynomial in its homogeneous degree `2dᵢ(-aᵢⱼ - 1)`, for variable degrees
`2dᵢ,2dᵢ,2dⱼ`. No filteredness is needed. -/
theorem braidPolynomial_homogeneousPart (i j : I) :
    P.homogeneousPart.braidPolynomial i j =
      weightedHomogeneousComponent
        ![2 * A.symmetrizer i, 2 * A.symmetrizer i, 2 * A.symmetrizer j]
        (2 * (A.symmetrizer i * (edgeDegree A i j - 1))) (P.braidPolynomial i j) := by
  by_cases hij : i = j
  · subst j
    simp only [braidPolynomial_self, map_zero]
  by_cases hz : A.cartan i j = 0
  · simp only [braidPolynomial_of_cartan_eq_zero _ hij hz, map_zero]
  have he := edgeDegree_pos A hij hz
  have hd := two_mul_symmetrizer_mul_edgeDegree A he
  rw [braidPolynomial_def, braidPolynomial_def, Q_homogeneousPart, hd,
    firstDividedDifference_weightedHomogeneousComponent]

-- The two orientations in type A₂ give opposite braid defects.
example {i j : I} (h : i ≠ j) (hij : A.cartan i j = -1) (hji : A.cartan j i = -1)
    (htij : P.t i j h = 1) (htji : P.t j i (Ne.symm h) = -1) :
    P.braidPolynomial i j = 1 ∧ P.braidPolynomial j i = -1 := by
  simp [P.braidPolynomial_of_cartan_eq_neg_one hij,
    P.braidPolynomial_of_cartan_eq_neg_one hji, htij, htji]

end TauCeti.KLR.Parameters
