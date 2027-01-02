/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Intertwining
public import TauCeti.RepresentationTheory.SU2.ClebschGordan.ThreeJ.Basic
public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Jacobi
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Finset.SumComm
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.Legendre.Orthogonality
import TauCeti.RepresentationTheory.SU2.MatrixElement.Orthogonality

/-!
# The Clebsch–Gordan series

The product of two matrix elements of the unitary models of `SU(2)` of spins `j₁ = d₁ / 2` and
`j₂ = d₂ / 2` is a combination of the matrix elements of the spins `j ≤ j₁ + j₂`, with products
of two Clebsch–Gordan coefficients as weights. Taking traces gives the Clebsch–Gordan series of
the characters, integrating against a third matrix element gives the product of two 3-j
symbols, and restricting to the zonal matrix elements gives the linearization of products of
Legendre polynomials and, with Legendre orthogonality, the integral of three of them.

## Main results

* `TauCeti.SU2.matrixElement_mul_matrixElement`: the Clebsch–Gordan series
  `D^{j₁}_{m₁'m₁} D^{j₂}_{m₂'m₂} = Σ (j₁ m₁' j₂ m₂' | j m') D^j_{m'm} (j₁ m₁ j₂ m₂ | j m)`
  [Edmonds, (4.3.1)], summed over `j ≤ j₁ + j₂`, `m'` and `m`.
* `TauCeti.SU2.matrixElement_mul_matrixElement_eq_sum_threeJ`: the Clebsch–Gordan series
  `D^{j₁}_{m₁'m₁} D^{j₂}_{m₂'m₂} = Σ (2j+1) (j₁ j₂ j; m₁' m₂' m') (j₁ j₂ j; m₁ m₂ m)
  conj D^j_{m'm}` with 3-j symbols.
* `TauCeti.SU2.matrixElement_eq_sum_mul_matrixElement`: the inverse Clebsch–Gordan series
  `D^j_{m'm} = Σ (j₁ m₁' j₂ m₂' | j m') (j₁ m₁ j₂ m₂ | j m) D^{j₁}_{m₁'m₁} D^{j₂}_{m₂'m₂}`.
* `TauCeti.SU2.wignerSmallD_mul_wignerSmallD`: the forward Clebsch–Gordan series for the
  functions `d^j_{m'm}`.
* `TauCeti.SU2.wignerSmallD_eq_sum_mul_wignerSmallD`: the inverse series for the functions
  `d^j_{m'm}`.
* `TauCeti.SU2.character_mul_character`: `χ_{j₁} χ_{j₂} = Σ_j χ_j` over the admissible `j`
  [Wawrzyńczyk, (8.7.2)].
* `TauCeti.SU2.integral_matrixElement_mul_mul_conj`: for the Haar probability measure,
  `∫ D^{j₁}_{m₁'m₁} D^{j₂}_{m₂'m₂} conj D^{j₃}_{m₃'m₃}` is the product of two Clebsch–Gordan
  coefficients divided by `2j₃ + 1` [Wawrzyńczyk, (8.7.8)].
* `TauCeti.SU2.integral_matrixElement_mul_mul`: for the Haar probability measure,
  `∫ D^{j₁}_{m₁'m₁} D^{j₂}_{m₂'m₂} D^{j₃}_{m₃'m₃} = (j₁ j₂ j₃; m₁' m₂' m₃') (j₁ j₂ j₃; m₁ m₂ m₃)`
  [Edmonds, (4.6.2)].
* `TauCeti.SU2.jacobi_mul_jacobi`: `P_{l₁} P_{l₂} = Σ_l (2l + 1) (l₁ l₂ l; 0 0 0)² P_l` for the
  Legendre polynomials `P_l = P_l^{(0,0)}` (DLMF 34.3.19).
* `TauCeti.SU2.integral_jacobi_mul_mul`: `∫_{-1}^{1} P_{l₁} P_{l₂} P_{l₃} = 2 (l₁ l₂ l₃; 0 0 0)²`
  [Edmonds, (4.6.4)] (DLMF 34.3.21).

## Implementation notes

The series is the matrix coefficient of `ContRepresentation.tprod` between two product basis
vectors: the second is expanded in the coupled basis (`tmul_single_eq_sum_coupledVector`), each
coupled vector transforms as a standard basis vector (`tprod_coupledVector`), and its product
coordinates are the Clebsch–Gordan coefficients. The integral of three matrix elements follows by
writing the third as a signed conjugate (`conj_matrixElement`) and using Schur orthogonality.
The integral of three Legendre polynomials integrates the linearization term by term against the
third polynomial (`TauCeti.Real.integral_legP_mul_legP`).

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.3.1), p. 60, (4.3.2), p. 61, (4.6.2), p. 62, and (4.6.4), p. 63.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §8.2.4, (1), p. 507.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, (8.7.2), p. 305,
  and (8.7.7)–(8.7.8), p. 306.
* NIST Digital Library of Mathematical Functions, §34.3, (34.3.19) and (34.3.21),
  <https://dlmf.nist.gov/34.3>.

The statements of `matrixElement_mul_matrixElement`, `character_mul_character` and
`integral_matrixElement_mul_mul`, with these names, follow the prior formalization lean-SFVK of
B. Braams (<https://github.com/bjbraams/lean-SFVK>, Apache-2.0), commit `2a512fe`, file
`SFVK/ClebschGordan/Coupling.lean`. There `character_mul_character` is proved by another route,
through the weights of the maximal torus, and the other two are stated without proof. The Legendre
linearization is `legendrePolynomialP_mul_legendrePolynomialP` in `SFVK/ClebschGordan/ThreeJ.lean`
of the same commit, for the Legendre polynomial of the prior formalization lean-DLMF of B. Braams
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0). It is deduced there from `linearization` in
the lean-DLMF file `DLMF/WignerSymbols/LegendreProducts.lean` (commit `28bd7999`), which specializes
the product formula of the Gegenbauer polynomials. The integral of three Legendre polynomials is
`integral_legendrePolynomialP_mul_mul` in the same lean-SFVK file, also for the lean-DLMF Legendre
polynomial, deduced there from `triple_integral` in the same lean-DLMF file. The proofs here are
new.
-/

noncomputable section

public section

open scoped TensorProduct InnerProductSpace ComplexConjugate
open Finset MeasureTheory

namespace TauCeti.SU2

/-! ### The Clebsch–Gordan series of the matrix elements -/

/-- **The Clebsch–Gordan series** [Edmonds, (4.3.1); Wawrzyńczyk, (8.7.7)]:
`D^{j₁}_{m₁'m₁} D^{j₂}_{m₂'m₂} = Σ_{j m' m} (j₁ m₁' j₂ m₂' | j m') D^j_{m'm} (j₁ m₁ j₂ m₂ | j m)`,
summed over all `j ≤ j₁ + j₂`; the terms of the inadmissible `j` vanish. -/
theorem matrixElement_mul_matrixElement (d₁ d₂ : ℕ) (a₁ b₁ : Fin (d₁ + 1))
    (a₂ b₂ : Fin (d₂ + 1)) (g : SU2) :
    matrixElement d₁ a₁ b₁ g * matrixElement d₂ a₂ b₂ g =
      ∑ d ∈ range (d₁ + d₂ + 1), ∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
        (clebschGordan d₁ d₂ d a₁ a₂ k * clebschGordan d₁ d₂ d b₁ b₂ l : ℝ) *
          matrixElement d k l g := by
  -- the product is the matrix coefficient of the tensor product representation
  have h : matrixElement d₁ a₁ b₁ g * matrixElement d₂ a₂ b₂ g =
      ⟪EuclideanSpace.single a₁ 1 ⊗ₜ[ℂ] EuclideanSpace.single a₂ 1,
        ContRepresentation.tprod (unitaryModel d₁) (unitaryModel d₂) g
          (EuclideanSpace.single b₁ 1 ⊗ₜ[ℂ] EuclideanSpace.single b₂ 1)⟫_ℂ := by
    rw [ContRepresentation.tprod_apply, TensorProduct.mapL_tmul, TensorProduct.inner_tmul,
      matrixElement_def, matrixElement_def]
  rw [h, tmul_single_eq_sum_coupledVector d₁ d₂ b₁ b₂, map_sum, inner_sum, Fintype.sum_sigma]
  simp only [map_smul, tprod_coupledVector, inner_sum, inner_smul_right (𝕜 := ℂ)
    (E := EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1))),
    inner_tmul_coupledVector]
  refine sum_fin_sub_two_mul_eq_sum_range d₁ d₂ (fun d ↦ ∑ l : Fin (d + 1),
    (clebschGordan d₁ d₂ d b₁ b₂ l : ℂ) * ∑ k : Fin (d + 1),
      matrixElement d k l g * clebschGordan d₁ d₂ d a₁ a₂ k) (fun d hd ↦ ?_) |>.trans
    (sum_congr rfl fun d _ ↦ ?_)
  · simp [clebschGordan_eq_zero_of_not_isTriad hd]
  · rw [sum_comm]
    simp only [mul_sum]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
    push_cast
    ring

open scoped _root_.Real in
/-- **The Clebsch–Gordan series with 3-j symbols** [Edmonds, (4.3.2)]:
`D^{j₁}_{m₁'m₁} D^{j₂}_{m₂'m₂} = Σ_{j m' m} (2j + 1) (j₁ j₂ j; m₁' m₂' m') (j₁ j₂ j; m₁ m₂ m)
conj D^j_{m'm}`, summed over all `j ≤ j₁ + j₂`; the terms of the inadmissible `j` vanish. -/
theorem matrixElement_mul_matrixElement_eq_sum_threeJ (d₁ d₂ : ℕ) (a₁ b₁ : Fin (d₁ + 1))
    (a₂ b₂ : Fin (d₂ + 1)) (g : SU2) :
    matrixElement d₁ a₁ b₁ g * matrixElement d₂ a₂ b₂ g =
      ∑ d ∈ range (d₁ + d₂ + 1), ∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
        ((d + 1) * threeJ d₁ d₂ d a₁ a₂ k * threeJ d₁ d₂ d b₁ b₂ l : ℝ) *
          conj (matrixElement d k l g) := by
  rw [matrixElement_mul_matrixElement]
  refine sum_congr rfl fun d _ ↦ ?_
  -- reverse both indices
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (sum_congr rfl fun k _ ↦ ?_)
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (sum_congr rfl fun l _ ↦ ?_)
  have hk : d - (k.rev : ℕ) = k := by rw [Fin.val_rev]; omega
  have hl : d - (l.rev : ℕ) = l := by rw [Fin.val_rev]; omega
  have hs : (-1 : ℝ) ^ ((d₁ + d₂ - d) / 2 + k.rev + d₂) * (-1) ^ ((d₁ + d₂ - d) / 2 + l.rev + d₂) =
      (-1) ^ (k + l : ℕ) := by
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (k + l : ℕ)),
      Fin.val_rev, Fin.val_rev]
    congr 1
    omega
  have hq : √((d : ℝ) + 1) * √((d : ℝ) + 1) = d + 1 := Real.mul_self_sqrt (by positivity)
  rw [Fin.revPerm_apply, Fin.revPerm_apply, conj_matrixElement, ← mul_assoc,
    clebschGordan_eq_threeJ _ _ _ _ _ k.rev.is_le, clebschGordan_eq_threeJ _ _ _ _ _ l.rev.is_le,
    hk, hl]
  have h (x y σ τ : ℝ) : σ * √((d : ℝ) + 1) * x * (τ * √((d : ℝ) + 1) * y) =
      (d + 1) * x * y * (σ * τ) := by linear_combination (x * y * σ * τ) * hq
  rw [h, hs]
  push_cast
  ring

/-- **The Clebsch–Gordan series of the functions `d^j_{m'm}`**, the restriction of
`matrixElement_mul_matrixElement` to the middle Euler factor:
`d^{j₁}_{m₁'m₁}(β) d^{j₂}_{m₂'m₂}(β) = Σ_{j m' m} (j₁ m₁' j₂ m₂' | j m') d^j_{m'm}(β)
(j₁ m₁ j₂ m₂ | j m)`. For an index out of range both sides are `0`. -/
theorem wignerSmallD_mul_wignerSmallD (d₁ d₂ a₁ b₁ a₂ b₂ : ℕ) (β : ℝ) :
    wignerSmallD d₁ a₁ b₁ β * wignerSmallD d₂ a₂ b₂ β =
      ∑ d ∈ range (d₁ + d₂ + 1), ∑ k ∈ range (d + 1), ∑ l ∈ range (d + 1),
        clebschGordan d₁ d₂ d a₁ a₂ k * clebschGordan d₁ d₂ d b₁ b₂ l * wignerSmallD d k l β := by
  by_cases hr : a₁ ≤ d₁ ∧ b₁ ≤ d₁ ∧ a₂ ≤ d₂ ∧ b₂ ≤ d₂
  swap
  · simp only [not_and_or, not_le] at hr
    rcases hr with h | h | h | h
    · simp [wignerSmallD_eq_zero_of_lt_left h, clebschGordan_eq_zero_of_lt_left h]
    · simp [wignerSmallD_eq_zero_of_lt_right h, clebschGordan_eq_zero_of_lt_left h]
    · simp [wignerSmallD_eq_zero_of_lt_left h, clebschGordan_eq_zero_of_lt_right h]
    · simp [wignerSmallD_eq_zero_of_lt_right h, clebschGordan_eq_zero_of_lt_right h]
  have h := matrixElement_mul_matrixElement d₁ d₂ ⟨a₁, by omega⟩ ⟨b₁, by omega⟩ ⟨a₂, by omega⟩
    ⟨b₂, by omega⟩ (eulerMiddle β)
  simp only [matrixElement_eulerMiddle] at h
  refine Complex.ofReal_injective ?_
  push_cast
  rw [h]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Complex.ofReal_mul]

/-- **The inverse Clebsch–Gordan series**, the converse to `matrixElement_mul_matrixElement`:
for an admissible triple `(j₁, j₂, j)`,
`D^j_{m'm} = Σ (j₁ m₁' j₂ m₂' | j m') (j₁ m₁ j₂ m₂ | j m) D^{j₁}_{m₁'m₁} D^{j₂}_{m₂'m₂}`,
summed over all magnetic indices `m₁', m₂', m₁, m₂`. Only the terms with `m₁' + m₂' = m'` and
`m₁ + m₂ = m` are nonzero. -/
theorem matrixElement_eq_sum_mul_matrixElement {d₁ d₂ d : ℕ} (h : IsTriad d₁ d₂ d)
    (k l : Fin (d + 1)) (g : SU2) :
    matrixElement d k l g =
      ∑ a₁ : Fin (d₁ + 1), ∑ a₂ : Fin (d₂ + 1), ∑ b₁ : Fin (d₁ + 1), ∑ b₂ : Fin (d₂ + 1),
        (clebschGordan d₁ d₂ d a₁ a₂ k * clebschGordan d₁ d₂ d b₁ b₂ l : ℝ) *
          (matrixElement d₁ a₁ b₁ g * matrixElement d₂ a₂ b₂ g) := by
  have hL : matrixElement d k l g =
      ⟪coupledVector d₁ d₂ d k,
        ContRepresentation.tprod (unitaryModel d₁) (unitaryModel d₂) g
          (coupledVector d₁ d₂ d l)⟫_ℂ := by
    rw [tprod_coupledVector g l, inner_sum]
    simp only [inner_smul_right (𝕜 := ℂ)
      (E := EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1))),
      inner_coupledVector h k.is_le]
    simp [Fin.val_inj]
  rw [hL, coupledVector_def, coupledVector_def]
  simp only [sum_inner, map_sum, inner_sum, map_smul,
    inner_smul_left (𝕜 := ℂ)
      (E := EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1))),
    inner_smul_right (𝕜 := ℂ)
      (E := EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1))),
    ContRepresentation.tprod_apply, TensorProduct.mapL_tmul, TensorProduct.inner_tmul,
    Complex.conj_ofReal, ← matrixElement_def, mul_sum]
  rw [sum_comm_pairs]
  refine sum_congr rfl fun a₁ _ ↦ sum_congr rfl fun a₂ _ ↦
    sum_congr rfl fun b₁ _ ↦ sum_congr rfl fun b₂ _ ↦ ?_
  push_cast
  ring

/-- **The inverse Clebsch–Gordan series for the functions `d^j_{m'm}`**, the restriction of
`matrixElement_eq_sum_mul_matrixElement` to the middle Euler factor: for an admissible triple
`(j₁, j₂, j)`,
`d^j_{m'm}(β) = Σ (j₁ m₁' j₂ m₂' | j m') (j₁ m₁ j₂ m₂ | j m) d^{j₁}_{m₁'m₁}(β) d^{j₂}_{m₂'m₂}(β)`.
If `k > d` or `l > d`, both sides are `0`. -/
theorem wignerSmallD_eq_sum_mul_wignerSmallD {d₁ d₂ d k l : ℕ} (h : IsTriad d₁ d₂ d) (β : ℝ) :
    wignerSmallD d k l β =
      ∑ a₁ ∈ range (d₁ + 1), ∑ a₂ ∈ range (d₂ + 1), ∑ b₁ ∈ range (d₁ + 1), ∑ b₂ ∈ range (d₂ + 1),
        clebschGordan d₁ d₂ d a₁ a₂ k * clebschGordan d₁ d₂ d b₁ b₂ l *
          (wignerSmallD d₁ a₁ b₁ β * wignerSmallD d₂ a₂ b₂ β) := by
  by_cases hr : k ≤ d ∧ l ≤ d
  swap
  · rcases not_and_or.1 hr with hk | hl
    · simp [wignerSmallD_eq_zero_of_lt_left (not_le.1 hk),
        clebschGordan_eq_zero_of_lt (not_le.1 hk)]
    · simp [wignerSmallD_eq_zero_of_lt_right (not_le.1 hl),
        clebschGordan_eq_zero_of_lt (not_le.1 hl)]
  have hM := matrixElement_eq_sum_mul_matrixElement h ⟨k, by omega⟩ ⟨l, by omega⟩ (eulerMiddle β)
  simp only [matrixElement_eulerMiddle] at hM
  refine Complex.ofReal_injective ?_
  push_cast
  rw [hM, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun a₁ _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun a₂ _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun b₁ _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Complex.ofReal_mul]

/-! ### Characters -/

/-- **The Clebsch–Gordan series of the characters** [Wawrzyńczyk, (8.7.2)]:
`χ_{j₁} χ_{j₂} = Σ_j χ_j`, the sum over the admissible `j`, that is over
`j = |j₁ - j₂|, |j₁ - j₂| + 1, …, j₁ + j₂`. -/
theorem character_mul_character (d₁ d₂ : ℕ) (g : SU2) :
    (∑ i, matrixElement d₁ i i g) * (∑ i, matrixElement d₂ i i g) =
      ∑ d ∈ (range (d₁ + d₂ + 1)).filter (IsTriad d₁ d₂), ∑ i : Fin (d + 1),
        matrixElement d i i g := by
  rw [sum_mul_sum]
  simp only [matrixElement_mul_matrixElement]
  rw [sum_comm_cycle, sum_filter]
  refine sum_congr rfl fun d _ ↦ ?_
  -- the coefficient of `D^j_{kl}` is the sum of the products of two Clebsch–Gordan coefficients
  rw [sum_comm_pairs]
  simp only [← sum_mul, ← Complex.ofReal_sum]
  have ho (k l : Fin (d + 1)) : ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
      clebschGordan d₁ d₂ d i j k * clebschGordan d₁ d₂ d i j l =
        if IsTriad d₁ d₂ d ∧ k = l then 1 else 0 := by
    by_cases hd : IsTriad d₁ d₂ d
    · have h := sum_clebschGordan_mul_clebschGordan hd k.is_le (d' := d) (i' := l)
      simp only [← Fin.sum_univ_eq_sum_range] at h
      simp [h, hd, Fin.val_inj]
    · simp [clebschGordan_eq_zero_of_not_isTriad hd, hd]
  split_ifs with hd <;> simp [ho, hd, apply_ite, ite_mul]

/-! ### Integrals of three matrix elements -/

/-- **The integral of two matrix elements against a conjugate one** [Wawrzyńczyk, (8.7.8);
Vilenkin–Klimyk, §8.2.4, (1)]: for the Haar probability measure,
`∫ D^{j₁}_{m₁'m₁} D^{j₂}_{m₂'m₂} conj D^{j₃}_{m₃'m₃} dg
= (j₁ m₁' j₂ m₂' | j₃ m₃') (j₁ m₁ j₂ m₂ | j₃ m₃) / (2j₃ + 1)`. -/
theorem integral_matrixElement_mul_mul_conj (d₁ d₂ d₃ : ℕ) (a₁ b₁ : Fin (d₁ + 1))
    (a₂ b₂ : Fin (d₂ + 1)) (a₃ b₃ : Fin (d₃ + 1)) :
    ∫ g, matrixElement d₁ a₁ b₁ g * matrixElement d₂ a₂ b₂ g * conj (matrixElement d₃ a₃ b₃ g)
        ∂haarProb SU2 =
      ((clebschGordan d₁ d₂ d₃ a₁ a₂ a₃ * clebschGordan d₁ d₂ d₃ b₁ b₂ b₃ / (d₃ + 1) : ℝ) : ℂ) := by
  have hint (d : ℕ) (k l : Fin (d + 1)) :=
    integrable_matrixElement_mul_conj d d₃ k l a₃ b₃ (haarProb SU2)
  calc _ = ∫ g, ∑ d ∈ range (d₁ + d₂ + 1), ∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
        ((clebschGordan d₁ d₂ d a₁ a₂ k * clebschGordan d₁ d₂ d b₁ b₂ l : ℝ) : ℂ) *
          (matrixElement d k l g * conj (matrixElement d₃ a₃ b₃ g)) ∂haarProb SU2 := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
        simp only [matrixElement_mul_matrixElement, sum_mul, mul_assoc]
    _ = ∑ d ∈ range (d₁ + d₂ + 1), ∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
        ((clebschGordan d₁ d₂ d a₁ a₂ k * clebschGordan d₁ d₂ d b₁ b₂ l : ℝ) : ℂ) *
          ∫ g, matrixElement d k l g * conj (matrixElement d₃ a₃ b₃ g) ∂haarProb SU2 := by
        rw [integral_finsetSum _ fun d _ ↦ integrable_finsetSum _ fun k _ ↦
          integrable_finsetSum _ fun l _ ↦ (hint d k l).const_mul _]
        refine sum_congr rfl fun d _ ↦ ?_
        rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
          (hint d k l).const_mul _]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [integral_finsetSum _ fun l _ ↦ (hint d k l).const_mul _]
        exact sum_congr rfl fun l _ ↦ integral_const_mul _ _
    _ = _ := by
      simp only [integral_matrixElement_mul_conj]
      by_cases hd₃ : d₃ ≤ d₁ + d₂
      swap
      · rw [clebschGordan_eq_zero_of_not_isTriad fun h ↦ hd₃ h.le_add, zero_mul, zero_div,
          Complex.ofReal_zero]
        refine sum_eq_zero fun d hd ↦ sum_eq_zero fun k _ ↦ sum_eq_zero fun l _ ↦ ?_
        rw [ite_eq_right (by rintro ⟨rfl, -⟩; exact absurd (mem_range.1 hd) (by omega)),
          mul_zero]
      rw [sum_eq_single_of_mem d₃ (mem_range.2 (by omega)) fun d _ hd ↦ by simp [hd]]
      simp only [true_and, Fin.val_inj, mul_ite, mul_zero, ite_and]
      rw [Fintype.sum_eq_single a₃ fun k hk ↦ sum_eq_zero fun l _ ↦ by simp [hk],
        Fintype.sum_eq_single b₃ fun l hl ↦ by simp [hl], ite_eq_left rfl, ite_eq_left rfl]
      push_cast
      ring

/-- **The integral of three matrix elements** [Edmonds, (4.6.2)]: for the Haar probability
measure, `∫ D^{j₁}_{m₁'m₁} D^{j₂}_{m₂'m₂} D^{j₃}_{m₃'m₃} dg` is the product of the 3-j symbols
`(j₁ j₂ j₃; m₁' m₂' m₃') (j₁ j₂ j₃; m₁ m₂ m₃)`. -/
theorem integral_matrixElement_mul_mul (d₁ d₂ d₃ : ℕ) (a₁ b₁ : Fin (d₁ + 1))
    (a₂ b₂ : Fin (d₂ + 1)) (a₃ b₃ : Fin (d₃ + 1)) :
    ∫ g, matrixElement d₁ a₁ b₁ g * matrixElement d₂ a₂ b₂ g * matrixElement d₃ a₃ b₃ g
        ∂haarProb SU2 =
      ((threeJ d₁ d₂ d₃ a₁ a₂ a₃ * threeJ d₁ d₂ d₃ b₁ b₂ b₃ : ℝ) : ℂ) := by
  -- the third factor is a signed conjugate matrix element at the reversed indices
  set σ : ℂ := (-1) ^ ((a₃.rev : ℕ) + b₃.rev)
  have hD (g : SU2) : matrixElement d₃ a₃ b₃ g =
      σ * conj (matrixElement d₃ a₃.rev b₃.rev g) := by
    rw [conj_matrixElement, Fin.rev_rev, Fin.rev_rev, ← mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  simp_rw [hD, mul_left_comm _ σ, integral_const_mul, integral_matrixElement_mul_mul_conj]
  have hra : (a₃.rev : ℕ) = d₃ - a₃ := by rw [Fin.val_rev]; omega
  have hrb : (b₃.rev : ℕ) = d₃ - b₃ := by rw [Fin.val_rev]; omega
  have hs : ((-1 : ℝ) ^ ((d₁ + d₃ - d₂) / 2 + 2 * d₃ - a₃) *
      (-1) ^ ((d₁ + d₃ - d₂) / 2 + 2 * d₃ - b₃)) = (-1) ^ ((a₃.rev : ℕ) + b₃.rev) := by
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (R := ℝ)
      (n := (a₃.rev : ℕ) + b₃.rev), hra, hrb]
    congr 1
    omega
  have hq : √(d₃ + 1) * √(d₃ + 1) = d₃ + 1 := Real.mul_self_sqrt (by positivity)
  rw [threeJ_def, threeJ_def, ite_eq_left a₃.is_le, ite_eq_left b₃.is_le, ← hra, ← hrb]
  have hr (x y u v : ℝ) : u / √(d₃ + 1) * x * (v / √(d₃ + 1) * y) =
      x * y * (u * v) / (√(d₃ + 1) * √(d₃ + 1)) := by ring
  rw [hr, hs, hq]
  push_cast
  ring

/-! ### Legendre polynomials -/

/-- **Linearization of products of Legendre polynomials** (DLMF 34.3.19):
`P_{l₁} P_{l₂} = Σ_l (2l + 1) (l₁ l₂ l; 0 0 0)² P_l`, the sum over `l ≤ l₁ + l₂`, for the Legendre
polynomials `P_l = P_l^{(0,0)}`; the terms with `l` outside `|l₁ - l₂| ≤ l` or with `l₁ + l₂ + l`
odd vanish. -/
theorem jacobi_mul_jacobi (l₁ l₂ : ℕ) :
    Polynomial.jacobi (0 : ℝ) 0 l₁ * Polynomial.jacobi (0 : ℝ) 0 l₂ =
      ∑ l ∈ range (l₁ + l₂ + 1),
        ((2 * l + 1 : ℝ) * threeJ (2 * l₁) (2 * l₂) (2 * l) l₁ l₂ l ^ 2) •
          Polynomial.jacobi (0 : ℝ) 0 l := by
  -- both sides agree at `x = cos β` for every `β`, hence on `[-1, 1]`
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Icc_infinite
    (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦ ?_)
  obtain ⟨β, rfl⟩ : ∃ β, Real.cos β = x := ⟨Real.arccos x, Real.cos_arccos hx.1 hx.2⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_finsetSum,
    Polynomial.eval_smul, smul_eq_mul, ← wignerSmallD_two_mul_self]
  rw [wignerSmallD_mul_wignerSmallD,
    sum_range_succ_eq_sum_two_mul fun m _ ↦ sum_eq_zero fun k _ ↦ sum_eq_zero fun l _ ↦ by
      rw [clebschGordan_eq_zero_of_ne (by omega), zero_mul, zero_mul],
    show (2 * l₁ + 2 * l₂) / 2 = l₁ + l₂ by omega]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_eq_single l (fun k _ hk ↦ sum_eq_zero fun l' _ ↦ by
      rw [clebschGordan_eq_zero_of_ne (by omega), zero_mul, zero_mul])
      fun h ↦ absurd (mem_range.2 (by omega)) h,
    sum_eq_single l (fun l' _ hl' ↦ by rw [clebschGordan_eq_zero_of_ne (d := 2 * l) (i := l')
      (by omega), mul_zero, zero_mul]) fun h ↦ absurd (mem_range.2 (by omega)) h,
    clebschGordan_eq_threeJ _ _ _ _ _ (by omega : l ≤ 2 * l), show 2 * l - l = l by omega]
  have hq : √((2 * l : ℕ) + 1) * √((2 * l : ℕ) + 1) = 2 * l + 1 := by
    rw [Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  set σ : ℝ := (-1) ^ ((2 * l₁ + 2 * l₂ - 2 * l) / 2 + l + 2 * l₂)
  have hσ : σ ^ 2 = 1 := by rw [← pow_mul]; exact Even.neg_one_pow ⟨_, mul_two _⟩
  set T := threeJ (2 * l₁) (2 * l₂) (2 * l) l₁ l₂ l
  linear_combination (σ ^ 2 * T ^ 2 * wignerSmallD (2 * l) l l β) * hq +
    (T ^ 2 * wignerSmallD (2 * l) l l β * (2 * l + 1)) * hσ

/-- **The integral of three Legendre polynomials** [Edmonds, (4.6.4)] (DLMF 34.3.21):
`∫_{-1}^{1} P_{l₁}(x) P_{l₂}(x) P_{l₃}(x) dx = 2 (l₁ l₂ l₃; 0 0 0)²` for the Legendre polynomials
`P_l = P_l^{(0,0)}`. In particular the integral vanishes unless `(l₁, l₂, l₃)` satisfies the
triangle inequalities and `l₁ + l₂ + l₃` is even. -/
theorem integral_jacobi_mul_mul (l₁ l₂ l₃ : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.jacobi (0 : ℝ) 0 l₁).eval x *
        (Polynomial.jacobi (0 : ℝ) 0 l₂).eval x * (Polynomial.jacobi (0 : ℝ) 0 l₃).eval x =
      2 * threeJ (2 * l₁) (2 * l₂) (2 * l₃) l₁ l₂ l₃ ^ 2 := by
  -- Legendre orthogonality, `∫_{-1}^{1} P_l P_{l₃} = δ_{l l₃} 2 / (2l₃ + 1)`
  have horth (l : ℕ) : ∫ x in (-1 : ℝ)..1,
      (Polynomial.jacobi (0 : ℝ) 0 l).eval x * (Polynomial.jacobi (0 : ℝ) 0 l₃).eval x =
        if l = l₃ then 2 / (2 * (l₃ : ℝ) + 1) else 0 := by
    simpa [Polynomial.jacobi_zero_zero_eq_shiftedLegendre_comp, Polynomial.eval_comp,
      div_eq_mul_inv, mul_comm] using TauCeti.Real.integral_legP_mul_legP l l₃
  -- expand `P_{l₁} P_{l₂}` by the linearization formula and integrate term by term
  simp_rw [← Polynomial.eval_mul, jacobi_mul_jacobi, Polynomial.eval_mul, Polynomial.eval_finsetSum,
    Polynomial.eval_smul, smul_eq_mul, sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum fun l _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  simp_rw [intervalIntegral.integral_const_mul, horth, mul_ite, mul_zero, sum_ite_eq']
  split_ifs with h
  · field_simp
  · rw [threeJ_eq_zero_of_notMem_support fun h' ↦ h (mem_range.2 (by
      have := h'.1.le_add; omega)), zero_pow two_ne_zero, mul_zero]

end TauCeti.SU2
