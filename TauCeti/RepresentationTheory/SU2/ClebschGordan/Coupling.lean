/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Orthogonality
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# The orthonormal coupled basis

The coupled vector of spin `d / 2` and magnetic index `i` is the sum of the product basis
vectors weighted by the real Clebsch–Gordan coefficients. The orthogonality relations for
these coefficients give an orthonormal basis of the algebraic tensor product of the two
Euclidean model spaces. Its coordinate map is the unitary change from product coordinates to
coupled coordinates; in particular, it supplies the expansion of any tensor in coupled vectors.

The admissible spins are indexed without repetition by `k ≤ min d₁ d₂`, with
`d = d₁ + d₂ - 2k`. This file concerns the vectors and their inner products; their transformation
under the group action is a separate assertion.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (3.5.1)–(3.5.4), pp. 37–38.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §8.1.2, (4)–(6), p. 500.
-/

noncomputable section

public section

open scoped TensorProduct InnerProductSpace
open Finset

namespace TauCeti.SU2

/-- The coupled vector of spin `d / 2` and magnetic number `i - d / 2`, in the tensor product
of the unitary model spaces of spins `d₁ / 2` and `d₂ / 2` [Edmonds, (3.5.1)]. -/
def coupledVector (d₁ d₂ d i : ℕ) :
    EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1)) :=
  ∑ i₁ : Fin (d₁ + 1), ∑ i₂ : Fin (d₂ + 1),
    (clebschGordan d₁ d₂ d i₁ i₂ i : ℂ) •
      (EuclideanSpace.single i₁ 1 ⊗ₜ[ℂ] EuclideanSpace.single i₂ 1)

/-- The product-coordinate expansion of a coupled vector. -/
theorem coupledVector_def (d₁ d₂ d i : ℕ) :
    coupledVector d₁ d₂ d i =
      ∑ i₁ : Fin (d₁ + 1), ∑ i₂ : Fin (d₂ + 1),
        (clebschGordan d₁ d₂ d i₁ i₂ i : ℂ) •
          (EuclideanSpace.single i₁ 1 ⊗ₜ[ℂ] EuclideanSpace.single i₂ 1) := (rfl)

/-- A coupled vector has the Clebsch–Gordan coefficients as its product coordinates. -/
@[simp] theorem inner_tmul_coupledVector (d₁ d₂ d i : ℕ)
    (i₁ : Fin (d₁ + 1)) (i₂ : Fin (d₂ + 1)) :
    ⟪EuclideanSpace.single i₁ 1 ⊗ₜ[ℂ] EuclideanSpace.single i₂ 1,
      coupledVector d₁ d₂ d i⟫_ℂ = clebschGordan d₁ d₂ d i₁ i₂ i := by
  rw [coupledVector_def]
  simp only [inner_sum, inner_smul_right (𝕜 := ℂ)
    (E := EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1)))]
  simp [TensorProduct.inner_tmul, EuclideanSpace.inner_single_left, PiLp.single_apply]

/-- Inadmissible coupled spins give the zero vector. -/
theorem coupledVector_eq_zero_of_not_isTriad {d₁ d₂ d : ℕ} (h : ¬IsTriad d₁ d₂ d) (i : ℕ) :
    coupledVector d₁ d₂ d i = 0 := by
  simp [coupledVector_def, clebschGordan_eq_zero_of_not_isTriad h]

/-- A magnetic index above the coupled spin gives the zero vector. -/
theorem coupledVector_eq_zero_of_lt {d₁ d₂ d i : ℕ} (h : d < i) :
    coupledVector d₁ d₂ d i = 0 := by
  simp [coupledVector_def, clebschGordan_eq_zero_of_lt h]

/-- The coupled vectors are orthonormal on admissible spins and magnetic indices
[Edmonds, (3.5.4)]. The second vector may have arbitrary natural indices. -/
theorem inner_coupledVector {d₁ d₂ d d' i i' : ℕ} (hd : IsTriad d₁ d₂ d) (hi : i ≤ d) :
    ⟪coupledVector d₁ d₂ d i, coupledVector d₁ d₂ d' i'⟫_ℂ =
      if d = d' ∧ i = i' then 1 else 0 := by
  nth_rw 1 [coupledVector_def]
  simp only [sum_inner, inner_smul_left (𝕜 := ℂ)
    (E := EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1))),
    inner_tmul_coupledVector, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have hsum := congrArg Complex.ofReal (sum_clebschGordan_mul_clebschGordan hd hi
    (d' := d') (i' := i'))
  simp only [← Fin.sum_univ_eq_sum_range] at hsum
  simpa only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using hsum

/-- The coupled vectors of an admissible spin have norm `1`. -/
theorem norm_coupledVector {d₁ d₂ d i : ℕ} (h : IsTriad d₁ d₂ d) (hi : i ≤ d) :
    ‖coupledVector d₁ d₂ d i‖ = 1 := by
  have hin : ⟪coupledVector d₁ d₂ d i, coupledVector d₁ d₂ d i⟫_ℂ = 1 := by
    simp [inner_coupledVector h hi]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hin]
  simp

/-- The coupled basis index: an admissible spin `d₁ + d₂ - 2k` and a magnetic index in that
spin. The parametrization by `k` lists every admissible spin exactly once. -/
abbrev CoupledIndex (d₁ d₂ : ℕ) :=
  (k : Fin (min d₁ d₂ + 1)) × Fin (d₁ + d₂ - 2 * (k : ℕ) + 1)

/-- The family of coupled vectors indexed by admissible spins is orthonormal. -/
theorem orthonormal_coupledVector (d₁ d₂ : ℕ) :
    Orthonormal ℂ (fun p : CoupledIndex d₁ d₂ ↦
      coupledVector d₁ d₂ (d₁ + d₂ - 2 * (p.1 : ℕ)) p.2) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [inner_coupledVector (isTriad_sub_two_mul p.1) (by omega)]
  congr 1
  apply propext
  constructor
  · rintro ⟨hd, hi⟩
    have hk : p.1 = q.1 := by
      simpa using (isTriad_sub_two_mul p.1).index_eq_of_eq hd.symm
    exact Sigma.ext hk ((Fin.heq_ext_iff (congrArg (· + 1) hd)).2 hi)
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- The number of coupled basis indices is the dimension of the product space. -/
theorem card_coupledIndex (d₁ d₂ : ℕ) :
    Fintype.card (CoupledIndex d₁ d₂) = (d₁ + 1) * (d₂ + 1) := by
  simp only [CoupledIndex, Fintype.card_sigma, Fintype.card_fin]
  simpa only [← Fin.sum_univ_eq_sum_range] using sum_range_min_add_one_sub_two_mul d₁ d₂

/-- The admissible coupled vectors span the entire tensor product [Edmonds, (3.5.2)]. -/
theorem span_coupledVector (d₁ d₂ : ℕ) :
    Submodule.span ℂ (Set.range (fun p : CoupledIndex d₁ d₂ ↦
      coupledVector d₁ d₂ (d₁ + d₂ - 2 * (p.1 : ℕ)) p.2)) = ⊤ := by
  have hcard : Fintype.card (CoupledIndex d₁ d₂) =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ]
        EuclideanSpace ℂ (Fin (d₂ + 1))) := by
    rw [card_coupledIndex, Module.finrank_tensorProduct]
    simp
  simpa using (basisOfOrthonormalOfCardEqFinrank (orthonormal_coupledVector d₁ d₂) hcard).span_eq

/-- The orthonormal coupled basis of the tensor product of the two unitary model spaces.
Its coordinate map `repr` is the unitary change to coupled coordinates. -/
def coupledBasis (d₁ d₂ : ℕ) : OrthonormalBasis (CoupledIndex d₁ d₂) ℂ
    (EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1))) :=
  OrthonormalBasis.mk (orthonormal_coupledVector d₁ d₂) (span_coupledVector d₁ d₂).ge

/-- The basis vector at an admissible index is the corresponding coupled vector. -/
@[simp] theorem coupledBasis_apply (d₁ d₂ : ℕ) (p : CoupledIndex d₁ d₂) :
    coupledBasis d₁ d₂ p = coupledVector d₁ d₂ (d₁ + d₂ - 2 * (p.1 : ℕ)) p.2 := by
  simp [coupledBasis]

/-- The coupled coordinate of a product basis vector is its Clebsch–Gordan coefficient. -/
@[simp] theorem coupledBasis_repr_tmul_single (d₁ d₂ : ℕ) (p : CoupledIndex d₁ d₂)
    (i₁ : Fin (d₁ + 1)) (i₂ : Fin (d₂ + 1)) :
    (coupledBasis d₁ d₂).repr
        (EuclideanSpace.single i₁ 1 ⊗ₜ[ℂ] EuclideanSpace.single i₂ 1) p =
      clebschGordan d₁ d₂ (d₁ + d₂ - 2 * (p.1 : ℕ)) i₁ i₂ p.2 := by
  rw [OrthonormalBasis.repr_apply_apply, coupledBasis_apply, ← inner_conj_symm]
  simp

/-- The inverse Clebsch–Gordan expansion: every product basis vector is the sum of coupled
vectors weighted by the same real coefficients [Edmonds, (3.5.2)]. -/
theorem tmul_single_eq_sum_coupledVector (d₁ d₂ : ℕ)
    (i₁ : Fin (d₁ + 1)) (i₂ : Fin (d₂ + 1)) :
    EuclideanSpace.single i₁ 1 ⊗ₜ[ℂ] EuclideanSpace.single i₂ 1 =
      ∑ p : CoupledIndex d₁ d₂,
        (clebschGordan d₁ d₂ (d₁ + d₂ - 2 * (p.1 : ℕ)) i₁ i₂ p.2 : ℂ) •
          coupledVector d₁ d₂ (d₁ + d₂ - 2 * (p.1 : ℕ)) p.2 := by
  simpa using ((coupledBasis d₁ d₂).sum_repr
    (EuclideanSpace.single i₁ 1 ⊗ₜ[ℂ] EuclideanSpace.single i₂ 1)).symm

end TauCeti.SU2
