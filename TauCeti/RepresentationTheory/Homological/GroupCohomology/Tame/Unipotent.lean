/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Tame.Resolution
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.LinearAlgebra.SymmetricPower.Derivation
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.End.Exponential
import TauCeti.LinearAlgebra.End.Nilpotent.Basic
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.SymmetricPower.FinTwo
import TauCeti.LinearAlgebra.TensorProduct.Intersection
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Cohomology of `ℤ²` with unipotent coefficients

The tame group with `q = 1` has the presentation `⟨F, τ | F τ F⁻¹ = τ⟩`, so it is `ℤ²`. Let `M` and
`M'` be two-dimensional vector spaces over a field `K` of characteristic zero, with nonzero
nilpotent endomorphisms `N` and `N'`. Let `ℤ²` act on `Symⁿ M ⊗ Symᵐ M'` with `τ` acting by
`Symⁿ (1 + a N) ⊗ Symᵐ (1 + b N')` and `F` by `Symⁿ (1 + c N) ⊗ Symᵐ (1 + d N')`. If
`a d - b c ≠ 0`, the cohomology has dimensions `1, 2, 1` in degrees `0, 1, 2`, and it vanishes from
degree three on by `TauCeti.TameCohomology.isZero_groupCohomology_add_three`.

This is the cohomology of a cusp torus of a neat Bianchi group with coefficients in
`Eₙ = Symⁿ ℂ² ⊗ conj Symⁿ ℂ²`: the unipotent stabilizer of the cusp is a lattice `ℤ ω₁ + ℤ ω₂` in
`ℂ`, and `ω` acts by `Symⁿ (1 + ω N) ⊗ Symⁿ (1 + conj ω N)` for the raising operator `N`. The
determinant `ω₁ conj ω₂ - conj ω₁ ω₂` is nonzero because `ω₁` and `ω₂` are linearly independent
over `ℝ` (`TauCeti.linearIndependent_pair_iff_mul_conj_sub_conj_mul_ne_zero`).

The proof follows the Koszul complex of the two generators, which computes the cohomology of the
tame group by `TauCeti.TameCohomology.groupCohomologyIso₂` and
`TauCeti.TameCohomology.ker_d₀`. Since `1 + r N` is the exponential of `r N`, the operator
`Symⁿ (1 + a N) ⊗ Symᵐ (1 + b N')` is the exponential of `a X + b Y` for the commuting nilpotent
operators `X = D ⊗ 1` and `Y = 1 ⊗ D'`, where `D` and `D'` are the derivations induced by `N` and
`N'`; subtracting one keeps kernels and ranges. Since `a d - b c ≠ 0`, the common kernel of the
two generators and the sum of their ranges are those of `X` and `Y`. The common kernel and the
cokernel of the joint range are tensor products of those of `D` and `D'`, which are lines
(`TauCeti.finrank_ker_differential_eq_one`,
`TauCeti.finrank_quotient_range_differential_eq_one`). The Euler characteristic of the tame
group is zero, which gives degree one.

## Main results

* `TauCeti.TameCohomology.finrank_H0_eq_one_of_unipotent`,
  `TauCeti.TameCohomology.finrank_H1_eq_two_of_unipotent` and
  `TauCeti.TameCohomology.finrank_H2_eq_one_of_unipotent`: the cohomology has dimensions `1, 2, 1`.
* `TauCeti.TameCohomology.finrank_H0_eq_one_of_unipotent_of_linearIndependent`,
  `TauCeti.TameCohomology.finrank_H1_eq_two_of_unipotent_of_linearIndependent` and
  `TauCeti.TameCohomology.finrank_H2_eq_one_of_unipotent_of_linearIndependent`: the Bianchi case,
  with `a, b, c, d = ω₁, conj ω₁, ω₂, conj ω₂` for complex numbers `ω₁`, `ω₂` linearly independent
  over `ℝ`.

## References

* T. Finis, F. Grunewald and P. Tirao, *The cohomology of lattices in `SL(2, ℂ)`*, Experiment.
  Math. 19 (2010), Section 1, equations (1.2)–(1.8).
* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Ann. of Math. (2) 200 (2024),
  123–152, arXiv:2201.11190v2, Corollary 1.3 and equation (2).
-/

public section

open Module SymmetricPower LinearMap TensorProduct

namespace TauCeti.TameCohomology

open _root_.groupCohomology GraphOfGroups

universe u

section Field

variable {K Γ M M' : Type u} [Field K] [CharZero K] [Group Γ] [AddCommGroup M] [Module K M]
  [AddCommGroup M'] [Module K M'] {N : End K M} {N' : End K M'}

/-- On `Symⁿ M ⊗ Symᵐ M'`, the operator `Symⁿ (1 + a N) ⊗ Symᵐ (1 + b N') - 1` has the kernel and
the range of `a D ⊗ 1 + b 1 ⊗ D'`, for the derivations `D` and `D'` induced by `N` and `N'`. -/
private theorem ker_range_map_one_add_smul_sub_one (hM : finrank K M = 2)
    (hM' : finrank K M' = 2) (hN : IsNilpotent N) (hN' : IsNilpotent N') (n m : ℕ) (a b : K) :
    ker (TensorProduct.map (map (ι := Fin n) (1 + a • N)) (map (ι := Fin m) (1 + b • N')) - 1) =
        ker (a • (differential K M n N).rTensor (Sym[K]^m M') +
          b • (differential K M' m N').lTensor (Sym[K]^n M)) ∧
      range (TensorProduct.map (map (ι := Fin n) (1 + a • N)) (map (ι := Fin m) (1 + b • N')) -
          1) =
        range (a • (differential K M n N).rTensor (Sym[K]^m M') +
          b • (differential K M' m N').lTensor (Sym[K]^n M)) := by
  let : Module ℚ M := Module.compHom M (algebraMap ℚ K)
  let : Module ℚ M' := Module.compHom M' (algebraMap ℚ K)
  let : Module ℚ (Sym[K]^n M) := Module.compHom _ (algebraMap ℚ K)
  let : Module ℚ (Sym[K]^m M') := Module.compHom _ (algebraMap ℚ K)
  let : Module ℚ (Sym[K]^n M ⊗[K] Sym[K]^m M') := Module.compHom _ (algebraMap ℚ K)
  have : FiniteDimensional K M := Module.finite_of_finrank_eq_succ hM
  have : FiniteDimensional K M' := Module.finite_of_finrank_eq_succ hM'
  -- On a plane, `1 + r N` is the exponential of `r N`, because `N ^ 2 = 0`.
  have hexp : IsNilpotent.exp (a • N) = 1 + a • N :=
    IsNilpotent.exp_eq_one_add_of_sq_eq_zero
      (by rw [smul_pow, End.pow_eq_zero_of_finrank_le N hN hM.le, smul_zero])
  have hexp' : IsNilpotent.exp (b • N') = 1 + b • N' :=
    IsNilpotent.exp_eq_one_add_of_sq_eq_zero
      (by rw [smul_pow, End.pow_eq_zero_of_finrank_le N' hN' hM'.le, smul_zero])
  have hP := (isNilpotent_differential n hN).smul a
  have hQ := (isNilpotent_differential m hN').smul b
  have hPQ : IsNilpotent (a • (differential K M n N).rTensor (Sym[K]^m M') +
      b • (differential K M' m N').lTensor (Sym[K]^n M)) := by
    rw [← rTensor_smul, ← lTensor_smul]
    exact (End.commute_rTensor_lTensor _ _).isNilpotent_add
      (hP.map (End.rTensorAlgHom K _ (Sym[K]^m M'))) (hQ.map (End.lTensorAlgHom K _ (Sym[K]^n M)))
  rw [← hexp, ← hexp', map_exp (hN.smul a), map_exp (hN'.smul b), map_smul, map_smul,
    hP.tensorProduct_map_exp hQ, ← rTensor_smul, ← lTensor_smul]
  simpa using ⟨End.ker_pow_exp_sub_one _ hPQ 1, End.range_pow_exp_sub_one _ hPQ 1⟩

variable (e : PresentedGroup {baumslagSolitarRelator ((1 : ℕ) : ℤ) 1} ≃* Γ) {n m : ℕ}
  (ρ : Representation K Γ (Sym[K]^n M ⊗[K] Sym[K]^m M')) {a b c d : K}

/-- If `a d - b c ≠ 0`, the two generators `τ - 1` and `F - 1` have the common kernel and the
joint range of `D ⊗ 1` and `1 ⊗ D'`. -/
private theorem ker_inf_ker_eq_and_range_sup_range_eq (hM : finrank K M = 2)
    (hM' : finrank K M' = 2) (hN : IsNilpotent N) (hN' : IsNilpotent N') (hdet : a * d - b * c ≠ 0)
    (hτ : ρ (e (.of false)) = TensorProduct.map (map (1 + a • N)) (map (1 + b • N')))
    (hF : ρ (e (.of true)) = TensorProduct.map (map (1 + c • N)) (map (1 + d • N'))) :
    ker (ρ (e (.of false)) - 1) ⊓ ker (ρ (e (.of true)) - 1) =
        ker ((differential K M n N).rTensor (Sym[K]^m M')) ⊓
          ker ((differential K M' m N').lTensor (Sym[K]^n M)) ∧
      range (ρ (e (.of false)) - 1) ⊔ range (ρ (e (.of true)) - 1) =
        range ((differential K M n N).rTensor (Sym[K]^m M')) ⊔
          range ((differential K M' m N').lTensor (Sym[K]^n M)) := by
  obtain ⟨hk₁, hr₁⟩ := ker_range_map_one_add_smul_sub_one hM hM' hN hN' n m a b
  obtain ⟨hk₂, hr₂⟩ := ker_range_map_one_add_smul_sub_one hM hM' hN hN' n m c d
  rw [hτ, hF, hk₁, hk₂, hr₁, hr₂]
  exact ⟨ker_smul_add_smul_inf_ker_smul_add_smul _ _ (Ne.isUnit hdet),
    range_smul_add_smul_sup_range_smul_add_smul _ _ (Ne.isUnit hdet)⟩

/-- **`H⁰` of `ℤ²` with unipotent coefficients is a line.** Let `τ` act on `Symⁿ M ⊗ Symᵐ M'` by
`Symⁿ (1 + a N) ⊗ Symᵐ (1 + b N')` and `F` by `Symⁿ (1 + c N) ⊗ Symᵐ (1 + d N')`, for nonzero
nilpotent endomorphisms `N`, `N'` of planes and `a d - b c ≠ 0`. Then the invariants form a line. -/
theorem finrank_H0_eq_one_of_unipotent (hM : finrank K M = 2) (hM' : finrank K M' = 2)
    (hN : IsNilpotent N) (hN0 : N ≠ 0) (hN' : IsNilpotent N') (hN'0 : N' ≠ 0)
    (hdet : a * d - b * c ≠ 0)
    (hτ : ρ (e (.of false)) = TensorProduct.map (map (1 + a • N)) (map (1 + b • N')))
    (hF : ρ (e (.of true)) = TensorProduct.map (map (1 + c • N)) (map (1 + d • N'))) :
    finrank K (H0 (Rep.of ρ)) = 1 := by
  have h₀ : finrank K (H0 (Rep.of ρ)) = finrank K ρ.invariants :=
    (H0Iso (Rep.of ρ)).toLinearEquiv.finrank_eq
  have h₁ : ρ.invariants = ker (ρ (e (.of false)) - 1) ⊓ ker (ρ (e (.of true)) - 1) := by
    rw [← ker_prod, ← ker_d₀ (Rep.of ρ) (closure_pair_eq_top e)]
    ext
    simp
  rw [h₀, h₁, (ker_inf_ker_eq_and_range_sup_range_eq e ρ hM hM' hN hN' hdet hτ hF).1,
    finrank_ker_rTensor_inf_ker_lTensor, finrank_ker_differential_eq_one hM hN hN0,
    finrank_ker_differential_eq_one hM' hN' hN'0]

/-- **`H²` of `ℤ²` with unipotent coefficients is a line.** With the action of
`TauCeti.TameCohomology.finrank_H0_eq_one_of_unipotent`, the cokernel of the joint range of
`τ - 1` and `F - 1` is a line. -/
theorem finrank_H2_eq_one_of_unipotent (hM : finrank K M = 2) (hM' : finrank K M' = 2)
    (hN : IsNilpotent N) (hN0 : N ≠ 0) (hN' : IsNilpotent N') (hN'0 : N' ≠ 0)
    (hdet : a * d - b * c ≠ 0)
    (hτ : ρ (e (.of false)) = TensorProduct.map (map (1 + a • N)) (map (1 + b • N')))
    (hF : ρ (e (.of true)) = TensorProduct.map (map (1 + c • N)) (map (1 + d • N'))) :
    finrank K (H2 (Rep.of ρ)) = 1 := by
  have : FiniteDimensional K M := Module.finite_of_finrank_eq_succ hM
  have : FiniteDimensional K M' := Module.finite_of_finrank_eq_succ hM'
  have h₂ : finrank K (H2 (Rep.of ρ)) =
      finrank K (_ ⧸ range (d₁ 1 (ρ (e (.of true))) (ρ (e (.of false))))) :=
    (groupCohomologyIso₂ e (Rep.of ρ)).toLinearEquiv.finrank_eq
  have hrel : ρ (e (.of true)) * ρ (e (.of false)) = ρ (e (.of false)) ^ 1 * ρ (e (.of true)) := by
    rw [← map_pow, ← map_mul ρ, ← map_mul ρ, of_true_mul_of_false e]
  have hrange : range (d₁ 1 (ρ (e (.of true))) (ρ (e (.of false)))) =
      range (ρ (e (.of false)) - 1) ⊔ range (ρ (e (.of true)) - 1) := by
    rw [range_d₁ (ρ.apply_bijective _).2 hrel]
    congr 1
    · rw [← range_neg]
      congr 1
      exact neg_sub (1 : End K (Sym[K]^n M ⊗[K] Sym[K]^m M')) _
    · exact congrArg (fun f ↦ range (_ - f)) Nat.cast_one
  rw [h₂, hrange, (ker_inf_ker_eq_and_range_sup_range_eq e ρ hM hM' hN hN' hdet hτ hF).2,
    finrank_quotient_range_rTensor_sup_range_lTensor,
    finrank_quotient_range_differential_eq_one hM hN hN0,
    finrank_quotient_range_differential_eq_one hM' hN' hN'0]

/-- **`H¹` of `ℤ²` with unipotent coefficients is a plane.** With the action of
`TauCeti.TameCohomology.finrank_H0_eq_one_of_unipotent`, `H¹` has dimension two, since the Euler
characteristic is zero. -/
theorem finrank_H1_eq_two_of_unipotent (hM : finrank K M = 2) (hM' : finrank K M' = 2)
    (hN : IsNilpotent N) (hN0 : N ≠ 0) (hN' : IsNilpotent N') (hN'0 : N' ≠ 0)
    (hdet : a * d - b * c ≠ 0)
    (hτ : ρ (e (.of false)) = TensorProduct.map (map (1 + a • N)) (map (1 + b • N')))
    (hF : ρ (e (.of true)) = TensorProduct.map (map (1 + c • N)) (map (1 + d • N'))) :
    finrank K (H1 (Rep.of ρ)) = 2 := by
  have : FiniteDimensional K M := Module.finite_of_finrank_eq_succ hM
  have : FiniteDimensional K M' := Module.finite_of_finrank_eq_succ hM'
  have : FiniteDimensional K (Rep.of ρ) :=
    inferInstanceAs (FiniteDimensional K (Sym[K]^n M ⊗[K] Sym[K]^m M'))
  rw [← finrank_H0_add_finrank_H2 e,
    finrank_H0_eq_one_of_unipotent e ρ hM hM' hN hN0 hN' hN'0 hdet hτ hF,
    finrank_H2_eq_one_of_unipotent e ρ hM hM' hN hN0 hN' hN'0 hdet hτ hF]

end Field

section Bianchi

open ComplexConjugate

variable {Γ M M' : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  {N : End ℂ M} {N' : End ℂ M'} {n m : ℕ}
  (e : PresentedGroup {baumslagSolitarRelator ((1 : ℕ) : ℤ) 1} ≃* Γ)
  (ρ : Representation ℂ Γ (Sym[ℂ]^n M ⊗[ℂ] Sym[ℂ]^m M')) {ω₁ ω₂ : ℂ}

/-- **`H⁰` of a Bianchi cusp torus.** Let `ω₁`, `ω₂` be complex numbers, linearly independent over
`ℝ`, and let `τ` act on `Symⁿ M ⊗ Symᵐ M'` by `Symⁿ (1 + ω₁ N) ⊗ Symᵐ (1 + conj ω₁ N')` and `F`
by `Symⁿ (1 + ω₂ N) ⊗ Symᵐ (1 + conj ω₂ N')`. Then the invariants form a line. For `m = n`, this
is the cohomology of the coefficient system `Eₙ` on a cusp torus with periods `ω₁`, `ω₂`. -/
theorem finrank_H0_eq_one_of_unipotent_of_linearIndependent (hω : LinearIndependent ℝ ![ω₁, ω₂])
    (hM : finrank ℂ M = 2) (hM' : finrank ℂ M' = 2)
    (hN : IsNilpotent N) (hN0 : N ≠ 0) (hN' : IsNilpotent N') (hN'0 : N' ≠ 0)
    (hτ : ρ (e (.of false)) = TensorProduct.map (map (1 + ω₁ • N)) (map (1 + conj ω₁ • N')))
    (hF : ρ (e (.of true)) = TensorProduct.map (map (1 + ω₂ • N)) (map (1 + conj ω₂ • N'))) :
    finrank ℂ (H0 (Rep.of ρ)) = 1 :=
  finrank_H0_eq_one_of_unipotent e ρ hM hM' hN hN0 hN' hN'0
    (linearIndependent_pair_iff_mul_conj_sub_conj_mul_ne_zero.1 hω) hτ hF

/-- **`H¹` of a Bianchi cusp torus.** With the action of
`TauCeti.TameCohomology.finrank_H0_eq_one_of_unipotent_of_linearIndependent`, `H¹` has dimension
two. -/
theorem finrank_H1_eq_two_of_unipotent_of_linearIndependent (hω : LinearIndependent ℝ ![ω₁, ω₂])
    (hM : finrank ℂ M = 2) (hM' : finrank ℂ M' = 2)
    (hN : IsNilpotent N) (hN0 : N ≠ 0) (hN' : IsNilpotent N') (hN'0 : N' ≠ 0)
    (hτ : ρ (e (.of false)) = TensorProduct.map (map (1 + ω₁ • N)) (map (1 + conj ω₁ • N')))
    (hF : ρ (e (.of true)) = TensorProduct.map (map (1 + ω₂ • N)) (map (1 + conj ω₂ • N'))) :
    finrank ℂ (H1 (Rep.of ρ)) = 2 :=
  finrank_H1_eq_two_of_unipotent e ρ hM hM' hN hN0 hN' hN'0
    (linearIndependent_pair_iff_mul_conj_sub_conj_mul_ne_zero.1 hω) hτ hF

/-- **`H²` of a Bianchi cusp torus.** With the action of
`TauCeti.TameCohomology.finrank_H0_eq_one_of_unipotent_of_linearIndependent`, `H²` is a line. -/
theorem finrank_H2_eq_one_of_unipotent_of_linearIndependent (hω : LinearIndependent ℝ ![ω₁, ω₂])
    (hM : finrank ℂ M = 2) (hM' : finrank ℂ M' = 2)
    (hN : IsNilpotent N) (hN0 : N ≠ 0) (hN' : IsNilpotent N') (hN'0 : N' ≠ 0)
    (hτ : ρ (e (.of false)) = TensorProduct.map (map (1 + ω₁ • N)) (map (1 + conj ω₁ • N')))
    (hF : ρ (e (.of true)) = TensorProduct.map (map (1 + ω₂ • N)) (map (1 + conj ω₂ • N'))) :
    finrank ℂ (H2 (Rep.of ρ)) = 1 :=
  finrank_H2_eq_one_of_unipotent e ρ hM hM' hN hN0 hN' hN'0
    (linearIndependent_pair_iff_mul_conj_sub_conj_mul_ne_zero.1 hω) hτ hF

end Bianchi

end TauCeti.TameCohomology
