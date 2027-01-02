/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation
public import TauCeti.RingTheory.Kaehler.DeRham.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Derivation
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
import TauCeti.RingTheory.Kaehler.DeRham.Polynomial.LieDerivative

/-!
# The algebraic Poincaré lemma for polynomial algebras

Let `R` be a commutative `ℚ`-algebra and `S = R[X_i : i ∈ σ]` a polynomial algebra over `R`, on
an arbitrary set of variables. The **algebraic Poincaré lemma** says that the de Rham complex
`Ω•_(S/R) = ⋀_S Ω[S⁄R]` is a resolution of `R`: every closed form is a scalar plus an exact form,
and no nonzero scalar is exact. Equivalently, the unit `R → Ω•_(S/R)` is a quasi-isomorphism of
differential graded algebras.

Applied to `S = K[t₁, …, tₙ]`, this is the Poincaré lemma for the polynomial differential forms
`A_PL(Δⁿ)` on the standard simplices, which is one of the two inputs to the polynomial de Rham
theorem. The `ℚ`-algebra hypothesis is needed: over `ℤ` the form `t dt` on the line is closed and
not exact, and over `𝔽_p` so is `t ^ (p - 1) dt`.

## Main results

* `TauCeti.KaehlerDeRham.exists_algebraMap_sub_mem_range_extDeriv_mvPolynomial`: every closed form
  is cohomologous to a scalar.
* `TauCeti.KaehlerDeRham.mem_range_extDeriv_of_algebraMapInv_eq_zero_mvPolynomial`,
  `TauCeti.KaehlerDeRham.extDeriv_eq_zero_iff_mem_range_of_algebraMapInv_eq_zero_mvPolynomial`:
  a form with zero degree-zero component is closed precisely when it is exact.
* `TauCeti.KaehlerDeRham.mem_range_extDeriv_of_mem_exteriorPower_mvPolynomial`: every closed
  homogeneous `(n + 1)`-form is exact.
* `TauCeti.KaehlerDeRham.unitHom_cohomologyMap_bijective_mvPolynomial`: the unit
  `R → Ω•_(S/R)` is a quasi-isomorphism.

## Implementation notes

The Euler derivation `E = ∑ᵢ X i ∂ᵢ` (`MvPolynomial.mkDerivation R X`) acts through its Lie
derivative `L_E` on the monomial form `X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}` of
`TauCeti.KaehlerDeRham.mvPolynomialFormBasis` by its total weight `|a| + k`
(`TauCeti.KaehlerDeRham.deRhamLieDeriv_mvPolynomialFormBasis`). Dividing each basis
coefficient by its weight, and discarding the weight-zero coefficient of `1`, gives an operator `G`
with `L_E (G z) = z - c` for the constant coefficient `c` of `z`. By the Cartan formula
`L_E = d ι_E + ι_E d` (`Derivation.deRhamLieDeriv_eq_extDeriv_contractLeft_add`), a closed `z`
then satisfies `z - c = d (ι_E (G z)) + ι_E (d (G z))`. The form `d (G z)` is killed by `L_E`, so
it is a scalar, and `ι_E` kills scalars.

## References

* Y. Félix, S. Halperin, J.-C. Thomas, *Rational homotopy theory*, Graduate Texts in Mathematics
  **205**, Springer, 2001, §10.
* D. Sullivan, *Infinitesimal computations in topology*, Publ. Math. IHÉS **47** (1977), §7.
-/

public section

open KaehlerDifferential CliffordAlgebra MvPolynomial

namespace TauCeti.KaehlerDeRham

variable {R σ : Type*} [CommRing R]

/-- The Euler derivation `∑ᵢ X i ∂ᵢ` of `MvPolynomial σ R`, which multiplies the monomial
`X ^ a` by its degree. -/
private noncomputable abbrev euler : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  mkDerivation R X

/-- The Lie derivative `L_E` along the Euler derivation on the de Rham complex. -/
private noncomputable abbrev eulerOp :
    Module.End R (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]) :=
  (euler (R := R) (σ := σ)).deRhamLieDeriv euler.D_apply_algebraMap_eq_zero

/-- The total weight `|a| + k` of the monomial form `X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}`. -/
private def weight (x : (σ →₀ ℕ) × Finset σ) : ℕ :=
  x.1.degree + x.2.card

private theorem weight_eq_zero_iff {x : (σ →₀ ℕ) × Finset σ} : weight x = 0 ↔ x = (0, ∅) := by
  rw [weight, Nat.add_eq_zero_iff, Finsupp.degree_eq_zero_iff, Finset.card_eq_zero, Prod.ext_iff]

section Basis

variable [LinearOrder σ]

/-- The monomial forms are eigenvectors of `L_E`, with their total weights as eigenvalues. -/
private theorem eulerOp_formBasis (x : (σ →₀ ℕ) × Finset σ) :
    eulerOp (mvPolynomialFormBasis R σ x) = (weight x : R) • mvPolynomialFormBasis R σ x := by
  rw [deRhamLieDeriv_mvPolynomialFormBasis (w := fun _ ↦ 1) fun j ↦ by
      rw [mkDerivation_X, one_smul],
    ← Nat.cast_smul_eq_nsmul R, weight, Finsupp.degree_eq_weight_one, Finset.card_eq_sum_ones]

/-- The scalar part of a form: its coefficient on `1` in the monomial basis, times `1`. -/
private noncomputable def scalarPart :
    Module.End R (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]) :=
  ((mvPolynomialFormBasis R σ).coord (0, ∅)).smulRight 1

private theorem scalarPart_apply (z : ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]) :
    scalarPart z = algebraMap R _ ((mvPolynomialFormBasis R σ).repr z (0, ∅)) := by
  rw [scalarPart, LinearMap.smulRight_apply, Algebra.algebraMap_eq_smul_one,
    Module.Basis.coord_apply]

private theorem scalarPart_formBasis (x : (σ →₀ ℕ) × Finset σ) :
    scalarPart (mvPolynomialFormBasis R σ x) =
      if x = (0, ∅) then mvPolynomialFormBasis R σ x else 0 := by
  rw [scalarPart, LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  split_ifs with h₁ h₂ h₂
  · rw [one_smul, h₂, mvPolynomialFormBasis_zero]
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · rw [zero_smul]

variable [Algebra ℚ R]

/-- The inverse of the weight, read in `R`; it is `0` on the weight-zero index `(0, ∅)`. -/
private noncomputable def invWeight (x : (σ →₀ ℕ) × Finset σ) : R :=
  algebraMap ℚ R ((weight x : ℚ)⁻¹)

private theorem invWeight_mul_weight (x : (σ →₀ ℕ) × Finset σ) :
    invWeight x * (weight x : R) = if x = (0, ∅) then 0 else 1 := by
  rw [invWeight, ← map_natCast (algebraMap ℚ R), ← map_mul]
  split_ifs with hx
  · rw [weight_eq_zero_iff.mpr hx]
    simp
  · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (mt weight_eq_zero_iff.mp hx)), map_one]

/-- The operator dividing each monomial form by its weight, and killing `1`. -/
private noncomputable def weightInv :
    Module.End R (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]) :=
  (mvPolynomialFormBasis R σ).constr R fun x ↦ (invWeight x : R) • mvPolynomialFormBasis R σ x

private theorem weightInv_formBasis (x : (σ →₀ ℕ) × Finset σ) :
    weightInv (mvPolynomialFormBasis R σ x) = (invWeight x : R) • mvPolynomialFormBasis R σ x :=
  Module.Basis.constr_basis ..

private theorem eulerOp_comp_weightInv :
    eulerOp ∘ₗ weightInv = (1 - scalarPart :
      Module.End R (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R])) := by
  refine (mvPolynomialFormBasis R σ).ext fun x ↦ ?_
  rw [LinearMap.comp_apply, weightInv_formBasis, LinearMap.map_smul, eulerOp_formBasis, smul_smul,
    invWeight_mul_weight, LinearMap.sub_apply, one_apply_eq_self, scalarPart_formBasis]
  split_ifs <;> simp

private theorem weightInv_comp_eulerOp :
    weightInv ∘ₗ eulerOp = (1 - scalarPart :
      Module.End R (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R])) := by
  refine (mvPolynomialFormBasis R σ).ext fun x ↦ ?_
  rw [LinearMap.comp_apply, eulerOp_formBasis, LinearMap.map_smul, weightInv_formBasis, smul_smul,
    mul_comm, invWeight_mul_weight, LinearMap.sub_apply, one_apply_eq_self, scalarPart_formBasis]
  split_ifs <;> simp

/-- A form killed by `L_E` is a scalar. -/
private theorem eq_scalarPart_of_eulerOp_eq_zero
    {z : ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]} (hz : eulerOp z = 0) :
    z = scalarPart z := by
  have h := LinearMap.congr_fun (weightInv_comp_eulerOp (R := R) (σ := σ)) z
  rw [LinearMap.comp_apply, hz, map_zero, LinearMap.sub_apply, one_apply_eq_self] at h
  exact (sub_eq_zero.mp h.symm)

end Basis

variable [Algebra ℚ R]

/-- **The algebraic Poincaré lemma** for a polynomial algebra over a `ℚ`-algebra `R`: every closed
form in the de Rham complex of `MvPolynomial σ R` differs from a scalar by an exact form. -/
theorem exists_algebraMap_sub_mem_range_extDeriv_mvPolynomial
    {z : ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]}
    (hz : extDeriv R (MvPolynomial σ R) z = 0) :
    ∃ r : R, algebraMap R _ r - z ∈ LinearMap.range (extDeriv R (MvPolynomial σ R)) := by
  classical
  let _ : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  set ι := contractLeft (Q := (0 : QuadraticForm (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]))
    (euler (R := R) (σ := σ)).liftKaehlerDifferential
  set y := weightInv (R := R) (σ := σ) z
  -- `L_E y = z - c` for the scalar part `c` of `z`.
  have hLy : eulerOp y = z - scalarPart z := by
    simpa using LinearMap.congr_fun (eulerOp_comp_weightInv (R := R) (σ := σ)) z
  -- Hence `L_E (d y) = d (z - c) = 0`, so `d y` is a scalar and `ι_E (d y) = 0`.
  have hdy : ι (extDeriv R (MvPolynomial σ R) y) = 0 := by
    have h : eulerOp (extDeriv R (MvPolynomial σ R) y) = 0 := by
      rw [← Derivation.extDeriv_deRhamLieDeriv, hLy, map_sub, hz, scalarPart_apply,
        extDeriv_algebraMap_base, sub_zero]
    rw [eq_scalarPart_of_eulerOp_eq_zero h, scalarPart_apply,
      IsScalarTower.algebraMap_apply R (MvPolynomial σ R), contractLeft_algebraMap]
  refine ⟨(mvPolynomialFormBasis R σ).repr z (0, ∅), -ι y, ?_⟩
  rw [map_neg, ← scalarPart_apply, neg_eq_iff_eq_neg, neg_sub, ← hLy,
    Derivation.deRhamLieDeriv_eq_extDeriv_contractLeft_add, hdy, add_zero]

/-- **The algebraic Poincaré lemma**, cohomologically: over a `ℚ`-algebra `R`, the unit from `R`
into the de Rham complex of `MvPolynomial σ R` is a quasi-isomorphism. -/
theorem unitHom_cohomologyMap_bijective_mvPolynomial :
    Function.Bijective (isDGAlgebra R (MvPolynomial σ R)).unitHom.cohomologyMap := by
  rw [DGAlgHom.bijective_cohomologyMap_iff_forall_cycles]
  refine ⟨fun z hz ↦ ?_, fun r _ hr ↦ ?_⟩
  · obtain ⟨r, hr⟩ := exists_algebraMap_sub_mem_range_extDeriv_mvPolynomial
      ((isDGAlgebra R (MvPolynomial σ R)).mem_cycles.mp hz)
    exact ⟨r, (isDGAlgebra_trivialGrading R).mem_cycles.mpr rfl, by rwa [IsDGAlgebra.unitHom_apply]⟩
  · rw [IsDGAlgebra.unitHom_apply, IsScalarTower.algebraMap_apply R (MvPolynomial σ R),
      algebraMap_mem_range_extDeriv_iff, MvPolynomial.algebraMap_eq,
      MvPolynomial.C_eq_zero] at hr
    simp [hr]

/-- Over a `ℚ`-algebra, a closed polynomial form with zero degree-zero component is exact. -/
theorem mem_range_extDeriv_of_algebraMapInv_eq_zero_mvPolynomial
    {z : ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]}
    (hzero : ExteriorAlgebra.algebraMapInv z = 0)
    (hz : extDeriv R (MvPolynomial σ R) z = 0) :
    z ∈ LinearMap.range (extDeriv R (MvPolynomial σ R)) := by
  obtain ⟨r, x, hx⟩ := exists_algebraMap_sub_mem_range_extDeriv_mvPolynomial hz
  have hinv := congrArg ExteriorAlgebra.algebraMapInv hx
  rw [IsScalarTower.algebraMap_apply R (MvPolynomial σ R)] at hinv
  simp only [algebraMapInv_extDeriv, map_sub, hzero, sub_zero] at hinv
  have hleft := ExteriorAlgebra.algebraMap_leftInverse
    (R := MvPolynomial σ R) Ω[MvPolynomial σ R⁄R] (algebraMap R (MvPolynomial σ R) r)
  rw [hleft] at hinv
  have hr : algebraMap R (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]) r = 0 := by
    rw [IsScalarTower.algebraMap_apply R (MvPolynomial σ R), ← hinv, map_zero]
  exact ⟨-x, by rw [map_neg, hx, hr, zero_sub, neg_neg]⟩

/-- Over a `ℚ`-algebra, a polynomial form with zero degree-zero component is closed iff exact. -/
theorem extDeriv_eq_zero_iff_mem_range_of_algebraMapInv_eq_zero_mvPolynomial
    {z : ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]}
    (hzero : ExteriorAlgebra.algebraMapInv z = 0) :
    extDeriv R (MvPolynomial σ R) z = 0 ↔
      z ∈ LinearMap.range (extDeriv R (MvPolynomial σ R)) :=
  ⟨mem_range_extDeriv_of_algebraMapInv_eq_zero_mvPolynomial hzero,
    by rintro ⟨y, rfl⟩; exact extDeriv_extDeriv y⟩

/-- **The algebraic Poincaré lemma in positive degree**: over a `ℚ`-algebra `R`, every closed
homogeneous `(n + 1)`-form on `MvPolynomial σ R` is exact. -/
theorem mem_range_extDeriv_of_mem_exteriorPower_mvPolynomial {n : ℕ}
    {z : ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]}
    (hdeg : z ∈ ⋀[MvPolynomial σ R]^(n + 1) Ω[MvPolynomial σ R⁄R])
    (hz : extDeriv R (MvPolynomial σ R) z = 0) :
    z ∈ LinearMap.range (extDeriv R (MvPolynomial σ R)) :=
  mem_range_extDeriv_of_algebraMapInv_eq_zero_mvPolynomial
    (ExteriorAlgebra.algebraMapInv_eq_zero_of_mem_exteriorPower (Nat.succ_ne_zero n) hdeg) hz

/-- Over a `ℚ`-algebra `R`, a homogeneous `(n + 1)`-form on `MvPolynomial σ R` is closed if and
only if it is exact. -/
theorem extDeriv_eq_zero_iff_mem_range_of_mem_exteriorPower_mvPolynomial {n : ℕ}
    {z : ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]}
    (hdeg : z ∈ ⋀[MvPolynomial σ R]^(n + 1) Ω[MvPolynomial σ R⁄R]) :
    extDeriv R (MvPolynomial σ R) z = 0 ↔
      z ∈ LinearMap.range (extDeriv R (MvPolynomial σ R)) :=
  extDeriv_eq_zero_iff_mem_range_of_algebraMapInv_eq_zero_mvPolynomial
    (ExteriorAlgebra.algebraMapInv_eq_zero_of_mem_exteriorPower (Nat.succ_ne_zero n) hdeg)

end TauCeti.KaehlerDeRham
