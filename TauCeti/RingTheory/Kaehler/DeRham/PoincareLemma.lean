/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation
public import TauCeti.RingTheory.Kaehler.DeRham.Polynomial
import Mathlib.Algebra.MvPolynomial.Derivation
import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative

/-!
# The algebraic Poincaré lemma for polynomial algebras

Let `R` be a commutative `ℚ`-algebra and `S = R[X_i : i ∈ σ]` a polynomial algebra over `R`, on
an arbitrary set of variables. The **algebraic Poincaré lemma** says that the de Rham complex
`Ω•_(S/R) = ⋀_S Ω[S⁄R]` is a resolution of `R`: every closed form is a scalar plus an exact form,
and no nonzero scalar is exact. Equivalently, the unit `R → Ω•_(S/R)` is a quasi-isomorphism of
differential graded algebras.

Applied to `S = K[t₁, …, tₙ]`, this is the Poincaré lemma for the polynomial differential forms
`A_PL(Δⁿ)` on the standard simplices, which is one of the two inputs to the polynomial de Rham
theorem. Characteristic zero is needed: over `𝔽_p` the form `t ^ (p - 1) dt` on the line is closed
and not exact.

## Main results

* `TauCeti.KaehlerDeRham.exists_algebraMap_sub_mem_range_extDeriv_mvPolynomial`: every closed form
  is cohomologous to a scalar.
* `TauCeti.KaehlerDeRham.unitHom_cohomologyMap_bijective_mvPolynomial`: the unit
  `R → Ω•_(S/R)` is a quasi-isomorphism.

## Implementation notes

The Euler derivation `E = ∑ᵢ X i ∂ᵢ` (`MvPolynomial.mkDerivation R X`) acts through its Lie
derivative `L_E` on the monomial form `X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}` of
`TauCeti.KaehlerDeRham.mvPolynomialFormBasis` by its total weight `|a| + k`. Dividing each basis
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

private theorem euler_monomial (a : σ →₀ ℕ) :
    euler (monomial a (1 : R)) = (a.degree : R) • monomial a (1 : R) := by
  classical
  rw [mkDerivation_monomial, one_smul, Finsupp.sum, Finsupp.degree_apply, Nat.cast_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [smul_eq_mul, X, monomial_mul_monomial, mul_one, Finsupp.sub_add_single_one_cancel
    (Finsupp.mem_support_iff.mp hi), smul_monomial, smul_eq_mul, mul_one]

private theorem eulerOp_ι_D_X (j : σ) :
    eulerOp (R := R) (ExteriorAlgebra.ι _ (D R (MvPolynomial σ R) (X j))) =
      ExteriorAlgebra.ι _ (D R (MvPolynomial σ R) (X j)) := by
  rw [Derivation.deRhamLieDeriv_ι, Derivation.kaehlerLieDeriv_D, mkDerivation_X]

/-- `L_E` multiplies a product of coordinate differentials by the number of factors. -/
private theorem eulerOp_prod (l : List σ) :
    eulerOp (R := R) ((l.map fun j ↦ ExteriorAlgebra.ι _ (D R (MvPolynomial σ R) (X j))).prod) =
      (l.length : R) • (l.map fun j ↦ ExteriorAlgebra.ι _ (D R (MvPolynomial σ R) (X j))).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Derivation.deRhamLieDeriv_mul, ih, eulerOp_ι_D_X,
      mul_smul_comm, List.length_cons, Nat.cast_succ, add_smul, one_smul, add_comm]

/-- The total weight `|a| + k` of the monomial form `X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}`. -/
private def weight (x : (σ →₀ ℕ) × Finset σ) : ℕ :=
  x.1.degree + x.2.card

private theorem weight_eq_zero_iff {x : (σ →₀ ℕ) × Finset σ} : weight x = 0 ↔ x = (0, ∅) := by
  rw [weight, Nat.add_eq_zero_iff, Finsupp.degree_eq_zero_iff, Finset.card_eq_zero, Prod.ext_iff]

section Basis

variable [LinearOrder σ]

private theorem mvPolynomialFormBasis_zero : mvPolynomialFormBasis R σ (0, ∅) = 1 := by
  simp [mvPolynomialFormBasis_apply, Module.Basis.exteriorAlgebra_eq_prod_map_sort]

/-- The monomial forms are eigenvectors of `L_E`, with their total weights as eigenvalues. -/
private theorem eulerOp_formBasis (x : (σ →₀ ℕ) × Finset σ) :
    eulerOp (mvPolynomialFormBasis R σ x) = (weight x : R) • mvPolynomialFormBasis R σ x := by
  rw [mvPolynomialFormBasis_eq_smul_prod, Derivation.deRhamLieDeriv_smul, eulerOp_prod,
    euler_monomial, Finset.length_sort, weight, Nat.cast_add, add_smul, smul_assoc,
    smul_comm (monomial x.1 (1 : R))]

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

private theorem eulerOp_comp_weightInv :
    eulerOp ∘ₗ weightInv = (1 - scalarPart :
      Module.End R (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R])) := by
  refine (mvPolynomialFormBasis R σ).ext fun x ↦ ?_
  rw [LinearMap.comp_apply, weightInv, Module.Basis.constr_basis, LinearMap.map_smul,
    eulerOp_formBasis, smul_smul, invWeight_mul_weight, LinearMap.sub_apply, one_apply_eq_self,
    scalarPart_formBasis]
  split_ifs <;> simp

private theorem weightInv_comp_eulerOp :
    weightInv ∘ₗ eulerOp = (1 - scalarPart :
      Module.End R (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R])) := by
  refine (mvPolynomialFormBasis R σ).ext fun x ↦ ?_
  rw [LinearMap.comp_apply, eulerOp_formBasis, LinearMap.map_smul, weightInv,
    Module.Basis.constr_basis, smul_smul, mul_comm, invWeight_mul_weight, LinearMap.sub_apply,
    one_apply_eq_self, scalarPart_formBasis]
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

end TauCeti.KaehlerDeRham
