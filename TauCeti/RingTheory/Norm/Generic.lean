/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.Module.LinearMap.Polynomial
public import TauCeti.Algebra.MvPolynomial.Affine
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Anisotropic
public import TauCeti.RingTheory.Norm.NonZeroDivisors
public import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# Norm form in a basis

The determinant of left multiplication by the universal element specializes to the
norm of any element after extending scalars. At the identity its value is one, so
the polynomial is nonzero over a nontrivial base ring. It is the determinant polynomial
`LinearMap.detPoly` of left multiplication, hence homogeneous of degree the number of
basis elements, and over an algebra without zero divisors its only zero is `0`.

## Main results

* `Module.Basis.map_normForm`: the norm form specializes to the norm in every scalar extension.
* `Module.Basis.normForm_eq_detPoly`: the norm form is the determinant polynomial of left
  multiplication.
* `Module.Basis.eval_normForm`: the norm form evaluates at `x` to the norm of `∑ xᵢ bᵢ`.
* `Module.Basis.isHomogeneous_normForm`: the norm form is homogeneous of degree `Nat.card ι`.
* `Module.Basis.eval_normForm_eq_zero_iff`: if the algebra is a domain, the only zero of the norm
  form is `0`.
* `Module.Basis.anisotropic_normForm`: the norm form of a domain is anisotropic.
* `Algebra.exists_isHomogeneous_eval_eq_norm`: on the combinations of any finite family in a free
  algebra, the norm is a homogeneous polynomial in the coefficients, of degree the rank.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1997,
  Example 6.7, pp. 272–273, for the norm form of an extension of finite fields.
* The evaluation at scalars, the homogeneity and the zeros of the norm form are adapted from
  B. Braams, `lean-POLY`, file `POLY/FiniteField/ChevalleyWarning.lean`,
  <https://github.com/bjbraams/lean-POLY>.
-/

public section

noncomputable section

open scoped TensorProduct
open MvPolynomial

namespace Module.Basis

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] (b : Basis ι R A)

/-- The determinant of left multiplication by the universal element in the basis `b`. -/
def normForm [Finite ι] : MvPolynomial ι R :=
  Algebra.norm (MvPolynomial ι R) (b.affinePointsEquiv (MvPolynomial ι R) (AlgHom.id _ _))

/-- The universal element has the variables themselves as its coordinates. -/
theorem normForm_def [Fintype ι] :
    b.normForm = Algebra.norm (MvPolynomial ι R) (∑ i, (X i : MvPolynomial ι R) ⊗ₜ[R] b i) := by
  simp [normForm, affinePointsEquiv_apply]

/-- The norm form is the determinant polynomial `LinearMap.detPoly` of left multiplication. -/
theorem normForm_eq_detPoly [Fintype ι] [DecidableEq ι] [Module.Free R A] [Module.Finite R A] :
    b.normForm = LinearMap.detPoly (Algebra.lmul R A).toLinearMap b := by
  rw [LinearMap.detPoly_eq_det_sum_X_smul, normForm_def, Algebra.norm_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext a
  simp [TensorProduct.smul_tmul']

/-- Evaluation computes the norm after extension of scalars. -/
theorem map_normForm [Finite ι] {S : Type*} [CommRing S] [Algebra R S]
    (f : MvPolynomial ι R →ₐ[R] S) :
    f b.normForm = Algebra.norm S (b.affinePointsEquiv S f) := by
  let := Fintype.ofFinite ι
  rw [b.affinePointsEquiv_apply, b.norm_sum_tmul_eq_aeval, ← b.normForm_def]
  exact DFunLike.congr_fun (aeval_unique f) b.normForm

/-- The norm form evaluates at `x` to the norm of `∑ xᵢ bᵢ`. -/
@[simp]
theorem eval_normForm [Fintype ι] (x : ι → R) :
    eval x b.normForm = Algebra.norm R (∑ i, x i • b i) := by
  have h := b.map_normForm (aeval x : MvPolynomial ι R →ₐ[R] R)
  rw [← Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid R A), affinePointsEquiv_apply] at h
  simpa [coe_aeval_eq_eval] using h

variable [Finite ι] {S : Type*} [CommRing S] [Algebra R S]

/-- Evaluation at the identity gives one. -/
@[simp]
theorem affinePointsEquiv_symm_one_normForm :
    (b.affinePointsEquiv R).symm 1 b.normForm = 1 := by
  simp [map_normForm]

/-- The norm form is nonzero over a nontrivial base ring. -/
theorem normForm_ne_zero [Nontrivial R] : b.normForm ≠ 0 := by
  intro h
  have he := b.affinePointsEquiv_symm_one_normForm
  rw [h, map_zero] at he
  exact zero_ne_one he

/-- The norm form tests invertibility in the scalar extension. -/
theorem isUnit_map_normForm_iff (f : MvPolynomial ι R →ₐ[R] S) :
    IsUnit (f b.normForm) ↔ IsUnit (b.affinePointsEquiv S f) := by
  let := Module.Free.of_basis (Algebra.TensorProduct.basis S b)
  let := Module.Finite.of_basis (Algebra.TensorProduct.basis S b)
  rw [map_normForm, Algebra.isUnit_norm_iff]

/-- The norm form after extending scalars is obtained by mapping the coefficients. -/
theorem normForm_baseChange (S : Type*) [CommRing S] [Algebra R S] :
    (Algebra.TensorProduct.basis S b).normForm = MvPolynomial.map (algebraMap R S) b.normForm := by
  let := Fintype.ofFinite ι
  rw [normForm_def, normForm_def, TauCeti.Algebra.norm_sum_X_tmul_tensorProductBasis]

/-- The norm form is homogeneous of degree the number of basis elements. -/
theorem isHomogeneous_normForm : b.normForm.IsHomogeneous (Nat.card ι) := by
  classical
  let := Fintype.ofFinite ι
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim b.normForm 0]
    exact isHomogeneous_zero _ _ _
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  rw [normForm_eq_detPoly, ← Module.finrank_eq_nat_card_basis b]
  exact LinearMap.isHomogeneous_detPoly _ b

/-- The only zero of the norm form of a domain is `0`: the norm of a nonzero element is nonzero,
and `∑ xᵢ bᵢ = 0` only for `x = 0`. It is a `simp↓` lemma, to apply before
`Module.Basis.eval_normForm` rewrites the left-hand side. -/
@[simp↓]
theorem eval_normForm_eq_zero_iff [IsDomain A] (x : ι → R) :
    eval x b.normForm = 0 ↔ x = 0 := by
  let := Fintype.ofFinite ι
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  -- `R` embeds in the nontrivial free algebra `A`, so it is a domain
  have := Function.Injective.isDomain (algebraMap R A) (FaithfulSMul.algebraMap_injective R A)
  rw [eval_normForm, Algebra.norm_eq_zero_iff, ← equivFun_symm_apply,
    LinearEquiv.map_eq_zero_iff]

/-- The norm form of a domain is anisotropic. -/
theorem anisotropic_normForm [IsDomain A] : b.normForm.Anisotropic :=
  anisotropic_iff.mpr fun x hx ↦ (b.eval_normForm_eq_zero_iff x).mp hx

end Module.Basis

namespace Algebra

variable (R : Type*) {D ι : Type*} [CommRing R] [Ring D] [Algebra R D] [Module.Free R D]

/-- **The regular norm is a homogeneous polynomial function.** For every finite family `e` in an
`R`-algebra `D` that is free as an `R`-module, the norm `N_{D/R}(∑ᵢ cᵢ eᵢ)` is a homogeneous
polynomial of degree the rank of `D` in the coefficients `c`: the determinant polynomial of left
multiplication. If `D` has infinite rank, the norm is `1` and the rank is `0`. -/
theorem exists_isHomogeneous_eval_eq_norm [Fintype ι] (e : ι → D) :
    ∃ P : MvPolynomial ι R, P.IsHomogeneous (Module.finrank R D) ∧
      ∀ c, P.eval c = Algebra.norm R (∑ i, c i • e i) := by
  classical
  by_cases hD : Module.Finite R D
  · let φ : (ι → R) →ₗ[R] Module.End R D :=
      (Algebra.lmul R D).toLinearMap ∘ₗ Fintype.linearCombination R e
    refine ⟨LinearMap.detPoly φ (Pi.basisFun R ι), LinearMap.isHomogeneous_detPoly _ _,
      fun c ↦ ?_⟩
    rw [LinearMap.eval_detPoly_eq_det, Algebra.norm_apply]
    simp [φ, Fintype.linearCombination_apply]
  · rcases subsingleton_or_nontrivial R with hR | hR
    · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, fun _ ↦ Subsingleton.elim _ _⟩
    refine ⟨1, ?_, fun c ↦ ?_⟩
    · rw [Module.finrank_of_not_finite hD]
      exact MvPolynomial.isHomogeneous_one _ _
    · rw [map_one, Algebra.norm_eq_one_of_not_module_finite hD]

end Algebra
