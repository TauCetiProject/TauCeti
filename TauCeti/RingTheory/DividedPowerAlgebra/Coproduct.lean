/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.BaseChange
public import TauCeti.RingTheory.DividedPowerAlgebra.SymmetricTensor
public import TauCeti.RingTheory.PolynomialLaw.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# The homogeneous divided-power coproduct

The degree-`(a,b)` part of the diagonal coproduct is represented by the polynomial law
`x ↦ γ_a(x) ⊗ γ_b(x)`. This characterizes the map over every scalar algebra, including
when the degree-`(a+b)` divided powers of individual vectors fail to span. On a divided-power
monomial it is the sum over the splittings of its exponents; for a two-variable monomial
`x^{[s]} y^{[t]}` this is `mapIncl_homogeneousCoproduct_dp_mul_dp`. For a projective
module, Roby's comparison transports the coproduct to symmetric tensors. Inside the ordinary
tensor powers the transported map cuts a tensor after the first `a` slots.

The construction uses Roby's representability theorem for homogeneous polynomial laws
(*Lois polynômes et lois formelles en théorie des modules*, Chapter IV) and Mathlib's
divided-power algebra. These components provide the splitting used in the Clebsch–Gordan
construction of [Kings–Loeffler–Zerbes, §5.1](https://arxiv.org/abs/1501.03289v2).
-/

public noncomputable section

open TensorProduct TensorProduct.AlgebraTensorModule

universe u

namespace TauCeti.DividedPowerAlgebra

open _root_.DividedPowerAlgebra

variable {R : Type u} [CommSemiring R] {M N : Type*}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

local notation "Γₙ" => homogeneousSubmodule (R := R) (M := M)

private theorem tmul_gamma_mem_homogeneousSubmodule (a b : ℕ) :
    (gamma R M a).tmul (gamma R M b) ∈ PolynomialLaw.homogeneousSubmodule R M _ (a + b) :=
  PolynomialLaw.mem_homogeneousSubmodule.mpr
    ((isHomogeneousOfDegree_gamma a).tmul (isHomogeneousOfDegree_gamma b))

private def coproductLaw (a b : ℕ) :
    PolynomialLaw.homogeneousSubmodule R M (Γₙ a ⊗[R] Γₙ b) (a + b) :=
  ⟨(gamma R M a).tmul (gamma R M b), tmul_gamma_mem_homogeneousSubmodule a b⟩

variable (R M) in
/-- The bidegree-`(a,b)` coproduct in the divided-power algebra, representing the law
`x ↦ γ_a(x) ⊗ γ_b(x)`. -/
def homogeneousCoproduct (a b : ℕ) :
    Γₙ (a + b) →ₗ[R] Γₙ a ⊗[R] Γₙ b :=
  (homogeneousLawEquiv R M _ (a + b)).symm (coproductLaw a b)

/-- The law represented by the homogeneous coproduct is the pointwise tensor product of the
two universal divided-power laws. -/
@[simp]
theorem toPolynomialLaw_homogeneousCoproduct_comp_gamma (a b : ℕ) :
    (homogeneousCoproduct R M a b).toPolynomialLaw.comp (gamma R M (a + b)) =
      (gamma R M a).tmul (gamma R M b) := by
  rw [← coe_homogeneousLawMap_apply, ← homogeneousLawEquiv_apply, homogeneousCoproduct,
    LinearEquiv.apply_symm_apply]
  rfl

/-- Over every scalar algebra, the coproduct of a universal divided power is the tensor of
the two divided powers in the indicated degrees. -/
theorem homogeneousCoproduct_baseChange_gamma (a b : ℕ) (S : Type*) [CommSemiring S]
    [Algebra R S] (x : S ⊗[R] M) :
    (homogeneousCoproduct R M a b).baseChange S ((gamma R M (a + b)).toFun S x) =
      (distribBaseChange R S (Γₙ a) (Γₙ b)).symm
        ((gamma R M a).toFun S x ⊗ₜ[S] (gamma R M b).toFun S x) := by
  simpa only [PolynomialLaw.toFun_comp_apply, LinearMap.toPolynomialLaw_toFun,
    PolynomialLaw.tmul_toFun] using
    congrArg (fun f : M →ₚₗ[R] _ ↦ f.toFun S x)
      (toPolynomialLaw_homogeneousCoproduct_comp_gamma (R := R) (M := M) a b)

/-- The coproduct of a single divided power has coefficient one in each bidegree. -/
@[simp]
theorem homogeneousCoproduct_dp (a b : ℕ) (x : M) :
    homogeneousCoproduct R M a b ⟨dp R (a + b) x, dp_mem_homogeneousSubmodule _ _⟩ =
      ⟨dp R a x, dp_mem_homogeneousSubmodule _ _⟩ ⊗ₜ[R]
        ⟨dp R b x, dp_mem_homogeneousSubmodule _ _⟩ := by
  simp only [homogeneousCoproduct, homogeneousLawEquiv_symm_apply_dp, coproductLaw,
    PolynomialLaw.ground_tmul, ground_gamma_apply]

open MvPolynomial in
/-- The coproduct of a divided-power monomial is the sum over splittings of its exponent
vector into vectors of total degrees `a` and `b`. Each factor is the divided-power product
with the corresponding exponents, taken in its homogeneous component. -/
theorem homogeneousCoproduct_prod_dp (a b : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → M) (k : ι →₀ ℕ) (hk : ∑ j, k j = a + b) :
    homogeneousCoproduct R M a b
        ⟨∏ j, dp R (k j) (m j), prod_dp_mem_homogeneousSubmodule_of_sum_eq m k hk⟩ =
      ∑ p ∈ ((Finset.univ.finsuppAntidiag a ×ˢ Finset.univ.finsuppAntidiag b).filter
          fun p : (ι →₀ ℕ) × (ι →₀ ℕ) ↦ p.1 + p.2 = k),
        DirectSum.decompose Γₙ (∏ j, dp R (p.1 j) (m j)) a ⊗ₜ[R]
          DirectSum.decompose Γₙ (∏ j, dp R (p.2 j) (m j)) b := by
  have hX (l : ι →₀ ℕ) : ∏ j, (X j : MvPolynomial ι R) ^ l j = monomial l 1 := by
    rw [prod_univ_X_pow_eq_monomial, Finsupp.equivFunOnFinite_symm_coe]
  rw [homogeneousCoproduct, homogeneousLawEquiv_symm_apply_prod_dp _ _ _ _ hk,
    PolynomialLaw.coeff_apply]
  simp only [coproductLaw, Subtype.coe_mk, PolynomialLaw.tmul_toFun, gamma_toFun_sum_tmul,
    sum_tmul, tmul_sum, map_sum,
    distribBaseChange_symm_tmul, hX, monomial_mul_monomial, mul_one, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, lcoeff_apply, coeff_monomial, ite_smul, one_smul, zero_smul,
    Finset.sum_filter, Finset.sum_product, @eq_comm _ k]
  exact Finset.sum_comm

/-- The coproduct of a two-variable divided-power monomial `x^{[s]} y^{[t]}`: the sum, over
`p₁ + p₂ = a` and `q₁ + q₂ = b` with `p₁ + q₁ = s`, of `x^{[p₁]} y^{[p₂]} ⊗ x^{[q₁]} y^{[q₂]}`,
computed inside `Γ_R(M) ⊗[R] Γ_R(M)`. Then also `p₂ + q₂ = t`. -/
theorem mapIncl_homogeneousCoproduct_dp_mul_dp (a b : ℕ) {s t : ℕ} (hst : s + t = a + b)
    (x y : M) :
    mapIncl _ _ (homogeneousCoproduct R M a b
        ⟨dp R s x * dp R t y, dp_mul_dp_mem_homogeneousSubmodule hst x y⟩) =
      ∑ pq ∈ Finset.antidiagonal a ×ˢ Finset.antidiagonal b with pq.1.1 + pq.2.1 = s,
        (dp R pq.1.1 x * dp R pq.1.2 y) ⊗ₜ[R] (dp R pq.2.1 x * dp R pq.2.2 y) := by
  classical
  -- Write the monomial as a product over `Fin 2` and reindex the splittings of its exponents.
  have hk : ∑ i, (Finsupp.equivFunOnFinite.symm ![s, t] : Fin 2 →₀ ℕ) i = a + b := by
    simp [Fin.sum_univ_two, hst]
  have he : (⟨dp R s x * dp R t y, dp_mul_dp_mem_homogeneousSubmodule hst x y⟩ : Γₙ (a + b)) =
      ⟨_, prod_dp_mem_homogeneousSubmodule_of_sum_eq ![x, y] _ hk⟩ := by
    ext
    simp [Fin.prod_univ_two]
  rw [he, homogeneousCoproduct_prod_dp a b ![x, y] _ hk, map_sum]
  refine Finset.sum_nbij' (fun fg ↦ ((fg.1 0, fg.1 1), (fg.2 0, fg.2 1)))
    (fun pq ↦ (Finsupp.equivFunOnFinite.symm ![pq.1.1, pq.1.2],
      Finsupp.equivFunOnFinite.symm ![pq.2.1, pq.2.2])) ?_ ?_ ?_ ?_ ?_
  · intro fg hfg
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_finsuppAntidiag,
      Finset.subset_univ, and_true, Fin.sum_univ_two, Finsupp.ext_iff, Fin.forall_fin_two,
      add_apply, Finsupp.equivFunOnFinite_symm_apply_apply, Finset.mem_antidiagonal] at hfg ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hfg
    omega
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_finsuppAntidiag,
      Finset.subset_univ, and_true, Fin.sum_univ_two, Finsupp.ext_iff, Fin.forall_fin_two,
      add_apply, Finsupp.equivFunOnFinite_symm_apply_apply, Finset.mem_antidiagonal] at hpq ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · intro fg _
    ext i <;> fin_cases i <;> simp [Finsupp.equivFunOnFinite_symm_apply_apply]
  · intro pq _
    simp [Finsupp.equivFunOnFinite_symm_apply_apply]
  · intro fg hfg
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_finsuppAntidiag,
      Finset.subset_univ, and_true] at hfg
    rw [decompose_prod_dp _ _ hfg.1.1, decompose_prod_dp _ _ hfg.1.2]
    simp [Fin.prod_univ_two]

section BaseChange

variable (S : Type*) [CommSemiring S] [Algebra R S]

/-- The homogeneous coproduct commutes with extension of scalars, with the usual distribution
of scalar extension over the two tensor factors. -/
theorem homogeneousCoproduct_comp_baseChangeHomogeneousEquiv (a b : ℕ) :
    homogeneousCoproduct S (S ⊗[R] M) a b ∘ₗ
        (baseChangeHomogeneousEquiv R M S (a + b)).toLinearMap =
      TensorProduct.map (baseChangeHomogeneousEquiv R M S a).toLinearMap
        (baseChangeHomogeneousEquiv R M S b).toLinearMap ∘ₗ
        (distribBaseChange R S (Γₙ a) (Γₙ b)).toLinearMap ∘ₗ
        (homogeneousCoproduct R M a b).baseChange S := by
  apply (LinearMap.liftBaseChangeEquiv S).symm.injective
  apply homogeneousSubmodule_ext_prod_dp
  intro n m k hk
  classical
  obtain ⟨l, rfl⟩ := Finsupp.equivFunOnFinite.surjective k
  simp only [Finsupp.equivFunOnFinite_apply] at hk ⊢
  simp only [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul,
    baseChangeHomogeneousEquiv_one_tmul_prod_dp R M S (a + b) m l hk]
  rw [homogeneousCoproduct_prod_dp _ _ _ _ hk, homogeneousCoproduct_prod_dp _ _ _ _ hk]
  simp only [tmul_sum, map_sum, distribBaseChange_tmul, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, baseChangeHomogeneousEquiv_one_tmul_decompose_prod_dp]

end BaseChange

/-- The homogeneous coproduct commutes with linear maps on the coefficient modules. -/
theorem homogeneousCoproduct_comp_mapHomogeneousSubmodule (a b : ℕ) (f : M →ₗ[R] N) :
    homogeneousCoproduct R N a b ∘ₗ mapHomogeneousSubmodule f (a + b) =
      TensorProduct.map (mapHomogeneousSubmodule f a) (mapHomogeneousSubmodule f b) ∘ₗ
        homogeneousCoproduct R M a b := by
  apply homogeneousLawMap_injective (a + b)
  apply Subtype.ext
  rw [homogeneousLawMap_comp_mapHomogeneousSubmodule, homogeneousLawMap_comp]
  simp only [coe_homogeneousLawMap_apply, toPolynomialLaw_homogeneousCoproduct_comp_gamma,
    PolynomialLaw.tmul_comp, PolynomialLaw.toPolynomialLaw_map_comp_tmul,
    gamma_comp_toPolynomialLaw]

/-- In the ordinary tensor powers, concatenating the factors of the coproduct recovers the
comparison in the total degree. -/
theorem mulEquiv_comp_map_toTensorPower_comp_homogeneousCoproduct (a b : ℕ) :
    TensorPower.mulEquiv.toLinearMap ∘ₗ TensorProduct.map
          (toTensorPower (R := R) (M := M) a) (toTensorPower b) ∘ₗ
        homogeneousCoproduct R M a b = toTensorPower (a + b) := by
  apply homogeneousLawMap_injective (a + b)
  apply Subtype.ext
  simp only [coe_homogeneousLawMap_apply, LinearMap.toPolynomialLaw_comp,
    ← PolynomialLaw.comp_assoc,
    toPolynomialLaw_homogeneousCoproduct_comp_gamma, PolynomialLaw.toPolynomialLaw_map_comp_tmul,
    toPolynomialLaw_toTensorPower_comp_gamma,
    TensorPower.toPolynomialLaw_mulEquiv_comp_tmul_diagonalLaw]

end TauCeti.DividedPowerAlgebra

-- The transport through Roby’s equivalence follows
-- https://github.com/TauCetiProject/TauCeti/pull/58802.
namespace TauCeti.TensorPower

open _root_.DividedPowerAlgebra _root_.TensorPower TauCeti.DividedPowerAlgebra

variable {R : Type u} [CommSemiring R] {M N : Type*}
  [AddCommMonoid M] [Module R M] [Module.Projective R M]
  [AddCommMonoid N] [Module R N] [Module.Projective R N]

variable (R M) in
/-- The bidegree-`(a,b)` coproduct on invariant tensors of a projective module. -/
def symmetricTensorsCoproduct (a b : ℕ) :
    symmetricTensors R M (a + b) →ₗ[R] symmetricTensors R M a ⊗[R] symmetricTensors R M b :=
  (symmetricTensorEquiv R M (a + b)).arrowCongr
    (TensorProduct.congr (symmetricTensorEquiv R M a) (symmetricTensorEquiv R M b))
    (homogeneousCoproduct R M a b)

/-- Roby's comparison intertwines the divided-power and symmetric-tensor coproducts. -/
@[simp]
theorem symmetricTensorsCoproduct_symmetricTensorMap (a b : ℕ)
    (z : homogeneousSubmodule (R := R) (M := M) (a + b)) :
    symmetricTensorsCoproduct R M a b (symmetricTensorMap R M (a + b) z) =
      TensorProduct.map (symmetricTensorMap R M a) (symmetricTensorMap R M b)
        (homogeneousCoproduct R M a b z) := by
  rw [← symmetricTensorEquiv_apply, symmetricTensorsCoproduct, LinearEquiv.arrowCongr_apply,
    LinearEquiv.symm_apply_apply]
  rw [← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_congr,
    toLinearMap_symmetricTensorEquiv, toLinearMap_symmetricTensorEquiv]

/-- Roby's comparison intertwines the coproducts as linear maps. -/
theorem symmetricTensorsCoproduct_comp_symmetricTensorMap (a b : ℕ) :
    symmetricTensorsCoproduct R M a b ∘ₗ symmetricTensorMap R M (a + b) =
      TensorProduct.map (symmetricTensorMap R M a) (symmetricTensorMap R M b) ∘ₗ
        homogeneousCoproduct R M a b :=
  LinearMap.ext (symmetricTensorsCoproduct_symmetricTensorMap a b)

/-- Including both output factors into ordinary tensor powers gives the consecutive-block
splitting of the input tensor. -/
@[simp]
theorem map_subtype_symmetricTensorsCoproduct (a b : ℕ) (t : symmetricTensors R M (a + b)) :
    TensorProduct.map (symmetricTensors R M a).subtype (symmetricTensors R M b).subtype
        (symmetricTensorsCoproduct R M a b t) =
      TensorPower.mulEquiv.symm (t : TensorPower R (a + b) M) := by
  obtain ⟨z, rfl⟩ := (symmetricTensorMap_bijective (a + b)).surjective t
  apply TensorPower.mulEquiv.injective
  simp only [symmetricTensorsCoproduct_symmetricTensorMap, TensorProduct.map_map,
    subtype_comp_symmetricTensorMap, LinearEquiv.apply_symm_apply, coe_symmetricTensorMap_apply]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
    LinearMap.congr_fun (mulEquiv_comp_map_toTensorPower_comp_homogeneousCoproduct a b) z

/-- A diagonal tensor splits into the diagonal tensors of the two blocks with coefficient one. -/
@[simp]
theorem symmetricTensorsCoproduct_tprod_const (a b : ℕ) (x : M) :
    symmetricTensorsCoproduct R M a b
        ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := a + b) x⟩ =
      ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := a) x⟩ ⊗ₜ[R]
        ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := b) x⟩ := by
  rw [← symmetricTensorMap_dp (R := R) (a + b) x,
    symmetricTensorsCoproduct_symmetricTensorMap, homogeneousCoproduct_dp, TensorProduct.map_tmul]
  simp only [symmetricTensorMap_dp]

/-- The symmetric-tensor coproduct commutes with linear maps between projective modules. -/
theorem symmetricTensorsCoproduct_comp_mapSymmetricTensors (a b : ℕ) (f : M →ₗ[R] N) :
    symmetricTensorsCoproduct R N a b ∘ₗ mapSymmetricTensors f (a + b) =
      TensorProduct.map (mapSymmetricTensors f a) (mapSymmetricTensors f b) ∘ₗ
        symmetricTensorsCoproduct R M a b := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := (symmetricTensorMap_bijective (a + b)).surjective x
  have h := LinearMap.congr_fun (homogeneousCoproduct_comp_mapHomogeneousSubmodule a b f) z
  simp only [LinearMap.comp_apply] at h
  simp only [LinearMap.comp_apply, mapSymmetricTensors_symmetricTensorMap,
    symmetricTensorsCoproduct_symmetricTensorMap, h, TensorProduct.map_map,
    symmetricTensorMap_comp_mapHomogeneousSubmodule]

end TauCeti.TensorPower
