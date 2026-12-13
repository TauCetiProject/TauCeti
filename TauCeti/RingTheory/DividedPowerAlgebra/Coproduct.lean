/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.Representability
public import TauCeti.RingTheory.PolynomialLaw.TensorProduct

/-!
# The homogeneous divided-power coproduct

The degree-`(a,b)` part of the diagonal coproduct is represented by the polynomial law
`x ↦ γ_a(x) ⊗ γ_b(x)`. This characterizes the map over every scalar algebra, including
when the degree-`(a+b)` divided powers of individual vectors fail to span.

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

variable (R M) in
/-- The bidegree-`(a,b)` coproduct in the divided-power algebra, representing the law
`x ↦ γ_a(x) ⊗ γ_b(x)`. -/
def homogeneousCoproduct (a b : ℕ) :
    Γₙ (a + b) →ₗ[R] Γₙ a ⊗[R] Γₙ b :=
  (homogeneousLawEquiv R M _ (a + b)).symm
    ⟨(gamma R M a).tmul (gamma R M b), PolynomialLaw.mem_homogeneousSubmodule.mpr
      ((isHomogeneousOfDegree_gamma a).tmul (isHomogeneousOfDegree_gamma b))⟩

/-- The law represented by the homogeneous coproduct is the pointwise tensor product of the
two universal divided-power laws. -/
@[simp]
theorem toPolynomialLaw_homogeneousCoproduct_comp_gamma (a b : ℕ) :
    (homogeneousCoproduct R M a b).toPolynomialLaw.comp (gamma R M (a + b)) =
      (gamma R M a).tmul (gamma R M b) := by
  simpa only [homogeneousCoproduct, homogeneousLawEquiv_apply, coe_homogeneousLawMap_apply] using
    congrArg Subtype.val ((homogeneousLawEquiv R M _ (a + b)).apply_symm_apply
      ⟨(gamma R M a).tmul (gamma R M b), PolynomialLaw.mem_homogeneousSubmodule.mpr
        ((isHomogeneousOfDegree_gamma a).tmul (isHomogeneousOfDegree_gamma b))⟩)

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
  simp only [homogeneousCoproduct, homogeneousLawEquiv_symm_apply_dp, PolynomialLaw.tmul_ground,
    ground_gamma_apply]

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

end TauCeti.DividedPowerAlgebra
