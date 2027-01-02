/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Chern.Pontryagin.Basic
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Hermitian
public import TauCeti.AlgebraicTopology.Cohomology.Cup.DegreeTwo

/-!
# The actual realified hyperplane sum on CP²

Here `H` is the actual bundle `twistCore (n := 2) 1`. The compatible metric retains
its native fibre and total-space topologies, and the tensor complexification uses the
native complexification topology. The two equal summands exhibit the Whitney cross-term.
-/

public section

noncomputable section

open Bundle Module CategoryTheory MonoidalCategory TauCeti
open scoped LinearAlgebra.Projectivization TauCeti.Complexification TauCeti.ComplexManifold

namespace Projectivization

attribute [local instance 1100] ModuleCat.instLinear
attribute [local instance] MonoidalPreadditive.monoidalLinearInt
attribute [local instance] TauCeti.finiteDimensionalComplexification

local notation "X" => ℙ ℂ (Fin 3 → ℂ)
local notation "H" => VectorBundleCore.Fiber (twistCore (𝕜 := ℂ) (n := 2) 1)
local notation "W₂" => EuclideanSpace ℂ (Fin 2)
local notation "W₄" => EuclideanSpace ℂ (Fin 4)

-- As in Chern.Basic, each component is fixed to universe zero before dependent
-- direct-sum elaboration; the native even cohomology ring names the whole sum.
local macro "evenH(" B:term ")" : term => `(fun i : ℕ ↦
  (TopCat.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) $B (2 * i) : Type))

-- Reuse the original compatible metric data directly.
attribute [local instance] hyperplaneHermitianNormCP2 hyperplaneHermitianInnerCP2

/-- The Hermitian norm of the hyperplane bundle is continuous on its total space. -/
local instance hyperplaneContinuousNorm : ContinuousFiberNorm ℂ H :=
  continuousFiberNorm_hyperplaneHermitianCP2

/-- Each fibre of the hyperplane bundle is a real normed space by restriction of scalars. -/
local instance hyperplaneRealSpace : ∀ x, NormedSpace ℝ (H x) :=
  fun x ↦ NormedSpace.restrictScalars ℝ ℂ (H x)

/-- The hyperplane bundle as a real vector bundle, by restriction of scalars. -/
local instance hyperplaneRealBundle : VectorBundle ℝ ℂ H :=
  VectorBundle.restrictScalars ℝ ℂ ℂ H

/-- The model space `ℂ` has the rank of the hyperplane bundle's model fibre. -/
local instance hyperplaneModelFact : Fact (finrank ℂ ℂ = finrank ℂ ℂ) := ⟨rfl⟩

/-- The model space `W₂` has the rank of the model fibre `ℂ × ℂ` of the sum. -/
local instance hyperplaneSumModelFact : Fact (finrank ℂ W₂ = finrank ℂ (ℂ × ℂ)) :=
  ⟨by simp [Module.finrank_prod]⟩

/-- The model space `W₄` has the rank of the complexified model fibre of the sum. -/
local instance hyperplaneComplexificationModelFact :
    Fact (finrank ℂ W₄ = finrank ℂ (TauCeti.Complexification (ℂ × ℂ))) := by
  exact ⟨by simp⟩

/-- The second Chern class of the native sum is exactly the Whitney cross-term. -/
theorem of_chernClass_two_nativeHyperplaneSumCP2 :
    _root_.DirectSum.of evenH(TopCat.of X) 2
        (chernClass (ℂ × ℂ) (HermitianSum ℂ H H) W₂ 2) =
      _root_.DirectSum.of evenH(TopCat.of X) 1
        ((TopCat.of X).uliftIntegralCohomologyEquiv 2 (firstChernClass ℂ H)) ^ 2 := by
  have h := of_chernClass_hermitianSum (F₁ := ℂ) (F₂ := ℂ) (E₁ := H) (E₂ := H)
    (V₁ := ℂ) (V₂ := ℂ) (V := W₂) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    chernClass_eq_zero_of_finrank_lt (F := ℂ) (E := H) (V := ℂ) (i := 2) (by simp),
    chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass, map_zero,
    zero_mul, mul_zero, add_zero] at h
  simpa only [pow_two] using h

/-- The actual underlying real hyperplane sum has first Pontryagin class twice the square
of the native hyperplane class, in the integral graded cup ring. -/
theorem of_firstPontryaginClass_nativeHyperplaneSumCP2 :
    _root_.DirectSum.of evenH(TopCat.of X) 2
        (firstPontryaginClassRealification (ℂ × ℂ) (HermitianSum ℂ H H) W₄) =
      2 * _root_.DirectSum.of evenH(TopCat.of X) 1
        ((TopCat.of X).uliftIntegralCohomologyEquiv 2 (firstChernClass ℂ H)) ^ 2 := by
  rw [of_firstPontryaginClassRealification (ℂ × ℂ) (HermitianSum ℂ H H) W₂ W₄,
    chernClass_one_hermitianSum (V₁ := ℂ) (V₂ := ℂ),
    chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass,
    map_add, of_chernClass_two_nativeHyperplaneSumCP2]
  ring

/-- The actual realified Pontryagin class, read in the native coefficients paired with
fundamental classes. This definition uses the inverse of the integral coefficient equivalence. -/
def hyperplaneSumCP2PontryaginULift :
    (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 4 :=
  ((TopCat.of X).uliftIntegralCohomologyEquiv 4).symm
    (firstPontryaginClassRealification (ℂ × ℂ) (HermitianSum ℂ H H) W₄)

/-- In the original integral coefficients the class is the sum of two native hyperplane
cup squares. -/
theorem hyperplaneSumCP2PontryaginULift_eq_firstChernClass :
    hyperplaneSumCP2PontryaginULift =
      (TopCat.of X).degreeTwoCupMultilinear 1 (fun _ ↦ firstChernClass ℂ H) +
        (TopCat.of X).degreeTwoCupMultilinear 1 (fun _ ↦ firstChernClass ℂ H) := by
  apply ((TopCat.of X).uliftIntegralCohomologyEquiv 4).injective
  apply _root_.DirectSum.of_injective (β := evenH(TopCat.of X)) 2
  rw [hyperplaneSumCP2PontryaginULift, LinearEquiv.apply_symm_apply,
    of_firstPontryaginClass_nativeHyperplaneSumCP2, map_add, map_add]
  have h : _root_.DirectSum.of evenH(TopCat.of X) 2
      ((TopCat.of X).uliftIntegralCohomologyEquiv 4
        ((TopCat.of X).degreeTwoCupMultilinear 1 fun _ ↦ firstChernClass ℂ H)) =
        _root_.DirectSum.of evenH(TopCat.of X) 1
          ((TopCat.of X).uliftIntegralCohomologyEquiv 2 (firstChernClass ℂ H)) ^ 2 := by
    rw [TopCat.degreeTwoCupMultilinear_succ_apply, TopCat.degreeTwoCupMultilinear_zero_apply,
      TopCat.uliftIntegralCohomologyEquiv_singularCup,
      (TopCat.of X).of_singularCup_evenSingularCohomology (i := 1) (j := 1) (n := 2) rfl, pow_two]
    rfl
  rw [h]
  ring

end Projectivization
