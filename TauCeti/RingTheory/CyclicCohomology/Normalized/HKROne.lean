/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Antisymmetrization
public import TauCeti.RingTheory.CyclicCohomology.Normalized.CoefficientAction
public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The Hochschild–Kostant–Rosenberg isomorphism in degree one

For a commutative algebra `A` over `R`, the first normalized Hochschild homology is the module of
Kähler differentials: `HH₁(A/R) ≃ Ω[A⁄R]`, with no smoothness hypothesis. The isomorphism sends
the class of `a₀ ⊗ a₁` to `a₀ da₁`; it is the degree-one HKR projection. Its inverse is the
antisymmetrization `ε₁`, the `A`-linear map `Ω[A⁄R] → HH₁(A/R)` induced by the derivation
`a ↦ [1 ⊗ a]`, for the action of `A` on the zeroth tensor factor.

The antisymmetrized classes are `A`-linear in the initial coefficient for that action in every
degree (`zerothFactorHomologyAction_antisymmetrizedClass`).

## Main declarations

* `TauCeti.normalizedHochschildChains.hkrOneDerivation`: the derivation `a ↦ [1 ⊗ a]` into
  `HH₁(A/R)`.
* `TauCeti.normalizedHochschildChains.hkrOneEquiv`: `HH₁(A/R) ≃ₗ[R] Ω[A⁄R]`, sending `[a₀ ⊗ a₁]` to
  `a₀ da₁` (`hkrOneEquiv_antisymmetrizedClass`), with inverse the antisymmetrization
  (`hkrOneEquiv_symm_D`).

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §9.2.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped KaehlerDifferential

noncomputable section

namespace TauCeti.normalizedHochschildChains

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- Multiplying the zeroth factor of an antisymmetrized chain multiplies its coefficient. -/
theorem zerothFactorMul_antisymmetrizedChain (n : ℕ) (x a₀ : A) (a : Fin n → A) :
    zerothFactorMul R A n x (antisymmetrizedChain R A n a₀ a) =
      antisymmetrizedChain R A n (x * a₀) a := by
  rw [antisymmetrizedChain_apply, antisymmetrizedChain_apply, map_sum]
  simp only [Units.smul_def, map_zsmul, zerothFactorMul_tensor, Fin.cons_zero, Fin.tail_cons]

/-- **Antisymmetrized classes are linear in the coefficient**: the zeroth-factor action of `x`
sends `ε(a₀; a)` to `ε(x a₀; a)`. -/
theorem zerothFactorHomologyAction_antisymmetrizedClass (n : ℕ) (x a₀ : A) (a : Fin n → A) :
    zerothFactorHomologyAction R A n x (antisymmetrizedClass R A n a₀ a) =
      antisymmetrizedClass R A n (x * a₀) a := by
  rw [antisymmetrizedClass_apply, antisymmetrizedClass_apply, zerothFactorHomologyAction_homologyπ]
  congr 1
  apply (chainComplexXIso R A n).toLinearEquiv.injective.comp
    ((chainComplex R A).moduleCat_iCycles_injective n)
  change (chainComplexXIso R A n).hom _ = (chainComplexXIso R A n).hom _
  rw [iCycles_zerothFactorChainMap, iCycles_antisymmetrizedCycle, iCycles_antisymmetrizedCycle,
    zerothFactorMul_antisymmetrizedChain]

private theorem update_fin_one (a : A) :
    Function.update (fun _ : Fin 1 ↦ (0 : A)) 0 a = fun _ ↦ a :=
  funext fun i ↦ by rw [Fin.fin_one_eq_zero i, Function.update_self]

/-- The derivation `a ↦ [1 ⊗ a]` into the first Hochschild homology, an `A`-module through the
zeroth tensor factor. -/
def hkrOneDerivation :
    letI := zerothFactorHomologyModule R A 1
    Derivation R A ((chainComplex R A).homology 1) :=
  letI := zerothFactorHomologyModule R A 1
  { toLinearMap := (antisymmetrizedClass R A 1 1).toMultilinearMap.toLinearMap (fun _ ↦ 0) 0
    map_one_eq_zero' := by
      change antisymmetrizedClass R A 1 1 (Function.update (fun _ ↦ 0) 0 1) = 0
      rw [update_fin_one, antisymmetrizedClass_apply]
      convert map_zero ((chainComplex R A).homologyπ 1).hom
      apply (chainComplexXIso R A 1).toLinearEquiv.injective.comp
        ((chainComplex R A).moduleCat_iCycles_injective 1)
      change (chainComplexXIso R A 1).hom _ = (chainComplexXIso R A 1).hom _
      rw [iCycles_antisymmetrizedCycle, antisymmetrizedChain_one, map_zero, map_zero,
        tensor_eq_zero R A _ 1 (by simp) (by simp)]
    leibniz' := fun x y ↦ by
      change antisymmetrizedClass R A 1 1 (Function.update (fun _ ↦ 0) 0 (x * y)) =
        zerothFactorHomologyAction R A 1 x
            (antisymmetrizedClass R A 1 1 (Function.update (fun _ ↦ 0) 0 y)) +
          zerothFactorHomologyAction R A 1 y
            (antisymmetrizedClass R A 1 1 (Function.update (fun _ ↦ 0) 0 x))
      simp only [update_fin_one]
      change antisymmetrizedClass R A 1 1 (fun _ ↦ x * y) =
        zerothFactorHomologyAction R A 1 x (antisymmetrizedClass R A 1 1 fun _ ↦ y) +
          zerothFactorHomologyAction R A 1 y (antisymmetrizedClass R A 1 1 fun _ ↦ x)
      rw [zerothFactorHomologyAction_antisymmetrizedClass,
        zerothFactorHomologyAction_antisymmetrizedClass, antisymmetrizedClass_one_mul, one_mul,
        one_mul, mul_one, mul_one] }

/-- The derivation `hkrOneDerivation` sends `a` to the class of `1 ⊗ a`. -/
theorem hkrOneDerivation_apply (a : A) :
    hkrOneDerivation R A a = antisymmetrizedClass R A 1 1 fun _ ↦ a := by
  change antisymmetrizedClass R A 1 1 (Function.update (fun _ ↦ 0) 0 a) = _
  rw [update_fin_one]

/-- The antisymmetrization `ε₁ : Ω[A⁄R] → HH₁(A/R)`, `a₀ da₁ ↦ [a₀ ⊗ a₁]`. -/
private def hkrOneInv : Ω[A⁄R] →ₗ[R] (chainComplex R A).homology 1 :=
  letI := zerothFactorHomologyModule R A 1
  haveI := zerothFactorHomologyTower R A 1
  ((hkrOneDerivation R A).liftKaehlerDifferential).restrictScalars R

private theorem hkrOneInv_smul_D (a₀ a : A) :
    hkrOneInv R A (a₀ • KaehlerDifferential.D R A a) =
      antisymmetrizedClass R A 1 a₀ fun _ ↦ a := by
  let _ := zerothFactorHomologyModule R A 1
  have _ := zerothFactorHomologyTower R A 1
  change (hkrOneDerivation R A).liftKaehlerDifferential (a₀ • KaehlerDifferential.D R A a) = _
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, hkrOneDerivation_apply]
  change zerothFactorHomologyAction R A 1 a₀ _ = _
  rw [zerothFactorHomologyAction_antisymmetrizedClass, mul_one]

/-- The degree-one HKR projection, `[a₀ ⊗ a₁] ↦ a₀ da₁`. -/
private def hkrOneProj : (chainComplex R A).homology 1 →ₗ[R] Ω[A⁄R] :=
  ((exteriorPower.oneEquiv A (Ω[A⁄R])).toLinearMap.restrictScalars R) ∘ₗ
    hkrHomologyProjection R A 1

private theorem hkrOneProj_antisymmetrizedClass (a₀ a : A) :
    hkrOneProj R A (antisymmetrizedClass R A 1 a₀ fun _ ↦ a) =
      a₀ • KaehlerDifferential.D R A a := by
  rw [hkrOneProj, LinearMap.comp_apply, antisymmetrizedClass_apply,
    hkrHomologyProjection_homologyπ, iCycles_antisymmetrizedCycle, antisymmetrizedChain_one]
  simp

private theorem d_one_chainComplexXIso_inv (m : ℕ) (t : normalizedHochschildChains R A 1) :
    (chainComplex R A).d 1 m ((chainComplexXIso R A 1).inv t) = 0 := by
  by_cases h : m + 1 = 1
  · obtain rfl : m = 0 := by omega
    have hd := ConcreteCategory.congr_hom (chainComplex_d R A 0) ((chainComplexXIso R A 1).inv t)
    simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply, b_zero_eq_zero] at hd
    apply (chainComplexXIso R A 0).toLinearEquiv.injective
    change (chainComplexXIso R A 0).hom _ = (chainComplexXIso R A 0).hom 0
    rw [hd, map_zero]
    rfl
  · rw [(chainComplex R A).shape _ _ h]
    rfl

/-- Every normalized one-chain is a cycle; its homology class. -/
private def chainToHomologyOne :
    normalizedHochschildChains R A 1 →ₗ[R] (chainComplex R A).homology 1 :=
  ((chainComplex R A).homologyπ 1).hom ∘ₗ ((chainComplex R A).sc 1).moduleCatCyclesIso.inv.hom ∘ₗ
    LinearMap.codRestrict (LinearMap.ker ((chainComplex R A).sc 1).g.hom)
      (chainComplexXIso R A 1).inv.hom fun t ↦
        LinearMap.mem_ker.mpr (d_one_chainComplexXIso_inv R A _ t)

private theorem chainToHomologyOne_iCycles (z : (chainComplex R A).cycles 1) :
    chainToHomologyOne R A ((chainComplexXIso R A 1).hom ((chainComplex R A).iCycles 1 z)) =
      (chainComplex R A).homologyπ 1 z := by
  simp only [chainToHomologyOne, LinearMap.comp_apply]
  congr 1
  apply (chainComplex R A).moduleCat_iCycles_injective 1
  rw [HomologicalComplex.iCycles, ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
  simp

private theorem chainToHomologyOne_tensor (a : Fin 2 → A) :
    chainToHomologyOne R A (tensor R A 1 a) = antisymmetrizedClass R A 1 (a 0) fun _ ↦ a 1 := by
  rw [antisymmetrizedClass_apply]
  simp only [chainToHomologyOne, LinearMap.comp_apply]
  congr 1
  apply (chainComplexXIso R A 1).toLinearEquiv.injective.comp
    ((chainComplex R A).moduleCat_iCycles_injective 1)
  change (chainComplexXIso R A 1).hom _ = (chainComplexXIso R A 1).hom _
  rw [iCycles_antisymmetrizedCycle, antisymmetrizedChain_one, HomologicalComplex.iCycles,
    ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
  erw [LinearMap.codRestrict_apply, Iso.inv_hom_id_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **The HKR isomorphism in degree one**: `HH₁(A/R) ≃ Ω[A⁄R]` for every commutative `A`,
sending the class of `a₀ ⊗ a₁` to `a₀ da₁`. -/
def hkrOneEquiv : (chainComplex R A).homology 1 ≃ₗ[R] Ω[A⁄R] where
  __ := hkrOneProj R A
  invFun := hkrOneInv R A
  left_inv h := by
    obtain ⟨z, rfl⟩ := (chainComplex R A).moduleCat_homologyπ_surjective 1 h
    rw [← chainToHomologyOne_iCycles]
    generalize (chainComplexXIso R A 1).hom ((chainComplex R A).iCycles 1 z) = t
    change (hkrOneInv R A ∘ₗ hkrOneProj R A ∘ₗ chainToHomologyOne R A) t =
      chainToHomologyOne R A t
    congr 1
    apply hom_ext
    intro a
    simp only [LinearMap.comp_apply, chainToHomologyOne_tensor, hkrOneProj_antisymmetrizedClass,
      hkrOneInv_smul_D]
  right_inv ω := by
    change hkrOneProj R A (hkrOneInv R A ω) = ω
    suffices h : ∀ c : A, hkrOneProj R A (hkrOneInv R A (c • ω)) = c • ω by
      simpa using h 1
    have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      intro c
      rw [hkrOneInv_smul_D, hkrOneProj_antisymmetrizedClass]
    | zero => simp
    | add x y _ _ hx hy => intro c; simp [smul_add, hx, hy]
    | smul a x _ hx => intro c; rw [smul_smul, hx]

/-- `hkrOneEquiv` sends the class of `a₀ ⊗ a₁` to `a₀ da₁`. -/
theorem hkrOneEquiv_antisymmetrizedClass (a₀ a : A) :
    hkrOneEquiv R A (antisymmetrizedClass R A 1 a₀ fun _ ↦ a) =
      a₀ • KaehlerDifferential.D R A a :=
  hkrOneProj_antisymmetrizedClass R A a₀ a

/-- The inverse of `hkrOneEquiv` sends `a₀ da₁` to the class of `a₀ ⊗ a₁`. -/
theorem hkrOneEquiv_symm_D (a₀ a : A) :
    (hkrOneEquiv R A).symm (a₀ • KaehlerDifferential.D R A a) =
      antisymmetrizedClass R A 1 a₀ fun _ ↦ a :=
  hkrOneInv_smul_D R A a₀ a

end TauCeti.normalizedHochschildChains
