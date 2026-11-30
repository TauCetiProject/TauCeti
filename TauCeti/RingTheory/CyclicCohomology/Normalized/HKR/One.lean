/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Antisymmetrization
public import TauCeti.RingTheory.CyclicCohomology.Normalized.CoefficientAction
public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Basic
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
  (`hkrOneEquiv_symm_smul_D`, `hkrOneEquiv_symm_D`). It is the degree-one
  `hkrHomologyProjection` (`hkrOneEquiv_apply`) and is `A`-linear for the zeroth-factor action
  (`hkrOneEquiv_zerothFactorHomologyAction`).

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §9.2.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped KaehlerDifferential

noncomputable section

namespace TauCeti.normalizedHochschildChains

section Ring

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- Multiplying the zeroth factor of an antisymmetrized chain multiplies its coefficient. -/
@[simp]
theorem zerothFactorMul_antisymmetrizedChain (n : ℕ) (x a₀ : A) (a : Fin n → A) :
    zerothFactorMul R A n x (antisymmetrizedChain R A n a₀ a) =
      antisymmetrizedChain R A n (x * a₀) a := by
  rw [antisymmetrizedChain_apply, antisymmetrizedChain_apply, map_sum]
  simp only [Units.smul_def, map_zsmul, zerothFactorMul_tensor, Fin.cons_zero, Fin.tail_cons]

end Ring

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- Cycles of the normalized Hochschild complex are determined by their underlying chains. -/
private theorem cycles_ext {n : ℕ} {z₁ z₂ : (chainComplex R A).cycles n}
    (h : (chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z₁) =
      (chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z₂)) : z₁ = z₂ :=
  (chainComplex R A).moduleCat_iCycles_injective n
    ((chainComplexXIso R A n).toLinearEquiv.injective h)

/-- **Antisymmetrized classes are linear in the coefficient**: the zeroth-factor action of `x`
sends `ε(a₀; a)` to `ε(x a₀; a)`. -/
theorem zerothFactorHomologyAction_antisymmetrizedClass (n : ℕ) (x a₀ : A) (a : Fin n → A) :
    zerothFactorHomologyAction R A n x (antisymmetrizedClass R A n a₀ a) =
      antisymmetrizedClass R A n (x * a₀) a := by
  rw [antisymmetrizedClass_apply, antisymmetrizedClass_apply, zerothFactorHomologyAction_homologyπ]
  congr 1
  apply cycles_ext
  rw [iCycles_zerothFactorChainMap, iCycles_antisymmetrizedCycle, iCycles_antisymmetrizedCycle,
    zerothFactorMul_antisymmetrizedChain]

/-- The derivation `a ↦ [1 ⊗ a]` into the first Hochschild homology, an `A`-module through the
zeroth tensor factor. -/
def hkrOneDerivation :
    letI := zerothFactorHomologyModule R A 1
    Derivation R A ((chainComplex R A).homology 1) :=
  letI := zerothFactorHomologyModule R A 1
  { toLinearMap := (AlternatingMap.ofSubsingleton R A _ (0 : Fin 1)).symm
      (antisymmetrizedClass R A 1 1)
    map_one_eq_zero' := by
      rw [AlternatingMap.ofSubsingleton_symm_apply_apply, antisymmetrizedClass_apply,
        ← map_zero ((chainComplex R A).homologyπ 1).hom]
      congr 1
      apply cycles_ext
      rw [iCycles_antisymmetrizedCycle, antisymmetrizedChain_one, map_zero, map_zero,
        tensor_eq_zero R A _ 1 (by simp) (by simp)]
    leibniz' x y := by
      simp only [AlternatingMap.ofSubsingleton_symm_apply_apply]
      -- In the transported module, scalar multiplication evaluates the endomorphism.
      change _ = zerothFactorHomologyAction R A 1 x _ + zerothFactorHomologyAction R A 1 y _
      rw [zerothFactorHomologyAction_antisymmetrizedClass,
        zerothFactorHomologyAction_antisymmetrizedClass, antisymmetrizedClass_one_mul, one_mul,
        one_mul, mul_one, mul_one] }

/-- The derivation `hkrOneDerivation` sends `a` to the class of `1 ⊗ a`. -/
@[simp]
theorem hkrOneDerivation_apply (a : A) :
    hkrOneDerivation R A a = antisymmetrizedClass R A 1 1 fun _ ↦ a :=
  AlternatingMap.ofSubsingleton_symm_apply_apply ..

/-- The antisymmetrization `ε₁ : Ω[A⁄R] → HH₁(A/R)`, `a₀ da₁ ↦ [a₀ ⊗ a₁]`. -/
private def hkrOneInv : Ω[A⁄R] →ₗ[R] (chainComplex R A).homology 1 :=
  letI := zerothFactorHomologyModule R A 1
  haveI := zerothFactorHomologyTower R A 1
  ((hkrOneDerivation R A).liftKaehlerDifferential).restrictScalars R

private theorem hkrOneInv_smul (x : A) (ω : Ω[A⁄R]) :
    hkrOneInv R A (x • ω) = zerothFactorHomologyAction R A 1 x (hkrOneInv R A ω) := by
  let _ := zerothFactorHomologyModule R A 1
  have _ := zerothFactorHomologyTower R A 1
  rw [hkrOneInv, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, map_smul]
  -- In the transported module, scalar multiplication evaluates the endomorphism.
  rfl

private theorem hkrOneInv_smul_D (a₀ a : A) :
    hkrOneInv R A (a₀ • KaehlerDifferential.D R A a) =
      antisymmetrizedClass R A 1 a₀ fun _ ↦ a := by
  let _ := zerothFactorHomologyModule R A 1
  have _ := zerothFactorHomologyTower R A 1
  rw [hkrOneInv_smul, hkrOneInv, LinearMap.restrictScalars_apply,
    Derivation.liftKaehlerDifferential_comp_D, hkrOneDerivation_apply,
    zerothFactorHomologyAction_antisymmetrizedClass, mul_one]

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

/-- Every normalized one-chain is a cycle. -/
private theorem d_one_chainComplexXIso_inv (t : normalizedHochschildChains R A 1) :
    (chainComplex R A).d 1 0 ((chainComplexXIso R A 1).inv t) = 0 := by
  have hd := ConcreteCategory.congr_hom (chainComplex_d R A 0) ((chainComplexXIso R A 1).inv t)
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply, b_zero_eq_zero] at hd
  rw [← (chainComplexXIso R A 0).toLinearEquiv.map_eq_zero_iff, Iso.toLinearEquiv_apply]
  simpa using hd

/-- The homology class of a normalized one-chain. -/
private theorem moduleCatHomologyClass_tensor (a : Fin 2 → A) :
    (chainComplex R A).moduleCatHomologyClass (ChainComplex.next_nat_succ 0)
        (chainComplexXIso R A 1).inv.hom (d_one_chainComplexXIso_inv R A) (tensor R A 1 a) =
      antisymmetrizedClass R A 1 (a 0) fun _ ↦ a 1 := by
  rw [HomologicalComplex.moduleCatHomologyClass_apply, antisymmetrizedClass_apply]
  congr 1
  apply cycles_ext
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk, iCycles_antisymmetrizedCycle,
    antisymmetrizedChain_one]
  simp only [Iso.inv_hom_id_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **The HKR isomorphism in degree one**: `HH₁(A/R) ≃ Ω[A⁄R]` for every commutative `A`,
sending the class of `a₀ ⊗ a₁` to `a₀ da₁`. -/
def hkrOneEquiv : (chainComplex R A).homology 1 ≃ₗ[R] Ω[A⁄R] where
  __ := hkrOneProj R A
  invFun := hkrOneInv R A
  left_inv h := by
    -- Every normalized one-chain is a cycle, so every class is the class of a one-chain.
    obtain ⟨t, rfl⟩ := (chainComplex R A).moduleCatHomologyClass_surjective
      (ChainComplex.next_nat_succ 0) _ (d_one_chainComplexXIso_inv R A)
      (fun x _ ↦ ⟨(chainComplexXIso R A 1).hom x, Iso.hom_inv_id_apply _ x⟩) h
    refine LinearMap.congr_fun (f := hkrOneInv R A ∘ₗ hkrOneProj R A ∘ₗ _) (g := _)
      (hom_ext fun a ↦ ?_) t
    rw [LinearMap.comp_apply, LinearMap.comp_apply, moduleCatHomologyClass_tensor,
      hkrOneProj_antisymmetrizedClass, hkrOneInv_smul_D]
  right_inv ω := by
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

/-- `hkrOneEquiv` is the degree-one HKR projection `hkrHomologyProjection`, read in
`⋀[A]^1 Ω[A⁄R] ≃ Ω[A⁄R]`. -/
theorem hkrOneEquiv_apply (h : (chainComplex R A).homology 1) :
    hkrOneEquiv R A h = exteriorPower.oneEquiv A (Ω[A⁄R]) (hkrHomologyProjection R A 1 h) :=
  (rfl)

/-- `hkrOneEquiv` sends the class of `a₀ ⊗ a₁` to `a₀ da₁`. -/
@[simp]
theorem hkrOneEquiv_antisymmetrizedClass (a₀ a : A) :
    hkrOneEquiv R A (antisymmetrizedClass R A 1 a₀ fun _ ↦ a) =
      a₀ • KaehlerDifferential.D R A a :=
  hkrOneProj_antisymmetrizedClass R A a₀ a

/-- The inverse of `hkrOneEquiv` sends `a₀ da₁` to the class of `a₀ ⊗ a₁`. -/
@[simp]
theorem hkrOneEquiv_symm_smul_D (a₀ a : A) :
    (hkrOneEquiv R A).symm (a₀ • KaehlerDifferential.D R A a) =
      antisymmetrizedClass R A 1 a₀ fun _ ↦ a :=
  hkrOneInv_smul_D R A a₀ a

/-- The inverse of `hkrOneEquiv` restricts along `d` to `hkrOneDerivation`. -/
@[simp]
theorem hkrOneEquiv_symm_D (a : A) :
    (hkrOneEquiv R A).symm (KaehlerDifferential.D R A a) = hkrOneDerivation R A a := by
  rw [← one_smul A (KaehlerDifferential.D R A a), hkrOneEquiv_symm_smul_D, hkrOneDerivation_apply]

private theorem coe_hkrOneEquiv_symm : ⇑(hkrOneEquiv R A).symm = hkrOneInv R A :=
  (rfl)

/-- `hkrOneEquiv` is `A`-linear for the zeroth-factor action on `HH₁(A/R)`. -/
theorem hkrOneEquiv_zerothFactorHomologyAction (x : A) (h : (chainComplex R A).homology 1) :
    hkrOneEquiv R A (zerothFactorHomologyAction R A 1 x h) = x • hkrOneEquiv R A h := by
  rw [← LinearEquiv.eq_symm_apply, coe_hkrOneEquiv_symm, hkrOneInv_smul,
    ← coe_hkrOneEquiv_symm, LinearEquiv.symm_apply_apply]

end TauCeti.normalizedHochschildChains
