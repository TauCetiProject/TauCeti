/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.TensorCoordinates
public import Mathlib.Algebra.Homology.Linear
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.Homology.Linear
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Coefficient action on normalized Hochschild chains

Multiplication of the zeroth tensor factor acts on every normalized chain group.
For a commutative algebra, this action commutes with the Hochschild boundary and induces an action
on normalized Hochschild homology.
-/

public section

noncomputable section

open PiTensorProduct CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace TauCeti.normalizedHochschildChains

section ChainGroup

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

private def zerothFactorAlgHom (n : ℕ) : A →ₐ[R] Module.End R (normalizedHochschildChains R A n) :=
  ((tensorEquiv R A n).symm.conjAlgEquiv R).toAlgHom.comp
    ((Module.End.rTensorAlgHom R A (⨂[R] (_ : Fin n), A ⧸ Submodule.span R {(1 : A)})).comp
      (Algebra.lsmul R R A))

/-- On each chain group, the zeroth-factor endomorphisms form a ring action. -/
def zerothFactorAction (n : ℕ) : A →+* Module.End R (normalizedHochschildChains R A n) :=
  (zerothFactorAlgHom R A n).toRingHom

/-- Multiplication of the zeroth factor of a normalized Hochschild chain. -/
def zerothFactorMul (n : ℕ) (a : A) : Module.End R (normalizedHochschildChains R A n) :=
  zerothFactorAlgHom R A n a

/-- The bundled chain-group action evaluates as multiplication of the zeroth factor. -/
@[simp]
theorem zerothFactorAction_apply (n : ℕ) (a : A) :
    zerothFactorAction R A n a = zerothFactorMul R A n a := (rfl)

/-- The coefficient action on a normalized tensor multiplies its first entry. -/
@[simp]
theorem zerothFactorMul_tensor (n : ℕ) (a : A) (x : Fin (n + 1) → A) :
    zerothFactorMul R A n a (tensor R A n x) =
      tensor R A n (Fin.cons (a * x 0) (Fin.tail x)) := by
  simp only [zerothFactorMul, zerothFactorAlgHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_symm, tensorEquiv_tensor, Module.End.rTensorAlgHom_apply_apply,
    TensorProduct.liftAux_tmul, LinearMap.comp_apply, Algebra.lsmul_apply, smul_eq_mul]
  exact tensorEquiv_symm_tmul R A (a * x 0) (Fin.tail x)

/-- The coefficient action extends the base-ring action on each chain group. -/
theorem zerothFactorMul_algebraMap (n : ℕ) (r : R) :
    zerothFactorMul R A n (algebraMap R A r) = r • 1 := by
  rw [zerothFactorMul, (zerothFactorAlgHom R A n).commutes, Module.algebraMap_end_eq_smul_id]
  rfl

end ChainGroup

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

private theorem hochschildFace_zerothFactorMul (a : A) (n : ℕ) (i : Fin (n + 2))
    (x : Fin (n + 2) → A) :
    hochschildFace i (Fin.cons (a * x 0) (Fin.tail x)) =
      Fin.cons (a * (hochschildFace i x) 0) (Fin.tail (hochschildFace i x)) := by
  obtain ⟨x₀, y, rfl⟩ : ∃ x₀ y, x = Fin.cons x₀ y :=
    ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
  simp only [Fin.cons_zero, Fin.tail_cons]
  induction i using Fin.lastCases with
  | last =>
    simp only [hochschildFace_last, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
    congr 1
    ac_rfl
  | cast j =>
    cases j using Fin.cases with
    | zero =>
      have hz (c : A) : hochschildFace 0 (Fin.cons c y) =
          Fin.cons (c * y 0) (Fin.tail y) := by
        rw [← Fin.castSucc_zero, hochschildFace_castSucc, Fin.castSucc_zero,
          Fin.contractNth_zero_cons]
      simp only [Fin.castSucc_zero, hz, Fin.cons_zero, Fin.tail_cons, mul_assoc]
    | succ j =>
      cases n with
      | zero => exact Fin.elim0 j
      | succ n =>
        simp only [hochschildFace_succ_castSucc_cons, Fin.cons_zero, Fin.tail_cons]

/-- The Hochschild boundary commutes with multiplication of the zeroth factor. -/
theorem b_comp_zerothFactorMul (n : ℕ) (a : A) :
    b R A n ∘ₗ zerothFactorMul R A (n + 1) a = zerothFactorMul R A n a ∘ₗ b R A n := by
  apply hom_ext
  intro x
  simp only [LinearMap.comp_apply, zerothFactorMul_tensor, b_tensor, map_sum, map_zsmul]
  simp only [hochschildFace_zerothFactorMul]

/-- The normalized chain endomorphism given by multiplication of the zeroth factor. -/
def zerothFactorChainMap (a : A) : chainComplex R A ⟶ chainComplex R A :=
  ChainComplex.ofHom (fun n ↦ (chainComplexXIso R A n).hom ≫
    ModuleCat.ofHom (zerothFactorMul R A n a) ≫ (chainComplexXIso R A n).inv) fun n ↦ by
      rw [← cancel_mono (chainComplexXIso R A n).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [chainComplex_d_assoc, chainComplex_d, Iso.inv_hom_id_assoc]
      congr 1
      exact ModuleCat.hom_ext (b_comp_zerothFactorMul R A n a)

/-- Multiplication on normalized homology induced by the zeroth-factor chain endomorphism. -/
def zerothFactorHomologyMap (n : ℕ) (a : A) :
    (chainComplex R A).homology n ⟶ (chainComplex R A).homology n :=
  HomologicalComplex.homologyMap (zerothFactorChainMap R A a) n


/-- The component of the zeroth-factor chain map is the corresponding coefficient endomorphism. -/
theorem zerothFactorChainMap_f (a : A) (n : ℕ) :
    (zerothFactorChainMap R A a).f n ≫ (chainComplexXIso R A n).hom =
      (chainComplexXIso R A n).hom ≫ ModuleCat.ofHom (zerothFactorMul R A n a) := by
  simp [zerothFactorChainMap, ChainComplex.ofHom]

/-- The zeroth-factor chain endomorphism is additive in the coefficient. -/
theorem zerothFactorChainMap_add (a b : A) :
    zerothFactorChainMap R A (a + b) = zerothFactorChainMap R A a + zerothFactorChainMap R A b := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply (cancel_mono (chainComplexXIso R A n).hom).mp
  simp only [HomologicalComplex.add_f_apply, Preadditive.add_comp, zerothFactorChainMap_f,
    ← Preadditive.comp_add]
  congr 1
  apply ModuleCat.hom_ext
  simpa only [zerothFactorAction_apply, ModuleCat.hom_ofHom, ModuleCat.hom_add]
    using (zerothFactorAction R A n).map_add a b

/-- Multiplication of coefficients corresponds to composition of the chain endomorphisms. -/
theorem zerothFactorChainMap_mul (a b : A) :
    zerothFactorChainMap R A (a * b) = zerothFactorChainMap R A b ≫ zerothFactorChainMap R A a := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply (cancel_mono (chainComplexXIso R A n).hom).mp
  rw [HomologicalComplex.comp_f, Category.assoc, zerothFactorChainMap_f,
    zerothFactorChainMap_f, ← Category.assoc ((zerothFactorChainMap R A b).f n),
    zerothFactorChainMap_f, Category.assoc]
  congr 1
  apply ModuleCat.hom_ext
  simpa only [zerothFactorAction_apply, ModuleCat.hom_ofHom, ModuleCat.hom_comp,
    Module.End.mul_eq_comp] using (zerothFactorAction R A n).map_mul a b

/-- The zero coefficient acts by the zero chain endomorphism. -/
@[simp]
theorem zerothFactorChainMap_zero : zerothFactorChainMap R A 0 = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply (cancel_mono (chainComplexXIso R A n).hom).mp
  rw [HomologicalComplex.zero_f, zero_comp, zerothFactorChainMap_f]
  have hd : ModuleCat.ofHom (zerothFactorMul R A n 0) =
      (0 : ModuleCat.of R (normalizedHochschildChains R A n) ⟶ _) :=
    ModuleCat.hom_ext (by simpa only [zerothFactorAction_apply, ModuleCat.hom_ofHom,
      ModuleCat.hom_zero] using (zerothFactorAction R A n).map_zero)
  rw [hd, comp_zero]

/-- The unit coefficient acts by the identity chain endomorphism. -/
@[simp]
theorem zerothFactorChainMap_one : zerothFactorChainMap R A 1 = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply (cancel_mono (chainComplexXIso R A n).hom).mp
  rw [HomologicalComplex.id_f, Category.id_comp, zerothFactorChainMap_f]
  have hd : ModuleCat.ofHom (zerothFactorMul R A n 1) =
      (𝟙 (ModuleCat.of R (normalizedHochschildChains R A n))) :=
    ModuleCat.hom_ext (by simpa only [zerothFactorAction_apply, ModuleCat.hom_ofHom,
      ModuleCat.hom_id, Module.End.one_eq_id] using (zerothFactorAction R A n).map_one)
  rw [hd, Category.comp_id]

/-- The action of the coefficient algebra on normalized Hochschild homology. -/
def zerothFactorHomologyAction (n : ℕ) :
    A →+* Module.End R ((chainComplex R A).homology n) where
  toFun a := (zerothFactorHomologyMap R A n a).hom
  map_zero' := by
    rw [zerothFactorHomologyMap, zerothFactorChainMap_zero, HomologicalComplex.homologyMap_zero]
    rfl
  map_one' := by
    rw [zerothFactorHomologyMap, zerothFactorChainMap_one, HomologicalComplex.homologyMap_id]
    rfl
  map_add' a b := by
    simp only [zerothFactorHomologyMap, zerothFactorChainMap_add,
      HomologicalComplex.homologyMap_add,
      ModuleCat.hom_add]
  map_mul' a b := by
    simp only [zerothFactorHomologyMap, zerothFactorChainMap_mul,
      HomologicalComplex.homologyMap_comp,
      ModuleCat.hom_comp, Module.End.mul_eq_comp]


/-- The bundled homology action evaluates as the induced map on homology. -/
@[simp]
theorem zerothFactorHomologyAction_apply (n : ℕ) (a : A) :
    zerothFactorHomologyAction R A n a = (zerothFactorHomologyMap R A n a).hom := (rfl)

/-- A coefficient from the base ring acts by the corresponding scalar on chains. -/
theorem zerothFactorChainMap_algebraMap (r : R) :
    zerothFactorChainMap R A (algebraMap R A r) = r • 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply (cancel_mono (chainComplexXIso R A n).hom).mp
  rw [zerothFactorChainMap_f, zerothFactorMul_algebraMap, HomologicalComplex.smul_f_apply,
    HomologicalComplex.id_f, Linear.smul_comp, Category.id_comp]
  have h : ModuleCat.ofHom (r • (1 : Module.End R (normalizedHochschildChains R A n))) =
      r • 𝟙 _ := ModuleCat.hom_ext rfl
  rw [h, Linear.comp_smul, Category.comp_id]

/-- The coefficient action extends the original scalar action of the base ring. -/
theorem zerothFactorHomologyAction_algebraMap (n : ℕ) (r : R) :
    zerothFactorHomologyAction R A n (algebraMap R A r) = r • 1 := by
  simp only [zerothFactorHomologyAction, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    zerothFactorHomologyMap, zerothFactorChainMap_algebraMap, HomologicalComplex.homologyMap_smul,
    HomologicalComplex.homologyMap_id]
  rfl

/-- The module structure on normalized Hochschild homology induced by the zeroth factor. -/
abbrev zerothFactorHomologyModule (n : ℕ) : Module A ((chainComplex R A).homology n) :=
  Module.compHom _ (zerothFactorHomologyAction R A n)

/-- In the zeroth-factor module structure, scalar multiplication is the homology action. -/
theorem zerothFactorHomologyModule_smul (n : ℕ) (x : A)
    (h : (chainComplex R A).homology n) :
    letI := zerothFactorHomologyModule R A n
    x • h = zerothFactorHomologyAction R A n x h :=
  (rfl)

/-- The zeroth-factor module structure is compatible with restriction of scalars to the base. -/
theorem zerothFactorHomologyTower (n : ℕ) :
    letI := zerothFactorHomologyModule R A n
    IsScalarTower R A ((chainComplex R A).homology n) := by
  let := zerothFactorHomologyModule R A n
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  rw [zerothFactorHomologyModule_smul, zerothFactorHomologyAction_algebraMap, LinearMap.smul_apply,
    one_apply_eq_self]

/-- The homology coefficient action takes a class to the class of the acted-on cycle. -/
theorem zerothFactorHomologyAction_homologyπ (n : ℕ) (a : A)
    (z : (chainComplex R A).cycles n) :
    zerothFactorHomologyAction R A n a ((chainComplex R A).homologyπ n z) =
      (chainComplex R A).homologyπ n
        (HomologicalComplex.cyclesMap (zerothFactorChainMap R A a) n z) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (zerothFactorChainMap R A a) n) z
  simp only [ConcreteCategory.comp_apply] at h
  simpa only [zerothFactorHomologyAction, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    zerothFactorHomologyMap] using h

/-- The cycle action multiplies the zeroth factor of the underlying chain. -/
theorem iCycles_zerothFactorChainMap (n : ℕ) (a : A) (z : (chainComplex R A).cycles n) :
    (chainComplexXIso R A n).hom ((chainComplex R A).iCycles n
      (HomologicalComplex.cyclesMap (zerothFactorChainMap R A a) n z)) =
      zerothFactorMul R A n a ((chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z)) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (zerothFactorChainMap R A a) n) z
  simp only [ConcreteCategory.comp_apply] at h
  rw [h, ← ConcreteCategory.comp_apply, zerothFactorChainMap_f, ConcreteCategory.comp_apply,
    ModuleCat.ofHom_apply]

end TauCeti.normalizedHochschildChains
