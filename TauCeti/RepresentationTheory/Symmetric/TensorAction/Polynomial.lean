/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Equivalence
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Hecke
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Homogeneous polynomial representations as modules over the place centralizer

Green's comparison identifies the Schur algebra with the centralizer of the place
permutations. Transporting finite coalgebra duality along this comparison describes
degree-`n` polynomial representations over any commutative ring, including over finite
fields where rational points need not span the Schur algebra.

`SchurAlgebra.tensorCentralizerModuleEquivalence` keeps the elements of the modules and
the values of the morphisms. Its inverse reconstructs the coaction by pairing each
monomial with the action of its orbit indicator. The module itself can be infinite.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §2, Theorem 2.6c.
* M. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public noncomputable section

open CategoryTheory Module
open scoped TensorProduct

namespace TauCeti.SchurAlgebra

open MatrixMonoid ComoduleCat

universe w

variable {R ι M : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] [Module R M] (n : ℕ) (b : Basis ι R M)

local notation "𝒞" => Subcoalgebra.toSubmodule (homogeneousSubcoalgebra R ι n)
local notation "A" => Subalgebra.centralizer R
  (Set.range (Representation.asAlgebraHom (PiTensorProduct.reindexRepresentation R M (Fin n))))

-- The carrier must reduce in both directions to use the original elements in the formulas.
/-- Right comodules over degree-`n` matrix coordinates are equivalent to left modules
over the centralizer of place permutations on the tensor power of the based module. -/
@[expose] def tensorCentralizerModuleEquivalence :
    ComoduleCat.{_, _, w} R 𝒞 ≌ ModuleCat.{w} A :=
  let e : WithConv (Module.Dual R 𝒞) ≃+* A := (equivTensorCentralizer R n b).toRingEquiv
  (convolutionModuleEquivalence R 𝒞).trans
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).symm

local notation "E" => tensorCentralizerModuleEquivalence n b

/-- A commuting operator acts by contracting the coaction against its Schur functional. -/
@[simp]
theorem tensorCentralizerModuleEquivalence_functor_obj_smul
    (X : ComoduleCat.{_, _, w} R 𝒞) (a : A) (x : (E).functor.obj X) :
    a • x = LinearMap.tensorComponent ((equivTensorCentralizer R n b).symm a).ofConv
      (Comodule.coact (R := R) (C := 𝒞) (M := X) x) := by
  let e : WithConv (Module.Dual R 𝒞) ≃+* A := (equivTensorCentralizer R n b).toRingEquiv
  have hs := ModuleCat.restrictScalars.smul_def e.symm.toRingHom
    (M := (toConvolutionModuleCat R 𝒞).obj X) a x
  exact hs.trans (toConvolutionModuleCat_obj_smul R 𝒞 X (e.symm a) x)

/-- A comodule morphism acts unchanged on elements. -/
@[simp]
theorem tensorCentralizerModuleEquivalence_functor_map_apply
    {X Y : ComoduleCat.{_, _, w} R 𝒞} (f : X ⟶ Y) (x : X) :
    ((E).functor.map f).hom x = f x := by
  let e : WithConv (Module.Dual R 𝒞) ≃+* A := (equivTensorCentralizer R n b).toRingEquiv
  have hf := ModuleCat.restrictScalars.map_apply (R := A) e.symm.toRingHom
    ((toConvolutionModuleCat R 𝒞).map f) x
  exact hf.trans (toConvolutionModuleCat_map_apply R 𝒞 f x)

/-- A centralizer-linear map acts unchanged on the reconstructed comodules. -/
@[simp]
theorem tensorCentralizerModuleEquivalence_inverse_map_apply
    {X Y : ModuleCat.{w} A} (f : X ⟶ Y) (x : X) :
    dsimp% (E).inverse.map f x = f x := by
  let e : WithConv (Module.Dual R 𝒞) ≃+* A := (equivTensorCentralizer R n b).toRingEquiv
  have hf := ofConvolutionModuleCat_map_apply R 𝒞
    ((ModuleCat.restrictScalars e.toRingHom).map f) x
  have hg := ModuleCat.restrictScalars.map_apply
    (R := WithConv (Module.Dual R 𝒞)) e.toRingHom f x
  exact hf.trans hg

-- Restriction along a ring equivalence preserves elements. In the composite unit
-- and counit its comparison maps reduce to identities, leaving the convolution maps.
/-- The unit identifies each element with itself after reconstruction. -/
@[simp]
theorem tensorCentralizerModuleEquivalence_unitIso_hom_app_apply
    (X : ComoduleCat.{_, _, w} R 𝒞) (x : X) :
    dsimp% ((E).unitIso.hom.app X) x = x := by
  exact convolutionModuleEquivalence_unitIso_hom_app_apply R 𝒞
    X x

/-- The inverse unit preserves elements. -/
@[simp]
theorem tensorCentralizerModuleEquivalence_unitIso_inv_app_apply
    (X : ComoduleCat.{_, _, w} R 𝒞) (x : (E).inverse.obj ((E).functor.obj X)) :
    dsimp% ((E).unitIso.inv.app X) x = x := by
  exact convolutionModuleEquivalence_unitIso_inv_app_apply R 𝒞
    X x

/-- The counit recovers the original module element. -/
@[simp]
theorem tensorCentralizerModuleEquivalence_counitIso_hom_app_apply
    (X : ModuleCat.{w} A) (x : (E).functor.obj ((E).inverse.obj X)) :
    dsimp% ((E).counitIso.hom.app X).hom x = x := by
  erw [convolutionModuleEquivalence_counitIso_hom_app_apply R 𝒞]

/-- The inverse counit preserves elements. -/
@[simp]
theorem tensorCentralizerModuleEquivalence_counitIso_inv_app_apply
    (X : ModuleCat.{w} A) (x : X) :
    dsimp% ((E).counitIso.inv.app X).hom x = x := by
  erw [convolutionModuleEquivalence_counitIso_inv_app_apply R 𝒞]
  rfl

-- The type annotations distinguish the centralizer action from the reconstructed
-- ground-ring action on the same elements.
/-- Contraction of the reconstructed coaction recovers the action of the corresponding
commuting operator. -/
@[simp]
theorem tensorComponent_coact_tensorCentralizerModuleEquivalence_inverse_obj
    (X : ModuleCat.{w} A) (φ : Module.Dual R 𝒞) (x : (E).inverse.obj X) :
    LinearMap.tensorComponent φ (Comodule.coact (R := R) (C := 𝒞) x) =
      equivTensorCentralizer R n b (WithConv.toConv φ) • (show X from x) := by
  -- Reduce the composite inverse to reconstruction on the restricted module.
  erw [tensorComponent_coact_ofConvolutionModuleCat_obj R 𝒞
    ((ModuleCat.restrictScalars (equivTensorCentralizer R n b).toRingEquiv.toRingHom).obj X) φ]
  rw [ModuleCat.restrictScalars.smul_def]
  rfl

/-- Reconstruction in the monomial basis. Each coefficient of the coaction is the
action of the orbit indicator with that letter-pair count. Any enumeration works,
for example `(Finsupp.finite_of_degree_eq n).fintype`. -/
theorem tensorCentralizerModuleEquivalence_inverse_obj_coact_eq_sum
    [Fintype {s : (ι × ι) →₀ ℕ // s.degree = n}]
    (X : ModuleCat.{w} A) (x : (E).inverse.obj X) :
    Comodule.coact (R := R) (C := 𝒞) x =
      ∑ s, (show (E).inverse.obj X from
        equivTensorCentralizer R n b (basis R ι n s) • (show X from x)) ⊗ₜ[R]
          homogeneousSubcoalgebraBasis R ι n s := by
  let c := homogeneousSubcoalgebraBasis R ι n
  have h (s) : WithConv.toConv (c.coord s) = basis R ι n s := by
    apply WithConv.ofConv_injective
    apply c.ext
    intro t
    simp [c, basis_apply, Finsupp.single_apply, eq_comm]
  -- Unpack the composite inverse to use finite-dual reconstruction.
  erw [ofConvolutionModuleCat_obj_coact_eq_sum R 𝒞
    ((ModuleCat.restrictScalars (equivTensorCentralizer R n b).toRingEquiv.toRingHom).obj X) c]
  apply Finset.sum_congr rfl
  intro s _
  rw [h, ModuleCat.restrictScalars.smul_def]
  rfl

/-- Ground scalars on the reconstructed comodule act through the original centralizer
algebra structure. -/
theorem tensorCentralizerModuleEquivalence_inverse_obj_smul
    (X : ModuleCat.{w} A) (r : R) (x : (E).inverse.obj X) :
    r • x = algebraMap R A r • (show X from x) := by
  -- Expose the two successive restrictions, first along Green's comparison, then
  -- along the scalar map into the convolution dual.
  erw [ofConvolutionModuleCat_obj_smul R 𝒞
    ((ModuleCat.restrictScalars (equivTensorCentralizer R n b).toRingEquiv.toRingHom).obj X) r]
  rw [ModuleCat.restrictScalars.smul_def]
  exact congrArg (fun a : A => a • (show X from x)) ((equivTensorCentralizer R n b).commutes r)

local notation "T" => ModuleCat.of A (⨂[R] _ : Fin n, M)
local notation "v" => Basis.piTensorProduct fun _ : Fin n ↦ b

/-- On tensor space itself the inverse comparison gives the polynomial tensor action:
the coefficient of output word `I` on input `J` is the word monomial `x_{I,J}`. -/
theorem tensorCentralizerModuleEquivalence_inverse_obj_coact_piTensorProduct (J : Fin n → ι) :
    Comodule.coact (R := R) (C := 𝒞) (M := (E).inverse.obj T)
        (show (E).inverse.obj T from v J) =
      ∑ I : Fin n → ι, (show (E).inverse.obj T from v I) ⊗ₜ[R]
        homogeneousWordMonomial R ι I J := by
  apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
  intro φ
  rw [tensorComponent_coact_tensorCentralizerModuleEquivalence_inverse_obj]
  rw [map_sum]
  let a := equivTensorCentralizer R n b (WithConv.toConv φ)
  refine ((v).sum_repr (a.val (v J))).symm.trans ?_
  apply Finset.sum_congr rfl
  intro I _
  rw [repr_equivTensorCentralizer_apply]
  -- Read the basis vector in the reconstructed module before contracting.
  erw [LinearMap.tensorComponent_tmul, tensorCentralizerModuleEquivalence_inverse_obj_smul n b T]
  exact (algebraMap_smul A (φ (homogeneousWordMonomial R ι I J)) (v I)).symm

end TauCeti.SchurAlgebra
