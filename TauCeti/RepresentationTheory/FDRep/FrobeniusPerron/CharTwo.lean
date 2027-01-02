/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.FrobeniusPerron
public import TauCeti.Data.ZMod.Two
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Abelian
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.FDRep.Pivotal
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.GrothendieckRing
public import TauCeti.Algebra.Category.FGModuleCat.Finite
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.FDRep.Rigid
public import TauCeti.RepresentationTheory.FDRep.Unit
public import TauCeti.RepresentationTheory.GrothendieckGroup.FDRep
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Equivalence
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.RepresentationTheory.Rep.TensorShortExact
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import TauCeti.RepresentationTheory.Semisimple.NonSemisimple
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple


/-!
# The standard two-dimensional S₃-representation in characteristic two

Let 𝔽₂ be the field with two elements and identify S₃ with GL₂(𝔽₂). This file constructs the
natural two-dimensional representation V and an explicit filtration of V ⊗ V with factors
V, 𝟙, 𝟙. Consequently its ordinary Grothendieck class satisfies [V]² = [V] + 2[𝟙], and positivity
of the finite-tensor-category Frobenius--Perron character gives FPdim(V) = 2. The tensor square
is not semisimple: its two-dimensional kernel is a nonsplit extension of 𝟙 by 𝟙.

The class relation is also transported through the existing strong monoidal equivalence from
FDRep to finite-dimensional modules over the group algebra. It is stated in the native exact
Grothendieck ring of FiniteHopfModuleCat.

## Main results

* standard_square_class: [V]² = [V] + 2[𝟙] in ordinary K₀ of FDRep;
* frobeniusPerronDim_standard: FPdim(V) = 2;
* standard_tensor_not_isSemisimpleRepresentation: V ⊗ V is not semisimple;
* hopf_standard_square_class: the same relation in native finite-Hopf-module exact K₀.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, AMS 2015,
  Definition 3.3.1 and Propositions 3.3.6, 3.3.13 (printed pp. 52--56), and Lemma 4.5.1,
  Definition 4.5.2, Proposition 4.5.4, Example 4.5.5, and Proposition 4.5.7
  (printed pp. 71--73).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Kronecker

public noncomputable section

namespace TauCeti.FrobeniusPerron.SymmetricThreeCharTwo

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The field with two elements. -/
abbrev 𝔽₂ := ZMod 2
/-- The group `GL₂(𝔽₂)`, isomorphic to the symmetric group `S₃`. -/
abbrev G := GL (Fin 2) 𝔽₂

/-- The identity of `GL₂(𝔽₂)`, viewed as the matrix form of the standard representation. -/
@[expose] def standardHom : G →* GL (Fin 2) 𝔽₂ := MonoidHom.id G

/-- The Kronecker square of `standardHom`, the matrix form of the tensor square. -/
@[expose] def tensorHom : G →* GL (Fin 2 × Fin 2) 𝔽₂ :=
  Matrix.GeneralLinearGroup.kroneckerHom.comp (standardHom.prod standardHom)

/-- The standard two-dimensional representation `V` of `GL₂(𝔽₂)` on `Fin 2 → 𝔽₂`. -/
@[expose] def standardRep : Representation 𝔽₂ G (Fin 2 → 𝔽₂) :=
  Representation.ofGL standardHom

/-- The tensor square `V ⊗ V`, in the coordinates `Fin 2 × Fin 2 → 𝔽₂`. -/
@[expose] def tensorRep : Representation 𝔽₂ G (Fin 2 × Fin 2 → 𝔽₂) :=
  Representation.ofGL tensorHom

/-- The matrix, in the standard coordinates, of the equivariant surjection `V ⊗ V → V`. -/
@[expose] def quotientMatrix : Matrix (Fin 2) (Fin 2 × Fin 2) 𝔽₂ := fun i j ↦
  if i = 0 then if j = (1, 1) then 0 else 1
  else if j = (0, 0) then 0 else 1

/-- The linear map `V ⊗ V → V` given by `quotientMatrix`. -/
@[expose] def quotientLinear : (Fin 2 × Fin 2 → 𝔽₂) →ₗ[𝔽₂] (Fin 2 → 𝔽₂) :=
  quotientMatrix.mulVecLin

theorem quotientLinear_intertwines :
    Representation.IsIntertwiningMap tensorRep standardRep quotientLinear := by
  refine (Representation.isIntertwiningMap_ofGL_comp_mulVecLin_iff
    tensorHom standardHom (MonoidHom.id G) (MonoidHom.id G) quotientMatrix).2 ?_
  intro g
  have hdet : Matrix.det (g : Matrix (Fin 2) (Fin 2) 𝔽₂) = 1 := by
    have h := congrArg Units.val
      (Subsingleton.elim (Matrix.GeneralLinearGroup.det g) 1)
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using h
  ext i j
  rcases j with ⟨j, k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    rcases ZMod.eq_zero_or_eq_one (g.val 0 0) with h00 | h00 <;>
    rcases ZMod.eq_zero_or_eq_one (g.val 0 1) with h01 | h01 <;>
    rcases ZMod.eq_zero_or_eq_one (g.val 1 0) with h10 | h10 <;>
    rcases ZMod.eq_zero_or_eq_one (g.val 1 1) with h11 | h11
  all_goals
    simp_all [quotientMatrix, tensorHom, standardHom,
      Matrix.GeneralLinearGroup.coe_kroneckerHom, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.det_fin_two, CharTwo.add_self_eq_zero]

/-- The equivariant surjection `V ⊗ V → V`. -/
@[expose] def quotient : tensorRep.IntertwiningMap standardRep :=
  quotientLinear.intertwiningMap_of_isIntertwiningMap _ _
    quotientLinear_intertwines.isIntertwining

/-- The two-dimensional kernel of the surjection `V ⊗ V → V`. -/
abbrev kernel : Subrepresentation tensorRep := quotient.ker

/-- The invariant vector `e₀ ⊗ e₁ + e₁ ⊗ e₀` of `V ⊗ V`. -/
@[expose] def fixedVector : Fin 2 × Fin 2 → 𝔽₂ := fun i ↦
  if i = (0, 1) ∨ i = (1, 0) then 1 else 0

theorem fixedVector_invariant (g : G) : tensorRep g fixedVector = fixedVector := by
  have hdet : Matrix.det (g : Matrix (Fin 2) (Fin 2) 𝔽₂) = 1 := by
    have h := congrArg Units.val
      (Subsingleton.elim (Matrix.GeneralLinearGroup.det g) 1)
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using h
  funext i
  rcases i with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [tensorRep, tensorHom, standardHom, Representation.ofGL_apply,
      Matrix.toLin'_apply', Matrix.mulVec, dotProduct, fixedVector,
      Matrix.GeneralLinearGroup.coe_kroneckerHom, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.det_fin_two] at hdet ⊢
  · simpa [mul_comm] using CharTwo.add_self_eq_zero (g.val 0 0 * g.val 0 1)
  · simpa [sub_eq_add_neg] using hdet
  · simpa [sub_eq_add_neg, add_comm, mul_comm] using hdet
  · simpa [mul_comm] using CharTwo.add_self_eq_zero (g.val 1 0 * g.val 1 1)

theorem fixedVector_mem_kernel : fixedVector ∈ kernel := by
  change quotientLinear fixedVector = 0
  ext i
  fin_cases i <;> decide

/-- The invariant vector `fixedVector`, as an element of `kernel`. -/
@[expose] def fixedVectorKernel : kernel.toSubmodule := ⟨fixedVector, fixedVector_mem_kernel⟩

/-- The linear inclusion of the trivial line into `kernel`, spanned by `fixedVector`. -/
@[expose] def trivialInclusionLinear : 𝔽₂ →ₗ[𝔽₂] kernel.toSubmodule :=
  LinearMap.toSpanSingleton 𝔽₂ kernel.toSubmodule fixedVectorKernel

/-- The linear form on `V ⊗ V` summing the coordinates at `(0, 1)` and `(1, 0)`. -/
@[expose] def alternatingLinear : (Fin 2 × Fin 2 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂ :=
  (LinearMap.proj (0, 1) : (Fin 2 × Fin 2 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) +
    (LinearMap.proj (1, 0) : (Fin 2 × Fin 2 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂)

/-- The restriction of `alternatingLinear` to `kernel`. -/
@[expose] def trivialQuotientLinear : kernel.toSubmodule →ₗ[𝔽₂] 𝔽₂ :=
  alternatingLinear.comp kernel.toSubmodule.subtype

theorem alternatingLinear_invariant (g : G) (z : Fin 2 × Fin 2 → 𝔽₂) :
    alternatingLinear (tensorRep g z) = alternatingLinear z := by
  have htwo : (2 : 𝔽₂) = 0 := by decide
  have hneg (x : 𝔽₂) : -x = x := by
    rcases ZMod.eq_zero_or_eq_one x with rfl | rfl <;> decide
  have hdet : Matrix.det (g : Matrix (Fin 2) (Fin 2) 𝔽₂) = 1 := by
    have h := congrArg Units.val
      (Subsingleton.elim (Matrix.GeneralLinearGroup.det g) 1)
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using h
  have hdet' :
      g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  suffices hExpanded :
    g.val 0 0 * g.val 1 0 * z (0, 0) +
          g.val 0 0 * g.val 1 1 * z (0, 1) +
          (g.val 0 1 * g.val 1 0 * z (1, 0) +
            g.val 0 1 * g.val 1 1 * z (1, 1)) +
        (g.val 1 0 * g.val 0 0 * z (0, 0) +
          g.val 1 0 * g.val 0 1 * z (0, 1) +
          (g.val 1 1 * g.val 0 0 * z (1, 0) +
            g.val 1 1 * g.val 0 1 * z (1, 1))) =
      z (0, 1) + z (1, 0) by
    simpa [alternatingLinear, tensorRep, tensorHom, standardHom,
      Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.mulVec, dotProduct,
      Matrix.GeneralLinearGroup.coe_kroneckerHom, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] using hExpanded
  rw [← one_mul (z (0, 1) + z (1, 0)), ← hdet']
  ring_nf
  simp only [sub_eq_add_neg, hneg, htwo, mul_zero, zero_add, add_zero]

theorem trivialInclusionLinear_intertwines :
    Representation.IsIntertwiningMap (Representation.trivial 𝔽₂ G 𝔽₂)
      kernel.toRepresentation trivialInclusionLinear := by
  constructor
  intro g a
  apply Subtype.ext
  simp only [trivialInclusionLinear, LinearMap.toSpanSingleton_apply,
    Representation.trivial_apply, map_smul]
  exact congrArg (a • ·) (fixedVector_invariant g).symm

theorem trivialQuotientLinear_intertwines :
    Representation.IsIntertwiningMap kernel.toRepresentation
      (Representation.trivial 𝔽₂ G 𝔽₂) trivialQuotientLinear := by
  constructor
  intro g z
  simpa [trivialQuotientLinear] using alternatingLinear_invariant g z.val

/-- The equivariant inclusion of the trivial representation into `kernel`. -/
@[expose] def trivialInclusion :
    (Representation.trivial 𝔽₂ G 𝔽₂).IntertwiningMap kernel.toRepresentation :=
  trivialInclusionLinear.intertwiningMap_of_isIntertwiningMap _ _
    trivialInclusionLinear_intertwines.isIntertwining

/-- The equivariant surjection from `kernel` onto the trivial representation. -/
@[expose] def trivialQuotient :
    kernel.toRepresentation.IntertwiningMap (Representation.trivial 𝔽₂ G 𝔽₂) :=
  trivialQuotientLinear.intertwiningMap_of_isIntertwiningMap _ _
    trivialQuotientLinear_intertwines.isIntertwining

@[simp]
theorem quotient_apply (x : Fin 2 × Fin 2 → 𝔽₂) : quotient x = quotientLinear x := rfl

@[simp]
theorem trivialInclusion_apply (x : 𝔽₂) :
    trivialInclusion x = trivialInclusionLinear x := rfl

@[simp]
theorem trivialQuotient_apply (x : kernel.toSubmodule) :
    trivialQuotient x = trivialQuotientLinear x := rfl

/-- A vector of `kernel` that maps to `1` in the trivial quotient. -/
@[expose] def extensionVector : Fin 2 × Fin 2 → 𝔽₂ := fun i ↦
  if i = (0, 0) ∨ i = (1, 0) ∨ i = (1, 1) then 1 else 0

theorem extensionVector_mem_kernel : extensionVector ∈ kernel := by
  change quotientLinear extensionVector = 0
  ext i
  fin_cases i <;> decide

/-- The vector `extensionVector`, as an element of `kernel`. -/
@[expose] def extensionVectorKernel : kernel.toSubmodule :=
  ⟨extensionVector, extensionVector_mem_kernel⟩

theorem trivialQuotientLinear_extensionVectorKernel :
    trivialQuotientLinear extensionVectorKernel = 1 := by
  decide

theorem trivialQuotientLinear_surjective : Function.Surjective trivialQuotientLinear := by
  intro a
  refine ⟨a • extensionVectorKernel, ?_⟩
  rw [map_smul, trivialQuotientLinear_extensionVectorKernel, smul_eq_mul, mul_one]

theorem exact_trivialLinear :
    Function.Exact trivialInclusionLinear trivialQuotientLinear := by
  intro z
  constructor
  · intro hz
    have hk := z.property
    change quotientLinear z.val = 0 at hk
    have hk0 := congrFun hk 0
    have hk1 := congrFun hk 1
    change alternatingLinear z.val = 0 at hz
    simp [quotientLinear, quotientMatrix, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two] at hk0 hk1
    simp [alternatingLinear] at hz
    refine ⟨z.val (0, 1), ?_⟩
    apply Subtype.ext
    funext i
    rcases i with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    all_goals
      rcases ZMod.eq_zero_or_eq_one (z.val (0, 0)) with h00 | h00 <;>
      rcases ZMod.eq_zero_or_eq_one (z.val (0, 1)) with h01 | h01 <;>
      rcases ZMod.eq_zero_or_eq_one (z.val (1, 0)) with h10 | h10 <;>
      rcases ZMod.eq_zero_or_eq_one (z.val (1, 1)) with h11 | h11
    all_goals
      simp_all [trivialInclusionLinear, fixedVectorKernel, fixedVector]
  · rintro ⟨a, rfl⟩
    simp [trivialQuotientLinear, trivialInclusionLinear, alternatingLinear,
      fixedVectorKernel, fixedVector, CharTwo.add_self_eq_zero]

theorem kernelSubtype_comp_quotient :
    Rep.ofHom kernel.subtype ≫ Rep.ofHom quotient = 0 := by
  rw [Rep.hom_ext_iff, Rep.hom_comp, Rep.hom_ofHom, Rep.hom_ofHom, Rep.zero_hom]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  have hx := x.property
  change quotientLinear x.val = 0 at hx
  rw [Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply]
  rw [Representation.IntertwiningMap.coe_toLinearMap, quotient_apply,
    Representation.IntertwiningMap.coe_toLinearMap, Subrepresentation.coe_subtype,
    Representation.IntertwiningMap.coe_toLinearMap,
    Representation.IntertwiningMap.coe_zero, Pi.zero_apply]
  exact hx

theorem trivialInclusion_comp_trivialQuotient :
    Rep.ofHom trivialInclusion ≫ Rep.ofHom trivialQuotient = 0 := by
  rw [Rep.hom_ext_iff, Rep.hom_comp, Rep.hom_ofHom, Rep.hom_ofHom, Rep.zero_hom]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  rw [Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply]
  change trivialQuotientLinear (trivialInclusionLinear x) = 0
  exact (exact_trivialLinear (trivialInclusionLinear x)).2 ⟨x, rfl⟩

/-- The standard representation `V` as an object of `FDRep 𝔽₂ G`. -/
abbrev Standard : FDRep 𝔽₂ G := FDRep.of standardRep
/-- The coordinate model of `V ⊗ V` as an object of `FDRep 𝔽₂ G`. -/
abbrev TensorSquareModel : FDRep 𝔽₂ G := FDRep.of tensorRep
/-- The kernel of `V ⊗ V → V` as an object of `FDRep 𝔽₂ G`. -/
abbrev KernelModel : FDRep 𝔽₂ G := FDRep.of kernel.toRepresentation
/-- The trivial one-dimensional representation as an object of `FDRep 𝔽₂ G`. -/
abbrev Trivial : FDRep 𝔽₂ G :=
  FDRep.of (Representation.trivial 𝔽₂ G 𝔽₂)

/-- The inclusion of the kernel into the tensor square, as a morphism of `Rep 𝔽₂ G`. -/
@[expose] def kernelInclusionRep :
    (forget₂ (FDRep 𝔽₂ G) (Rep 𝔽₂ G)).obj KernelModel ⟶
      (forget₂ (FDRep 𝔽₂ G) (Rep 𝔽₂ G)).obj TensorSquareModel :=
  Rep.ofHom kernel.subtype

/-- The surjection `V ⊗ V → V`, as a morphism of `Rep 𝔽₂ G`. -/
@[expose] def quotientRep :
    (forget₂ (FDRep 𝔽₂ G) (Rep 𝔽₂ G)).obj TensorSquareModel ⟶
      (forget₂ (FDRep 𝔽₂ G) (Rep 𝔽₂ G)).obj Standard :=
  Rep.ofHom quotient

/-- The inclusion of the trivial line into the kernel, as a morphism of `Rep 𝔽₂ G`. -/
@[expose] def trivialInclusionRep :
    (forget₂ (FDRep 𝔽₂ G) (Rep 𝔽₂ G)).obj Trivial ⟶
      (forget₂ (FDRep 𝔽₂ G) (Rep 𝔽₂ G)).obj KernelModel :=
  Rep.ofHom trivialInclusion

/-- The surjection from the kernel onto the trivial representation, in `Rep 𝔽₂ G`. -/
@[expose] def trivialQuotientRep :
    (forget₂ (FDRep 𝔽₂ G) (Rep 𝔽₂ G)).obj KernelModel ⟶
      (forget₂ (FDRep 𝔽₂ G) (Rep 𝔽₂ G)).obj Trivial :=
  Rep.ofHom trivialQuotient

@[simp]
theorem kernelInclusionRep_hom : kernelInclusionRep.hom = kernel.subtype := rfl

theorem kernelInclusionRep_comp_quotientRep :
    kernelInclusionRep ≫ quotientRep = 0 := by
  rw [kernelInclusionRep, quotientRep]
  exact kernelSubtype_comp_quotient

theorem trivialInclusionRep_comp_trivialQuotientRep :
    trivialInclusionRep ≫ trivialQuotientRep = 0 := by
  rw [trivialInclusionRep, trivialQuotientRep]
  exact trivialInclusion_comp_trivialQuotient

/-- The inclusion of the kernel into the tensor square, as a morphism of `FDRep 𝔽₂ G`. -/
@[expose] def kernelInclusionFD : KernelModel ⟶ TensorSquareModel :=
  FDRep.forget₂HomLinearEquiv _ _ kernelInclusionRep

/-- The surjection `V ⊗ V → V`, as a morphism of `FDRep 𝔽₂ G`. -/
@[expose] def quotientFD : TensorSquareModel ⟶ Standard :=
  FDRep.forget₂HomLinearEquiv _ _ quotientRep

/-- The inclusion of the trivial line into the kernel, in `FDRep 𝔽₂ G`. -/
@[expose] def trivialInclusionFD : Trivial ⟶ KernelModel :=
  FDRep.forget₂HomLinearEquiv _ _ trivialInclusionRep

/-- The surjection from the kernel onto the trivial representation, in `FDRep 𝔽₂ G`. -/
@[expose] def trivialQuotientFD : KernelModel ⟶ Trivial :=
  FDRep.forget₂HomLinearEquiv _ _ trivialQuotientRep

@[simp]
theorem kernelInclusionFD_apply (x : KernelModel) :
    (ConcreteCategory.hom kernelInclusionFD.hom.hom) x = x.val := by
  rw [kernelInclusionFD]
  change kernelInclusionRep.hom x = x.val
  rw [kernelInclusionRep_hom]
  exact congrFun (Subrepresentation.coe_subtype kernel) x

@[simp]
theorem quotientFD_apply (x : TensorSquareModel) :
    (ConcreteCategory.hom quotientFD.hom.hom) x = quotientLinear x := by
  rw [quotientFD]
  change quotientRep.hom x = quotientLinear x
  rw [quotientRep]
  rfl

@[simp]
theorem trivialInclusionFD_apply (x : Trivial) :
    (ConcreteCategory.hom trivialInclusionFD.hom.hom) x = trivialInclusionLinear x := by
  rw [trivialInclusionFD]
  change trivialInclusionRep.hom x = trivialInclusionLinear x
  rw [trivialInclusionRep]
  rfl

@[simp]
theorem trivialQuotientFD_apply (x : KernelModel) :
    (ConcreteCategory.hom trivialQuotientFD.hom.hom) x = trivialQuotientLinear x := by
  rw [trivialQuotientFD]
  change trivialQuotientRep.hom x = trivialQuotientLinear x
  rw [trivialQuotientRep]
  rfl

/-- The short complex `kernel → V ⊗ V → V` in `FDRep 𝔽₂ G`. -/
@[expose] def tensorShortComplex : ShortComplex (FDRep 𝔽₂ G) :=
  ShortComplex.mk kernelInclusionFD quotientFD (by
    apply (forget₂ (FDRep 𝔽₂ G) (Rep 𝔽₂ G)).map_injective
    simp only [kernelInclusionFD, quotientFD, Functor.map_comp]
    rw [FDRep.forget₂_map_forget₂HomLinearEquiv,
      FDRep.forget₂_map_forget₂HomLinearEquiv]
    rw [Functor.map_zero]
    exact kernelInclusionRep_comp_quotientRep)

/-- The short complex `𝟙 → kernel → 𝟙` in `FDRep 𝔽₂ G`. -/
@[expose] def trivialShortComplex : ShortComplex (FDRep 𝔽₂ G) :=
  ShortComplex.mk trivialInclusionFD trivialQuotientFD (by
    apply (forget₂ (FDRep 𝔽₂ G) (Rep 𝔽₂ G)).map_injective
    simp only [trivialInclusionFD, trivialQuotientFD, Functor.map_comp]
    rw [FDRep.forget₂_map_forget₂HomLinearEquiv,
      FDRep.forget₂_map_forget₂HomLinearEquiv]
    rw [Functor.map_zero]
    exact trivialInclusionRep_comp_trivialQuotientRep)

theorem tensorShortComplex_shortExact : tensorShortComplex.ShortExact := by
  let F : FDRep 𝔽₂ G ⥤ ModuleCat 𝔽₂ :=
    Action.forget (FGModuleCat 𝔽₂) G ⋙ forget₂ (FGModuleCat 𝔽₂) (ModuleCat 𝔽₂)
  refine ShortExact.reflects_shortExact_of_faithful F ?_
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · dsimp [F, tensorShortComplex]
    intro x
    constructor
    · intro hx
      have hx' : quotientLinear x = 0 := by
        calc
          quotientLinear x = (ConcreteCategory.hom quotientFD.hom.hom) x :=
            (quotientFD_apply x).symm
          _ = 0 := hx
      refine ⟨⟨x, hx'⟩, ?_⟩
      exact kernelInclusionFD_apply ⟨x, hx'⟩
    · rintro ⟨y, rfl⟩
      have hy := y.property
      change quotientLinear y.val = 0 at hy
      calc
        (ConcreteCategory.hom quotientFD.hom.hom)
            ((ConcreteCategory.hom kernelInclusionFD.hom.hom) y) =
            quotientLinear ((ConcreteCategory.hom kernelInclusionFD.hom.hom) y) :=
          quotientFD_apply _
        _ = quotientLinear y.val := congrArg quotientLinear (kernelInclusionFD_apply y)
        _ = 0 := hy
  · dsimp [F, tensorShortComplex]
    intro x y h
    apply Subtype.ext
    calc
      x.val = (ConcreteCategory.hom kernelInclusionFD.hom.hom) x :=
        (kernelInclusionFD_apply x).symm
      _ = (ConcreteCategory.hom kernelInclusionFD.hom.hom) y := h
      _ = y.val := kernelInclusionFD_apply y
  · exact (by decide : Function.Surjective quotientLinear)

theorem trivialShortComplex_shortExact : trivialShortComplex.ShortExact := by
  let F : FDRep 𝔽₂ G ⥤ ModuleCat 𝔽₂ :=
    Action.forget (FGModuleCat 𝔽₂) G ⋙ forget₂ (FGModuleCat 𝔽₂) (ModuleCat 𝔽₂)
  refine ShortExact.reflects_shortExact_of_faithful F ?_
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · dsimp [F, trivialShortComplex]
    intro x
    constructor
    · intro hx
      have hx' : trivialQuotientLinear x = 0 := by
        calc
          trivialQuotientLinear x = (ConcreteCategory.hom trivialQuotientFD.hom.hom) x :=
            (trivialQuotientFD_apply x).symm
          _ = 0 := hx
      obtain ⟨y, hy⟩ := (exact_trivialLinear x).1 hx'
      exact ⟨y, (trivialInclusionFD_apply y).trans hy⟩
    · rintro ⟨y, rfl⟩
      calc
        (ConcreteCategory.hom trivialQuotientFD.hom.hom)
            ((ConcreteCategory.hom trivialInclusionFD.hom.hom) y) =
            trivialQuotientLinear ((ConcreteCategory.hom trivialInclusionFD.hom.hom) y) :=
          trivialQuotientFD_apply _
        _ = trivialQuotientLinear (trivialInclusionLinear y) :=
          congrArg trivialQuotientLinear (trivialInclusionFD_apply y)
        _ = 0 := (exact_trivialLinear (trivialInclusionLinear y)).2 ⟨y, rfl⟩
  · dsimp [F, trivialShortComplex]
    intro x y h
    apply (by decide : Function.Injective trivialInclusionLinear)
    calc
      trivialInclusionLinear x = (ConcreteCategory.hom trivialInclusionFD.hom.hom) x :=
        (trivialInclusionFD_apply x).symm
      _ = (ConcreteCategory.hom trivialInclusionFD.hom.hom) y := h
      _ = trivialInclusionLinear y := trivialInclusionFD_apply y
  · dsimp [F, trivialShortComplex]
    intro y
    obtain ⟨x, hx⟩ := trivialQuotientLinear_surjective y
    exact ⟨x, (trivialQuotientFD_apply x).trans hx⟩

theorem abelianK0_kernelModel :
    (AbelianK0.of KernelModel : AbelianK0 (FDRep 𝔽₂ G)) =
      AbelianK0.of Trivial + AbelianK0.of Trivial := by
  simpa [trivialShortComplex] using AbelianK0.of_shortExact trivialShortComplex_shortExact

theorem abelianK0_tensorSquareModel :
    (AbelianK0.of TensorSquareModel : AbelianK0 (FDRep 𝔽₂ G)) =
      AbelianK0.of Standard + AbelianK0.of Trivial + AbelianK0.of Trivial := by
  rw [show (AbelianK0.of TensorSquareModel : AbelianK0 (FDRep 𝔽₂ G)) =
    AbelianK0.of KernelModel + AbelianK0.of Standard by
      simpa [tensorShortComplex] using AbelianK0.of_shortExact tensorShortComplex_shortExact]
  rw [abelianK0_kernelModel]
  abel

/-- The coordinate isomorphism `(Fin 2 → 𝔽₂) ⊗ (Fin 2 → 𝔽₂) ≃ (Fin 2 × Fin 2 → 𝔽₂)`. -/
@[expose] noncomputable def tensorCoordinates :
    TensorProduct 𝔽₂ (Fin 2 → 𝔽₂) (Fin 2 → 𝔽₂) ≃ₗ[𝔽₂] (Fin 2 × Fin 2 → 𝔽₂) :=
  ((Pi.basisFun 𝔽₂ (Fin 2)).tensorProduct (Pi.basisFun 𝔽₂ (Fin 2))).equivFun

/-- The tensor product representation `V ⊗ V` is equivalent to its coordinate model. -/
@[expose] noncomputable def tprodEquivTensorRep :
    (Representation.tprod standardRep standardRep).Equiv tensorRep :=
  .mk tensorCoordinates fun g ↦ by
    apply LinearMap.ext
    intro x
    have h := congrArg Units.val
      (Matrix.GeneralLinearGroup.toLin_kroneckerHom (standardHom g) (standardHom g))
    simpa [tensorCoordinates, standardRep, tensorRep, tensorHom, standardHom,
      Representation.tprod_apply, Representation.ofGL_apply,
      LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
      LinearMap.GeneralLinearGroup.coe_tensorProduct] using
        (congrArg (fun f ↦ f (tensorCoordinates x)) h).symm

/-- The monoidal tensor square `Standard ⊗ Standard` is isomorphic to its coordinate model. -/
@[expose] noncomputable def tensorSquareIso : Standard ⊗ Standard ≅ TensorSquareModel :=
  tensorCoordinates.toFDRepIso fun g x ↦ by
    exact LinearMap.congr_fun (tprodEquivTensorRep.isIntertwining' g) x

theorem standard_square_class :
    (AbelianK0.of Standard : AbelianK0 (FDRep 𝔽₂ G)) * AbelianK0.of Standard =
      AbelianK0.of Standard + AbelianK0.of Trivial + AbelianK0.of Trivial := by
  rw [AbelianK0.of_mul_of, AbelianK0.of_congr tensorSquareIso]
  exact abelianK0_tensorSquareModel

theorem finiteLinear : IsFiniteLinear 𝔽₂ (FDRep 𝔽₂ G) :=
  letI : IsNoetherianRing (MonoidAlgebra 𝔽₂ G) :=
    isNoetherian_of_tower 𝔽₂ inferInstance
  let e := fdRepEquivalence 𝔽₂ G
  letI : e.functor.Linear 𝔽₂ :=
    { map_smul := by
        intro X Y f a
        rcases ZMod.eq_zero_or_eq_one a with rfl | rfl <;> simp }
  IsFiniteLinear.of_equivalence
    (isFiniteLinear_fgModuleCat 𝔽₂ (MonoidAlgebra 𝔽₂ G))
    e

theorem standard_not_isZero : ¬ IsZero Standard := by
  intro h
  have hz : (𝟙 Standard : Standard ⟶ Standard) = 0 := h.eq_of_src (𝟙 Standard) 0
  have hv := congrArg
    (fun f : Standard ⟶ Standard ↦ f.hom.hom.hom (fun _ ↦ (1 : 𝔽₂))) hz
  have h0 := congrFun hv 0
  change (1 : 𝔽₂) = 0 at h0
  exact one_ne_zero h0

theorem frobeniusPerronDim_standard :
    AbelianK0.frobeniusPerronDim finiteLinear Standard = 2 := by
  have hpos := AbelianK0.frobeniusPerronDim_pos_of_not_isZero
    finiteLinear standard_not_isZero
  have htrivial : AbelianK0.frobeniusPerronDim finiteLinear Trivial = 1 := by
    exact AbelianK0.frobeniusPerronDim_unit finiteLinear
  have hkernel := AbelianK0.frobeniusPerronDim_shortExact
    finiteLinear trivialShortComplex_shortExact
  have htensor := AbelianK0.frobeniusPerronDim_shortExact
    finiteLinear tensorShortComplex_shortExact
  have hiso := AbelianK0.frobeniusPerronDim_eq_of_iso finiteLinear tensorSquareIso
  have hmul := AbelianK0.frobeniusPerronDim_tensor finiteLinear Standard Standard
  dsimp [trivialShortComplex] at hkernel
  dsimp [tensorShortComplex] at htensor
  nlinarith

/-- The standard representation, as a finite-dimensional module over the group algebra. -/
abbrev HopfStandard : FiniteHopfModuleCat 𝔽₂ (MonoidAlgebra 𝔽₂ G) :=
  (FiniteHopfModuleCat.ofFDRep 𝔽₂ G).obj Standard

/-- The trivial representation, as a finite-dimensional module over the group algebra. -/
abbrev HopfTrivial : FiniteHopfModuleCat 𝔽₂ (MonoidAlgebra 𝔽₂ G) :=
  (FiniteHopfModuleCat.ofFDRep 𝔽₂ G).obj Trivial

local instance : (FiniteHopfModuleCat.ofFDRep 𝔽₂ G).Additive where
  map_add := by
    intro X Y f g
    ext x
    rfl

local instance : (FiniteHopfModuleCat.ofFDRep 𝔽₂ G).IsEquivalence :=
  inferInstanceAs (FiniteHopfModuleCat.equivalenceFDRep 𝔽₂ G).functor.IsEquivalence

local instance : (FiniteHopfModuleCat.ofFDRep 𝔽₂ G).Linear 𝔽₂ where
  map_smul f a := by
    rcases ZMod.eq_zero_or_eq_one a with rfl | rfl
    · simp only [zero_smul]
      ext x
      rfl
    · simp

theorem hopf_trivial_class_eq_one :
    (ExactK0.of HopfTrivial :
      ExactK0 (FiniteHopfModuleCat.exactStructure 𝔽₂ (MonoidAlgebra 𝔽₂ G))) = 1 := by
  rw [ExactK0.one_def]
  exact ExactK0.of_congr
    (E := FiniteHopfModuleCat.exactStructure 𝔽₂ (MonoidAlgebra 𝔽₂ G))
    (Functor.Monoidal.εIso (FiniteHopfModuleCat.ofFDRep 𝔽₂ G)).symm

theorem ofFDRep_isConflationExact :
    (ExactStructure.abelian (FDRep 𝔽₂ G)).IsConflationExact
      (FiniteHopfModuleCat.exactStructure 𝔽₂ (MonoidAlgebra 𝔽₂ G))
      (FiniteHopfModuleCat.ofFDRep 𝔽₂ G) := by
  constructor
  intro S hS
  apply (FiniteHopfModuleCat.exactStructure_conflation_iff_shortExact _ _ _).2
  exact ((ExactStructure.abelian_conflation _).1 hS).map_of_exact _

theorem hopf_standard_square_class :
    (ExactK0.of HopfStandard :
      ExactK0 (FiniteHopfModuleCat.exactStructure 𝔽₂ (MonoidAlgebra 𝔽₂ G))) *
        ExactK0.of HopfStandard =
      ExactK0.of HopfStandard + 1 + 1 := by
  let F := FiniteHopfModuleCat.ofFDRep 𝔽₂ G
  let φ := (ExactK0.mapRingHom F ofFDRep_isConflationExact).comp
    (AbelianK0.toExactK0RingEquiv (C := FDRep 𝔽₂ G)).toRingHom
  have h := congrArg φ standard_square_class
  rw [ExactK0.of_mul_of,
    ExactK0.of_congr
      (E := FiniteHopfModuleCat.exactStructure 𝔽₂ (MonoidAlgebra 𝔽₂ G))
      (Functor.Monoidal.μIso F Standard Standard)]
  simpa [φ, F, HopfStandard, HopfTrivial, hopf_trivial_class_eq_one] using h

/-- The transvection `1 + E₀₁` of `GL₂(𝔽₂)`, which moves `extensionVector`. -/
@[expose] def movingElement : G where
  val := 1 + Matrix.single 0 1 1
  inv := 1 + Matrix.single 0 1 1
  val_inv := by decide
  inv_val := by decide

theorem movingElement_moves_extensionVector :
    kernel.toRepresentation movingElement extensionVectorKernel ≠ extensionVectorKernel := by
  intro h
  have h01 := congrArg (fun z : kernel.toSubmodule ↦ z.val (0, 1)) h
  change tensorRep movingElement extensionVector (0, 1) = 0 at h01
  simp [tensorRep, tensorHom, standardHom, movingElement, extensionVector,
    Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.mulVec, dotProduct,
    Matrix.GeneralLinearGroup.coe_kroneckerHom, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two] at h01

/-- The invariant line of `kernel`, the image of the trivial inclusion. -/
@[expose] def trivialLine : Subrepresentation kernel.toRepresentation := trivialInclusion.range

theorem trivialLine_fixed (g : G) (w : kernel.toSubmodule) (hw : w ∈ trivialLine) :
    kernel.toRepresentation g w = w := by
  obtain ⟨a, rfl⟩ := hw
  exact (LinearMap.congr_fun (trivialInclusion.isIntertwining' g) a).symm

theorem quotient_by_trivialLine_fixed (g : G) (z : kernel.toSubmodule) :
    kernel.toRepresentation g z - z ∈ trivialLine := by
  change kernel.toRepresentation g z - z ∈ LinearMap.range trivialInclusionLinear
  apply (exact_trivialLinear (kernel.toRepresentation g z - z)).1
  change alternatingLinear (tensorRep g z.val - z.val) = 0
  rw [map_sub, alternatingLinear_invariant]
  simp

theorem kernel_not_isSemisimpleRepresentation :
    ¬ kernel.toRepresentation.IsSemisimpleRepresentation :=
  Representation.not_isSemisimpleRepresentation_of_apply_ne trivialLine trivialLine_fixed
    quotient_by_trivialLine_fixed movingElement_moves_extensionVector

theorem tensorRep_not_isSemisimpleRepresentation :
    ¬ tensorRep.IsSemisimpleRepresentation := by
  intro h
  let _ : tensorRep.IsSemisimpleRepresentation := h
  exact kernel_not_isSemisimpleRepresentation
    (kernel.subtype.isSemisimpleRepresentation_of_injective fun x y hxy ↦ by
      apply Subtype.ext
      simpa only [Subrepresentation.coe_subtype] using hxy)

/-- The representation underlying `Standard ⊗ Standard` is equivalent to `tensorRep`. -/
@[expose] noncomputable def tensorSquareRepresentationEquiv :
    Representation.Equiv (Standard ⊗ Standard).ρ tensorRep :=
  (FDRep.tprodEquiv Standard Standard).trans tprodEquivTensorRep

theorem standard_tensor_not_isSemisimpleRepresentation :
    ¬ Representation.IsSemisimpleRepresentation (Standard ⊗ Standard).ρ := by
  intro h
  exact tensorRep_not_isSemisimpleRepresentation
    (tensorSquareRepresentationEquiv.isSemisimpleRepresentation_iff.mp h)

end TauCeti.FrobeniusPerron.SymmetricThreeCharTwo

