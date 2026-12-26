/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.CrossProduct
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import TauCeti.Algebra.DirectSum.Ring

/-!
# The graded Čech cohomology algebra

For a space `X` and a commutative ring `R`, `TauCeti.Topology.constCechAlgebra X R` is the
direct sum of the Čech cohomology groups with constant coefficients. Its multiplication is
the cup product on the colimit over point-neighbourhood covers. Homogeneous elements
commute with the Koszul sign. The grading by summands lets us use the ordinary algebra
operations on inhomogeneous classes while keeping track of degrees under pullback.
`TopCat.Hom.constCechPullbackGradedAlgHom` packages pullback as a graded algebra map.
`TauCeti.Topology.constCechAlgebra.ofLocallyConstant` identifies the degree-zero summand
with the algebra of locally constant functions under pointwise multiplication.

The construction follows the direct sum convention of `TauCeti.deRhamAlgebra` and uses
`TauCeti.DirectSum.gRingOfMul` for the bilinear cup product, as in
`TauCeti.TopPairing.cohomologyGRing`. The cup product is that of the Stacks Project,
Cohomology of Sheaves, §20.25 (Tag 01FP).
-/

public section

noncomputable section

open CategoryTheory
open scoped DirectSum
open TauCeti.CategoryTheory

universe u

namespace TauCeti.Topology

variable (X : TopCat.{u}) (R : Type u) [CommRing R]

/-- The total Čech cohomology algebra of `X` with constant coefficients in `R`. -/
abbrev constCechAlgebra := ⨁ n : ℕ, ↥(constCechCohomology X R n)

namespace constCechAlgebra

-- Transport only the output degree of a cup product, leaving the inputs fixed.
private theorem mk_cup {p q n : ℕ} (h : p + q = n)
    (a : constCechCohomology X R p) (b : constCechCohomology X R q) :
    GradedMonoid.mk (A := fun i ↦ ↥(constCechCohomology X R i)) (p + q)
      (cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf X R) p q (p + q) rfl a b) =
    GradedMonoid.mk n
      (cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf X R) p q n h a b) := by
  subst n
  rfl

/-- The cup product and the degree-zero unit give a graded ring. -/
instance gRing : DirectSum.GRing (fun i ↦ ↥(constCechCohomology X R i)) :=
  TauCeti.DirectSum.gRingOfMul
    (fun p q ↦ LinearMap.toAddMonoidHom'.comp
      (cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf X R) p q (p + q) rfl).toAddMonoidHom)
    (cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
      (TopCat.locallyConstantAlgCatPresheaf X R))
    (by
      intro p a
      exact (mk_cup X R (zero_add p) _ a).trans (congrArg (GradedMonoid.mk p)
        (cechCohomologyOne_cechCohomologyCup _ _ (TopCat.locallyConstantAlgCatPresheaf X R) a)))
    (by
      intro p a
      exact (mk_cup X R (add_zero p) a _).trans (congrArg (GradedMonoid.mk p)
        (cechCohomologyCup_cechCohomologyOne _ _ (TopCat.locallyConstantAlgCatPresheaf X R) a)))
    (by
      intro p q r a b c
      exact (mk_cup X R (add_assoc p q r) _ c).trans (congrArg (GradedMonoid.mk _)
        (cechCohomologyCup_assoc _ _ (TopCat.locallyConstantAlgCatPresheaf X R)
          rfl (add_assoc p q r) rfl rfl a b c)))

variable {X R}

/-- The homogeneous multiplication is the cup product. -/
@[simp]
theorem gMul_mul {p q : ℕ} (a : constCechCohomology X R p) (b : constCechCohomology X R q) :
    GradedMonoid.GMul.mul (A := fun i ↦ ↥(constCechCohomology X R i)) a b =
      cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf X R) p q (p + q) rfl a b := (rfl)

/-- The graded unit is the class of the constant function one. -/
@[simp]
theorem gOne_one :
    GradedMonoid.GOne.one (A := fun i ↦ ↥(constCechCohomology X R i)) =
      cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf X R) := (rfl)

private theorem mk_smul_one_mul (r : R) {n : ℕ} (a : constCechCohomology X R n) :
    GradedMonoid.mk (A := fun i ↦ ↥(constCechCohomology X R i)) 0
        (r • GradedMonoid.GOne.one (A := fun i ↦ ↥(constCechCohomology X R i))) *
        GradedMonoid.mk n a =
      GradedMonoid.mk n (r • a) := by
  rw [GradedMonoid.mk_mul_mk, gMul_mul, mk_cup X R (zero_add n)]
  simp [gOne_one]

variable (X R) in
/-- Scalars act on Čech cohomology by cupping with multiples of the unit class. -/
instance gAlgebra : DirectSum.GAlgebra R (fun i ↦ ↥(constCechCohomology X R i)) where
  toFun := (LinearMap.toSpanSingleton R _
    (GradedMonoid.GOne.one (A := fun i ↦ ↥(constCechCohomology X R i)))).toAddMonoidHom
  map_one := by simp
  map_mul r s := by
    rw [← GradedMonoid.mk_mul_mk]
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply,
      mk_smul_one_mul, mul_smul]
  commutes r a := by
    refine (mk_smul_one_mul r a.2).trans ?_
    refine Eq.trans ?_ (GradedMonoid.mk_mul_mk (A := fun i ↦ ↥(constCechCohomology X R i))
      a.2 (r • GradedMonoid.GOne.one (A := fun i ↦ ↥(constCechCohomology X R i)))).symm
    rw [gMul_mul, mk_cup X R (add_zero a.1)]
    simp [gOne_one]
  smul_def r a := by exact (mk_smul_one_mul r a.2).symm

/-- The scalar class in degree zero is the corresponding multiple of the unit. -/
@[simp]
theorem gAlgebra_toFun (r : R) :
    DirectSum.GAlgebra.toFun (A := fun i ↦ ↥(constCechCohomology X R i)) r =
      r • cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf X R) := (rfl)

/-- Homogeneous elements of the Čech algebra commute with the Koszul sign. -/
theorem of_mul_of_comm {p q : ℕ} (a : constCechCohomology X R p) (b : constCechCohomology X R q) :
    DirectSum.of (fun i ↦ ↥(constCechCohomology X R i)) q b * DirectSum.of _ p a =
      (-1 : ℤ) ^ (p * q) •
        (DirectSum.of (fun i ↦ ↥(constCechCohomology X R i)) p a * DirectSum.of _ q b) := by
  rw [DirectSum.of_mul_of, DirectSum.of_mul_of, ← map_zsmul]
  apply DirectSum.of_eq_of_gradedMonoid_eq
  rw [gMul_mul, gMul_mul, mk_cup X R (add_comm q p),
    cechCohomologyCup_locallyConstantAlgCatPresheaf_comm X R rfl (add_comm q p)]

variable (X R) in
/-- The submodule of homogeneous Čech classes of degree `n`. -/
abbrev grade (n : ℕ) : Submodule R (constCechAlgebra X R) :=
  DirectSum.summand R (fun i ↦ ↥(constCechCohomology X R i)) n

end constCechAlgebra

end TauCeti.Topology

open TauCeti.Topology (constCechCohomology constCechAlgebra)
open TauCeti.Topology.constCechAlgebra

namespace TopCat.Hom

variable {X Y Z : TopCat.{u}} (f : X ⟶ Y) (R : Type u) [CommRing R]

private def pullbackAlgHom : constCechAlgebra Y R →ₐ[R] constCechAlgebra X R :=
  DirectSum.toAlgebra R _
    (fun n ↦ (DirectSum.lof R ℕ (fun i ↦ ↥(constCechCohomology X R i)) n).comp
      (f.constCechPullback R n).hom)
    (by simp [DirectSum.lof_eq_of, DirectSum.one_def])
    (by
      intro p q a b
      simp [DirectSum.lof_eq_of, DirectSum.of_mul_of])

private theorem pullbackAlgHom_of (n : ℕ) (a : constCechCohomology Y R n) :
    f.pullbackAlgHom R (DirectSum.of (fun i ↦ ↥(constCechCohomology Y R i)) n a) =
      DirectSum.of _ n ((f.constCechPullback R n).hom a) :=
  (DirectSum.toAlgebra_apply _ _ _ _ _ _).trans (DirectSum.toSemiring_of _ _ _ _ _)

/-- Pullback along a continuous map on the total Čech algebra, preserving the grading
by cohomological degree. -/
def constCechPullbackGradedAlgHom : grade Y R →ₐᵍ[R] grade X R where
  toAlgHom := f.pullbackAlgHom R
  map_mem := by
    intro n x hx
    obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp hx
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pullbackAlgHom_of]
    exact DirectSum.of_mem_summand _ _

/-- On homogeneous elements the graded pullback is the pullback in that degree. -/
@[simp]
theorem constCechPullbackGradedAlgHom_of (n : ℕ) (a : constCechCohomology Y R n) :
    f.constCechPullbackGradedAlgHom R (DirectSum.of (fun i ↦ ↥(constCechCohomology Y R i)) n a) =
      DirectSum.of _ n ((f.constCechPullback R n).hom a) :=
  f.pullbackAlgHom_of R n a

/-- The identity map acts identically on the Čech algebra. -/
@[simp]
theorem constCechPullbackGradedAlgHom_id :
    constCechPullbackGradedAlgHom (𝟙 X) R = GradedAlgHom.id R (grade X R) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  apply DirectSum.algHom_ext
  intro n a
  simp

/-- Pullback on the Čech algebra reverses composition. -/
@[simp]
theorem constCechPullbackGradedAlgHom_comp (g : Y ⟶ Z) :
    constCechPullbackGradedAlgHom (f ≫ g) R =
      (f.constCechPullbackGradedAlgHom R).comp (g.constCechPullbackGradedAlgHom R) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  apply DirectSum.algHom_ext
  intro n a
  simp

end TopCat.Hom

namespace TauCeti.Topology.constCechAlgebra

open Limits TopologicalSpace

variable (X : TopCat.{u}) (R : Type u) [CommRing R]

/-- The sheaf of modules underlying the locally constant coefficient algebra. -/
abbrev coefficientSheaf : X.Sheaf (ModuleCat.{u} R) :=
  ⟨TopCat.locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R), by
    apply (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget (ModuleCat.{u} R))).mpr
    exact Presheaf.isSheaf_comp_of_isSheaf _ _ (forget (AlgCat.{u} R))
      (TopCat.isSheaf_locallyConstantAlgCatPresheaf X R)⟩

/-- Locally constant functions represent the degree-zero Čech classes. -/
def zeroEquiv : LocallyConstant X R ≃ₗ[R] constCechCohomology X R 0 :=
  (LocallyConstant.congrLeftₐ R (Homeomorph.Set.univ X).symm).toLinearEquiv.trans
    (TauCeti.Topology.cechCohomologyZeroIso (coefficientSheaf X R)).toLinearEquiv

/-- The degree-zero identification sends a function to the class of its global section. -/
theorem zeroEquiv_apply (a : LocallyConstant X R) :
    zeroEquiv X R a =
      (TauCeti.Topology.cechCohomologyZeroIso (coefficientSheaf X R)).hom.hom
        (LocallyConstant.congrLeftₐ R (Homeomorph.Set.univ X).symm a) := (rfl)

private theorem zeroEquiv_eq (a : LocallyConstant X R) :
    zeroEquiv X R a =
      (TauCeti.CategoryTheory.cechCohomologyZeroIso PointOpenCover.toFormalCoproduct
        (fun _ _ h ↦ h) isTerminalTop (coefficientSheaf X R).obj
        (fun U ↦ quasiIsoAt_cechAugmentation_zero_of_iSup_eq_top U.opens U.isOpenCover
          (coefficientSheaf X R))).hom.hom
        (LocallyConstant.congrLeftₐ R (Homeomorph.Set.univ X).symm a) := by
  let U := Classical.arbitrary (PointOpenCover X)
  rw [zeroEquiv_apply, TauCeti.Topology.cechCohomologyZeroIso_hom _ U,
    TauCeti.CategoryTheory.cechCohomologyZeroIso_hom _ _ _ _ _ U]

/-- The unit in degree zero is the class of the constant function one. -/
@[simp]
theorem zeroEquiv_one :
    zeroEquiv X R 1 = cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
      (TopCat.locallyConstantAlgCatPresheaf X R) := by
  rw [zeroEquiv_eq, map_one]
  exact cechCohomologyZeroIso_hom_one _ _ (TopCat.locallyConstantAlgCatPresheaf X R)
    isTerminalTop _

/-- The cup product in degree zero is pointwise multiplication. -/
@[simp]
theorem zeroEquiv_mul (a b : LocallyConstant X R) :
    zeroEquiv X R (a * b) =
      cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf X R) 0 0 0 rfl
          (zeroEquiv X R a) (zeroEquiv X R b) := by
  simp only [zeroEquiv_eq, map_mul]
  exact cechCohomologyZeroIso_hom_mul _ _ (TopCat.locallyConstantAlgCatPresheaf X R)
    isTerminalTop _ _ _

/-- Inclusion of locally constant functions into the total Čech algebra in degree zero. -/
def ofLocallyConstant : LocallyConstant X R →ₐ[R] constCechAlgebra X R :=
  AlgHom.ofLinearMap ((DirectSum.lof R ℕ (fun i ↦ ↥(constCechCohomology X R i)) 0).comp
    (zeroEquiv X R).toLinearMap)
    (by simp [DirectSum.lof_eq_of, DirectSum.one_def])
    (by simp [DirectSum.lof_eq_of, DirectSum.of_mul_of])

/-- A locally constant function enters the direct sum via its class in degree zero. -/
@[simp]
theorem ofLocallyConstant_apply (a : LocallyConstant X R) :
    ofLocallyConstant X R a = DirectSum.of _ 0 (zeroEquiv X R a) := by
  simp [ofLocallyConstant, DirectSum.lof_eq_of]

/-- Distinct locally constant functions give distinct classes in the Čech algebra. -/
theorem ofLocallyConstant_injective : Function.Injective (ofLocallyConstant X R) := by
  intro a b h
  rw [ofLocallyConstant_apply, ofLocallyConstant_apply] at h
  exact (zeroEquiv X R).injective (DirectSum.of_injective 0 h)

/-- The image of the locally constant functions is exactly the degree-zero summand. -/
theorem range_ofLocallyConstant :
    LinearMap.range (ofLocallyConstant X R).toLinearMap = grade X R 0 := by
  rw [ofLocallyConstant, AlgHom.toLinearMap_ofLinearMap, grade, DirectSum.summand_def]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    (zeroEquiv X R).surjective)

end TauCeti.Topology.constCechAlgebra
