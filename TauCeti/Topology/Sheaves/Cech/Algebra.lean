/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.CrossProduct
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Cup.Algebra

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

The construction follows the direct sum convention of `TauCeti.deRhamAlgebra`. It specializes
the graded algebra of a presheaf of algebras and its pullback
`TopCat.Hom.cechCohomologyPullbackGradedAlgHom` to locally constant functions. The cup product
is that of the Stacks Project, Cohomology of Sheaves, §20.25 (Tag 01FP).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace
open scoped DirectSum
open TauCeti.CategoryTheory

universe u u'

namespace TauCeti.Topology

section Presheaf

variable {X : TopCat.{u}} {R : Type u'} [CommRing R] (P : X.Presheaf (AlgCat.{u} R))

/-- Total Čech cohomology of a presheaf of algebras on a space. -/
abbrev cechAlgebra :=
  ⨁ n : ℕ, ↥(cechAlgebraComponent PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) P n)

/-- The degree `n` summand of the Čech algebra of a presheaf. -/
abbrev cechAlgebra.grade (n : ℕ) : Submodule R (cechAlgebra P) :=
  DirectSum.summand R
    (fun i ↦ ↥(cechAlgebraComponent PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) P i)) n

namespace cechAlgebra

variable (hP : TopCat.Presheaf.IsSheaf (X := X) (P ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))

/-- Global sections of a sheaf of algebras enter the Čech algebra in degree zero. -/
def ofSections : P.obj (Opposite.op ⊤) →ₐ[R] cechAlgebra P :=
  AlgHom.ofLinearMap ((DirectSum.lof R ℕ
    (fun i ↦ ↥(cechAlgebraComponent PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) P i)) 0).comp
      (cechCohomologyZeroIso ⟨_, hP⟩).hom.hom)
    (by simp [DirectSum.lof_eq_of, DirectSum.one_def, cechCohomologyZeroIso_hom_one P hP])
    (by simp [DirectSum.lof_eq_of, DirectSum.of_mul_of, cechCohomologyZeroIso_hom_mul P hP])

/-- The image of a global section is its class under the degree-zero comparison. -/
@[simp]
theorem ofSections_apply (s : P.obj (Opposite.op ⊤)) :
    ofSections P hP s = DirectSum.of _ 0 ((cechCohomologyZeroIso ⟨_, hP⟩).hom.hom s) := by
  simp [ofSections, DirectSum.lof_eq_of]

/-- Distinct global sections represent distinct Čech classes. -/
theorem ofSections_injective : Function.Injective (ofSections P hP) := by
  intro a b h
  rw [ofSections_apply, ofSections_apply] at h
  exact (cechCohomologyZeroIso ⟨_, hP⟩).toLinearEquiv.injective (DirectSum.of_injective 0 h)

/-- Global sections account for the whole degree-zero summand. -/
theorem range_ofSections :
    LinearMap.range (ofSections P hP).toLinearMap = grade P 0 := by
  rw [ofSections, AlgHom.toLinearMap_ofLinearMap, grade, DirectSum.summand_def]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    (cechCohomologyZeroIso ⟨_, hP⟩).toLinearEquiv.surjective)

end cechAlgebra

end Presheaf

variable (X : TopCat.{u}) (R : Type u) [CommRing R]

/-- The total Čech cohomology algebra of `X` with constant coefficients in `R`. -/
abbrev constCechAlgebra := cechAlgebra (TopCat.locallyConstantAlgCatPresheaf X R)

namespace constCechAlgebra

variable {X R}

/-- Homogeneous elements of the Čech algebra commute with the Koszul sign. -/
theorem of_mul_of_comm {p q : ℕ} (a : constCechCohomology X R p) (b : constCechCohomology X R q) :
    DirectSum.of (fun i ↦ ↥(constCechCohomology X R i)) q b * DirectSum.of _ p a =
      (-1 : ℤ) ^ (p * q) •
        (DirectSum.of (fun i ↦ ↥(constCechCohomology X R i)) p a * DirectSum.of _ q b) :=
  cechAlgebraComponent.of_mul_of_comm PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
    (TopCat.locallyConstantAlgCatPresheaf X R)
    (fun (U : (Opens X)ᵒᵖ) x y ↦ mul_comm (G := LocallyConstant U.unop R) x y) a b

variable (X R) in
/-- The submodule of homogeneous Čech classes of degree `n`. -/
abbrev grade := cechAlgebra.grade (TopCat.locallyConstantAlgCatPresheaf X R)

end constCechAlgebra

end TauCeti.Topology

open TauCeti.Topology (constCechCohomology constCechAlgebra cechAlgebra PointOpenCover)
open TauCeti.Topology.constCechAlgebra

namespace TopCat.Hom

variable {X Y Z : TopCat.{u}} (f : X ⟶ Y)

section Presheaf

variable {R : Type u'} [CommRing R] {P : Y.Presheaf (AlgCat.{u} R)} {Q : X.Presheaf (AlgCat.{u} R)}
  (α : P ⟶ (Presheaf.pushforward (AlgCat.{u} R) f).obj Q)

private def pullbackAlgHom : cechAlgebra P →ₐ[R] cechAlgebra Q :=
  DirectSum.toAlgebra R _
    (fun n ↦ (DirectSum.lof R ℕ
      (fun i ↦ ↥(cechAlgebraComponent PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) Q i)) n).comp
      (f.cechCohomologyPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) n
        (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).hom)
    (by simp [DirectSum.lof_eq_of, DirectSum.one_def])
    (by
      intro p q a b
      simp [DirectSum.lof_eq_of, DirectSum.of_mul_of])

private theorem pullbackAlgHom_of (n : ℕ)
    (a : (TauCeti.Topology.cechCohomology Y (ModuleCat.{u} R) n).obj
      (P ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))) :
    f.pullbackAlgHom α (DirectSum.of _ n a) =
      DirectSum.of _ n ((f.cechCohomologyPullback
        (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) n
        (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).hom a) :=
  (DirectSum.toAlgebra_apply _ _ _ _ _ _).trans (DirectSum.toSemiring_of _ _ _ _ _)

/-- Pullback of Čech algebras along a continuous map and a morphism of algebra presheaves. -/
def cechCohomologyPullbackGradedAlgHom : cechAlgebra.grade P →ₐᵍ[R] cechAlgebra.grade Q where
  toAlgHom := f.pullbackAlgHom α
  map_mem := by
    intro n x hx
    obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp hx
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pullbackAlgHom_of]
    exact DirectSum.of_mem_summand _ _

/-- On each summand the graded map acts by pullback of Čech classes. -/
@[simp]
theorem cechCohomologyPullbackGradedAlgHom_of (n : ℕ)
    (a : (TauCeti.Topology.cechCohomology Y (ModuleCat.{u} R) n).obj
      (P ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))) :
    f.cechCohomologyPullbackGradedAlgHom α (DirectSum.of _ n a) =
      DirectSum.of _ n ((f.cechCohomologyPullback
        (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) n
        (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).hom a) :=
  f.pullbackAlgHom_of α n a

/-- Pullback along the identity with the canonical coefficient map fixes the Čech algebra. -/
@[simp]
theorem cechCohomologyPullbackGradedAlgHom_id (P : X.Presheaf (AlgCat.{u} R)) :
    cechCohomologyPullbackGradedAlgHom (𝟙 X) (Presheaf.Pushforward.id P).inv =
      GradedAlgHom.id R (cechAlgebra.grade P) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  apply DirectSum.algHom_ext
  intro n a
  let U := forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)
  have h : Functor.whiskerRight (Presheaf.Pushforward.id P).inv U =
      (Presheaf.Pushforward.id (P ⋙ U)).inv := by
    apply NatTrans.ext
    funext V
    simp only [Functor.whiskerRight_app, Presheaf.Pushforward.id_inv_app]
    exact U.map_id _
  simp only [GradedAlgHom.coe_toAlgHom, cechCohomologyPullbackGradedAlgHom_of,
    GradedAlgHom.id_apply]
  rw [h, cechCohomologyPullback_id, ModuleCat.id_apply]

/-- Pullback with the composite coefficient map acts first along `g` and then along `f`. -/
@[simp]
theorem cechCohomologyPullbackGradedAlgHom_comp (g : Y ⟶ Z) {T : Z.Presheaf (AlgCat.{u} R)}
    (β : T ⟶ (Presheaf.pushforward (AlgCat.{u} R) g).obj P) :
    cechCohomologyPullbackGradedAlgHom (f ≫ g)
        (β ≫ (Presheaf.pushforward (AlgCat.{u} R) g).map α ≫
          (Presheaf.Pushforward.comp f g Q).inv) =
      (f.cechCohomologyPullbackGradedAlgHom α).comp (g.cechCohomologyPullbackGradedAlgHom β) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  apply DirectSum.algHom_ext
  intro n a
  let U := forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)
  have h : Functor.whiskerRight (β ≫ (Presheaf.pushforward _ g).map α ≫
      (Presheaf.Pushforward.comp f g Q).inv) U =
      Functor.whiskerRight β U ≫ (Presheaf.pushforward _ g).map (Functor.whiskerRight α U) ≫
        (Presheaf.Pushforward.comp f g (Q ⋙ U)).inv := by
    apply NatTrans.ext
    funext V
    simp
  simp only [GradedAlgHom.coe_toAlgHom, GradedAlgHom.comp_apply,
    cechCohomologyPullbackGradedAlgHom_of]
  rw [h, ← ModuleCat.comp_apply, ← cechCohomologyPullback_comp]

end Presheaf

variable (R : Type u) [CommRing R]

/-- Pullback along a continuous map on the total Čech algebra, preserving the grading
by cohomological degree. -/
def constCechPullbackGradedAlgHom : grade Y R →ₐᵍ[R] grade X R :=
  f.cechCohomologyPullbackGradedAlgHom (f.locallyConstantAlgCatComap R)

/-- On homogeneous elements the graded pullback is the pullback in that degree. -/
@[simp]
theorem constCechPullbackGradedAlgHom_of (n : ℕ) (a : constCechCohomology Y R n) :
    f.constCechPullbackGradedAlgHom R (DirectSum.of (fun i ↦ ↥(constCechCohomology Y R i)) n a) =
      DirectSum.of _ n ((f.constCechPullback R n).hom a) := by
  rw [constCechPullbackGradedAlgHom, cechCohomologyPullbackGradedAlgHom_of, constCechPullback_eq]

/-- The identity map acts identically on the Čech algebra. -/
@[simp]
theorem constCechPullbackGradedAlgHom_id :
    constCechPullbackGradedAlgHom (𝟙 X) R = GradedAlgHom.id R (grade X R) := by
  rw [constCechPullbackGradedAlgHom, locallyConstantAlgCatComap_id,
    cechCohomologyPullbackGradedAlgHom_id]

/-- Pullback on the Čech algebra reverses composition. -/
@[simp]
theorem constCechPullbackGradedAlgHom_comp (g : Y ⟶ Z) :
    constCechPullbackGradedAlgHom (f ≫ g) R =
      (f.constCechPullbackGradedAlgHom R).comp (g.constCechPullbackGradedAlgHom R) := by
  simp only [constCechPullbackGradedAlgHom, locallyConstantAlgCatComap_comp,
    cechCohomologyPullbackGradedAlgHom_comp]

end TopCat.Hom

namespace TauCeti.Topology.constCechAlgebra

variable (X : TopCat.{u}) (R : Type u) [CommRing R]

/-- Locally constant functions represent the degree-zero Čech classes. -/
def zeroEquiv : LocallyConstant X R ≃ₗ[R] constCechCohomology X R 0 :=
  (LocallyConstant.congrLeftₐ R (Homeomorph.Set.univ X).symm).toLinearEquiv.trans
    (cechCohomologyZeroIso (TopCat.locallyConstantModuleCatSheaf X R)).toLinearEquiv

/-- The degree-zero identification sends a function to the class of its global section. -/
theorem zeroEquiv_apply (a : LocallyConstant X R) :
    zeroEquiv X R a =
      (TauCeti.Topology.cechCohomologyZeroIso (TopCat.locallyConstantModuleCatSheaf X R)).hom.hom
        (LocallyConstant.congrLeftₐ R (Homeomorph.Set.univ X).symm a) := (rfl)

/-- The unit in degree zero is the class of the constant function one. -/
@[simp]
theorem zeroEquiv_one :
    zeroEquiv X R 1 = cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
      (TopCat.locallyConstantAlgCatPresheaf X R) := by
  rw [zeroEquiv_apply, map_one]
  exact TauCeti.Topology.cechCohomologyZeroIso_hom_one (TopCat.locallyConstantAlgCatPresheaf X R)
    (TopCat.locallyConstantModuleCatSheaf X R).property

/-- The cup product in degree zero is pointwise multiplication. -/
@[simp]
theorem zeroEquiv_mul (a b : LocallyConstant X R) :
    zeroEquiv X R (a * b) =
      cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf X R) 0 0 0 rfl
          (zeroEquiv X R a) (zeroEquiv X R b) := by
  simp only [zeroEquiv_apply, map_mul]
  exact TauCeti.Topology.cechCohomologyZeroIso_hom_mul (TopCat.locallyConstantAlgCatPresheaf X R)
    (TopCat.locallyConstantModuleCatSheaf X R).property _ _

/-- Inclusion of locally constant functions into the total Čech algebra in degree zero. -/
def ofLocallyConstant : LocallyConstant X R →ₐ[R] constCechAlgebra X R :=
  (cechAlgebra.ofSections (TopCat.locallyConstantAlgCatPresheaf X R)
    (TopCat.locallyConstantModuleCatSheaf X R).property).comp
      (LocallyConstant.congrLeftₐ R (Homeomorph.Set.univ X).symm).toAlgHom

/-- A locally constant function enters the direct sum via its class in degree zero. -/
@[simp]
theorem ofLocallyConstant_apply (a : LocallyConstant X R) :
    ofLocallyConstant X R a = DirectSum.of _ 0 (zeroEquiv X R a) := by
  rw [ofLocallyConstant, AlgHom.comp_apply, cechAlgebra.ofSections_apply, zeroEquiv_apply]
  -- Sections over the top open are locally constant functions on Set.univ.
  erw [AlgEquiv.toAlgHom_apply]

/-- Distinct locally constant functions give distinct classes in the Čech algebra. -/
theorem ofLocallyConstant_injective : Function.Injective (ofLocallyConstant X R) :=
  (cechAlgebra.ofSections_injective (TopCat.locallyConstantAlgCatPresheaf X R)
    (TopCat.locallyConstantModuleCatSheaf X R).property).comp
      (LocallyConstant.congrLeftₐ R (Homeomorph.Set.univ X).symm).injective

/-- The image of the locally constant functions is exactly the degree-zero summand. -/
theorem range_ofLocallyConstant :
    LinearMap.range (ofLocallyConstant X R).toLinearMap = grade X R 0 := by
  rw [ofLocallyConstant, AlgHom.comp_toLinearMap, LinearMap.range_comp_of_range_eq_top,
    cechAlgebra.range_ofSections]
  exact LinearMap.range_eq_top.mpr (LocallyConstant.congrLeftₐ R
    (Homeomorph.Set.univ X).symm).surjective

end TauCeti.Topology.constCechAlgebra

namespace TopCat.Hom

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (R : Type u) [CommRing R]

/-- Pulling back a degree-zero class precomposes its locally constant function with `f`. -/
@[simp]
theorem constCechPullback_zeroEquiv (a : LocallyConstant Y R) :
    (f.constCechPullback R 0).hom (zeroEquiv Y R a) = zeroEquiv X R (a.comap f.hom) := by
  rw [constCechPullback_eq, zeroEquiv_apply, zeroEquiv_apply]
  have h := f.cechCohomologyZeroIso_hom_comp_cechCohomologyPullback
    (F := TopCat.locallyConstantModuleCatSheaf Y R) (G := TopCat.locallyConstantModuleCatSheaf X R)
    (Functor.whiskerRight (f.locallyConstantAlgCatComap R)
      (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))
  refine (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h)
    (LocallyConstant.congrLeftₐ R (Homeomorph.Set.univ Y).symm a)).trans ?_
  apply congrArg (TauCeti.Topology.cechCohomologyZeroIso
    (TopCat.locallyConstantModuleCatSheaf X R)).hom.hom
  rw [Functor.whiskerRight_app, AlgCat.forget₂_module_map]
  -- The underlying linear map acts on sections by the same function as the algebra map.
  refine (f.locallyConstantAlgCatComap_app_apply R (Opposite.op ⊤) _).trans ?_
  apply LocallyConstant.ext
  intro x
  -- Over the top open, the restriction sends x to ⟨f x, _⟩, so both sides evaluate a at f x.
  erw [LocallyConstant.coe_comap_apply, LocallyConstant.congrLeftₐ_apply_apply R,
    LocallyConstant.congrLeftₐ_apply_apply R, LocallyConstant.coe_comap_apply]

end TopCat.Hom
