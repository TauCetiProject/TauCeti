/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.ToSquareZero
public import TauCeti.RingTheory.Derivation.Topology
public import TauCeti.Topology.Algebra.Module.HausdorffReduction
import TauCeti.RingTheory.Derivation.Quotient.Basic

/-!
# The normal sequence of an ideal of a topological algebra

Let `A` be a topological algebra over a commutative semiring `k`, and `I` an ideal of `A`. We regard
`A` as the functions on a space `X` and `A ⧸ I` as the functions on a subspace `Y`. For a
topological `A ⧸ I`-module `N` with closed points, for instance `A ⧸ I` if `I` is closed, the
continuous derivations `A ⧸ I → N` are the vector fields on `Y` with coefficients in `N`, and the
continuous derivations `A → N` are the vector fields on `X` along `Y` with coefficients in `N`. A
continuous derivation `A → N` kills `I ^ 2`, since `I` annihilates `N`, and then also the closure of
`I ^ 2`, since the points of `N` are closed. So on `I` it defines a continuous linear functional on
the Hausdorff conormal module (`Ideal.HausdorffConormal`), the **normal component**. This gives
the normal sequence

`0 → Der_cont(A ⧸ I, N) → Der_cont(A, N) → Hom_cont(I ⧸ closure (I ^ 2), N) → 0`,

which is exact on the left and in the middle. If the projection `A → A ⧸ I` has a
continuous section `σ` which is a homomorphism of algebras, it is exact on the right. In fact
`a ↦ [a - σ (a mod I)]` is then a derivation of `A` with values in the conormal module, which
restricts to the projection on `I`.

## Main definitions

* `Derivation.liftHausdorffConormal`: the functional on the Hausdorff conormal module defined
  by a continuous derivation.
* `AlgHom.sectionDerivation`: the derivation `a ↦ [a - σ (a mod I)]`.
* `TauCeti.continuousDerivationSubmodule.compAlgebraMap`,
  `TauCeti.continuousDerivationSubmodule.toNormal`: the maps of the normal sequence.

## Main results

* `TauCeti.continuousDerivationSubmodule.compAlgebraMap_injective`,
  `TauCeti.continuousDerivationSubmodule.exact_compAlgebraMap_toNormal`,
  `TauCeti.continuousDerivationSubmodule.toNormal_surjective`: the normal sequence is exact, on the
  right if there is a continuous section.
-/

public section

noncomputable section

open Topology

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A] [TopologicalSpace A]
  [IsSemitopologicalRing A] {I : Ideal A}

namespace Derivation

variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [Module (A ⧸ I) N]
  [IsScalarTower A (A ⧸ I) N] [TopologicalSpace N] [T1Space N]

/-- The functional `[x] ↦ D x` on the Hausdorff conormal module of `I` defined by a continuous
derivation `D` of `A` with values in a topological `A ⧸ I`-module with closed points. -/
def liftHausdorffConormal (D : Derivation k A N) (hD : Continuous D) :
    I.HausdorffConormal →L[A ⧸ I] N :=
  ContinuousLinearMap.liftHausdorffReduction
    { toFun x := D x
      map_add' x y := map_add D _ _
      map_smul' a x := by
        rw [Submodule.coe_smul, smul_eq_mul, Derivation.leibniz,
          I.isTorsionBySet_of_isScalarTower N (a := x), add_zero, RingHom.id_apply]
      cont := hD.comp continuous_subtypeVal }

/-- The functional defined by `D` sends the class of `x` to `D x`. -/
@[simp]
theorem liftHausdorffConormal_toHausdorffReduction (D : Derivation k A N) (hD : Continuous D)
    (x : I) : D.liftHausdorffConormal hD (I.toHausdorffReduction x) = D x :=
  ContinuousLinearMap.liftHausdorffReduction_toHausdorffReduction _ x

/-- The functional defined by `D` vanishes exactly when `D` vanishes on `I`. -/
theorem liftHausdorffConormal_eq_zero_iff {D : Derivation k A N} {hD : Continuous D} :
    D.liftHausdorffConormal (I := I) hD = 0 ↔ ∀ a ∈ I, D a = 0 := by
  refine ⟨fun h a ha ↦ ?_, fun h ↦ Ideal.HausdorffReduction.hom_ext fun x ↦ ?_⟩
  · simpa using congr($h (I.toHausdorffReduction ⟨a, ha⟩))
  · simpa using h x x.property

end Derivation

namespace AlgHom

variable (σ : A ⧸ I →ₐ[k] A) (hσ : ∀ x, Ideal.Quotient.mk I (σ x) = x)

include hσ in
omit [TopologicalSpace A] [IsSemitopologicalRing A] in
/-- The map `a ↦ σ (a mod I) mod I ^ 2` lifts the projection of `A` to the quotient of `A ⧸ I ^ 2`
by the ideal `I ⧸ I ^ 2`. -/
private theorem comp_eq_toAlgHom_of_section :
    (Ideal.Quotient.mkₐ k I.cotangentIdeal).comp
      ((Ideal.Quotient.mkₐ k (I ^ 2)).comp (σ.comp (Ideal.Quotient.mkₐ k I))) =
    IsScalarTower.toAlgHom k A ((A ⧸ I ^ 2) ⧸ I.cotangentIdeal) := by
  ext a
  have h : Ideal.Quotient.mk (I ^ 2) (σ (Ideal.Quotient.mk I a)) - Ideal.Quotient.mk (I ^ 2) a ∈
      I.cotangentIdeal := by
    rw [← map_sub, Ideal.mk_mem_cotangentIdeal, ← Ideal.Quotient.eq, hσ]
  rw [IsScalarTower.toAlgHom_apply, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.algebraMap_eq]
  simpa using Ideal.Quotient.eq.2 h

/-- The derivation `a ↦ [a - σ (a mod I)]` of `A` with values in the Hausdorff conormal module of
`I` defined by a section `σ` of the projection `A → A ⧸ I`. It restricts to the projection on `I`
(`AlgHom.sectionDerivation_coe`) and vanishes on the image of `σ`
(`AlgHom.sectionDerivation_section`). -/
def sectionDerivation : Derivation k A I.HausdorffConormal :=
  -- Mathlib's derivation `a ↦ σ (a mod I) - a` with values in the ideal `I ⧸ I ^ 2` of `A ⧸ I ^ 2`
  (-(I.cotangentToHausdorffConormal.restrictScalars A ∘ₗ
    I.cotangentEquivIdeal.symm.toLinearMap)).compDer <|
    derivationToSquareZeroOfLift I.cotangentIdeal I.cotangentIdeal_square _ <|
      comp_eq_toAlgHom_of_section σ hσ

/-- The value of the derivation defined by a section. -/
theorem sectionDerivation_apply (a : A) :
    σ.sectionDerivation hσ a =
      I.toHausdorffReduction ⟨a - σ (Ideal.Quotient.mk I a), Ideal.Quotient.eq.1 (hσ _).symm⟩ := by
  have h : I.cotangentEquivIdeal.symm (derivationToSquareZeroOfLift I.cotangentIdeal
      I.cotangentIdeal_square _ (comp_eq_toAlgHom_of_section σ hσ) a) =
      -I.toCotangent ⟨a - σ (Ideal.Quotient.mk I a), Ideal.Quotient.eq.1 (hσ _).symm⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    ext
    rw [derivationToSquareZeroOfLift_apply]
    simp
  simp [sectionDerivation, h]

/-- The derivation defined by a section is the projection to the conormal module on `I`. -/
@[simp]
theorem sectionDerivation_coe (x : I) :
    σ.sectionDerivation hσ (x : A) = I.toHausdorffReduction x := by
  rw [sectionDerivation_apply]
  congr 1
  ext
  simp [Ideal.Quotient.eq_zero_iff_mem.2 x.property]

/-- The derivation defined by a section vanishes on the image of the section. -/
@[simp]
theorem sectionDerivation_section (x : A ⧸ I) : σ.sectionDerivation hσ (σ x) = 0 := by
  rw [sectionDerivation_apply, ← map_zero I.toHausdorffReduction]
  congr 1
  ext
  simp [hσ]

/-- The derivation defined by a continuous section is continuous. -/
theorem continuous_sectionDerivation (hcont : Continuous σ) :
    Continuous (σ.sectionDerivation hσ) :=
  (I.toHausdorffReduction.continuous.comp <| .subtype_mk (continuous_id.sub <|
    hcont.comp continuous_quot_mk) _).congr fun a ↦ (sectionDerivation_apply σ hσ a).symm

end AlgHom

namespace TauCeti

namespace continuousDerivationSubmodule

section NormalSequence

variable (k I) (N : Type*) [AddCommGroup N] [Module k N] [Module A N] [Module (A ⧸ I) N]
  [IsScalarTower k A N] [IsScalarTower A (A ⧸ I) N] [TopologicalSpace N] [ContinuousAdd N]
  [ContinuousConstSMul A N]

section Normal

variable [T1Space N]

/-- **The normal component** of a continuous derivation of `A` with values in a topological
`A ⧸ I`-module `N` with closed points: its restriction to `I`, as a functional on the Hausdorff
conormal module. -/
def toNormal :
    continuousDerivationSubmodule k A N →ₗ[A] (I.HausdorffConormal →L[A ⧸ I] N) where
  toFun D := D.val.liftHausdorffConormal (mem_continuousDerivationSubmodule.1 D.property)
  map_add' _ _ := Ideal.HausdorffReduction.hom_ext fun _ ↦ by simp
  map_smul' _ _ := Ideal.HausdorffReduction.hom_ext fun _ ↦ by simp

/-- The normal component of `D` is the functional on the conormal module defined by `D`. -/
theorem toNormal_apply (D : continuousDerivationSubmodule k A N) :
    toNormal k I N D =
      D.val.liftHausdorffConormal (mem_continuousDerivationSubmodule.1 D.property) :=
  (rfl)

/-- The normal component of `D` sends the class of `x` to `D x`. -/
@[simp]
theorem toNormal_apply_mk (D : continuousDerivationSubmodule k A N) (x : I) :
    toNormal k I N D (I.toHausdorffReduction x) = D.val x := by
  rw [toNormal_apply, Derivation.liftHausdorffConormal_toHausdorffReduction]

/-- **Exactness of the normal sequence on the right.** If the projection `A → A ⧸ I` has a
continuous section which is a homomorphism of algebras, every continuous functional on the
Hausdorff conormal module with values in a topological `A ⧸ I`-module `N` with closed points is the
normal component of a continuous derivation `A → N`. -/
theorem toNormal_surjective {σ : A ⧸ I →ₐ[k] A} (hσ : ∀ x, Ideal.Quotient.mk I (σ x) = x)
    (hcont : Continuous σ) : Function.Surjective (toNormal k I N) := by
  intro φ
  have h : Continuous fun a ↦ φ (σ.sectionDerivation hσ a) :=
    φ.continuous.comp (σ.continuous_sectionDerivation hσ hcont)
  refine ⟨⟨(φ.toLinearMap.restrictScalars A).compDer (σ.sectionDerivation hσ),
    mem_continuousDerivationSubmodule.2 <| h.congr fun a ↦ by simp⟩, ?_⟩
  refine Ideal.HausdorffReduction.hom_ext fun x ↦ ?_
  simp

end Normal

variable [IsScalarTower k (A ⧸ I) N] [ContinuousConstSMul (A ⧸ I) N]

omit [IsSemitopologicalRing A] in
/-- The composition of continuous derivations of `A ⧸ I` with the projection `A → A ⧸ I`, the
restriction of Mathlib's `Derivation.compAlgebraMapL`. It is the inclusion of the vector fields on
the subspace `Y` defined by `I` into the vector fields on `X` along `Y`. -/
def compAlgebraMap :
    continuousDerivationSubmodule k (A ⧸ I) N →ₗ[A] continuousDerivationSubmodule k A N :=
  ((Derivation.compAlgebraMapL k A (A ⧸ I) N).restrictScalars A).restrict
      (p := (continuousDerivationSubmodule k (A ⧸ I) N).restrictScalars A) (fun D hD ↦
    have h : Continuous fun a ↦ D (Ideal.Quotient.mk I a) :=
      (mem_continuousDerivationSubmodule.1 ((Submodule.restrictScalars_mem _ _ _).1 hD)).comp
        continuous_quot_mk
    mem_continuousDerivationSubmodule.2 <| h.congr fun a ↦ by simp) ∘ₗ
  ((continuousDerivationSubmodule k (A ⧸ I) N).restrictScalarsEquiv
    A).symm.toLinearMap.restrictScalars A

omit [IsSemitopologicalRing A] in
/-- The composition of `D` with the projection sends `a` to the value of `D` at the class of `a`. -/
@[simp]
theorem compAlgebraMap_apply (D : continuousDerivationSubmodule k (A ⧸ I) N) (a : A) :
    (compAlgebraMap k I N D).val a = D.val (Ideal.Quotient.mk I a) := by
  rw [compAlgebraMap, LinearMap.comp_apply, LinearMap.restrict_apply]
  simp

omit [IsSemitopologicalRing A] in
/-- Exactness of the normal sequence on the left. -/
theorem compAlgebraMap_injective : Function.Injective (compAlgebraMap k I N) := by
  intro D E h
  refine Subtype.ext (Derivation.ext (Ideal.Quotient.mk_surjective.forall.2 fun a ↦ ?_))
  rw [← compAlgebraMap_apply, h, compAlgebraMap_apply]

variable [T1Space N]

/-- **Exactness of the normal sequence in the middle**: a continuous derivation of `A` with values
in a topological `A ⧸ I`-module with closed points has the normal component zero exactly when it
comes from a continuous derivation of `A ⧸ I`. -/
theorem exact_compAlgebraMap_toNormal :
    Function.Exact (compAlgebraMap k I N) (toNormal k I N) := by
  intro D
  rw [toNormal_apply, Derivation.liftHausdorffConormal_eq_zero_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · refine ⟨⟨D.val.liftQuotient I h, mem_continuousDerivationSubmodule.2 <|
      isQuotientMap_quot_mk.continuous_iff.2 <|
        (mem_continuousDerivationSubmodule.1 D.property).congr fun a ↦
          (Derivation.liftQuotient_mk I D.val h a).symm⟩, ?_⟩
    ext a
    rw [compAlgebraMap_apply, Derivation.liftQuotient_mk]
  · rintro ⟨E, rfl⟩ a ha
    rw [compAlgebraMap_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]

end NormalSequence

end continuousDerivationSubmodule

end TauCeti

end
