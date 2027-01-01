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
the Hausdorff conormal module (`TauCeti.HausdorffConormal`), the **normal component**. This gives
the normal sequence

`0 → Der_cont(A ⧸ I, N) → Der_cont(A, N) → Hom_cont(I ⧸ closure (I ^ 2), N) → 0`,

which is exact on the left and, if `k` is a ring, in the middle. If the projection `A → A ⧸ I` has a
continuous section `σ` which is a homomorphism of algebras, it is exact on the right. In fact
`a ↦ [a - σ (a mod I)]` is then a derivation of `A` with values in the conormal module, which
restricts to the projection on `I`.

## Main definitions

* `TauCeti.HausdorffConormal.ofDerivation`: the functional on the Hausdorff conormal module defined
  by a continuous derivation.
* `Derivation.compSection`: the derivation `x ↦ D (σ x)` of `A ⧸ I`.
* `TauCeti.HausdorffConormal.sectionDerivation`: the derivation `a ↦ [a - σ (a mod I)]`.
* `TauCeti.continuousDerivationSubmodule.inflation`,
  `TauCeti.continuousDerivationSubmodule.toNormal`: the maps of the normal sequence.

## Main results

* `TauCeti.continuousDerivationSubmodule.inflation_injective`,
  `TauCeti.continuousDerivationSubmodule.exact_inflation_toNormal`,
  `TauCeti.continuousDerivationSubmodule.toNormal_surjective`: the normal sequence is exact, on the
  right if there is a continuous section.
-/

public section

noncomputable section

open Topology

/-- The derivation `x ↦ D (σ x)` of `A ⧸ I` obtained from a derivation `D` of `A` with values in an
`A ⧸ I`-module by composition with a section `σ` of the projection `A → A ⧸ I`. The general
construction for a homomorphism of algebras, `AlgHom.derivationComp`, needs the action of `k` on the
values to commute with those of `A` and `A ⧸ I`, which is not necessary here. -/
def Derivation.compSection {k A N : Type*} [CommSemiring k] [CommRing A] [Algebra k A] {I : Ideal A}
    [AddCommGroup N] [Module k N] [Module A N] [Module (A ⧸ I) N] [IsScalarTower A (A ⧸ I) N]
    (D : Derivation k A N) (σ : A ⧸ I →ₐ[k] A) (hσ : ∀ x, Ideal.Quotient.mk I (σ x) = x) :
    Derivation k (A ⧸ I) N :=
  .mk' (D.toLinearMap ∘ₗ σ.toLinearMap) fun x y ↦ by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, coeFn_coe, leibniz]
    rw [← TauCeti.quotient_mk_smul_of_isScalarTower (I := I) (σ x),
      ← TauCeti.quotient_mk_smul_of_isScalarTower (I := I) (σ y), hσ, hσ]

/-- The value at `x` of the composition of `D` with a section `σ` is `D (σ x)`. -/
@[simp]
theorem Derivation.compSection_apply {k A N : Type*} [CommSemiring k] [CommRing A] [Algebra k A]
    {I : Ideal A} [AddCommGroup N] [Module k N] [Module A N] [Module (A ⧸ I) N]
    [IsScalarTower A (A ⧸ I) N] (D : Derivation k A N) (σ : A ⧸ I →ₐ[k] A)
    (hσ : ∀ x, Ideal.Quotient.mk I (σ x) = x) (x : A ⧸ I) : D.compSection σ hσ x = D (σ x) :=
  (rfl)

namespace TauCeti

open HausdorffReduction

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A] [TopologicalSpace A]
  [IsTopologicalRing A] {I : Ideal A}

namespace HausdorffConormal

section OfDerivation

variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [Module (A ⧸ I) N]
  [IsScalarTower A (A ⧸ I) N] [TopologicalSpace N] [T1Space N]

/-- The functional `[x] ↦ D x` on the Hausdorff conormal module of `I` defined by a continuous
derivation `D` of `A` with values in a topological `A ⧸ I`-module with closed points. -/
def ofDerivation (D : Derivation k A N) (hD : Continuous D) : HausdorffConormal I →L[A ⧸ I] N :=
  HausdorffReduction.lift
    { toFun x := D x
      map_add' x y := map_add D _ _
      map_smul' a x := by
        rw [Submodule.coe_smul, smul_eq_mul, Derivation.leibniz,
          I.isTorsionBySet_of_isScalarTower N (a := x), add_zero, RingHom.id_apply]
      cont := hD.comp continuous_subtypeVal }

/-- The functional defined by `D` sends the class of `x` to `D x`. -/
@[simp]
theorem ofDerivation_mk (D : Derivation k A N) (hD : Continuous D) (x : I) :
    ofDerivation D hD (mk I x) = D x :=
  HausdorffReduction.lift_mk _ x

/-- The functional defined by `D` vanishes exactly when `D` vanishes on `I`. -/
theorem ofDerivation_eq_zero_iff {D : Derivation k A N} {hD : Continuous D} :
    ofDerivation (I := I) D hD = 0 ↔ ∀ a ∈ I, D a = 0 := by
  refine ⟨fun h a ha ↦ ?_, fun h ↦ HausdorffReduction.hom_ext fun x ↦ ?_⟩
  · simpa using congr($h (mk I ⟨a, ha⟩))
  · simpa using h x x.property

end OfDerivation

section Section

variable (σ : A ⧸ I →ₐ[k] A) (hσ : ∀ x, Ideal.Quotient.mk I (σ x) = x)

/-- The derivation `a ↦ [a - σ (a mod I)]` of `A` with values in the Hausdorff conormal module of
`I` defined by a section `σ` of the projection `A → A ⧸ I`. It restricts to the projection on `I`
(`TauCeti.HausdorffConormal.sectionDerivation_coe`) and vanishes on the image of `σ`
(`TauCeti.HausdorffConormal.sectionDerivation_section`). -/
def sectionDerivation : Derivation k A (HausdorffConormal I) :=
  let δ : A →ₗ[k] I := diffToIdealOfQuotientCompEq I (.id k A) (σ.comp (Ideal.Quotient.mkₐ k I)) <|
    AlgHom.ext fun a ↦ (hσ (Ideal.Quotient.mk I a)).symm
  .mk' ((mk I : I →L[A] HausdorffConormal I).toLinearMap.restrictScalars k ∘ₗ δ) fun a b ↦ by
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe]
    rw [← map_smul (mk I), ← map_smul (mk I), ← map_add, ← sub_eq_zero, ← map_sub,
      mk_eq_zero_iff_mem_closure_sq]
    -- the difference of the two sides is `-(a - σ a) * (b - σ b)`
    convert subset_closure (neg_mem (pow_two I ▸
      Ideal.mul_mem_mul (δ a).property (δ b).property)) using 1
    simp only [δ, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, smul_eq_mul,
      diffToIdealOfQuotientCompEq_apply, AlgHom.id_apply, map_mul]
    ring

/-- The value of the derivation defined by a section. -/
theorem sectionDerivation_apply (a : A) :
    sectionDerivation σ hσ a =
      mk I ⟨a - σ (Ideal.Quotient.mk I a), Ideal.Quotient.eq.1 (hσ _).symm⟩ :=
  (rfl)

/-- The derivation defined by a section is the projection to the conormal module on `I`. -/
@[simp]
theorem sectionDerivation_coe (x : I) : sectionDerivation σ hσ (x : A) = mk I x := by
  rw [sectionDerivation_apply]
  congr 1
  ext
  simp [Ideal.Quotient.eq_zero_iff_mem.2 x.property]

/-- The derivation defined by a section vanishes on the image of the section. -/
@[simp]
theorem sectionDerivation_section (x : A ⧸ I) : sectionDerivation σ hσ (σ x) = 0 := by
  rw [sectionDerivation_apply, ← map_zero (mk I)]
  congr 1
  ext
  simp [hσ]

/-- The derivation defined by a continuous section is continuous. -/
theorem continuous_sectionDerivation (hcont : Continuous σ) :
    Continuous (sectionDerivation σ hσ) :=
  (mk I).continuous.comp <| .subtype_mk
    (continuous_id.sub (hcont.comp continuous_quot_mk)) _

end Section

end HausdorffConormal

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
    continuousDerivationSubmodule k A N →ₗ[A] (HausdorffConormal I →L[A ⧸ I] N) where
  toFun D := HausdorffConormal.ofDerivation D.val (mem_continuousDerivationSubmodule.1 D.property)
  map_add' _ _ := HausdorffReduction.hom_ext fun _ ↦ by simp
  map_smul' _ _ := HausdorffReduction.hom_ext fun _ ↦ by simp

/-- The normal component of `D` sends the class of `x` to `D x`. -/
@[simp]
theorem toNormal_apply_mk (D : continuousDerivationSubmodule k A N) (x : I) :
    toNormal k I N D (mk I x) = D.val x :=
  HausdorffConormal.ofDerivation_mk _ (mem_continuousDerivationSubmodule.1 D.property) x

/-- **Exactness of the normal sequence on the right.** If the projection `A → A ⧸ I` has a
continuous section which is a homomorphism of algebras, every continuous functional on the
Hausdorff conormal module with values in a topological `A ⧸ I`-module `N` with closed points is the
normal component of a continuous derivation `A → N`. -/
theorem toNormal_surjective {σ : A ⧸ I →ₐ[k] A} (hσ : ∀ x, Ideal.Quotient.mk I (σ x) = x)
    (hcont : Continuous σ) : Function.Surjective (toNormal k I N) := by
  intro φ
  refine ⟨⟨(φ.toLinearMap.restrictScalars A).compDer (HausdorffConormal.sectionDerivation σ hσ),
    mem_continuousDerivationSubmodule.2 <|
      φ.continuous.comp (HausdorffConormal.continuous_sectionDerivation σ hσ hcont)⟩, ?_⟩
  refine HausdorffReduction.hom_ext fun x ↦ ?_
  simp

end Normal

variable [IsScalarTower k (A ⧸ I) N] [ContinuousConstSMul (A ⧸ I) N]

omit [IsTopologicalRing A] in
/-- The inflation of a continuous derivation of `A ⧸ I` to a continuous derivation of `A`. It is the
inclusion of the vector fields along the subspace defined by `I`. -/
def inflation :
    continuousDerivationSubmodule k (A ⧸ I) N →ₗ[A] continuousDerivationSubmodule k A N where
  toFun D := ⟨D.val.compAlgebraMap A, mem_continuousDerivationSubmodule.2 <|
    (mem_continuousDerivationSubmodule.1 D.property).comp continuous_quot_mk⟩
  map_add' _ _ := rfl
  map_smul' a D := Subtype.ext <| Derivation.ext fun b ↦ by simp

omit [IsTopologicalRing A] in
/-- The inflation of `D` sends `a` to the value of `D` at the class of `a`. -/
@[simp]
theorem inflation_apply (D : continuousDerivationSubmodule k (A ⧸ I) N) (a : A) :
    (inflation k I N D).val a = D.val (Ideal.Quotient.mk I a) :=
  (rfl)

omit [IsTopologicalRing A] in
/-- Exactness of the normal sequence on the left. -/
theorem inflation_injective : Function.Injective (inflation k I N) := by
  intro D E h
  refine Subtype.ext (Derivation.ext (Ideal.Quotient.mk_surjective.forall.2 fun a ↦ ?_))
  rw [← inflation_apply, h, inflation_apply]

end NormalSequence

/-- **Exactness of the normal sequence in the middle**: a continuous derivation of `A` with values
in a topological `A ⧸ I`-module with closed points has the normal component zero exactly when it
comes from a continuous derivation of `A ⧸ I`. -/
theorem exact_inflation_toNormal (k : Type*) [CommRing k] [Algebra k A] (I : Ideal A) (N : Type*)
    [AddCommGroup N] [Module k N] [Module A N] [Module (A ⧸ I) N] [IsScalarTower k A N]
    [IsScalarTower k (A ⧸ I) N] [IsScalarTower A (A ⧸ I) N] [TopologicalSpace N] [T1Space N]
    [ContinuousAdd N] [ContinuousConstSMul A N] [ContinuousConstSMul (A ⧸ I) N] :
    Function.Exact (inflation k I N) (toNormal k I N) := by
  refine fun D ↦ ⟨fun h ↦ ?_, ?_⟩
  · have h : ∀ a ∈ I, D.val a = 0 :=
      (HausdorffConormal.ofDerivation_eq_zero_iff
        (hD := mem_continuousDerivationSubmodule.1 D.property)).1 h
    refine ⟨⟨D.val.liftQuotient I h, mem_continuousDerivationSubmodule.2 <|
      (Submodule.isOpenQuotientMap_mkQ I).isQuotientMap.continuous_iff.2 <|
        (mem_continuousDerivationSubmodule.1 D.property).congr fun a ↦
          (Derivation.liftQuotient_mk I D.val h a).symm⟩, ?_⟩
    ext a
    rw [inflation_apply, Derivation.liftQuotient_mk]
  · rintro ⟨E, rfl⟩
    refine HausdorffReduction.hom_ext fun x ↦ ?_
    simp [Ideal.Quotient.eq_zero_iff_mem.2 x.property]

end continuousDerivationSubmodule

end TauCeti

end
