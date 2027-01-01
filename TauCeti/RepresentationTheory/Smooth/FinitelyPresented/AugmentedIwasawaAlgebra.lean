/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
public import TauCeti.RepresentationTheory.Smooth.FinitelyPresented
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Exact
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RingTheory.Length

/-!
# Finite presentation of smooth representations over the augmented Iwasawa algebra

Let `G` be a topological group over a commutative ring `A`, and let `A⟨G⟩` be its augmented
Iwasawa algebra (`TauCeti.augmentedIwasawaAlgebra`). Every smooth representation `ρ` of `G` on an
`A`-module `V` carries a canonical `A⟨G⟩`-module structure extending the action of `G`
(`Representation.augmentedIwasawaAlgebraModule`).

This file identifies smooth intertwining maps with `A⟨G⟩`-linear maps, subrepresentations with
`A⟨G⟩`-submodules, and finite generation over `A[G]` with finite generation over `A⟨G⟩`. For a
compact open subgroup `U` of `G` and a smooth representation `σ` of `U` on `W`, it identifies the
compact induction `c-Ind_U^G W` as an `A⟨G⟩`-module with the extension of scalars
`A⟨G⟩ ⊗_{A[[U]]} W` (`Representation.compactInductionEquivBalancedExtension`).

When `G` has a compact open subgroup `U₀` whose completed group algebra `A[[U₀]]` is left
Noetherian, this characterizes smooth finite presentation (`Representation.IsFinitelyPresented`) as
ordinary finite presentation over `A⟨G⟩`:

* For a smooth representation `ρ` whose finitely generated `A`-submodules have finite length, `ρ`
  is finitely presented in the smooth sense if and only if `V` is finitely presented as an
  `A⟨G⟩`-module
  (`Representation.isFinitelyPresented_iff_finitePresentation_augmentedIwasawaAlgebra`).
* For a torsion representation over a ring of Krull dimension at most one, the finite-length
  hypothesis holds automatically, and Noetherianity of `A` follows from that of `A[[U₀]]` via the
  augmentation map
  (`Representation.isFinitelyPresented_iff_finitePresentation_augmentedIwasawaAlgebra_of_isTorsion`
  ).

## Main definitions

* `Representation.IntertwiningMap.toAugmentedIwasawaAlgebraLinearMap` and
  `Representation.IntertwiningMap.equivLinearMapAugmentedIwasawaAlgebra`: identification of
  intertwining maps between smooth representations with `A⟨G⟩`-linear maps.
* `Subrepresentation.orderIsoAugmentedIwasawaAlgebraSubmodule`: order isomorphism between
  subrepresentations of a smooth representation and `A⟨G⟩`-submodules.
* `Representation.compactInductionEquivBalancedExtension`: the `A⟨G⟩`-linear isomorphism
  `c-Ind_U^G W ≃ₗ[A⟨G⟩] A⟨G⟩ ⊗_{A[[U]]} W` for a compact open subgroup `U`.

## Main results

* `Representation.mem_span_augmentedIwasawaAlgebra_iff`: `A⟨G⟩`-spans agree with `A[G]`-spans on
  smooth representations.
* `Representation.finite_augmentedIwasawaAlgebra_iff_finite_asModule`: finite generation over
  `A⟨G⟩` is equivalent to finite generation over `A[G]`.
* `Subrepresentation.fg_orderIsoAugmentedIwasawaAlgebraSubmodule_iff`: a subrepresentation is
  finitely generated over `A⟨G⟩` iff it is finitely generated over `A[G]`.
* `Representation.finitePresentation_compactInduction_augmentedIwasawaAlgebra` and
  `Representation.finitePresentation_compactInduction_of_le`: compact inductions of finite
  representations are finitely presented over `A⟨G⟩`.
* `Representation.IsFinitelyPresented.finitePresentation_augmentedIwasawaAlgebra`,
  `Representation.isFinitelyPresented_of_finitePresentation_augmentedIwasawaAlgebra`,
  `Representation.isFinitelyPresented_iff_finitePresentation_augmentedIwasawaAlgebra`, and
  `Representation.isFinitelyPresented_iff_finitePresentation_augmentedIwasawaAlgebra_of_isTorsion`:
  smooth finite presentation is equivalent to finite presentation over `A⟨G⟩`.

## References

* J. Shotton, *The category of finitely presented smooth mod `p` representations of `GL₂(F)`*,
  Documenta Mathematica 25 (2020), 143–157, Lemmas 2.4 and 3.6, Proposition 3.8.
* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale `p`-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.2, p. 10.
-/

public section

open TauCeti TauCeti.augmentedIwasawaAlgebra
open scoped MonoidAlgebra

universe u v

/-! ### `A⟨G⟩`-linear maps, submodules, and finite generation -/

section Semiring

variable {A : Type u} {G : Type v} [CommSemiring A] [Group G] [TopologicalSpace G] [ContinuousMul G]
  {V W : Type*} [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G V} {σ : Representation A G W}

namespace Representation

/-- An intertwining map between smooth representations is linear over the augmented Iwasawa
algebra `A⟨G⟩`. -/
def IntertwiningMap.toAugmentedIwasawaAlgebraLinearMap [IsSmooth ρ] [IsSmooth σ]
    (f : ρ.IntertwiningMap σ) :
    letI := ρ.augmentedIwasawaAlgebraModule
    letI := σ.augmentedIwasawaAlgebraModule
    V →ₗ[augmentedIwasawaAlgebra A G] W :=
  letI := ρ.augmentedIwasawaAlgebraModule
  letI := σ.augmentedIwasawaAlgebraModule
  { toFun := f
    map_add' := f.map_add
    map_smul' x v := by
      simpa only [augmentedIwasawaAlgebraModule_smul, RingHom.id_apply] using
        f.map_asAugmentedIwasawaAlgebraHom x v }

@[simp]
theorem IntertwiningMap.toAugmentedIwasawaAlgebraLinearMap_apply [IsSmooth ρ] [IsSmooth σ]
    (f : ρ.IntertwiningMap σ) (v : V) :
    f.toAugmentedIwasawaAlgebraLinearMap v = f v :=
  (rfl)

/-- **Intertwining maps between smooth representations are `A⟨G⟩`-linear maps.** -/
noncomputable def IntertwiningMap.equivLinearMapAugmentedIwasawaAlgebra [IsSmooth ρ] [IsSmooth σ] :
    ρ.IntertwiningMap σ ≃
      (letI := ρ.augmentedIwasawaAlgebraModule
       letI := σ.augmentedIwasawaAlgebraModule
       V →ₗ[augmentedIwasawaAlgebra A G] W) :=
  letI := ρ.augmentedIwasawaAlgebraModule
  letI := σ.augmentedIwasawaAlgebraModule
  haveI := ρ.isScalarTower_augmentedIwasawaAlgebraModule
  haveI := σ.isScalarTower_augmentedIwasawaAlgebraModule
  { toFun := IntertwiningMap.toAugmentedIwasawaAlgebraLinearMap
    invFun f :=
      { toLinearMap := f.restrictScalars A
        isIntertwining' g := LinearMap.ext fun v ↦ by
          simpa only [LinearMap.comp_apply, LinearMap.coe_restrictScalars,
            augmentedIwasawaAlgebraModule_smul, asAugmentedIwasawaAlgebraHom_of] using
            f.map_smul (of A G g) v }
    left_inv _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
    right_inv _ := LinearMap.ext fun _ ↦ rfl }

@[simp]
theorem IntertwiningMap.equivLinearMapAugmentedIwasawaAlgebra_apply [IsSmooth ρ] [IsSmooth σ]
    (f : ρ.IntertwiningMap σ) :
    letI := ρ.augmentedIwasawaAlgebraModule
    letI := σ.augmentedIwasawaAlgebraModule
    IntertwiningMap.equivLinearMapAugmentedIwasawaAlgebra f =
      f.toAugmentedIwasawaAlgebraLinearMap :=
  (rfl)

@[simp]
theorem IntertwiningMap.equivLinearMapAugmentedIwasawaAlgebra_symm_apply
    [IsSmooth ρ] [IsSmooth σ]
    (f : letI := ρ.augmentedIwasawaAlgebraModule
         letI := σ.augmentedIwasawaAlgebraModule
         V →ₗ[augmentedIwasawaAlgebra A G] W) (v : V) :
    IntertwiningMap.equivLinearMapAugmentedIwasawaAlgebra (ρ := ρ) (σ := σ).symm f v = f v :=
  (rfl)

end Representation

/-- **Subrepresentations of a smooth representation correspond to `A⟨G⟩`-submodules.** -/
noncomputable def Subrepresentation.orderIsoAugmentedIwasawaAlgebraSubmodule
    (ρ : Representation A G V) [Representation.IsSmooth ρ] :
    letI := ρ.augmentedIwasawaAlgebraModule
    Subrepresentation ρ ≃o Submodule (augmentedIwasawaAlgebra A G) V :=
  letI := ρ.augmentedIwasawaAlgebraModule
  haveI := ρ.isScalarTower_augmentedIwasawaAlgebraModule
  { toFun S :=
      { carrier := S.toSubmodule
        add_mem' := S.toSubmodule.add_mem'
        zero_mem' := S.toSubmodule.zero_mem'
        smul_mem' x v hv := by
          have h := S.subtype.map_asAugmentedIwasawaAlgebraHom x ⟨v, hv⟩
          have h' : (S.toRepresentation.asAugmentedIwasawaAlgebraHom x ⟨v, hv⟩ : V) =
              ρ.asAugmentedIwasawaAlgebraHom x v := by
            simpa only [Subrepresentation.coe_subtype] using h
          rw [Representation.augmentedIwasawaAlgebraModule_smul, ← h']
          exact (S.toRepresentation.asAugmentedIwasawaAlgebraHom x ⟨v, hv⟩).property }
    invFun N :=
      { toSubmodule := N.restrictScalars A
        apply_mem_toSubmodule g v hv := by
          simpa only [Submodule.restrictScalars_mem,
            Representation.augmentedIwasawaAlgebraModule_smul,
            Representation.asAugmentedIwasawaAlgebraHom_of] using N.smul_mem (of A G g) hv }
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl }

@[simp]
theorem Subrepresentation.mem_orderIsoAugmentedIwasawaAlgebraSubmodule_iff
    {ρ : Representation A G V} [Representation.IsSmooth ρ] {S : Subrepresentation ρ} {v : V} :
    v ∈ Subrepresentation.orderIsoAugmentedIwasawaAlgebraSubmodule ρ S ↔ v ∈ S :=
  Iff.rfl

@[simp]
theorem Subrepresentation.mem_orderIsoAugmentedIwasawaAlgebraSubmodule_symm_iff
    {ρ : Representation A G V} [Representation.IsSmooth ρ]
    {N : letI := ρ.augmentedIwasawaAlgebraModule; Submodule (augmentedIwasawaAlgebra A G) V}
    {v : V} :
    v ∈ (Subrepresentation.orderIsoAugmentedIwasawaAlgebraSubmodule ρ).symm N ↔ v ∈ N :=
  Iff.rfl

/-- **Kernel compatibility.** The kernel of the `A⟨G⟩`-linear map attached to an intertwining map
is the `A⟨G⟩`-submodule corresponding to its kernel subrepresentation. -/
theorem Representation.IntertwiningMap.ker_toAugmentedIwasawaAlgebraLinearMap
    [IsSmooth ρ] [IsSmooth σ] (f : ρ.IntertwiningMap σ) :
    letI := ρ.augmentedIwasawaAlgebraModule
    letI := σ.augmentedIwasawaAlgebraModule
    LinearMap.ker f.toAugmentedIwasawaAlgebraLinearMap =
      Subrepresentation.orderIsoAugmentedIwasawaAlgebraSubmodule ρ f.ker := by
  let := ρ.augmentedIwasawaAlgebraModule
  let := σ.augmentedIwasawaAlgebraModule
  ext v
  simp only [LinearMap.mem_ker, toAugmentedIwasawaAlgebraLinearMap_apply,
    Subrepresentation.mem_orderIsoAugmentedIwasawaAlgebraSubmodule_iff,
    Representation.IntertwiningMap.mem_ker]

/-- **Spans over `A⟨G⟩` and `A[G]` agree** on a smooth representation. -/
theorem Representation.mem_span_augmentedIwasawaAlgebra_iff (ρ : Representation A G V) [IsSmooth ρ]
    (S : Set V) (v : V) :
    letI := ρ.augmentedIwasawaAlgebraModule
    v ∈ Submodule.span (augmentedIwasawaAlgebra A G) S ↔
      ρ.asModuleEquiv.symm v ∈ Submodule.span A[G] (ρ.asModuleEquiv.symm '' S) := by
  let := ρ.augmentedIwasawaAlgebraModule
  constructor
  · intro hv
    let M : Submodule (augmentedIwasawaAlgebra A G) V :=
      Subrepresentation.orderIsoAugmentedIwasawaAlgebraSubmodule ρ
        (Subrepresentation.ofSubmodule' (Submodule.span A[G] (ρ.asModuleEquiv.symm '' S)))
    have hle : Submodule.span (augmentedIwasawaAlgebra A G) S ≤ M :=
      Submodule.span_le.2 fun s hs ↦
        Subrepresentation.mem_orderIsoAugmentedIwasawaAlgebraSubmodule_iff.2 <|
          Subrepresentation.mem_ofSubmodule'_iff.2 <|
            Submodule.subset_span ⟨s, hs, ρ.asModuleEquiv_symm_apply s⟩
    have hv' : v ∈ M := hle hv
    rw [Subrepresentation.mem_orderIsoAugmentedIwasawaAlgebraSubmodule_iff (ρ := ρ),
      Subrepresentation.mem_ofSubmodule'_iff (ρ := ρ)] at hv'
    rwa [ρ.asModuleEquiv_symm_apply]
  · intro hv
    let N : Submodule A[G] ρ.asModule :=
      ((Subrepresentation.orderIsoAugmentedIwasawaAlgebraSubmodule ρ).symm
        (Submodule.span (augmentedIwasawaAlgebra A G) S)).asSubmodule
    have hle : Submodule.span A[G] (ρ.asModuleEquiv.symm '' S) ≤ N :=
      Submodule.span_le.2 fun _ ⟨s, hs, hEq⟩ ↦ by
        subst hEq
        exact Subrepresentation.mem_asSubmodule_iff.2 <|
          Subrepresentation.mem_orderIsoAugmentedIwasawaAlgebraSubmodule_symm_iff.2 <| by
            rw [ρ.asModuleEquiv_symm_apply]
            exact Submodule.subset_span hs
    have hv' : ρ.asModuleEquiv.symm v ∈ N := hle hv
    rw [ρ.asModuleEquiv_symm_apply] at hv'
    exact Subrepresentation.mem_orderIsoAugmentedIwasawaAlgebraSubmodule_symm_iff.1
      (Subrepresentation.mem_asSubmodule_iff.1 hv')

/-- **Finite generation over `A⟨G⟩` and over `A[G]` coincide** for a smooth representation. -/
theorem Representation.finite_augmentedIwasawaAlgebra_iff_finite_asModule
    (ρ : Representation A G V) [IsSmooth ρ] :
    letI := ρ.augmentedIwasawaAlgebraModule
    Module.Finite (augmentedIwasawaAlgebra A G) V ↔ Module.Finite A[G] ρ.asModule := by
  let := ρ.augmentedIwasawaAlgebraModule
  constructor
  · intro h
    obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.1 h.fg_top
    refine ⟨Submodule.fg_def.2 ⟨ρ.asModuleEquiv.symm '' s, hs.image _, ?_⟩⟩
    refine eq_top_iff.2 fun x _ ↦ ?_
    have hx := (ρ.mem_span_augmentedIwasawaAlgebra_iff s (ρ.asModuleEquiv x)).1
      (hspan ▸ Submodule.mem_top)
    simpa only [LinearEquiv.symm_apply_apply] using hx
  · intro h
    obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.1 h.fg_top
    refine ⟨Submodule.fg_def.2 ⟨ρ.asModuleEquiv '' s, hs.image _, ?_⟩⟩
    refine eq_top_iff.2 fun v _ ↦ (ρ.mem_span_augmentedIwasawaAlgebra_iff _ v).2 ?_
    rw [Set.image_image]
    simpa only [LinearEquiv.symm_apply_apply, Set.image_id'] using
      (hspan ▸ Submodule.mem_top (x := ρ.asModuleEquiv.symm v))

/-- A subrepresentation of a smooth representation is finitely generated as an `A⟨G⟩`-submodule
if and only if it is finitely generated over `A[G]`. -/
theorem Subrepresentation.fg_orderIsoAugmentedIwasawaAlgebraSubmodule_iff
    {ρ : Representation A G V} [Representation.IsSmooth ρ] (S : Subrepresentation ρ) :
    letI := ρ.augmentedIwasawaAlgebraModule
    (Subrepresentation.orderIsoAugmentedIwasawaAlgebraSubmodule ρ S).FG ↔
      Module.Finite A[G] S.toRepresentation.asModule := by
  let := ρ.augmentedIwasawaAlgebraModule
  let := S.toRepresentation.augmentedIwasawaAlgebraModule
  let e : S.toSubmodule ≃ₗ[augmentedIwasawaAlgebra A G]
      Subrepresentation.orderIsoAugmentedIwasawaAlgebraSubmodule ρ S :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun x v ↦ Subtype.ext <| by
        rw [S.toRepresentation.augmentedIwasawaAlgebraModule_smul, RingHom.id_apply,
          SetLike.val_smul, ρ.augmentedIwasawaAlgebraModule_smul]
        simpa only [Subrepresentation.coe_subtype] using
          S.subtype.map_asAugmentedIwasawaAlgebraHom x v }
  rw [← Module.Finite.iff_fg]
  exact (Module.Finite.equiv_iff e).symm.trans
    (Representation.finite_augmentedIwasawaAlgebra_iff_finite_asModule S.toRepresentation)

end Semiring

/-! ### Compact induction as extension of scalars -/

section CompactInduction

namespace Representation

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G] [ContinuousMul G]
  {U : Subgroup G} [CompactSpace U]
  {W : Type*} [AddCommGroup W] [Module A W] (σ : Representation A U W) [IsSmooth σ]

/-- The `A`-representation of `G` on `A⟨G⟩ ⊗_{A[[U]]} W` given by left multiplication by the
images of elements of `G` in `A⟨G⟩`. -/
private noncomputable def balancedExtensionRep :
    letI := σ.completedGroupAlgebraModule
    letI := BalancedExtension.moduleBase
      (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) W A
    Representation A G
      (BalancedExtension
        (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) W) :=
  letI := σ.completedGroupAlgebraModule
  let f := RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)
  letI := BalancedExtension.moduleBase f W A
  { toFun g := DistribSMul.toLinearMap A (BalancedExtension f W) (of A G g)
    map_one' := LinearMap.ext fun z ↦ by
      simp only [DistribSMul.toLinearMap_apply, map_one, one_smul, one_apply_eq_self]
    map_mul' g h := LinearMap.ext fun z ↦ by
      simp only [DistribSMul.toLinearMap_apply, map_mul, mul_smul, mul_apply_eq_comp] }

/-- The identity-coset embedding intertwines the `A[[U]]`-action on `σ` with the restricted
`A⟨G⟩`-action on `c-Ind_U^G W`. -/
private theorem compactInductionUnit_completedSMul (hU : IsOpen (U : Set G))
    (x : completedGroupAlgebra A U) (w : W) :
    compactInductionUnit hU (σ.completedSMul x w) =
      σ.compactInduction.toRepresentation.asAugmentedIwasawaAlgebraHom
        (ofCompleted U.subtype continuous_subtypeVal x) (compactInductionUnit hU w) := by
  have := IsSmooth.hasOpenNormalInvariants_comp
    (V := σ.compactInduction.toSubmodule) (ρ := σ.compactInduction.toRepresentation)
    (ψ := U.subtype) continuous_subtypeVal
  have h1 := IntertwiningMap.map_completedSMul
    (W := σ.compactInduction.toSubmodule) (compactInductionUnit (τ := σ) hU) x w
  have h2 := asAugmentedIwasawaAlgebraHom_ofCompleted
    (V := σ.compactInduction.toSubmodule) U.subtype continuous_subtypeVal
    σ.compactInduction.toRepresentation x (compactInductionUnit hU w)
  exact h1.trans h2.symm

/-- The `A⟨G⟩`-linear map `A⟨G⟩ ⊗_{A[[U]]} W →ₗ[A⟨G⟩] c-Ind_U^G W` induced by the identity-coset
embedding `compactInductionUnit hU`. -/
private noncomputable def balancedExtensionToCompactInduction (hU : IsOpen (U : Set G)) :
    letI := σ.completedGroupAlgebraModule
    letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
    BalancedExtension
      (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) W →ₗ[
      augmentedIwasawaAlgebra A G] σ.compactInduction.toSubmodule :=
  letI := σ.completedGroupAlgebraModule
  letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  let f := RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)
  let g : W →ₛₗ[f] σ.compactInduction.toSubmodule :=
    { toFun := compactInductionUnit hU
      map_add' := (compactInductionUnit hU).map_add
      map_smul' x w := by
        rw [completedGroupAlgebraModule_smul, augmentedIwasawaAlgebraModule_smul]
        exact compactInductionUnit_completedSMul σ hU x w }
  BalancedExtension.lift (Q := σ.compactInduction.toSubmodule) g

/-- Evaluating `balancedExtensionToCompactInduction` on a pure tensor. -/
private theorem balancedExtensionToCompactInduction_tmul (hU : IsOpen (U : Set G))
    (x : augmentedIwasawaAlgebra A G) (w : W) :
    letI := σ.completedGroupAlgebraModule
    letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
    balancedExtensionToCompactInduction σ hU
        (BalancedExtension.tmul
          (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) x w) =
      σ.compactInduction.toRepresentation.asAugmentedIwasawaAlgebraHom x
        (compactInductionUnit hU w) := by
  let := σ.completedGroupAlgebraModule
  let := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  exact (BalancedExtension.lift_tmul (Q := σ.compactInduction.toSubmodule) _ x w).trans
    (augmentedIwasawaAlgebraModule_smul (ρ := σ.compactInduction.toRepresentation) x
      (compactInductionUnit hU w))

/-- The `U`-intertwining map `w ↦ 1 ⊗ w` from `σ` to the restriction of
`balancedExtensionRep σ` to `U`. -/
private noncomputable def includeRightIntertwining :
    letI := σ.completedGroupAlgebraModule
    letI := BalancedExtension.moduleBase
      (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) W A
    σ.IntertwiningMap ((balancedExtensionRep (A := A) (G := G) σ).comp U.subtype) :=
  letI := σ.completedGroupAlgebraModule
  haveI := σ.isScalarTower_completedGroupAlgebraModule
  let f := RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)
  letI := BalancedExtension.moduleBase f W A
  { toFun := BalancedExtension.includeRight f W
    map_add' := map_add _
    map_smul' a w := by
      rw [RingHom.id_apply, BalancedExtension.includeRight_apply,
        BalancedExtension.includeRight_apply,
        ← algebraMap_smul (completedGroupAlgebra A U) a w, BalancedExtension.one_tmul_smul,
        show f (algebraMap A (completedGroupAlgebra A U) a) =
          algebraMap A (augmentedIwasawaAlgebra A G) a from AlgHom.commutes _ a,
        algebraMap_smul]
    isIntertwining' u := LinearMap.ext fun w ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        BalancedExtension.includeRight_apply, MonoidHom.comp_apply, balancedExtensionRep,
        MonoidHom.coe_mk, OneHom.coe_mk, DistribSMul.toLinearMap_apply]
      rw [← σ.completedSMul_of u w, ← completedGroupAlgebraModule_smul,
        BalancedExtension.one_tmul_smul,
        show f (completedGroupAlgebra.of A U u) = of A G u from
          ofCompleted_of U.subtype continuous_subtypeVal u]
      rfl }

/-- The `G`-intertwining map `c-Ind_U^G W → BalancedExtension f W` obtained by Frobenius
reciprocity from `w ↦ 1 ⊗ w`. -/
private noncomputable def compactInductionToBalancedExtension (hU : IsOpen (U : Set G)) :
    letI := σ.completedGroupAlgebraModule
    letI := BalancedExtension.moduleBase
      (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) W A
    σ.compactInduction.toRepresentation.IntertwiningMap
      (balancedExtensionRep (A := A) (G := G) σ) :=
  letI := σ.completedGroupAlgebraModule
  letI := BalancedExtension.moduleBase
    (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) W A
  (includeRightIntertwining σ).compactInductionLift hU

/-- Evaluating the Frobenius map `c-Ind_U^G W → A⟨G⟩ ⊗_{A[[U]]} W` on the identity-coset vector of
`w` yields `1 ⊗ w`. -/
private theorem compactInductionToBalancedExtension_compactInductionUnit
    (hU : IsOpen (U : Set G)) (w : W) :
    letI := σ.completedGroupAlgebraModule
    letI := BalancedExtension.moduleBase
      (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) W A
    compactInductionToBalancedExtension σ hU (compactInductionUnit hU w) =
      BalancedExtension.tmul
        (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) 1 w := by
  let := σ.completedGroupAlgebraModule
  let := BalancedExtension.moduleBase
    (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) W A
  exact ((includeRightIntertwining σ).compactInductionLift_apply_compactInductionUnit hU w).trans
    (BalancedExtension.includeRight_apply w)

/-- The `A⟨G⟩`-linear map `A⟨G⟩ ⊗_{A[[U]]} W → c-Ind_U^G W` viewed as a `G`-intertwining map. -/
private noncomputable def balancedExtensionToCompactInductionIntertwining
    (hU : IsOpen (U : Set G)) :
    letI := σ.completedGroupAlgebraModule
    letI := BalancedExtension.moduleBase
      (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) W A
    (balancedExtensionRep (A := A) (G := G) σ).IntertwiningMap
      σ.compactInduction.toRepresentation :=
  letI := σ.completedGroupAlgebraModule
  letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  haveI := σ.compactInduction.toRepresentation.isScalarTower_augmentedIwasawaAlgebraModule
  let f := RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)
  letI := BalancedExtension.moduleBase f W A
  let Φ := balancedExtensionToCompactInduction σ hU
  { toFun := Φ
    map_add' := Φ.map_add
    map_smul' a z := by
      simpa only [RingHom.id_apply, algebraMap_smul] using
        Φ.map_smul (algebraMap A (augmentedIwasawaAlgebra A G) a) z
    isIntertwining' g := LinearMap.ext fun z ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, balancedExtensionRep,
        MonoidHom.coe_mk, OneHom.coe_mk, DistribSMul.toLinearMap_apply,
        augmentedIwasawaAlgebraModule_smul, asAugmentedIwasawaAlgebraHom_of] using
        Φ.map_smul (of A G g) z }

/-- `compactInductionToBalancedExtension` is a right inverse to
`balancedExtensionToCompactInduction`. -/
private theorem balancedExtensionToCompactInduction_rightInverse (hU : IsOpen (U : Set G)) :
    letI := σ.completedGroupAlgebraModule
    letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
    Function.RightInverse (compactInductionToBalancedExtension σ hU)
      (balancedExtensionToCompactInduction σ hU) := by
  let := σ.completedGroupAlgebraModule
  let := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  let f := RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)
  let := BalancedExtension.moduleBase f W A
  let Φ' := balancedExtensionToCompactInductionIntertwining σ hU
  let Ψ := compactInductionToBalancedExtension σ hU
  have hΦ'_apply (z) : Φ' z = balancedExtensionToCompactInduction σ hU z := by
    simp only [Φ', balancedExtensionToCompactInductionIntertwining,
      IntertwiningMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  have hcomp : Φ'.comp Ψ = IntertwiningMap.id σ.compactInduction.toRepresentation :=
    IntertwiningMap.compactInduction_ext hU fun w hw ↦ by
      rw [← compactInductionUnit_apply hU w hw, IntertwiningMap.comp_apply,
        compactInductionToBalancedExtension_compactInductionUnit σ hU w,
        IntertwiningMap.id_apply, hΦ'_apply,
        balancedExtensionToCompactInduction_tmul σ hU 1 w, map_one, one_apply_eq_self]
  exact fun v ↦ (hΦ'_apply (Ψ v)).symm.trans (DFunLike.congr_fun hcomp v)

/-- `compactInductionToBalancedExtension` is a left inverse to
`balancedExtensionToCompactInduction`. -/
private theorem compactInductionToBalancedExtension_leftInverse (hU : IsOpen (U : Set G)) :
    letI := σ.completedGroupAlgebraModule
    letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
    Function.LeftInverse (compactInductionToBalancedExtension σ hU)
      (balancedExtensionToCompactInduction σ hU) := by
  let := σ.completedGroupAlgebraModule
  let := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  let f := RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)
  let := BalancedExtension.moduleBase f W A
  let Ψ := compactInductionToBalancedExtension σ hU
  obtain ⟨S, hS, -⟩ := U.subtype.range.exists_isComplement_left 1
  intro z
  induction z using BalancedExtension.induction_on with
  | tmul x w =>
    obtain ⟨F, a, rfl⟩ := exists_eq_sum hU.isOpenEmbedding_subtypeVal hS x
    rw [balancedExtensionToCompactInduction_tmul σ hU _ w, map_sum, LinearMap.sum_apply,
      map_sum, BalancedExtension.tmul_eq_smul_one_tmul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, mul_apply_eq_comp, mul_smul]
    have hact :
        σ.compactInduction.toRepresentation.asAugmentedIwasawaAlgebraHom (f (a s))
          (compactInductionUnit hU w) =
        compactInductionUnit hU (σ.completedSMul (a s) w) :=
      (compactInductionUnit_completedSMul σ hU (a s) w).symm
    rw [show σ.compactInduction.toRepresentation.asAugmentedIwasawaAlgebraHom
          (ofCompleted U.subtype continuous_subtypeVal (a s)) (compactInductionUnit hU w) =
        compactInductionUnit hU (σ.completedSMul (a s) w) from hact,
      asAugmentedIwasawaAlgebraHom_of, Ψ.isIntertwining,
      compactInductionToBalancedExtension_compactInductionUnit σ hU]
    have hcomp := BalancedExtension.one_tmul_smul (f := f) (a s) w
    rw [completedGroupAlgebraModule_smul] at hcomp
    rw [hcomp]
    rfl
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

/-- **Compact induction from a compact open subgroup is extension of scalars to `A⟨G⟩`.** For a
compact open subgroup `U` of `G` and a smooth representation `σ` of `U` on `W`, there is an
`A⟨G⟩`-linear isomorphism `c-Ind_U^G W ≃ₗ[A⟨G⟩] A⟨G⟩ ⊗_{A[[U]]} W` sending the identity-coset
vector of `w` to `1 ⊗ w`. -/
noncomputable def compactInductionEquivBalancedExtension (hU : IsOpen (U : Set G)) :
    letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
    letI := σ.completedGroupAlgebraModule
    σ.compactInduction.toSubmodule ≃ₗ[augmentedIwasawaAlgebra A G]
      BalancedExtension
        (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) W :=
  letI := σ.completedGroupAlgebraModule
  letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  (LinearEquiv.ofBijective (balancedExtensionToCompactInduction σ hU)
    ⟨(compactInductionToBalancedExtension_leftInverse σ hU).injective,
     (balancedExtensionToCompactInduction_rightInverse σ hU).surjective⟩).symm

@[simp]
theorem compactInductionEquivBalancedExtension_symm_tmul (hU : IsOpen (U : Set G))
    (x : augmentedIwasawaAlgebra A G) (w : W) :
    letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
    letI := σ.completedGroupAlgebraModule
    (compactInductionEquivBalancedExtension σ hU).symm
        (BalancedExtension.tmul
          (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) x w) =
      σ.compactInduction.toRepresentation.asAugmentedIwasawaAlgebraHom x
        (compactInductionUnit hU w) := by
  let := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  let := σ.completedGroupAlgebraModule
  exact balancedExtensionToCompactInduction_tmul σ hU x w

@[simp]
theorem compactInductionEquivBalancedExtension_compactInductionUnit (hU : IsOpen (U : Set G))
    (w : W) :
    letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
    letI := σ.completedGroupAlgebraModule
    compactInductionEquivBalancedExtension σ hU (compactInductionUnit hU w) =
      BalancedExtension.tmul
        (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) 1 w := by
  let := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  let := σ.completedGroupAlgebraModule
  apply (compactInductionEquivBalancedExtension σ hU).symm.injective
  rw [LinearEquiv.symm_apply_apply, compactInductionEquivBalancedExtension_symm_tmul, map_one,
    one_apply_eq_self]

/-- If `W` is finitely presented over `A[[U]]`, then `c-Ind_U^G W` is finitely presented over
`A⟨G⟩`. -/
theorem finitePresentation_compactInduction_augmentedIwasawaAlgebra (hU : IsOpen (U : Set G))
    (hW : letI := σ.completedGroupAlgebraModule
          Module.FinitePresentation (completedGroupAlgebra A U) W) :
    letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
    Module.FinitePresentation (augmentedIwasawaAlgebra A G) σ.compactInduction.toSubmodule := by
  let := σ.completedGroupAlgebraModule
  let := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  exact Module.FinitePresentation.of_equiv (N := σ.compactInduction.toSubmodule)
    (compactInductionEquivBalancedExtension σ hU).symm

/-- If `U` is contained in a compact subgroup `U₀` whose completed group algebra `A[[U₀]]` is
left Noetherian, then the compact induction of any finitely generated smooth representation `σ` of
`U` is finitely presented over `A⟨G⟩`. -/
theorem finitePresentation_compactInduction_of_le (hU : IsOpen (U : Set G)) {U₀ : Subgroup G}
    [CompactSpace U₀] (hUU₀ : U ≤ U₀) [IsNoetherianRing (completedGroupAlgebra A U₀)]
    [Module.Finite A W] :
    letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
    Module.FinitePresentation (augmentedIwasawaAlgebra A G) σ.compactInduction.toSubmodule := by
  let := σ.completedGroupAlgebraModule
  let := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  have := σ.isScalarTower_completedGroupAlgebraModule
  have : Module.Finite (completedGroupAlgebra A U) W :=
    Module.Finite.of_restrictScalars_finite A (completedGroupAlgebra A U) W
  let j := RingHomClass.toRingHom
    (completedGroupAlgebra.map A (Subgroup.inclusion hUU₀) (continuous_inclusion hUU₀))
  let i := RingHomClass.toRingHom (ofCompleted (A := A) U₀.subtype continuous_subtypeVal)
  have hfac : i.comp j =
      RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal) :=
    RingHom.ext fun x ↦ ofCompleted_map U₀.subtype continuous_subtypeVal
      (Subgroup.inclusion hUU₀) (continuous_inclusion hUU₀) x
  have : Module.FinitePresentation (completedGroupAlgebra A U₀) (BalancedExtension j W) :=
    Module.finitePresentation_of_finite _ _
  have : Module.FinitePresentation (augmentedIwasawaAlgebra A G)
      (BalancedExtension
        (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) W) :=
    Module.FinitePresentation.of_equiv (R := augmentedIwasawaAlgebra A G)
      ((BalancedExtension.cancelBaseChange j i).trans (BalancedExtension.congrRingHom hfac))
  exact Module.FinitePresentation.of_equiv (N := σ.compactInduction.toSubmodule)
    (compactInductionEquivBalancedExtension σ hU).symm

end Representation

end CompactInduction

/-! ### Characterization of smooth finite presentation over `A⟨G⟩` -/

section Characterization

variable {A : Type u} {G : Type v} {V : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [ContinuousMul G] [AddCommGroup V] [Module A V] {ρ : Representation A G V}

namespace Representation

/-- **A finitely presented smooth representation is finitely presented over `A⟨G⟩`**, provided `G`
contains a compact open subgroup whose completed group algebra is left Noetherian. -/
theorem IsFinitelyPresented.finitePresentation_augmentedIwasawaAlgebra
    (hρ : IsFinitelyPresented ρ) {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    [IsNoetherianRing (completedGroupAlgebra A U₀)] :
    haveI := hρ.isSmooth
    letI := ρ.augmentedIwasawaAlgebraModule
    Module.FinitePresentation (augmentedIwasawaAlgebra A G) V := by
  have := hρ.isSmooth
  let := ρ.augmentedIwasawaAlgebraModule
  obtain ⟨U, hU, hle⟩ := hρ.exists_forall_le_surjective
  let U' : OpenSubgroup G := U ⊓ U₀
  have hU'c : IsCompact (U' : Set G) := hU.inter_right U₀.isClosed
  have : CompactSpace U' := isCompact_iff_compactSpace.1 hU'c
  have : CompactSpace U₀ := isCompact_iff_compactSpace.1 hU₀
  obtain ⟨W, hW, p, hp, hpk⟩ := hle U' inf_le_left
  have : IsNoetherian A W.obj.V := (isFiniteLength_iff_isNoetherian_isArtinian.1 hW).1
  let := W.obj.ρ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  have := finitePresentation_compactInduction_of_le W.obj.ρ U'.isOpen
    (inf_le_right : (U' : Subgroup G) ≤ U₀)
  refine Module.finitePresentation_of_surjective
    (M := W.obj.ρ.compactInduction.toSubmodule) (N := V)
    p.toAugmentedIwasawaAlgebraLinearMap hp ?_
  rw [p.ker_toAugmentedIwasawaAlgebraLinearMap]
  exact (Subrepresentation.fg_orderIsoAugmentedIwasawaAlgebraSubmodule_iff p.ker).2 hpk

/-- **A smooth representation finitely presented over `A⟨G⟩` is finitely presented in the smooth
sense**, provided `G` has a compact open subgroup and the finitely generated `A`-submodules of `ρ`
have finite length. -/
theorem isFinitelyPresented_of_finitePresentation_augmentedIwasawaAlgebra [IsSmooth ρ]
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (hfl : ∀ S : Submodule A V, S.FG → IsFiniteLength A S)
    (hfp : letI := ρ.augmentedIwasawaAlgebraModule
           Module.FinitePresentation (augmentedIwasawaAlgebra A G) V) :
    IsFinitelyPresented ρ := by
  let := ρ.augmentedIwasawaAlgebraModule
  have : Module.Finite A[G] ρ.asModule :=
    (finite_augmentedIwasawaAlgebra_iff_finite_asModule ρ).1 inferInstance
  obtain ⟨U, W, hU, hW, p, hp⟩ :=
    exists_smoothRep_compactInduction_surjective_of_isFiniteLength (ρ := ρ) hG hfl
  have : IsNoetherian A W.obj.V := (isFiniteLength_iff_isNoetherian_isArtinian.1 hW).1
  have := finite_asModule_compactInduction U.isOpen W.obj.ρ
  let := W.obj.ρ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  have : Module.Finite (augmentedIwasawaAlgebra A G) W.obj.ρ.compactInduction.toSubmodule :=
    (finite_augmentedIwasawaAlgebra_iff_finite_asModule _).2 inferInstance
  have hker := Module.FinitePresentation.fg_ker
    (M := W.obj.ρ.compactInduction.toSubmodule) (N := V)
    p.toAugmentedIwasawaAlgebraLinearMap hp
  rw [p.ker_toAugmentedIwasawaAlgebraLinearMap,
    Subrepresentation.fg_orderIsoAugmentedIwasawaAlgebraSubmodule_iff] at hker
  exact isFinitelyPresented_iff_exists_surjective_finite_asModule_ker.2 ⟨U, W, hU, hW, p, hp, hker⟩

/-- **Smooth finite presentation is finite presentation over `A⟨G⟩`.** Let `G` have a compact open
subgroup `U₀` whose completed group algebra `A[[U₀]]` is left Noetherian, and let `ρ` be a smooth
representation whose finitely generated `A`-submodules have finite length. Then `ρ` is finitely
presented in the smooth sense if and only if its underlying module is finitely presented over
`A⟨G⟩`. -/
theorem isFinitelyPresented_iff_finitePresentation_augmentedIwasawaAlgebra [IsSmooth ρ]
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    [IsNoetherianRing (completedGroupAlgebra A U₀)]
    (hfl : ∀ S : Submodule A V, S.FG → IsFiniteLength A S) :
    letI := ρ.augmentedIwasawaAlgebraModule
    IsFinitelyPresented ρ ↔ Module.FinitePresentation (augmentedIwasawaAlgebra A G) V :=
  ⟨fun h ↦ h.finitePresentation_augmentedIwasawaAlgebra hU₀,
    isFinitelyPresented_of_finitePresentation_augmentedIwasawaAlgebra ⟨U₀, hU₀⟩ hfl⟩

/-- **Smooth finite presentation is finite presentation over `A⟨G⟩` for torsion representations.**
Over a commutative ring `A` of Krull dimension at most one, if `G` has a compact open subgroup `U₀`
whose completed group algebra `A[[U₀]]` is left Noetherian (which also makes `A` Noetherian via the
augmentation), then a smooth torsion representation is finitely presented in the smooth sense if and
only if its underlying module is finitely presented over `A⟨G⟩`. -/
theorem isFinitelyPresented_iff_finitePresentation_augmentedIwasawaAlgebra_of_isTorsion
    [Ring.KrullDimLE 1 A] [IsSmooth ρ] {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    [IsNoetherianRing (completedGroupAlgebra A U₀)] (ht : Module.IsTorsion A V) :
    letI := ρ.augmentedIwasawaAlgebraModule
    IsFinitelyPresented ρ ↔ Module.FinitePresentation (augmentedIwasawaAlgebra A G) V := by
  have : IsNoetherianRing A :=
    isNoetherianRing_of_surjective (completedGroupAlgebra A U₀) A
      (completedGroupAlgebra.augmentation A U₀)
      (fun r ↦ ⟨algebraMap A (completedGroupAlgebra A U₀) r,
        completedGroupAlgebra.augmentation_algebraMap (R := A) (Γ := U₀) r⟩)
  refine isFinitelyPresented_iff_finitePresentation_augmentedIwasawaAlgebra hU₀ fun S hS ↦ ?_
  have : Module.Finite A S := Module.Finite.iff_fg.2 hS
  have htS : Module.IsTorsion A S := fun x ↦ by
    obtain ⟨a, ha⟩ := ht (x := (x : V))
    exact ⟨a, Subtype.ext ha⟩
  exact htS.isFiniteLength

end Representation

end Characterization
