/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius

/-!
# Compact induction as extension of scalars over the augmented Iwasawa algebra

Let `G` be a topological group and `A` a commutative ring, let `U` be a compact open subgroup of
`G`, and let `σ` be a smooth representation of `U` on an `A`-module `W`. This file identifies the
compact induction `c-Ind_U^G W`, equipped with its canonical module structure over the augmented
Iwasawa algebra `A⟨G⟩` of `G` over `A`, with the extension of scalars `A⟨G⟩ ⊗_{A[[U]]} W` along the
natural homomorphism `A[[U]] → A⟨G⟩`.

The map `A⟨G⟩ ⊗_{A[[U]]} W → c-Ind_U^G W` is induced by the identity-coset embedding
`Representation.compactInductionUnit`. Its inverse is obtained from Frobenius reciprocity
(`Representation.IntertwiningMap.compactInductionLift`) applied to `w ↦ 1 ⊗ w`.

## Main definitions

* `Representation.compactInductionEquivBalancedExtension`: the `A⟨G⟩`-linear isomorphism
  `c-Ind_U^G W ≃ₗ[A⟨G⟩] A⟨G⟩ ⊗_{A[[U]]} W` for a compact open subgroup `U`.

## Main results

* `Representation.compactInductionEquivBalancedExtension_symm_tmul`: the inverse sends a pure
  tensor `x ⊗ w` to the action of `x` on the identity-coset vector of `w`.
* `Representation.compactInductionEquivBalancedExtension_compactInductionUnit`: the isomorphism
  sends the identity-coset vector of `w` to `1 ⊗ w`.
* `Representation.compactInductionEquivBalancedExtension_asAugmentedIwasawaAlgebraHom_compactInductionUnit`:
  the isomorphism sends the action of `x ∈ A⟨G⟩` on the identity-coset vector of `w` to `x ⊗ w`.
* `Representation.compactInductionEquivBalancedExtension_compactInductionMap`: naturality of the
  isomorphism in `σ`, carrying `compactInductionMap φ` to `BalancedExtension.map`.

## References

* J. Shotton, *The category of finitely presented smooth mod `p` representations of `GL₂(F)`*,
  Documenta Mathematica 25 (2020), 143–157, Lemma 3.6.
* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale `p`-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.2, p. 10.
-/

public section

open TauCeti TauCeti.augmentedIwasawaAlgebra

universe u v

namespace Representation

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G] [ContinuousMul G]
  {U : Subgroup G} [CompactSpace U]
  {W : Type*} [AddCommGroup W] [Module A W]

section

variable (σ : Representation A U W) [IsSmooth σ]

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
  (DistribMulAction.toModuleEnd A (BalancedExtension f W)).comp (of A G)

/-- `balancedExtensionRep` acts on `z` by left multiplication by `of A G g`. -/
private theorem balancedExtensionRep_apply (g : G)
    (z : letI := σ.completedGroupAlgebraModule
         BalancedExtension
           (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) W) :
    letI := σ.completedGroupAlgebraModule
    letI := BalancedExtension.moduleBase
      (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) W A
    balancedExtensionRep (A := A) (G := G) σ g z = of A G g • z :=
  (rfl)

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
        BalancedExtension.includeRight_apply, BalancedExtension.smul_tmul',
        BalancedExtension.tmul_smul' (φ := ofCompleted U.subtype continuous_subtypeVal)]
    isIntertwining' u := LinearMap.ext fun w ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        BalancedExtension.includeRight_apply, MonoidHom.comp_apply, balancedExtensionRep_apply]
      rw [← σ.completedSMul_of u w, ← completedGroupAlgebraModule_smul,
        BalancedExtension.one_tmul_smul, RingHom.coe_coe,
        ofCompleted_of U.subtype continuous_subtypeVal u, Subgroup.subtype_apply] }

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
  { toLinearMap := Φ.restrictScalars A
    isIntertwining' g := LinearMap.ext fun z ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, balancedExtensionRep_apply,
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
  have hΦ'_apply (z) : Φ' z = balancedExtensionToCompactInduction σ hU z := (rfl)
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
    rw [map_mul, mul_apply_eq_comp, ← compactInductionUnit_completedSMul σ hU (a s) w,
      asAugmentedIwasawaAlgebraHom_of, Ψ.isIntertwining,
      compactInductionToBalancedExtension_compactInductionUnit σ hU, balancedExtensionRep_apply,
      ← completedGroupAlgebraModule_smul, BalancedExtension.one_tmul_smul, RingHom.coe_coe,
      mul_smul]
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

/-- The inverse of `compactInductionEquivBalancedExtension` sends `x ⊗ w` to the action of
`x ∈ A⟨G⟩` on the identity-coset vector of `w`. -/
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

/-- `compactInductionEquivBalancedExtension` sends the identity-coset vector of `w` to `1 ⊗ w`. -/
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

/-- `compactInductionEquivBalancedExtension` sends the action of `x ∈ A⟨G⟩` on the
identity-coset vector of `w` to the pure tensor `x ⊗ w`. -/
@[simp]
theorem compactInductionEquivBalancedExtension_asAugmentedIwasawaAlgebraHom_compactInductionUnit
    (hU : IsOpen (U : Set G)) (x : augmentedIwasawaAlgebra A G) (w : W) :
    letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
    letI := σ.completedGroupAlgebraModule
    compactInductionEquivBalancedExtension σ hU
        (σ.compactInduction.toRepresentation.asAugmentedIwasawaAlgebraHom x
          (compactInductionUnit hU w)) =
      BalancedExtension.tmul
        (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal)) x w := by
  let := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  let := σ.completedGroupAlgebraModule
  rw [← compactInductionEquivBalancedExtension_symm_tmul, LinearEquiv.apply_symm_apply]

end

/-- `compactInductionEquivBalancedExtension` is natural in the representation: compact induction
of an intertwining map `φ : σ → τ` corresponds to extension of scalars of `φ` viewed as an
`A[[U]]`-linear map. -/
theorem compactInductionEquivBalancedExtension_compactInductionMap
    {W' : Type*} [AddCommGroup W'] [Module A W']
    {σ : Representation A U W} {τ : Representation A U W'} [IsSmooth σ] [IsSmooth τ]
    (hU : IsOpen (U : Set G)) (φ : σ.IntertwiningMap τ) (x : σ.compactInduction.toSubmodule) :
    letI := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
    letI := τ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
    letI := σ.completedGroupAlgebraModule
    letI := τ.completedGroupAlgebraModule
    compactInductionEquivBalancedExtension τ hU (compactInductionMap φ x) =
      BalancedExtension.map
        (RingHomClass.toRingHom (ofCompleted (A := A) U.subtype continuous_subtypeVal))
        ({ toFun := φ
           map_add' := φ.map_add
           map_smul' := fun r w ↦ by
             simpa only [completedGroupAlgebraModule_smul, RingHom.id_apply] using
               φ.map_completedSMul r w } : W →ₗ[completedGroupAlgebra A U] W')
        (compactInductionEquivBalancedExtension σ hU x) := by
  let := σ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  let := τ.compactInduction.toRepresentation.augmentedIwasawaAlgebraModule
  let := σ.completedGroupAlgebraModule
  let := τ.completedGroupAlgebraModule
  obtain ⟨z, rfl⟩ := (compactInductionEquivBalancedExtension σ hU).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction z using BalancedExtension.induction_on with
  | tmul a w =>
    rw [compactInductionEquivBalancedExtension_symm_tmul,
      (compactInductionMap φ).map_asAugmentedIwasawaAlgebraHom,
      compactInductionMap_compactInductionUnit,
      compactInductionEquivBalancedExtension_asAugmentedIwasawaAlgebraHom_compactInductionUnit,
      BalancedExtension.map_tmul]
    rfl
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]

end Representation
