/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import TauCeti.RepresentationTheory.Smooth.Induction
public import Mathlib.Topology.LocallyConstant.Algebra
import TauCeti.RepresentationTheory.Smooth.CompactInduction
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Smooth induction from a complement of a compact open subgroup

Let `H` and `P` be subgroups of a topological group `G` which are complements of each other, so
that every element of `G` is uniquely a product `h * x` with `h ∈ H` and `x ∈ P`, and suppose that
`P` is compact and open. Then a function in the smooth induction `Ind_H^G σ` is determined by its
restriction to `P`, which can be any locally constant function: restriction to `P` is an isomorphism
`Ind_H^G σ ≃ LocallyConstant P V`, where `V` is the space of `σ`.

The action of `G` on `Ind_H^G σ` by right translation becomes the following action on `φ : P → V`.
An element `y` of `P` acts by right translation, `(y • φ) x = φ (x * y)`. If `P` is normal then an
element `h` of `H` acts by conjugation on `P` and by `σ` on `V`,
`(h • φ) x = σ h (φ (h⁻¹ * x * h))`.

Here `Ind_H^G σ` is the smooth part of `σ.coind H.subtype`, the object of
`TauCeti.SmoothRep.indFunctor`.

## Main definitions

* `Representation.smoothVectorsCoindEquivLocallyConstant σ hP hHP`: the isomorphism
  `Ind_H^G σ ≃ LocallyConstant P V`, restriction to `P`.

## Main results

* `Representation.smoothVectorsCoindEquivLocallyConstant_symm_apply_mul`: the inverse isomorphism
  sends `φ` to the function `h * x ↦ σ h (φ x)`.
* `Representation.smoothVectorsCoindEquivLocallyConstant_toRepresentation_coe_right_apply` and
  `Representation.smoothVectorsCoindEquivLocallyConstant_toRepresentation_coe_left_apply`: the
  actions of `P` and of `H` on locally constant functions on `P`.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.4.
-/

public section

open TauCeti

namespace Representation

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommMonoid V] [Module A V] {H P : Subgroup G} (σ : Representation A H V)

/-- **Smooth induction from a complement.** If `P` is a compact open subgroup of `G` and `H` is a
complement of `P`, then restriction to `P` identifies the smooth induction `Ind_H^G σ` with the
locally constant functions from `P` to the space of `σ`. -/
noncomputable def smoothVectorsCoindEquivLocallyConstant [ContinuousMul P] [CompactSpace P]
    (hP : IsOpen (P : Set G)) (hHP : H.IsComplement' P) :
    (σ.coind H.subtype).smoothVectors.toSubmodule ≃ₗ[A] LocallyConstant P V where
  toFun f := ⟨fun x ↦ f.val.val x,
    (isLocallyConstant_coindV_of_mem_smoothVectors f.property).comp_continuous
      continuous_subtypeVal⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := ⟨⟨fun g ↦ σ (hHP.equiv g).1 (φ (hHP.equiv g).2), fun h g ↦ by
      simp [hHP.equiv_mul_left]⟩, by
    refine mem_smoothVectors_iff.2 (Subgroup.isOpen_mono (H₁ :=
      (rightTranslationStabilizer φ).map P.subtype) ?_ ?_)
    · rintro _ ⟨y, hy, rfl⟩
      rw [stabilizer_coind_eq]
      refine mem_rightTranslationStabilizer.2 fun g ↦ ?_
      exact (congrArg (fun z ↦ σ z.1 (φ z.2)) (hHP.equiv_mul_right g y)).trans
        (congrArg _ (mem_rightTranslationStabilizer.1 hy _))
    · exact hP.isOpenMap_subtypeVal _ (isOpen_rightTranslationStabilizer φ.isLocallyConstant)⟩
  left_inv f := Subtype.ext <| Subtype.ext <| funext fun g ↦
    (f.val.property (hHP.equiv g).1 (hHP.equiv g).2).symm.trans
      (congrArg f.val.val (hHP.equiv_fst_mul_equiv_snd g))
  right_inv φ := LocallyConstant.ext fun x ↦ by
    have h1 : (hHP.equiv x).1 = 1 :=
      hHP.equiv_fst_eq_one_of_mem_of_one_mem H.one_mem x.property
    have h2 : (hHP.equiv x).2 = x := hHP.equiv_snd_eq_self_of_mem_of_one_mem H.one_mem x.property
    simp [h1, h2]

variable [ContinuousMul P] [CompactSpace P] (hP : IsOpen (P : Set G)) (hHP : H.IsComplement' P)

/-- The isomorphism `smoothVectorsCoindEquivLocallyConstant` is restriction to `P`. -/
@[simp]
theorem smoothVectorsCoindEquivLocallyConstant_apply
    (f : (σ.coind H.subtype).smoothVectors.toSubmodule) (x : P) :
    σ.smoothVectorsCoindEquivLocallyConstant hP hHP f x = f.val.val x :=
  (rfl)

/-- The inverse of `smoothVectorsCoindEquivLocallyConstant` sends a locally constant function `φ`
on `P` to the function on `G` with value `σ h (φ x)` at `h * x`. -/
@[simp]
theorem smoothVectorsCoindEquivLocallyConstant_symm_apply_mul (φ : LocallyConstant P V) (h : H)
    (x : P) :
    ((σ.smoothVectorsCoindEquivLocallyConstant hP hHP).symm φ).val.val (h * x) = σ h (φ x) := by
  refine (((σ.smoothVectorsCoindEquivLocallyConstant hP hHP).symm φ).val.property h x).trans ?_
  rw [← σ.smoothVectorsCoindEquivLocallyConstant_apply hP hHP, LinearEquiv.apply_symm_apply]

/-- In the model of `Ind_H^G σ` by locally constant functions on `P`, the group `P` acts by right
translation. -/
theorem smoothVectorsCoindEquivLocallyConstant_toRepresentation_coe_right_apply
    (f : (σ.coind H.subtype).smoothVectors.toSubmodule) (y x : P) :
    σ.smoothVectorsCoindEquivLocallyConstant hP hHP
        ((σ.coind H.subtype).smoothVectors.toRepresentation y f) x =
      σ.smoothVectorsCoindEquivLocallyConstant hP hHP f (x * y) := by
  simp only [smoothVectorsCoindEquivLocallyConstant_apply,
    Subrepresentation.coe_toRepresentation_apply, coe_coind_apply, Subgroup.coe_mul]

/-- In the model of `Ind_H^G σ` by locally constant functions on `P`, for `P` normal, an element `h`
of `H` acts through its conjugation action on `P` and through `σ` on the values. -/
theorem smoothVectorsCoindEquivLocallyConstant_toRepresentation_coe_left_apply [hn : P.Normal]
    (f : (σ.coind H.subtype).smoothVectors.toSubmodule) (h : H) (x : P) :
    σ.smoothVectorsCoindEquivLocallyConstant hP hHP
        ((σ.coind H.subtype).smoothVectors.toRepresentation h f) x =
      σ h (σ.smoothVectorsCoindEquivLocallyConstant hP hHP f
        ⟨(h : G)⁻¹ * x * h, hn.conj_mem' x x.property h⟩) := by
  rw [smoothVectorsCoindEquivLocallyConstant_apply, smoothVectorsCoindEquivLocallyConstant_apply,
    Subrepresentation.coe_toRepresentation_apply, coe_coind_apply]
  refine Eq.trans (congrArg f.val.val ?_) (f.val.property h ((h : G)⁻¹ * x * h))
  simp [mul_assoc]

end Representation
