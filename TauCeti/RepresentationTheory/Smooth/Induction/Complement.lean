/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.LocallyConstant
public import Mathlib.Topology.LocallyConstant.Algebra
import TauCeti.RepresentationTheory.Coinduced.Supplement
import TauCeti.RepresentationTheory.Smooth.CompactInduction
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Smooth induction from a complement of a compact open subgroup

Let `H` and `P` be subgroups of a topological group `G` which are complements of each other, so
that every element of `G` is uniquely a product `h * x` with `h ∈ H` and `x ∈ P`, and suppose that
`P` is compact and open. Then a function in the smooth induction `Ind_H^G σ` is determined by its
restriction to `P`, which can be any locally constant function: restriction to `P` is an isomorphism
`Ind_H^G σ ≃ LocallyConstant P V`, where `V` is the space of `σ`. This is the case `H ∩ P = 1` of
the restriction of coinduction to a supplement, `Representation.coindResEquivOfMulEqUniv`.

The action of `G` on `Ind_H^G σ` by right translation becomes the following action on `φ : P → V`.
An element `y` of `P` acts by right translation, `(y • φ) x = φ (x * y)`. If `P` is normal then an
element `h` of `H` acts by conjugation on `P` and by `σ` on `V`,
`(h • φ) x = σ h (φ (h⁻¹ * x * h))`.

Here `Ind_H^G σ` is the smooth part of `σ.coind H.subtype`, the object of
`TauCeti.SmoothRep.indFunctor`.

If `G` is compact, then `H = 1` and `P = G` are complements. Composing with inversion on `G`, the
smooth induction of the trivial representation of the trivial subgroup on a module `W` becomes the
representation of `G` on the locally constant functions `G → W` by translation,
`(g • φ) x = φ (g⁻¹ * x)`.

## Main definitions

* `Representation.smoothVectorsCoindEquivLocallyConstant σ hP hHP`: the isomorphism
  `Ind_H^G σ ≃ LocallyConstant P V`, restriction to `P`.
* `TauCeti.SmoothRep.indFunctorBotIsoLocallyConstantRep W`: for compact `G`, the isomorphism from
  the smooth induction of the trivial representation of the trivial subgroup on `W` to the
  translation representation on `LocallyConstant G W`.

## Main results

* `Representation.smoothVectorsCoindEquivLocallyConstant_symm_apply_mul`: the inverse isomorphism
  sends `φ` to the function `h * x ↦ σ h (φ x)`.
* `Representation.smoothVectorsCoindEquivLocallyConstant_toRepresentation_coe_left_apply`: the
  action of `H` on locally constant functions on `P`.
* `TauCeti.SmoothRep.indFunctorBotIsoLocallyConstantRep_hom_apply` and
  `TauCeti.SmoothRep.indFunctorBotIsoLocallyConstantRep_inv_apply_val_val`: the isomorphism and its
  inverse are both given by `f ↦ (x ↦ f x⁻¹)`.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.4.
-/

public section

open CategoryTheory TauCeti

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
  invFun φ := ⟨(coindResEquivOfMulEqUniv σ (σ.comp (Subgroup.inclusion inf_le_left)) (fun _ ↦ rfl)
      hHP.mul_eq).symm ⟨φ, fun g x ↦ by
        -- The covariance is under `H ∩ P`, which is trivial.
        obtain rfl : g = 1 := Subtype.ext (Subgroup.mem_bot.1 (hHP.disjoint.le_bot g.property))
        simp⟩,
    (coindResEquivOfMulEqUniv_symm_mem_smoothVectors_iff hP _ hHP.mul_eq).2 <|
      mem_smoothVectors_iff.2 <| by
        rw [stabilizer_coind_eq]
        exact isOpen_rightTranslationStabilizer φ.isLocallyConstant⟩
  left_inv f := Subtype.ext <| coindRes_injective
    (τ := σ.comp (Subgroup.inclusion inf_le_left)) (fun _ ↦ rfl) hHP.mul_eq <|
      Subtype.ext <| funext fun x ↦ by
        simp only [coindRes_apply, coindResEquivOfMulEqUniv_symm_apply, LocallyConstant.coe_mk]
  right_inv φ := LocallyConstant.ext fun x ↦ coindResEquivOfMulEqUniv_symm_apply _ hHP.mul_eq _ x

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
  -- By definition, the inverse is the extension from `P` to `G` of `coindResEquivOfMulEqUniv`.
  exact coindResEquivOfMulEqUniv_symm_apply_mul (σ := σ)
    (τ := σ.comp (Subgroup.inclusion inf_le_left)) (fun _ ↦ rfl) hHP.mul_eq _ h x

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

namespace TauCeti.SmoothRep

universe u v w

variable {A : Type u} [Ring A] {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] (W : Type (max v w)) [AddCommGroup W] [Module A W]

/-- The linear equivalence underlying `indFunctorBotIsoLocallyConstantRep`: restriction to the
complement `⊤` of the trivial subgroup, followed by inversion on `K`. -/
private noncomputable def indBotEquivLocallyConstant :
    ((Representation.trivial A (⊥ : Subgroup K) W).coind
      (⊥ : Subgroup K).subtype).smoothVectors.toSubmodule ≃ₗ[A] LocallyConstant K W :=
  let t : (⊤ : Subgroup K) ≃ₜ K := Subgroup.topContinuousMulEquiv.toHomeomorph
  have : CompactSpace (⊤ : Subgroup K) := t.symm.compactSpace
  ((Representation.trivial A (⊥ : Subgroup K) W).smoothVectorsCoindEquivLocallyConstant (by simp)
    Subgroup.isComplement'_bot_top).trans
      (LocallyConstant.congrLeftₗ A (t.trans (Homeomorph.inv K)))

private theorem indBotEquivLocallyConstant_apply
    (f : ((Representation.trivial A (⊥ : Subgroup K) W).coind
      (⊥ : Subgroup K).subtype).smoothVectors.toSubmodule) (x : K) :
    indBotEquivLocallyConstant W f x = f.val.val x⁻¹ := by
  simp [indBotEquivLocallyConstant]

/-- **Smooth induction from the trivial subgroup.** For a compact group `K`, the representation
smoothly induced from the trivial representation of the trivial subgroup on `W` is the
representation of `K` on the locally constant functions `K → W` by translation. The isomorphism
sends `f` to `x ↦ f x⁻¹`, since `K` acts on the induced representation by right translation. -/
noncomputable def indFunctorBotIsoLocallyConstantRep :
    (indFunctor.{u, v, w} A (⊥ : Subgroup K)).obj (of (Representation.trivial A _ W)) ≅
      of (locallyConstantRep A K K W) :=
  -- By the definition of `indFunctor`, the module underlying the induced representation is the
  -- module of smooth vectors of the coinduced one, the source of `indBotEquivLocallyConstant`.
  mkIso (V := (indFunctor.{u, v, w} A (⊥ : Subgroup K)).obj (of (Representation.trivial A _ W)))
    (indBotEquivLocallyConstant W) fun g ↦
      LinearMap.ext fun f ↦ LocallyConstant.ext fun x ↦ by
        refine (indBotEquivLocallyConstant_apply W _ x).trans <|
          (indFunctor_obj_ρ_apply_val_val.{u, v, w} (of (Representation.trivial A _ W))
            g f x⁻¹).trans ?_
        refine Eq.trans ?_ (locallyConstantRep_apply g (indBotEquivLocallyConstant W f) x).symm
        rw [indBotEquivLocallyConstant_apply, smul_eq_mul, mul_inv_rev, inv_inv]

-- The two evaluation lemmas are not `@[simp]`, like those of `indFunctor`: `simp` first normalizes
-- the functor objects in the types of their left-hand sides, after which they no longer match.

/-- The isomorphism `indFunctorBotIsoLocallyConstantRep` sends `f` to `x ↦ f x⁻¹`. -/
theorem indFunctorBotIsoLocallyConstantRep_hom_apply
    (f : ((indFunctor.{u, v, w} A (⊥ : Subgroup K)).obj
      (of (Representation.trivial A _ W))).obj) (x : K) :
    DFunLike.coe (F := LocallyConstant K W)
      ((indFunctorBotIsoLocallyConstantRep.{u, v, w} W).hom.hom.hom f) x = f.val.val x⁻¹ :=
  -- By definition, the isomorphism is `mkIso` of `indBotEquivLocallyConstant`.
  (congrArg (fun φ : LocallyConstant K W ↦ φ x) (mkIso_hom_hom_hom_apply _ _ f)).trans
    (indBotEquivLocallyConstant_apply W f x)

/-- The inverse of `indFunctorBotIsoLocallyConstantRep` sends a locally constant function `φ` to
`g ↦ φ g⁻¹`. -/
theorem indFunctorBotIsoLocallyConstantRep_inv_apply_val_val (φ : LocallyConstant K W) (g : K) :
    ((indFunctorBotIsoLocallyConstantRep.{u, v, w} (A := A) W).inv.hom.hom φ).val.val g =
      φ g⁻¹ := by
  have h := indFunctorBotIsoLocallyConstantRep_hom_apply.{u, v, w} W
    ((indFunctorBotIsoLocallyConstantRep.{u, v, w} (A := A) W).inv.hom.hom φ) g⁻¹
  rw [inv_inv] at h
  have hφ := comp_hom_hom_apply (indFunctorBotIsoLocallyConstantRep.{u, v, w} (A := A) W).inv
    (indFunctorBotIsoLocallyConstantRep.{u, v, w} (A := A) W).hom φ
  rw [Iso.inv_hom_id, id_hom_hom_apply] at hφ
  exact h.symm.trans (congrArg (fun φ : LocallyConstant K W ↦ φ g⁻¹) hφ.symm)

end TauCeti.SmoothRep
