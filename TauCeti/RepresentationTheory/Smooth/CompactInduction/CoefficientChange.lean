/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.CoefficientChange
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.RepresentationTheory.Smooth.CompactInduction.ContinuousSection
import TauCeti.Topology.Algebra.Group.Profinite.Section
import TauCeti.Topology.LocallyConstant.CompactSupport.ScalarRight
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Compact induction commutes with change of coefficients

Let `H` be a closed subgroup of a locally profinite group `G`, let `B` be a commutative algebra over
`A`, and let `σ` be a smooth representation of `H` over `A`. Then

`B ⊗_A c-Ind_H^G(σ) ≅ c-Ind_H^G(B ⊗_A σ)`

by `b ⊗ f ↦ (g ↦ b ⊗ f(g))`, naturally in `σ`. The algebra `B` need not be flat over `A`, so this
covers reduction modulo an ideal as well as localization and extension of the coefficient field.

The map is defined for every topological group `G` and every subgroup `H`. It is bijective as soon
as `G → G ⧸ H` has a continuous section and `G ⧸ H` is Hausdorff.

## Main definitions

* `Representation.compactInductionBaseChange`: the comparison map
  `B ⊗_A c-Ind_H^G(σ) → c-Ind_H^G(B ⊗_A σ)`.
* `TauCeti.SmoothRep.cIndFunctorExtendScalarsIso`: the natural isomorphism of functors on smooth
  representations.

## Main results

* `Representation.compactInductionBaseChange_bijective_of_section`,
  `Representation.compactInductionBaseChange_bijective`: the comparison map is bijective if
  `G → G ⧸ H` has a continuous section, and for closed subgroups of locally profinite groups.

## References

* M.-F. Vignéras, *Représentations `l`-modulaires d'un groupe réductif `p`-adique avec `l ≠ p`*,
  Progress in Mathematics 137, Birkhäuser (1996), Ch. I §5, for
  smooth and compact induction over general coefficient rings.
-/

public section

open Function Set Topology
open TauCeti LocallyConstant QuotientGroup
open scoped TensorProduct

namespace Representation

section BaseChange

variable {A G V : Type*} [CommSemiring A] (B : Type*) [CommSemiring B] [Algebra A B] [Group G]
  [TopologicalSpace G] [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V] {H : Subgroup G}
  (σ : Representation A H V)

/-- The `A`-linear map `f ↦ (g ↦ 1 ⊗ f(g))` from `c-Ind_H^G(σ)` to `c-Ind_H^G(B ⊗_A σ)`. -/
private noncomputable def compactInductionOneTmul :
    σ.compactInduction.toSubmodule →ₗ[A] (σ.baseChange B).compactInduction.toSubmodule where
  toFun f :=
    have hcov : (fun g ↦ 1 ⊗ₜ[A] f.val.val g) ∈ (σ.baseChange B).coindV H.subtype :=
      mem_coindV.2 fun h g ↦ by
        rw [mem_coindV.1 f.val.property h g, baseChange_apply, LinearMap.baseChange_tmul]
    ⟨⟨_, hcov⟩, mem_compactInduction_iff.2 <| by
      obtain ⟨hf, hc⟩ := mem_compactInduction_iff.1 f.property
      have hs : ⟨_, hcov⟩ ∈ ((σ.baseChange B).coind H.subtype).smoothVectors := by
        obtain ⟨U, hU⟩ := mem_smoothVectors_iff_exists_openSubgroup.1 hf
        refine mem_smoothVectors_iff_exists_openSubgroup.2 ⟨U, fun u hu ↦ mem_stabilizer.2 <|
          Subtype.ext <| funext fun g ↦ ?_⟩
        rw [coe_coind_apply]
        exact congrArg (fun k : σ.coindV H.subtype ↦ 1 ⊗ₜ[A] k.val g) (mem_stabilizer.1 (hU hu))
      refine ⟨hs, hc.of_isClosed_subset (isClosed_coindSupport_of_mem_smoothVectors hs) ?_⟩
      rw [coindSupport_def, coindSupport_def]
      exact image_mono (support_comp_subset (TensorProduct.tmul_zero V (1 : B)) f.val.val)⟩
  map_add' _ _ := Subtype.ext <| Subtype.ext <| funext fun _ ↦ TensorProduct.tmul_add ..
  map_smul' _ _ := Subtype.ext <| Subtype.ext <| funext fun _ ↦ TensorProduct.tmul_smul ..

private theorem liftBaseChange_compactInductionOneTmul_tmul (b : B)
    (f : σ.compactInduction.toSubmodule) (g : G) :
    ((σ.compactInductionOneTmul B).liftBaseChange B (b ⊗ₜ f)).val.val g = b ⊗ₜ f.val.val g := by
  rw [LinearMap.liftBaseChange_tmul]
  exact (TensorProduct.smul_tmul' b (1 : B) (f.val.val g)).trans (by rw [smul_eq_mul, mul_one])

/-- **The base change map of compact induction**, `B ⊗_A c-Ind_H^G(σ) → c-Ind_H^G(B ⊗_A σ)`. It
sends `b ⊗ f` to `g ↦ b ⊗ f(g)` and commutes with the action of `G`. -/
noncomputable def compactInductionBaseChange :
    (σ.compactInduction.toRepresentation.baseChange B).IntertwiningMap
      (σ.baseChange B).compactInduction.toRepresentation where
  toLinearMap := (σ.compactInductionOneTmul B).liftBaseChange B
  isIntertwining' g := by
    refine TensorProduct.AlgebraTensorModule.ext fun b f ↦
      Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_
    simp only [LinearMap.comp_apply, compactInduction_apply_apply]
    rw [liftBaseChange_compactInductionOneTmul_tmul, baseChange_apply, LinearMap.baseChange_tmul,
      liftBaseChange_compactInductionOneTmul_tmul, compactInduction_apply_apply]

/-- The base change map of compact induction sends `b ⊗ f` to `g ↦ b ⊗ f(g)`. -/
@[simp]
theorem compactInductionBaseChange_tmul_apply (b : B) (f : σ.compactInduction.toSubmodule)
    (g : G) : (σ.compactInductionBaseChange B (b ⊗ₜ f)).val.val g = b ⊗ₜ f.val.val g :=
  σ.liftBaseChange_compactInductionOneTmul_tmul B b f g

/-- **Compact induction commutes with base change** if `G → G ⧸ H` has a continuous section and
`G ⧸ H` is Hausdorff. The algebra `B` need not be flat over `A`. -/
theorem compactInductionBaseChange_bijective_of_section {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G} (σ : Representation A H V)
    [IsSmooth σ] [T2Space (G ⧸ H)] {s : G ⧸ H → G} (hs : Continuous s)
    (hsec : ∀ q, (s q : G ⧸ H) = q) : Bijective (σ.compactInductionBaseChange B) := by
  let e := σ.compactInductionEquivOfSection hs hsec
  let e' := (σ.baseChange B).compactInductionEquivOfSection hs hsec
  let k : (B ⊗[A] V) ⊗[A] compactlySupported A (G ⧸ H) A ≃ₗ[A]
      B ⊗[A] σ.compactInduction.toSubmodule :=
    (_root_.TensorProduct.assoc A B V _).trans
      (((compactlySupported.scalarRight A A V (G ⧸ H)).trans e.symm).lTensor B)
  have h : (e' ∘ σ.compactInductionBaseChange B) ∘ k =
      compactlySupported.scalarRight A B (B ⊗[A] V) (G ⧸ H) := by
    -- Both sides are additive, and send `(b ⊗ v) ⊗ F` to `q ↦ F q • (b ⊗ v)`.
    have hk (b : B) (v : V) (F : compactlySupported A (G ⧸ H) A) :
        e' (σ.compactInductionBaseChange B (k ((b ⊗ₜ[A] v) ⊗ₜ[A] F))) =
          compactlySupported.scalarRight A B (B ⊗[A] V) (G ⧸ H) ((b ⊗ₜ[A] v) ⊗ₜ[A] F) := by
      refine compactlySupported.ext fun q ↦ ?_
      have hF := compactInductionEquivOfSection_apply σ hs hsec
        (e.symm (compactlySupported.scalarRight A A V (G ⧸ H) (v ⊗ₜ[A] F))) q
      rw [LinearEquiv.apply_symm_apply] at hF
      have hkF : k ((b ⊗ₜ[A] v) ⊗ₜ[A] F) =
          b ⊗ₜ e.symm (compactlySupported.scalarRight A A V (G ⧸ H) (v ⊗ₜ[A] F)) := rfl
      rw [hkF, compactInductionEquivOfSection_apply, compactInductionBaseChange_tmul_apply, ← hF]
      simp
    refine funext fun t ↦ ?_
    simp only [Function.comp_apply]
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | tmul x F =>
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ h₁ h₂ =>
        rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, h₁, h₂]
      | tmul b v => exact hk b v F
  exact (e'.bijective.of_comp_iff' _).1 (k.bijective.of_comp_iff _ |>.1
    (h ▸ LinearEquiv.bijective _))

/-- **Compact induction commutes with base change** for closed subgroups of locally profinite
groups. The algebra `B` need not be flat over `A`. -/
theorem compactInductionBaseChange_bijective {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] {H : Subgroup G}
    (σ : Representation A H V) [IsSmooth σ] (hH : IsClosed (H : Set G)) :
    Bijective (σ.compactInductionBaseChange B) := by
  obtain ⟨s, hs, hsec, -⟩ := exists_continuous_section_of_weaklyLocallyCompactSpace H hH
  exact σ.compactInductionBaseChange_bijective_of_section B hs hsec

end BaseChange

end Representation

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe u b v w

variable {A : Type u} [CommRing A] (B : Type b) [CommRing B] [Algebra A B] {G : Type v} [Group G]
  [TopologicalSpace G] [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] {H : Subgroup G}

/-- **Compact induction commutes with scalar extension**: the isomorphisms
`B ⊗_A c-Ind_H^G(σ) ≅ c-Ind_H^G(B ⊗_A σ)`, natural in the smooth representation `σ` of the closed
subgroup `H`. The algebra `B` need not be flat over `A`. -/
noncomputable def cIndFunctorExtendScalarsIso (hH : IsClosed (H : Set G)) :
    cIndFunctor.{u, v, max b w} A H ⋙ extendScalars.{max v w} B ≅
      extendScalars.{max v w} B ⋙ cIndFunctor.{b, v, max b w} B H :=
  NatIso.ofComponents (fun X ↦ mkIso
      (.ofBijective (X.obj.ρ.compactInductionBaseChange B).toLinearMap
        (X.obj.ρ.compactInductionBaseChange_bijective B hH))
      fun g ↦ (X.obj.ρ.compactInductionBaseChange B).isIntertwining' g)
    fun {X Y} f ↦ extendScalars_hom_ext B fun b k ↦ by
      refine cIndFunctor_obj_ext.{b, v, max b w} fun g ↦ ?_
      -- Both composites send `b ⊗ k` to `g ↦ b ⊗ f (k g)`.
      have h₁ := X.obj.ρ.compactInductionBaseChange_tmul_apply B b k g
      have h₂ := Y.obj.ρ.compactInductionBaseChange_tmul_apply B b
        (((cIndFunctor.{u, v, max b w} A H).map f).hom.hom k) g
      have h₃ := cIndFunctor_map_hom_hom_apply_val_val.{b, v, max b w}
        ((extendScalars.{max v w} B).map f) (X.obj.ρ.compactInductionBaseChange B (b ⊗ₜ k)) g
      have h₄ := cIndFunctor_map_hom_hom_apply_val_val.{u, v, max b w} f k g
      have h₅ := IntertwiningMap.baseChange_tmul f.hom.hom B b (k.val.val g)
      have h₆ := IntertwiningMap.baseChange_tmul
        ((cIndFunctor.{u, v, max b w} A H).map f).hom.hom B b k
      exact (congrArg (fun x ↦ (Y.obj.ρ.compactInductionBaseChange B x).val.val g) h₆).trans <|
        (h₂.trans (congrArg (b ⊗ₜ ·) h₄)).trans
          (h₃.trans ((congrArg (f.hom.hom.baseChange B) h₁).trans h₅)).symm

variable (hH : IsClosed (H : Set G)) (X : SmoothRep.{max b v w} A H)

-- The evaluation lemmas are not `@[simp]`, as those for `cIndFunctor`: `simp` first normalizes the
-- functor objects in the types of their left sides.

/-- The comparison sends `b ⊗ f` to `g ↦ b ⊗ f(g)`. -/
theorem cIndFunctorExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val (b : B)
    (f : ((cIndFunctor.{u, v, max b w} A H).obj X).obj) (g : G) :
    (((cIndFunctorExtendScalarsIso.{u, b, v, w} B hH).hom.app X).hom.hom (b ⊗ₜ[A] f)).val.val g =
      b ⊗ₜ[A] f.val.val g := by
  unfold cIndFunctorExtendScalarsIso
  exact X.obj.ρ.compactInductionBaseChange_tmul_apply B b f g

/-- The inverse of the comparison sends the function `g ↦ b ⊗ f(g)` to `b ⊗ f`. -/
theorem cIndFunctorExtendScalarsIso_inv_app_hom_hom_apply_eq (b : B)
    (f : ((cIndFunctor.{u, v, max b w} A H).obj X).obj)
    (F : ((cIndFunctor.{b, v, max b w} B H).obj ((extendScalars.{max v w} B).obj X)).obj)
    (hF : ∀ g, F.val.val g = b ⊗ₜ[A] f.val.val g) :
    ((cIndFunctorExtendScalarsIso.{u, b, v, w} B hH).inv.app X).hom.hom F = b ⊗ₜ[A] f := by
  have h : F = ((cIndFunctorExtendScalarsIso.{u, b, v, w} B hH).hom.app X).hom.hom (b ⊗ₜ[A] f) :=
    cIndFunctor_obj_ext.{b, v, max b w} fun g ↦ (hF g).trans
      (cIndFunctorExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val B hH X b f g).symm
  rw [h]
  exact congr(($((cIndFunctorExtendScalarsIso.{u, b, v, w} B hH).hom_inv_id_app X)).hom.hom
    (b ⊗ₜ[A] f))

end TauCeti.SmoothRep
