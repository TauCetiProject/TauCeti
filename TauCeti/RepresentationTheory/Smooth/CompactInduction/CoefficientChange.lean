/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.CoefficientChange
import TauCeti.CategoryTheory.ConcreteCategory.Basic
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

The map is defined for every topological group `G` and every subgroup `H`. It is compact induction
applied to `v ↦ 1 ⊗ v`, extended to a `B`-linear map. It is bijective as soon as `G → G ⧸ H` has a
continuous section and `G ⧸ H` is Hausdorff, and the isomorphism of functors is stated in this
generality.

## Main definitions

* `Representation.compactInductionBaseChange`: the comparison map
  `B ⊗_A c-Ind_H^G(σ) → c-Ind_H^G(B ⊗_A σ)`.
* `TauCeti.SmoothRep.cIndFunctorExtendScalarsIso`: the natural isomorphism of functors on smooth
  representations.

## Main results

* `Representation.mem_compactInduction_restrictScalars_iff`: compact induction does not see the
  coefficient ring.
* `Representation.compactInductionBaseChange_bijective_of_section`,
  `Representation.compactInductionBaseChange_bijective`: the comparison map is bijective if
  `G → G ⧸ H` has a continuous section and `G ⧸ H` is Hausdorff, and for closed subgroups of
  locally profinite groups.
* `TauCeti.SmoothRep.cIndFunctorExtendScalarsIso_hom_app_hom_hom`: the isomorphism of functors is
  given by the comparison map.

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

/-- Compact induction does not see the coefficient ring: a function on `G` belongs to the compact
induction of `τ` over `B` if and only if it belongs to that of `τ` as a representation over `A`. -/
theorem mem_compactInduction_restrictScalars_iff {A B G W : Type*} [Semiring A] [Semiring B]
    [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [AddCommMonoid W] [Module A W]
    [Module B W] [LinearMap.CompatibleSMul W W A B] {H : Subgroup G} {τ : Representation B H W}
    {f : (τ.restrictScalars A).coindV H.subtype} {f' : τ.coindV H.subtype} (h : f.val = f'.val) :
    f ∈ (τ.restrictScalars A).compactInduction ↔ f' ∈ τ.compactInduction := by
  simp only [mem_compactInduction_iff, mem_smoothVectors_iff, stabilizer_coind_eq, coindSupport_def,
    h]

section BaseChange

variable {A G V : Type*} [CommSemiring A] (B : Type*) [CommSemiring B] [Algebra A B] [Group G]
  [TopologicalSpace G] [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V] {H : Subgroup G}
  (σ : Representation A H V)

/-- The `A`-linear map `f ↦ (g ↦ 1 ⊗ f(g))` from `c-Ind_H^G(σ)` to `c-Ind_H^G(B ⊗_A σ)`: compact
induction applied to `v ↦ 1 ⊗ v`, a map of representations over `A`. -/
private noncomputable def compactInductionOneTmul :
    σ.compactInduction.toSubmodule →ₗ[A] (σ.baseChange B).compactInduction.toSubmodule :=
  let φ : σ.IntertwiningMap ((σ.baseChange B).restrictScalars A) :=
    ⟨TensorProduct.mk A B V 1, fun g ↦ by ext v; simp⟩
  { toFun f :=
      let k := compactInductionMap (G := G) φ f
      let k' : (σ.baseChange B).coindV H.subtype := ⟨k.val.val, mem_coindV.2 fun h g ↦ by
        rw [mem_coindV.1 k.val.property, restrictScalars_apply]⟩
      ⟨k', (mem_compactInduction_restrictScalars_iff rfl).1 k.property⟩
    map_add' _ _ := Subtype.ext <| Subtype.ext <| by simp
    map_smul' _ _ := Subtype.ext <| Subtype.ext <| by simp }

private theorem compactInductionOneTmul_apply (f : σ.compactInduction.toSubmodule) (g : G) :
    (σ.compactInductionOneTmul B f).val.val g = 1 ⊗ₜ f.val.val g :=
  compactInductionMap_apply_apply ..

/-- **The base change map of compact induction**, `B ⊗_A c-Ind_H^G(σ) → c-Ind_H^G(B ⊗_A σ)`. It
sends `b ⊗ f` to `g ↦ b ⊗ f(g)` and commutes with the action of `G`. -/
noncomputable def compactInductionBaseChange :
    (σ.compactInduction.toRepresentation.baseChange B).IntertwiningMap
      (σ.baseChange B).compactInduction.toRepresentation :=
  ((σ.compactInductionOneTmul B).liftBaseChange B).intertwiningMap_of_isIntertwiningMap _ _
    ((LinearMap.isIntertwiningMap_liftBaseChange_iff σ.compactInduction.toRepresentation
      (σ.baseChange B).compactInduction.toRepresentation _).2 fun g f ↦
        Subtype.ext <| Subtype.ext <| funext fun x ↦ by
          simp only [compactInduction_apply_apply, compactInductionOneTmul_apply]).isIntertwining

/-- The base change map of compact induction sends `b ⊗ f` to `g ↦ b ⊗ f(g)`. -/
@[simp]
theorem compactInductionBaseChange_tmul_apply (b : B) (f : σ.compactInduction.toSubmodule)
    (g : G) : (σ.compactInductionBaseChange B (b ⊗ₜ f)).val.val g = b ⊗ₜ f.val.val g := by
  simp [compactInductionBaseChange, compactInductionOneTmul_apply, TensorProduct.smul_tmul']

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
  let E := (e'.toLinearMap ∘ₗ (σ.compactInductionBaseChange B).toLinearMap).restrictScalars A
  -- Both sides send `(b ⊗ v) ⊗ F` to `q ↦ F q • (b ⊗ v)`.
  have h : E ∘ₗ k.toLinearMap =
      (compactlySupported.scalarRight A B (B ⊗[A] V) (G ⧸ H)).toLinearMap.restrictScalars A := by
    refine TensorProduct.ext_threefold fun b v F ↦ compactlySupported.ext fun q ↦ ?_
    have hF : (e.symm (compactlySupported.scalarRightHom A A V (G ⧸ H) (v ⊗ₜ F))).val.val (s q)⁻¹ =
        F.val q • v := by
      rw [← compactInductionEquivOfSection_apply σ hs hsec, LinearEquiv.apply_symm_apply,
        compactlySupported.scalarRightHom_tmul_apply]
    simp [E, k, e', hF]
  have hk : E ∘ k = compactlySupported.scalarRight A B (B ⊗[A] V) (G ⧸ H) :=
    funext (LinearMap.congr_fun h)
  have hE : Bijective E := (k.bijective.of_comp_iff _).1 (hk ▸ LinearEquiv.bijective _)
  exact (e'.bijective.of_comp_iff' _).1 hE

/-- **Compact induction commutes with base change** for closed subgroups of locally profinite
groups. The algebra `B` need not be flat over `A`. -/
theorem compactInductionBaseChange_bijective {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] {H : Subgroup G}
    (σ : Representation A H V) [IsSmooth σ] (hH : IsClosed (H : Set G)) :
    Bijective (σ.compactInductionBaseChange B) := by
  obtain ⟨s, hs, hsec, -⟩ := H.exists_continuous_section_of_weaklyLocallyCompactSpace hH
  exact σ.compactInductionBaseChange_bijective_of_section B hs hsec

end BaseChange

end Representation

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe u b v w

variable {A : Type u} [CommRing A] (B : Type b) [CommRing B] [Algebra A B] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G} [T2Space (G ⧸ H)]
  (hs : ∃ s : G ⧸ H → G, Continuous s ∧ ∀ q, (s q : G ⧸ H) = q)

/-- The component of `cIndFunctorExtendScalarsIso` at `X`, given by
`Representation.compactInductionBaseChange`. -/
private noncomputable def cIndFunctorExtendScalarsAppIso (X : SmoothRep.{max b v w} A H) :
    (extendScalars.{max v w} B).obj ((cIndFunctor.{u, v, max b w} A H).obj X) ≅
      (cIndFunctor.{b, v, max b w} B H).obj ((extendScalars.{max v w} B).obj X) :=
  mkIso (.ofBijective (X.obj.ρ.compactInductionBaseChange B).toLinearMap
      (hs.elim fun _ h ↦ X.obj.ρ.compactInductionBaseChange_bijective_of_section B h.1 h.2))
    -- The actions on the two objects are by definition those of the source and the target of
    -- `compactInductionBaseChange`.
    fun g ↦ (X.obj.ρ.compactInductionBaseChange B).isIntertwining' g

private theorem cIndFunctorExtendScalarsAppIso_hom_hom_hom_apply (X : SmoothRep.{max b v w} A H)
    (x : B ⊗[A] X.obj.ρ.compactInduction.toSubmodule) :
    (cIndFunctorExtendScalarsAppIso.{u, b, v, w} B hs X).hom.hom.hom x =
      X.obj.ρ.compactInductionBaseChange B x := by
  rw [cIndFunctorExtendScalarsAppIso]
  exact (mkIso_hom_hom_hom_apply ..).trans (LinearEquiv.ofBijective_apply ..)

/-- **Compact induction commutes with scalar extension** if `G → G ⧸ H` has a continuous section and
`G ⧸ H` is Hausdorff: the isomorphisms `B ⊗_A c-Ind_H^G(σ) ≅ c-Ind_H^G(B ⊗_A σ)`, natural in the
smooth representation `σ` of `H`. The algebra `B` need not be flat over `A`. For a closed subgroup
`H` of a locally profinite group, `Subgroup.exists_continuous_section_of_weaklyLocallyCompactSpace`
gives the section. -/
noncomputable def cIndFunctorExtendScalarsIso :
    cIndFunctor.{u, v, max b w} A H ⋙ extendScalars.{max v w} B ≅
      extendScalars.{max v w} B ⋙ cIndFunctor.{b, v, max b w} B H :=
  NatIso.ofComponents (cIndFunctorExtendScalarsAppIso.{u, b, v, w} B hs)
    fun {X Y} f ↦ extendScalars_hom_ext B fun b k ↦ by
      refine cIndFunctor_obj_ext.{b, v, max b w} fun g ↦ ?_
      -- Both composites send `b ⊗ k` to `g ↦ b ⊗ f (k g)`. The option `-proj` keeps `simp` from
      -- unfolding the functors, which are abbreviations.
      simp -proj only [comp_hom_hom_apply, Functor.comp_map, extendScalars_map_hom]
      rw [cIndFunctor_map_hom_hom_apply_val_val, extendScalars_map_hom,
        cIndFunctorExtendScalarsAppIso_hom_hom_hom_apply,
        cIndFunctorExtendScalarsAppIso_hom_hom_hom_apply, compactInductionBaseChange_tmul_apply,
        Rep.extendScalars_map_hom_tmul, Rep.extendScalars_map_hom_tmul,
        compactInductionBaseChange_tmul_apply, cIndFunctor_map_hom_hom_apply_val_val]

variable (X : SmoothRep.{max b v w} A H)

-- The evaluation lemmas are not `@[simp]`, as those for `cIndFunctor`: `simp` first normalizes the
-- functor objects in the types of their left sides.

/-- The intertwining map underlying the comparison is
`Representation.compactInductionBaseChange`. -/
theorem cIndFunctorExtendScalarsIso_hom_app_hom_hom :
    ((cIndFunctorExtendScalarsIso.{u, b, v, w} B hs).hom.app X).hom.hom =
      X.obj.ρ.compactInductionBaseChange B := by
  simp only [cIndFunctorExtendScalarsIso, NatIso.ofComponents_hom_app]
  exact DFunLike.ext _ _ (cIndFunctorExtendScalarsAppIso_hom_hom_hom_apply.{u, b, v, w} B hs X)

/-- The comparison sends `b ⊗ f` to `g ↦ b ⊗ f(g)`. -/
theorem cIndFunctorExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val (b : B)
    (f : ((cIndFunctor.{u, v, max b w} A H).obj X).obj) (g : G) :
    (((cIndFunctorExtendScalarsIso.{u, b, v, w} B hs).hom.app X).hom.hom (b ⊗ₜ[A] f)).val.val g =
      b ⊗ₜ[A] f.val.val g := by
  rw [cIndFunctorExtendScalarsIso_hom_app_hom_hom]
  exact X.obj.ρ.compactInductionBaseChange_tmul_apply B b f g

/-- The inverse of the comparison sends the function `g ↦ b ⊗ f(g)` to `b ⊗ f`. -/
theorem cIndFunctorExtendScalarsIso_inv_app_hom_hom_apply_eq (b : B)
    (f : ((cIndFunctor.{u, v, max b w} A H).obj X).obj)
    (F : ((cIndFunctor.{b, v, max b w} B H).obj ((extendScalars.{max v w} B).obj X)).obj)
    (hF : ∀ g, F.val.val g = b ⊗ₜ[A] f.val.val g) :
    ((cIndFunctorExtendScalarsIso.{u, b, v, w} B hs).inv.app X).hom.hom F = b ⊗ₜ[A] f :=
  ((ι B G).map_inv_apply_eq_iff
    ((cIndFunctorExtendScalarsIso.{u, b, v, w} B hs).app X)).2 <|
      cIndFunctor_obj_ext.{b, v, max b w} fun g ↦
        (cIndFunctorExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val B hs X b f g).trans
          (hF g).symm

end TauCeti.SmoothRep
