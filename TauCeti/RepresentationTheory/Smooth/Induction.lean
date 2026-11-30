/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Exact
public import TauCeti.RepresentationTheory.Smooth.Restriction
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.RepresentationTheory.Rep.Res

/-!
# Algebraic induction and Frobenius reciprocity for smooth representations

Let `A` be a commutative ring and `φ : H →* G` an open homomorphism of topological groups, where
`G` has separately continuous multiplication. Because the stabilizer of `IndV.mk φ ρ 1 a` contains
the open image `φ '' (ρ.stabilizer a)` and `Representation.ind φ ρ` is spanned by translates of
such generators, algebraic induction `Representation.ind φ ρ` preserves smoothness
(`MonoidHom.isSmooth_ind`, specialized to open subgroups in `Subgroup.isSmooth_ind_of_isOpen` and
`OpenSubgroup.isSmooth_ind`).

Consequently, Mathlib's `Rep.indFunctor A φ : Rep.{w} A H ⥤ Rep.{max w v₂ u} A G` lifts to a
smooth induction functor `TauCeti.SmoothRep.indFunctor A φ hφ` commuting with the inclusions into
`Rep` (`TauCeti.SmoothRep.indFunctorCompιIso`), which is additive, `A`-linear, preserves finite
colimits and epimorphisms, and when `φ` is injective also preserves finite limits, homology, and
monomorphisms. When `φ` is both continuous and an open map and carriers lie in the common
universe `max w v₂ u`, restricting `Rep.indResAdjunction` gives Frobenius reciprocity
`TauCeti.SmoothRep.indResAdjunction : indFunctor A φ hφ ⊣ resFunctor A φ hφcont`.

Whenever `φ` is also injective and the right coset space `Quotient (QuotientGroup.rightRel φ.range)`
is `w`-small (in particular whenever `G` is `w`-small, regardless of the universe of `A`, or always
at `w = max w' v₂ u`), Tau Ceti's resized induction functor
`TauCeti.Rep.indShrinkFunctor.{w} A hφinj : Rep.{w} A H ⥤ Rep.{w} A G` lifts to
`TauCeti.SmoothRep.indShrinkFunctor A hφ hφinj : SmoothRep.{w} A H ⥤ SmoothRep.{w} A G` landing in
the same carrier universe `w`. Restricting `TauCeti.Rep.indShrinkResAdjunction` yields
`TauCeti.SmoothRep.indShrinkResAdjunction : indShrinkFunctor A hφ hφinj ⊣ resFunctor A φ hφcont`
in universe `w`, whence `SmoothRep.resFunctor.{w} A φ hφcont` preserves injective objects
(`TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor_of_small_quotient`, and in particular
`TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor_openSubgroup` for `U : OpenSubgroup G`
whenever `G` is `w`-small).

## Main definitions

* `TauCeti.SmoothRep.indFunctor`: induction `SmoothRep.{w} A H ⥤ SmoothRep.{max w v₂ u} A G`
  along an open homomorphism `φ : H →* G`.
* `TauCeti.SmoothRep.indFunctorCompιIso`: the canonical isomorphism
  `indFunctor A φ hφ ⋙ ι A G ≅ ι A H ⋙ Rep.indFunctor A φ`.
* `TauCeti.SmoothRep.indResAdjunction`: Frobenius reciprocity
  `indFunctor.{max w v₂ u} A φ hφ ⊣ resFunctor.{max w v₂ u} A φ hφcont`.
* `TauCeti.SmoothRep.indShrinkFunctor`: resized induction `SmoothRep.{w} A H ⥤ SmoothRep.{w} A G`
  for an open injective homomorphism `φ` with `w`-small right coset space.
* `TauCeti.SmoothRep.indShrinkFunctorCompιIso`: the canonical isomorphism
  `indShrinkFunctor A hφ hφinj ⋙ ι A G ≅ ι A H ⋙ TauCeti.Rep.indShrinkFunctor A hφinj`.
* `TauCeti.SmoothRep.indShrinkResAdjunction`: Frobenius reciprocity in carrier universe `w` when
  `Quotient (QuotientGroup.rightRel φ.range)` is `w`-small.

## Main results

* `MonoidHom.isSmooth_ind`, `Subgroup.isSmooth_ind_of_isOpen`, `OpenSubgroup.isSmooth_ind`:
  algebraic induction along an open homomorphism (and from an open subgroup) preserves smoothness.
* `TauCeti.SmoothRep.preservesFiniteLimits_indFunctor_of_injective`,
  `TauCeti.SmoothRep.preservesHomology_indFunctor_of_injective`,
  `TauCeti.SmoothRep.preservesMonomorphisms_indFunctor_of_injective`: exactness of smooth
  induction along an open injective homomorphism.
* `TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor_of_small_quotient`,
  `TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor`,
  `TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor_of_isOpen`,
  `TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor_openSubgroup`: restriction along an open
  continuous injective homomorphism with `w`-small right coset space (in particular, restriction to
  an open subgroup when `G` is `w`-small) preserves injective smooth representations.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.
* J. Bernstein, *Second adjointness for representations of p-adic reductive groups* (1987),
  §1.1–1.2, pp. 3–4.
-/

public section

open CategoryTheory Limits Representation

universe w u v v₁ v₂

section Smoothness

variable {A : Type u} [CommRing A]

/-- **Algebraic induction along an open homomorphism preserves smoothness.** If `φ : H →* G` is an
open map, `G` has separately continuous multiplication, and `ρ` is a smooth `H`-representation, then
the induced `G`-representation `A[G] ⊗_{A[H]} ρ` is smooth. -/
theorem MonoidHom.isSmooth_ind {H : Type v₁} {G : Type v₂} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] (φ : H →* G) (hφ : IsOpenMap φ)
    {V : Type w} [AddCommGroup V] [Module A V] (ρ : Representation A H V) [IsSmooth ρ] :
    IsSmooth (Representation.ind φ ρ) := by
  refine Representation.isSmooth_iff_forall_mem_smoothVectors.2 fun x ↦ ?_
  have hle : iSup (fun s : G ↦ LinearMap.range (Representation.IndV.mk φ ρ s)) ≤
      (Representation.ind φ ρ).smoothVectors.toSubmodule := by
    refine iSup_le fun s ↦ ?_
    rintro _ ⟨a, rfl⟩
    have h1 : Representation.IndV.mk φ ρ 1 a ∈ (Representation.ind φ ρ).smoothVectors := by
      refine Representation.mem_smoothVectors_iff.2 ?_
      have hsub : ((ρ.stabilizer a).map φ : Subgroup G) ≤
          (Representation.ind φ ρ).stabilizer (Representation.IndV.mk φ ρ 1 a) := by
        rintro g ⟨h, hh, rfl⟩
        rw [Representation.mem_stabilizer, Representation.ind_apply_map_mk_one,
          Representation.mem_stabilizer.1 hh]
      exact Subgroup.isOpen_mono hsub (hφ _ (Representation.IsSmooth.isOpen_stabilizer a))
    have hmk : Representation.ind φ ρ s⁻¹ (Representation.IndV.mk φ ρ 1 a) =
        Representation.IndV.mk φ ρ s a := by
      rw [Representation.ind_mk, one_mul, inv_inv]
    exact hmk ▸ Representation.apply_mem_smoothVectors h1 s⁻¹
  rw [Representation.iSup_range_indV_mk_eq_top] at hle
  exact hle Submodule.mem_top

/-- **Algebraic induction from an open subgroup preserves smoothness.** If `S ≤ G` is open and `ρ`
is a smooth `S`-representation, then `A[G] ⊗_{A[S]} ρ` is smooth. -/
theorem Subgroup.isSmooth_ind_of_isOpen {G : Type v} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (S : Subgroup G) (hS : IsOpen (S : Set G)) {V : Type w}
    [AddCommGroup V] [Module A V] (ρ : Representation A S V) [IsSmooth ρ] :
    IsSmooth (Representation.ind S.subtype ρ) :=
  S.subtype.isSmooth_ind hS.isOpenMap_subtypeVal ρ

/-- Algebraic induction from an `OpenSubgroup` preserves smoothness. -/
instance OpenSubgroup.isSmooth_ind {G : Type v} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (U : OpenSubgroup G) {V : Type w}
    [AddCommGroup V] [Module A V] (ρ : Representation A U V) [IsSmooth ρ] :
    IsSmooth (Representation.ind (U : Subgroup G).subtype ρ) :=
  (U : Subgroup G).isSmooth_ind_of_isOpen U.isOpen ρ

end Smoothness

namespace TauCeti

namespace SmoothRep

variable {A : Type u} [CommRing A] {H : Type v₁} {G : Type v₂}
  [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

section Ind

variable (A) in
/-- Algebraic induction `SmoothRep.{w} A H ⥤ SmoothRep.{max w v₂ u} A G` along an open group
homomorphism `φ : H →* G`. Notice the target carrier universe increases to `max w v₂ u`. -/
noncomputable def indFunctor (φ : H →* G) (hφ : IsOpenMap φ) :
    SmoothRep.{w} A H ⥤ SmoothRep.{max w v₂ u} A G :=
  ObjectProperty.lift _ (ι.{w} A H ⋙ _root_.Rep.indFunctor A φ) fun V ↦ by
    have : IsSmooth V.obj.ρ := V.property
    exact φ.isSmooth_ind hφ V.obj.ρ

variable (A) in
/-- Composing `SmoothRep.indFunctor` with the inclusion into `Rep` yields the ambient induction
functor on `Rep`. -/
noncomputable def indFunctorCompιIso (φ : H →* G) (hφ : IsOpenMap φ) :
    indFunctor.{w} A φ hφ ⋙ ι.{max w v₂ u} A G ≅
      ι.{w} A H ⋙ _root_.Rep.indFunctor A φ :=
  ObjectProperty.liftCompιIso _ _ _

@[simp]
theorem indFunctor_obj_obj (φ : H →* G) (hφ : IsOpenMap φ) (V : SmoothRep.{w} A H) :
    ((indFunctor.{w} A φ hφ).obj V).obj = (_root_.Rep.indFunctor A φ).obj V.obj := by
  rfl

@[simp]
theorem indFunctorCompιIso_hom_app (φ : H →* G) (hφ : IsOpenMap φ)
    (V : SmoothRep.{w} A H) :
    (indFunctorCompιIso.{w} A φ hφ).hom.app V =
      eqToHom (indFunctor_obj_obj φ hφ V) := by
  rfl

@[simp]
theorem indFunctorCompιIso_inv_app (φ : H →* G) (hφ : IsOpenMap φ)
    (V : SmoothRep.{w} A H) :
    (indFunctorCompιIso.{w} A φ hφ).inv.app V =
      eqToHom (indFunctor_obj_obj φ hφ V).symm := by
  rfl

@[simp]
theorem indFunctor_map_hom (φ : H →* G) (hφ : IsOpenMap φ) {V W : SmoothRep.{w} A H}
    (f : V ⟶ W) :
    ((indFunctor.{w} A φ hφ).map f).hom =
      eqToHom (indFunctor_obj_obj φ hφ V) ≫ (_root_.Rep.indFunctor A φ).map f.hom ≫
        eqToHom (indFunctor_obj_obj φ hφ W).symm := by
  rfl

instance instAdditive_indFunctor (φ : H →* G) (hφ : IsOpenMap φ) :
    (indFunctor.{w} A φ hφ).Additive :=
  have : (indFunctor.{w} A φ hφ ⋙ ι.{max w v₂ u} A G).Additive :=
    Functor.additive_of_iso (indFunctorCompιIso.{w} A φ hφ).symm
  Functor.additive_of_comp_faithful (indFunctor.{w} A φ hφ) (ι.{max w v₂ u} A G)

instance instLinear_indFunctor (φ : H →* G) (hφ : IsOpenMap φ) :
    (indFunctor.{w} A φ hφ).Linear A where
  map_smul {_ _} f r := (ι.{max w v₂ u} A G).map_injective <| by
    have : (indFunctor.{w} A φ hφ ⋙ ι.{max w v₂ u} A G).Linear A :=
      Functor.linear_of_iso (R := A) (indFunctorCompιIso.{w} A φ hφ).symm
    rw [(ι.{max w v₂ u} A G).map_smul, ← Functor.comp_map,
      (indFunctor.{w} A φ hφ ⋙ ι.{max w v₂ u} A G).map_smul, Functor.comp_map]

instance preservesFiniteColimits_indFunctor [SeparatelyContinuousMul H] (φ : H →* G)
    (hφ : IsOpenMap φ) :
    PreservesFiniteColimits (indFunctor.{w} A φ hφ) :=
  have : PreservesFiniteColimits (ι.{w} A H) := ObjectProperty.preservesFiniteColimits_ι _
  have : PreservesFiniteColimits (indFunctor.{w} A φ hφ ⋙ ι.{max w v₂ u} A G) :=
    preservesFiniteColimits_of_natIso (indFunctorCompιIso.{w} A φ hφ).symm
  preservesFiniteColimits_of_reflects_of_preserves
    (indFunctor.{w} A φ hφ) (ι.{max w v₂ u} A G)

instance preservesEpimorphisms_indFunctor [SeparatelyContinuousMul H] (φ : H →* G)
    (hφ : IsOpenMap φ) :
    (indFunctor.{w} A φ hφ).PreservesEpimorphisms :=
  @preservesEpimorphisms_of_preservesColimitsOfShape _ _ _ _ (indFunctor.{w} A φ hφ)
    ((preservesFiniteColimits_indFunctor φ hφ).preservesFiniteColimits WalkingSpan)

theorem preservesFiniteLimits_indFunctor_of_injective (φ : H →* G) (hφ : IsOpenMap φ)
    (hφinj : Function.Injective φ) :
    PreservesFiniteLimits (indFunctor.{w} A φ hφ) :=
  have : PreservesFiniteLimits (ι.{w} A H) := ObjectProperty.preservesFiniteLimits_ι _
  have : PreservesFiniteLimits (_root_.Rep.indFunctor.{w} A φ) :=
    TauCeti.Rep.preservesFiniteLimits_indFunctor_of_injective φ hφinj
  have : PreservesFiniteLimits (indFunctor.{w} A φ hφ ⋙ ι.{max w v₂ u} A G) :=
    preservesFiniteLimits_of_natIso (indFunctorCompιIso.{w} A φ hφ).symm
  preservesFiniteLimits_of_reflects_of_preserves
    (indFunctor.{w} A φ hφ) (ι.{max w v₂ u} A G)

theorem preservesMonomorphisms_indFunctor_of_injective (φ : H →* G) (hφ : IsOpenMap φ)
    (hφinj : Function.Injective φ) :
    (indFunctor.{w} A φ hφ).PreservesMonomorphisms :=
  @preservesMonomorphisms_of_preservesLimitsOfShape _ _ _ _ (indFunctor.{w} A φ hφ)
    ((preservesFiniteLimits_indFunctor_of_injective φ hφ hφinj).preservesFiniteLimits
      WalkingCospan)

theorem preservesHomology_indFunctor_of_injective [SeparatelyContinuousMul H]
    (φ : H →* G) (hφ : IsOpenMap φ) (hφinj : Function.Injective φ) :
    (indFunctor.{w} A φ hφ).PreservesHomology :=
  have : PreservesFiniteLimits (indFunctor.{w} A φ hφ) :=
    preservesFiniteLimits_indFunctor_of_injective.{w} φ hφ hφinj
  Functor.preservesHomologyOfExact _

instance preservesFiniteLimits_indFunctor_openSubgroup (U : OpenSubgroup G) :
    PreservesFiniteLimits
      (indFunctor.{w} A (U : Subgroup G).subtype U.isOpen.isOpenMap_subtypeVal) :=
  preservesFiniteLimits_indFunctor_of_injective _ _ Subtype.coe_injective

instance preservesMonomorphisms_indFunctor_openSubgroup (U : OpenSubgroup G) :
    (indFunctor.{w} A (U : Subgroup G).subtype
      U.isOpen.isOpenMap_subtypeVal).PreservesMonomorphisms :=
  preservesMonomorphisms_indFunctor_of_injective _ _ Subtype.coe_injective

instance preservesHomology_indFunctor_openSubgroup (U : OpenSubgroup G) :
    (indFunctor.{w} A (U : Subgroup G).subtype
      U.isOpen.isOpenMap_subtypeVal).PreservesHomology :=
  have : SeparatelyContinuousMul (U : Subgroup G) :=
    (U : Subgroup G).toSubmonoid.separatelyContinuousMul
  preservesHomology_indFunctor_of_injective _ _ Subtype.coe_injective

variable (A) in
/-- **Frobenius reciprocity for smooth induction**: in a common carrier universe `max w v₂ u`
(at least as large as those of `A` and `G`), algebraic induction `indFunctor A φ hφ` is left adjoint
to restriction `resFunctor A φ hφcont`. -/
noncomputable def indResAdjunction (φ : H →* G) (hφ : IsOpenMap φ) (hφcont : Continuous φ) :
    indFunctor.{max w v₂ u} A φ hφ ⊣ resFunctor.{max w v₂ u} A φ hφcont :=
  (_root_.Rep.indResAdjunction.{w} A φ).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (indFunctorCompιIso.{max w v₂ u} A φ hφ).symm
    (resFunctorCompιIso.{max w v₂ u} A φ hφcont).symm

@[simp]
theorem indResAdjunction_unit_app_hom (φ : H →* G) (hφ : IsOpenMap φ) (hφcont : Continuous φ)
    (V : SmoothRep.{max w v₂ u} A H) :
    ((indResAdjunction.{w} A φ hφ hφcont).unit.app V).hom =
      (_root_.Rep.indResAdjunction.{w} A φ).unit.app V.obj ≫
        (_root_.Rep.resFunctor φ).map ((indFunctorCompιIso.{max w v₂ u} A φ hφ).inv.app V) ≫
        (resFunctorCompιIso.{max w v₂ u} A φ hφcont).inv.app
          ((indFunctor.{max w v₂ u} A φ hφ).obj V) :=
  by
    rw [← ObjectProperty.ι_map]
    exact Adjunction.map_restrictFullyFaithful_unit_app
      (_root_.Rep.indResAdjunction.{w} A φ) (ObjectProperty.fullyFaithfulι _)
      (ObjectProperty.fullyFaithfulι _) (indFunctorCompιIso.{max w v₂ u} A φ hφ).symm
      (resFunctorCompιIso.{max w v₂ u} A φ hφcont).symm V

@[simp]
theorem indResAdjunction_counit_app_hom (φ : H →* G) (hφ : IsOpenMap φ) (hφcont : Continuous φ)
    (W : SmoothRep.{max w v₂ u} A G) :
    ((indResAdjunction.{w} A φ hφ hφcont).counit.app W).hom =
      (indFunctorCompιIso.{max w v₂ u} A φ hφ).hom.app
          ((resFunctor.{max w v₂ u} A φ hφcont).obj W) ≫
        (_root_.Rep.indFunctor A φ).map
          ((resFunctorCompιIso.{max w v₂ u} A φ hφcont).hom.app W) ≫
        (_root_.Rep.indResAdjunction.{w} A φ).counit.app W.obj := by
  rw [← ObjectProperty.ι_map]
  exact Adjunction.map_restrictFullyFaithful_counit_app
    (_root_.Rep.indResAdjunction.{w} A φ) (ObjectProperty.fullyFaithfulι _)
    (ObjectProperty.fullyFaithfulι _) (indFunctorCompιIso.{max w v₂ u} A φ hφ).symm
    (resFunctorCompιIso.{max w v₂ u} A φ hφcont).symm W

instance isLeftAdjoint_indFunctor_openSubgroup (U : OpenSubgroup G) :
    (indFunctor.{max w v₂ u} A (U : Subgroup G).subtype
      U.isOpen.isOpenMap_subtypeVal).IsLeftAdjoint :=
  (indResAdjunction.{w} A (U : Subgroup G).subtype
    U.isOpen.isOpenMap_subtypeVal continuous_subtypeVal).isLeftAdjoint

end Ind

section IndShrink

variable {φ : H →* G}

variable (A) in
/-- Resized algebraic induction `SmoothRep.{w} A H ⥤ SmoothRep.{w} A G` along an open injective
homomorphism `φ : H →* G` whose right coset space `Quotient (QuotientGroup.rightRel φ.range)` is
`w`-small, landing in the same carrier universe `w` regardless of the universe of `A`. -/
noncomputable def indShrinkFunctor (hφ : IsOpenMap φ) (hφinj : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] :
    SmoothRep.{w} A H ⥤ SmoothRep.{w} A G :=
  ObjectProperty.lift _ (ι.{w} A H ⋙ TauCeti.Rep.indShrinkFunctor.{w} A hφinj) fun V ↦ by
    have : IsSmooth V.obj.ρ := V.property
    change IsSmooth ((TauCeti.Rep.indShrinkFunctor.{w} A hφinj).obj V.obj).ρ
    exact (TauCeti.Rep.indShrinkEquiv hφinj V.obj).isSmooth_iff.2 (φ.isSmooth_ind hφ V.obj.ρ)

variable (A) in
/-- Composing `SmoothRep.indShrinkFunctor` with the inclusion into `Rep` yields
`TauCeti.Rep.indShrinkFunctor`. -/
noncomputable def indShrinkFunctorCompιIso (hφ : IsOpenMap φ) (hφinj : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] :
    indShrinkFunctor.{w} A hφ hφinj ⋙ ι.{w} A G ≅
      ι.{w} A H ⋙ TauCeti.Rep.indShrinkFunctor.{w} A hφinj :=
  ObjectProperty.liftCompιIso _ _ _

@[simp]
theorem indShrinkFunctor_obj_obj (hφ : IsOpenMap φ) (hφinj : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] (V : SmoothRep.{w} A H) :
    ((indShrinkFunctor.{w} A hφ hφinj).obj V).obj =
      (TauCeti.Rep.indShrinkFunctor.{w} A hφinj).obj V.obj := by
  rfl

@[simp]
theorem indShrinkFunctorCompιIso_hom_app (hφ : IsOpenMap φ) (hφinj : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] (V : SmoothRep.{w} A H) :
    (indShrinkFunctorCompιIso.{w} A hφ hφinj).hom.app V =
      eqToHom (indShrinkFunctor_obj_obj hφ hφinj V) := by
  rfl

@[simp]
theorem indShrinkFunctorCompιIso_inv_app (hφ : IsOpenMap φ) (hφinj : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] (V : SmoothRep.{w} A H) :
    (indShrinkFunctorCompιIso.{w} A hφ hφinj).inv.app V =
      eqToHom (indShrinkFunctor_obj_obj hφ hφinj V).symm := by
  rfl

@[simp]
theorem indShrinkFunctor_map_hom (hφ : IsOpenMap φ) (hφinj : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] {V W : SmoothRep.{w} A H}
    (f : V ⟶ W) :
    ((indShrinkFunctor.{w} A hφ hφinj).map f).hom =
      eqToHom (indShrinkFunctor_obj_obj hφ hφinj V) ≫
        (TauCeti.Rep.indShrinkFunctor.{w} A hφinj).map f.hom ≫
        eqToHom (indShrinkFunctor_obj_obj hφ hφinj W).symm := by
  rfl

theorem preservesMonomorphisms_indShrinkFunctor (hφ : IsOpenMap φ) (hφinj : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] :
    (indShrinkFunctor.{w} A hφ hφinj).PreservesMonomorphisms := by
  constructor
  intro V W f _
  have hmono : Mono ((TauCeti.Rep.indShrinkFunctor.{w} A hφinj).map ((ι.{w} A H).map f)) :=
    (TauCeti.Rep.preservesMonomorphisms_indShrinkFunctor hφinj).preserves _
  have hcomp : Mono ((indShrinkFunctor.{w} A hφ hφinj ⋙ ι.{w} A G).map f) := by
    let e := indShrinkFunctorCompιIso.{w} A hφ hφinj
    have heq : (indShrinkFunctor.{w} A hφ hφinj ⋙ ι.{w} A G).map f =
        e.hom.app V ≫ (TauCeti.Rep.indShrinkFunctor.{w} A hφinj).map ((ι.{w} A H).map f) ≫
          e.inv.app W := by
      rw [← Category.comp_id ((indShrinkFunctor.{w} A hφ hφinj ⋙ ι.{w} A G).map f),
        ← e.hom_inv_id_app W, ← Category.assoc, e.hom.naturality f, Category.assoc]
      rfl
    rw [heq]
    have : Mono (e.hom.app V) := inferInstance
    have : Mono (e.inv.app W) := inferInstance
    infer_instance
  exact (ι.{w} A G).mono_of_mono_map hcomp

variable (A) in
/-- **Frobenius reciprocity for resized smooth induction**: when `φ : H →* G` is open, continuous,
and injective with `w`-small right coset space, `indShrinkFunctor A hφ hφinj` is left adjoint to
`resFunctor A φ hφcont` in carrier universe `w` (independently of the universe of `A`). -/
noncomputable def indShrinkResAdjunction (hφ : IsOpenMap φ) (hφinj : Function.Injective φ)
    (hφcont : Continuous φ) [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] :
    indShrinkFunctor.{w} A hφ hφinj ⊣ resFunctor.{w} A φ hφcont :=
  (TauCeti.Rep.indShrinkResAdjunction.{w} A hφinj).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (indShrinkFunctorCompιIso.{w} A hφ hφinj).symm
    (resFunctorCompιIso.{w} A φ hφcont).symm

@[simp]
theorem indShrinkResAdjunction_unit_app_hom (hφ : IsOpenMap φ) (hφinj : Function.Injective φ)
    (hφcont : Continuous φ) [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))]
    (V : SmoothRep.{w} A H) :
    ((indShrinkResAdjunction.{w} A hφ hφinj hφcont).unit.app V).hom =
      (TauCeti.Rep.indShrinkResAdjunction.{w} A hφinj).unit.app V.obj ≫
        (_root_.Rep.resFunctor φ).map
          ((indShrinkFunctorCompιIso.{w} A hφ hφinj).inv.app V) ≫
        (resFunctorCompιIso.{w} A φ hφcont).inv.app
          ((indShrinkFunctor.{w} A hφ hφinj).obj V) :=
  by
    rw [← ObjectProperty.ι_map]
    exact Adjunction.map_restrictFullyFaithful_unit_app
      (TauCeti.Rep.indShrinkResAdjunction.{w} A hφinj) (ObjectProperty.fullyFaithfulι _)
      (ObjectProperty.fullyFaithfulι _) (indShrinkFunctorCompιIso.{w} A hφ hφinj).symm
      (resFunctorCompιIso.{w} A φ hφcont).symm V

@[simp]
theorem indShrinkResAdjunction_counit_app_hom (hφ : IsOpenMap φ) (hφinj : Function.Injective φ)
    (hφcont : Continuous φ) [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))]
    (W : SmoothRep.{w} A G) :
    ((indShrinkResAdjunction.{w} A hφ hφinj hφcont).counit.app W).hom =
      (indShrinkFunctorCompιIso.{w} A hφ hφinj).hom.app
          ((resFunctor.{w} A φ hφcont).obj W) ≫
        (TauCeti.Rep.indShrinkFunctor.{w} A hφinj).map
          ((resFunctorCompιIso.{w} A φ hφcont).hom.app W) ≫
        (TauCeti.Rep.indShrinkResAdjunction.{w} A hφinj).counit.app W.obj := by
  rw [← ObjectProperty.ι_map]
  exact Adjunction.map_restrictFullyFaithful_counit_app
    (TauCeti.Rep.indShrinkResAdjunction.{w} A hφinj) (ObjectProperty.fullyFaithfulι _)
    (ObjectProperty.fullyFaithfulι _) (indShrinkFunctorCompιIso.{w} A hφ hφinj).symm
    (resFunctorCompιIso.{w} A φ hφcont).symm W

variable (A) in
/-- **Restriction along an open continuous injective homomorphism with `w`-small right coset space
preserves injective smooth representations** (independently of the universe of `A`). -/
theorem preservesInjectiveObjects_resFunctor_of_small_quotient (hφ : IsOpenMap φ)
    (hφinj : Function.Injective φ) (hφcont : Continuous φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] :
    (resFunctor.{w} A φ hφcont).PreservesInjectiveObjects :=
  have := preservesMonomorphisms_indShrinkFunctor.{w} (A := A) hφ hφinj
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (indShrinkResAdjunction.{w} A hφ hφinj hφcont)

variable (A) in
/-- **Restriction along an open continuous injective homomorphism `φ : H →* G` preserves
injective smooth representations whenever `G` is `w`-small** (in particular in universe
`max w' v₂ u`, and in universe `0` for `G : Type 0` over any commutative ring `A`). -/
theorem preservesInjectiveObjects_resFunctor (hφ : IsOpenMap φ)
    (hφinj : Function.Injective φ) (hφcont : Continuous φ) [Small.{w} G] :
    (resFunctor.{w} A φ hφcont).PreservesInjectiveObjects :=
  have : Small.{w} (Quotient (QuotientGroup.rightRel φ.range)) := small_quotient _
  preservesInjectiveObjects_resFunctor_of_small_quotient A hφ hφinj hφcont

instance isLeftAdjoint_indShrinkFunctor_openSubgroup [Small.{w} G] (U : OpenSubgroup G) :
    (indShrinkFunctor.{w} A (φ := (U : Subgroup G).subtype) U.isOpen.isOpenMap_subtypeVal
      Subtype.coe_injective).IsLeftAdjoint :=
  have : Small.{w} (Quotient (QuotientGroup.rightRel (U : Subgroup G).subtype.range)) :=
    small_quotient _
  (indShrinkResAdjunction.{w} A (φ := (U : Subgroup G).subtype) U.isOpen.isOpenMap_subtypeVal
    Subtype.coe_injective continuous_subtypeVal).isLeftAdjoint

instance isRightAdjoint_resFunctor_openSubgroup [Small.{w} G] (U : OpenSubgroup G) :
    (resFunctor.{w} A (U : Subgroup G).subtype continuous_subtypeVal).IsRightAdjoint :=
  have : Small.{w} (Quotient (QuotientGroup.rightRel (U : Subgroup G).subtype.range)) :=
    small_quotient _
  (indShrinkResAdjunction.{w} A (φ := (U : Subgroup G).subtype) U.isOpen.isOpenMap_subtypeVal
    Subtype.coe_injective continuous_subtypeVal).isRightAdjoint

variable (A) in
/-- **Restriction to an `OpenSubgroup` preserves injective smooth representations** whenever `G` is
`w`-small (matching the smallness hypothesis of `SmoothRep.isGrothendieckAbelian`). -/
instance preservesInjectiveObjects_resFunctor_openSubgroup [Small.{w} G] (U : OpenSubgroup G) :
    (resFunctor.{w} A (U : Subgroup G).subtype continuous_subtypeVal).PreservesInjectiveObjects :=
  preservesInjectiveObjects_resFunctor A U.isOpen.isOpenMap_subtypeVal
    Subtype.coe_injective continuous_subtypeVal

variable (A) in
/-- **Restriction to an open subgroup preserves injective smooth representations** whenever `G` is
`w`-small. -/
theorem preservesInjectiveObjects_resFunctor_of_isOpen [Small.{w} G] (S : Subgroup G)
    (hS : IsOpen (S : Set G)) :
    (resFunctor.{w} A S.subtype continuous_subtypeVal).PreservesInjectiveObjects :=
  preservesInjectiveObjects_resFunctor_openSubgroup A ⟨S, hS⟩

end IndShrink

end SmoothRep

end TauCeti
