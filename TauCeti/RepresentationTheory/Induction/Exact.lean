/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import TauCeti.RepresentationTheory.Induction.CosetDecomposition
public import TauCeti.RepresentationTheory.Shrink
import Mathlib.Algebra.Category.ModuleCat.Ulift
import TauCeti.RepresentationTheory.Rep.TensorShortExact

/-!
# Exactness of algebraic induction and injective-preserving restriction

For any group homomorphism `φ : G →* H`, Mathlib's algebraic induction functor
`Rep.indFunctor.{w} k φ : Rep.{w} k G ⥤ Rep.{max w v₂ u} k H` preserves finite colimits and
epimorphisms (`TauCeti.Rep.preservesFiniteColimits_indFunctor`,
`TauCeti.Rep.preservesEpimorphisms_indFunctor`), obtained by lifting carriers to `max w v₂ u` where
`Rep.indResAdjunction` applies.

When `φ` is injective, `Representation.indVEquivFinsupp` (from
`TauCeti.RepresentationTheory.Induction.CosetDecomposition`) identifies `Rep.indFunctor k φ` on
underlying modules with a direct sum of copies of the input indexed by right cosets of `φ.range`.
Hence `Rep.indFunctor.{w} k φ` preserves exactness of short complexes, homology, finite limits, and
monomorphisms (`TauCeti.Rep.indFunctor_map_exact_of_injective` and its corollaries).

Using `Representation.shrink.{w}` (from `TauCeti.RepresentationTheory.Shrink`), when the right coset
space `Quotient (QuotientGroup.rightRel φ.range)` is `w`-small (in particular whenever `H` is
`w`-small, or for a subgroup `S ≤ G` whenever `G` is `w`-small, and always for `w = max w' v₂ u`),
the resized induction functor `TauCeti.Rep.indShrinkFunctor.{w} k hφ : Rep.{w} k G ⥤ Rep.{w} k H`
lands in the same carrier universe `w`, preserves monomorphisms, and is left adjoint to
`Rep.resFunctor.{w} φ` (`TauCeti.Rep.indShrinkResAdjunction`). Consequently, restriction along an
injective `φ` (and in particular subgroup restriction `Rep.resFunctor.{w} S.subtype`) preserves
injective objects in `Rep.{w} k H`, independently of the universe of `k`.

## Main definitions

* `TauCeti.Rep.indShrinkFunctor`: resized algebraic induction `Rep.{w} k G ⥤ Rep.{w} k H` for an
  injective homomorphism `φ` with `w`-small right coset space.
* `TauCeti.Rep.indShrinkEquiv`: canonical equivariant linear equivalence between
  `(indShrinkFunctor.{w} k hφ).obj A` and `Rep.ind φ A`.
* `TauCeti.Rep.indShrinkResAdjunction`: the adjunction
  `indShrinkFunctor.{w} k hφ ⊣ Rep.resFunctor.{w} φ`.

## Main results

* `TauCeti.Rep.indFunctor_map_exact_of_injective`: `Rep.indFunctor k φ` preserves exactness of
  short complexes whenever `φ` is injective.
* `TauCeti.Rep.preservesHomology_indFunctor_of_injective`,
  `TauCeti.Rep.preservesFiniteLimits_indFunctor_of_injective`,
  `TauCeti.Rep.preservesMonomorphisms_indFunctor_of_injective`: left exactness and homology
  preservation for injective `φ`, with subgroup typeclass instances for `S.subtype`.
* `TauCeti.Rep.preservesFiniteColimits_indFunctor`,
  `TauCeti.Rep.preservesEpimorphisms_indFunctor`: right exactness for every group homomorphism `φ`.
* `TauCeti.Rep.preservesInjectiveObjects_resFunctor_of_small_quotient`,
  `TauCeti.Rep.preservesInjectiveObjects_resFunctor`,
  `TauCeti.Rep.preservesInjectiveObjects_resFunctor_subtype`: restriction along an injective
  homomorphism with `w`-small coset space (or `w`-small `H`, or subgroup inclusion with `w`-small
  `G`) preserves injective objects in `Rep.{w}`.
-/

public section

open CategoryTheory Limits

universe w w' u v₁ v₂

namespace TauCeti

namespace Rep

section Exact

variable {k : Type u} {G : Type v₁} {H : Type v₂} [CommRing k] [Group G] [Group H]
  (φ : G →* H)

/-- Algebraic induction along an injective group homomorphism preserves exactness of short
complexes. -/
theorem indFunctor_map_exact_of_injective (hφ : Function.Injective φ)
    (S : ShortComplex (_root_.Rep.{w} k G)) (hS : S.Exact) :
    (S.map (_root_.Rep.indFunctor k φ)).Exact := by
  have hS' : Function.Exact S.f.hom S.g.hom :=
    (_root_.Rep.exact_iff_function_exact S).1 hS
  rw [_root_.Rep.exact_iff_function_exact, ShortComplex.map_f, ShortComplex.map_g,
    _root_.Rep.indFunctor_map, _root_.Rep.indFunctor_map,
    _root_.Rep.indMap_hom_eq_ind, _root_.Rep.indMap_hom_eq_ind]
  refine (Function.Exact.iff_of_ladder_linearEquiv
    (S.f.hom.indVEquivFinsupp_comp_ind hφ).symm
    (S.g.hom.indVEquivFinsupp_comp_ind hφ).symm).1 fun y ↦ ?_
  conv_lhs =>
    rw [Finsupp.ext_iff]
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.coe_zero,
      Pi.zero_apply]
  have hr : y ∈ Set.range ⇑(Finsupp.mapRange.linearMap S.f.hom.toLinearMap) ↔
      ∀ q, ∃ x, S.f.hom x = y q := by
    change y ∈ Set.range (Finsupp.mapRange S.f.hom.toLinearMap (map_zero _)) ↔ _
    rw [Finsupp.range_mapRange]
    simp only [Set.mem_ofPred_eq, Set.mem_range,
      Representation.IntertwiningMap.toLinearMap_apply]
  rw [hr]
  exact forall_congr' fun q ↦ hS' (y q)

/-- Algebraic induction along an injective group homomorphism preserves homology. -/
theorem preservesHomology_indFunctor_of_injective (hφ : Function.Injective φ) :
    (_root_.Rep.indFunctor.{w} k φ).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (indFunctor_map_exact_of_injective φ hφ)

/-- Algebraic induction along an injective group homomorphism preserves finite limits. -/
theorem preservesFiniteLimits_indFunctor_of_injective (hφ : Function.Injective φ) :
    PreservesFiniteLimits (_root_.Rep.indFunctor.{w} k φ) :=
  have : (_root_.Rep.indFunctor.{w} k φ).PreservesHomology :=
    preservesHomology_indFunctor_of_injective φ hφ
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- Algebraic induction along an injective group homomorphism preserves monomorphisms. -/
theorem preservesMonomorphisms_indFunctor_of_injective (hφ : Function.Injective φ) :
    (_root_.Rep.indFunctor.{w} k φ).PreservesMonomorphisms :=
  Functor.preservesMonomorphisms_of_map_exact _ (indFunctor_map_exact_of_injective φ hφ)

private noncomputable def repUliftFunctor (k : Type u) (G : Type v₁)
    [Ring k] [Monoid G] : _root_.Rep.{w} k G ⥤ _root_.Rep.{max w w'} k G where
  obj A := _root_.Rep.of
    ((ULift.moduleEquiv : ULift.{w'} A ≃ₗ[k] A).symm.conjRingEquiv.toMonoidHom.comp A.ρ)
  map {X Y} f := _root_.Rep.ofHom
    ⟨ULift.moduleEquiv.symm.toLinearMap ∘ₗ f.hom.toLinearMap ∘ₗ ULift.moduleEquiv.toLinearMap,
      fun g ↦ LinearMap.ext fun ⟨x⟩ ↦ by
        dsimp [RingEquiv.toMonoidHom, LinearEquiv.conjRingEquiv, LinearEquiv.arrowCongrAddEquiv]
        exact congrArg ULift.up (LinearMap.congr_fun (f.hom.isIntertwining' g) x)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private instance (k : Type u) (G : Type v₁) [Ring k] [Monoid G] :
    (repUliftFunctor.{w, w'} k G).Faithful where
  map_injective {X Y f g} h := by
    apply _root_.Rep.hom_ext
    ext x
    have hx := congrArg (fun m : (repUliftFunctor.{w, w'} k G).obj X ⟶
        (repUliftFunctor.{w, w'} k G).obj Y ↦ (m.hom (ULift.up x)).down) h
    dsimp only [repUliftFunctor] at hx
    rw [_root_.Rep.hom_ofHom, _root_.Rep.hom_ofHom] at hx
    exact hx

private noncomputable def repUliftFunctorCompForgetIso (k : Type u) (G : Type v₁)
    [Ring k] [Monoid G] :
    repUliftFunctor.{w, w'} k G ⋙
        forget₂ (_root_.Rep.{max w w'} k G) (ModuleCat.{max w w'} k) ≅
      forget₂ (_root_.Rep.{w} k G) (ModuleCat.{w} k) ⋙ ModuleCat.uliftFunctor.{w', w} k :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

private instance (k : Type u) (G : Type v₁) [Ring k] [Monoid G] :
    PreservesFiniteColimits (repUliftFunctor.{w, w'} k G) := by
  have h1 : PreservesFiniteColimits
      (forget₂ (_root_.Rep.{w} k G) (ModuleCat.{w} k) ⋙ ModuleCat.uliftFunctor.{w', w} k) :=
    inferInstance
  have h2 : PreservesFiniteColimits
      (repUliftFunctor.{w, w'} k G ⋙
        forget₂ (_root_.Rep.{max w w'} k G) (ModuleCat.{max w w'} k)) :=
    preservesFiniteColimits_of_natIso (repUliftFunctorCompForgetIso k G).symm
  exact preservesFiniteColimits_of_reflects_of_preserves
    (repUliftFunctor.{w, w'} k G) (forget₂ (_root_.Rep.{max w w'} k G) (ModuleCat.{max w w'} k))

private noncomputable def repUliftEquiv (k : Type u) {G : Type v₁} [Ring k] [Monoid G]
    (A : _root_.Rep.{w} k G) :
    ((repUliftFunctor.{w, w'} k G).obj A).ρ.Equiv A.ρ :=
  Representation.Equiv.mk (ULift.moduleEquiv : ULift.{w'} A ≃ₗ[k] A)
    fun _ ↦ LinearMap.ext fun ⟨_⟩ ↦ rfl

private theorem repUliftEquiv_map (k : Type u) {G : Type v₁} [Ring k] [Monoid G]
    {A B : _root_.Rep.{w} k G} (f : A ⟶ B) (x : (repUliftFunctor.{w, w'} k G).obj A) :
    repUliftEquiv.{w, w'} k B (((repUliftFunctor.{w, w'} k G).map f).hom x) =
      f.hom (repUliftEquiv.{w, w'} k A x) :=
  rfl

private noncomputable def repUliftCompIndIso :
    repUliftFunctor.{w, max v₂ u} k G ⋙ _root_.Rep.indFunctor.{max w v₂ u} k φ ≅
      _root_.Rep.indFunctor.{w} k φ :=
  NatIso.ofComponents
    (fun A ↦ _root_.Rep.mkIso <| Representation.Equiv.ind φ (repUliftEquiv.{w, max v₂ u} k A))
    fun {A B} f ↦ by
      apply _root_.Rep.hom_ext
      refine Representation.IntertwiningMap.ext <| Representation.IndV.hom_ext φ _ fun h ↦
        LinearMap.ext fun x ↦ ?_
      conv_lhs =>
        rw [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply]
      conv_rhs =>
        rw [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply]
      rw [_root_.Rep.hom_comp, _root_.Rep.hom_comp,
        Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.comp_apply,
        Functor.comp_map, _root_.Rep.indFunctor_map, _root_.Rep.indFunctor_map,
        _root_.Rep.indMap_hom_mk]
      dsimp only [_root_.Rep.mkIso]
      rw [_root_.Rep.hom_ofHom, _root_.Rep.hom_ofHom,
        Representation.Equiv.coe_toIntertwiningMap,
        Representation.Equiv.coe_toIntertwiningMap,
        Representation.Equiv.ind_mk, Representation.Equiv.ind_mk,
        _root_.Rep.indMap_hom_mk, repUliftEquiv_map]

/-- Algebraic induction along any group homomorphism preserves finite colimits. -/
instance preservesFiniteColimits_indFunctor :
    PreservesFiniteColimits (_root_.Rep.indFunctor.{w} k φ) := by
  have : PreservesColimitsOfSize.{0, 0} (_root_.Rep.indFunctor.{max w v₂ u} k φ) :=
    (_root_.Rep.indResAdjunction.{w, u, v₁, v₂} k φ).leftAdjoint_preservesColimits.{0, 0}
  have : PreservesFiniteColimits
      (repUliftFunctor.{w, max v₂ u} k G ⋙ _root_.Rep.indFunctor.{max w v₂ u} k φ) :=
    inferInstance
  exact preservesFiniteColimits_of_natIso (repUliftCompIndIso φ)

/-- Algebraic induction along any group homomorphism preserves epimorphisms. -/
instance preservesEpimorphisms_indFunctor :
    (_root_.Rep.indFunctor.{w} k φ).PreservesEpimorphisms :=
  @preservesEpimorphisms_of_preservesColimitsOfShape _ _ _ _ (_root_.Rep.indFunctor.{w} k φ)
    (preservesFiniteColimits_indFunctor φ |>.preservesFiniteColimits WalkingSpan)

end Exact

section Shrink

variable (k : Type u) {G : Type v₁} {H : Type v₂} [CommRing k] [Group G] [Group H]
  {φ : G →* H}

/-- Resized algebraic induction along an injective homomorphism `φ : G →* H`, landing in
`Rep.{w} k H` whenever the right coset space `Quotient (QuotientGroup.rightRel φ.range)` is
`w`-small (independently of the universe of `k`). -/
noncomputable def indShrinkFunctor (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] :
    _root_.Rep.{w} k G ⥤ _root_.Rep.{w} k H where
  obj A :=
    have := Representation.small_indV.{w} A.ρ hφ
    _root_.Rep.of ((_root_.Rep.ind φ A).ρ.shrink.{w})
  map {A B} f :=
    have := Representation.small_indV.{w} A.ρ hφ
    have := Representation.small_indV.{w} B.ρ hφ
    _root_.Rep.ofHom
      (((_root_.Rep.ind φ B).ρ.shrinkEquiv.{w}).symm.toIntertwiningMap.comp
        ((_root_.Rep.indMap φ f).hom.comp
          ((_root_.Rep.ind φ A).ρ.shrinkEquiv.{w}).toIntertwiningMap))
  map_id A := by
    have hid : _root_.Rep.indMap φ (𝟙 A) = 𝟙 (_root_.Rep.ind φ A) :=
      (_root_.Rep.indFunctor k φ).map_id A
    apply _root_.Rep.hom_ext
    refine Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ ?_
    simp [hid]
  map_comp f g := by
    have hcomp : _root_.Rep.indMap φ (f ≫ g) = _root_.Rep.indMap φ f ≫ _root_.Rep.indMap φ g :=
      (_root_.Rep.indFunctor k φ).map_comp f g
    apply _root_.Rep.hom_ext
    refine Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ ?_
    simp [hcomp]

variable {k}

/-- The canonical equivariant linear equivalence between `(indShrinkFunctor k hφ).obj A` and
`Rep.ind φ A`. -/
noncomputable def indShrinkEquiv (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] (A : _root_.Rep.{w} k G) :
    ((indShrinkFunctor.{w} k hφ).obj A).ρ.Equiv (_root_.Rep.ind φ A).ρ :=
  have := Representation.small_indV.{w} A.ρ hφ
  (_root_.Rep.ind φ A).ρ.shrinkEquiv.{w}

/-- `indShrinkEquiv` intertwines `(indShrinkFunctor k hφ).map f` with `Rep.indMap φ f`. -/
theorem indShrinkEquiv_comp_map (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))]
    {A B : _root_.Rep.{w} k G} (f : A ⟶ B) :
    (indShrinkEquiv hφ B).toIntertwiningMap.comp ((indShrinkFunctor.{w} k hφ).map f).hom =
      (_root_.Rep.indMap φ f).hom.comp (indShrinkEquiv hφ A).toIntertwiningMap := by
  refine Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ ?_
  have := Representation.small_indV.{w} A.ρ hφ
  have := Representation.small_indV.{w} B.ρ hφ
  change (indShrinkEquiv hφ B) (((indShrinkFunctor.{w} k hφ).map f).hom x) =
    (_root_.Rep.indMap φ f).hom ((indShrinkEquiv hφ A) x)
  have hmap : ((indShrinkFunctor.{w} k hφ).map f).hom =
      ((_root_.Rep.ind φ B).ρ.shrinkEquiv.{w}).symm.toIntertwiningMap.comp
        ((_root_.Rep.indMap φ f).hom.comp
          ((_root_.Rep.ind φ A).ρ.shrinkEquiv.{w}).toIntertwiningMap) :=
    _root_.Rep.hom_ofHom _
  rw [hmap]
  change (_root_.Rep.ind φ B).ρ.shrinkEquiv.{w}
      (((_root_.Rep.ind φ B).ρ.shrinkEquiv.{w}).symm
        ((_root_.Rep.indMap φ f).hom ((_root_.Rep.ind φ A).ρ.shrinkEquiv.{w} x))) =
    (_root_.Rep.indMap φ f).hom ((_root_.Rep.ind φ A).ρ.shrinkEquiv.{w} x)
  rw [Representation.Equiv.apply_symm_apply]

private noncomputable def indShrinkCompUliftIso (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] :
    indShrinkFunctor.{w} k hφ ⋙ repUliftFunctor.{w, max v₂ u} k H ≅
      _root_.Rep.indFunctor.{w} k φ :=
  NatIso.ofComponents
    (fun A ↦ _root_.Rep.mkIso
      ((Representation.Equiv.mk (ULift.moduleEquiv : ULift.{max v₂ u} _ ≃ₗ[k] _)
        fun _ ↦ LinearMap.ext fun ⟨_⟩ ↦ rfl).trans (indShrinkEquiv hφ A)))
    fun {A B} f ↦ by
      apply _root_.Rep.hom_ext
      ext ⟨x⟩
      exact LinearMap.congr_fun
        (congrArg Representation.IntertwiningMap.toLinearMap (indShrinkEquiv_comp_map hφ f)) x

/-- Resized algebraic induction along an injective homomorphism preserves monomorphisms. -/
theorem preservesMonomorphisms_indShrinkFunctor (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] :
    (indShrinkFunctor.{w} k hφ).PreservesMonomorphisms := by
  constructor
  intro A B f _
  have hmono : Mono ((_root_.Rep.indFunctor.{w} k φ).map f) :=
    (preservesMonomorphisms_indFunctor_of_injective φ hφ).preserves f
  let e := indShrinkCompUliftIso (k := k) hφ
  have hcomp : Mono ((indShrinkFunctor.{w} k hφ ⋙ repUliftFunctor.{w, max v₂ u} k H).map f) := by
    let F := indShrinkFunctor.{w} k hφ ⋙ repUliftFunctor.{w, max v₂ u} k H
    have heq : F.map f = e.hom.app A ≫ (_root_.Rep.indFunctor.{w} k φ).map f ≫ e.inv.app B := by
      rw [← Category.comp_id (F.map f), ← e.hom_inv_id_app B, ← Category.assoc,
        e.hom.naturality f, Category.assoc]
    rw [heq]
    have : Mono (e.hom.app A) := inferInstance
    have : Mono (e.inv.app B) := inferInstance
    infer_instance
  exact (repUliftFunctor.{w, max v₂ u} k H).mono_of_mono_map hcomp

private noncomputable def indShrinkToHom (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))]
    {A : _root_.Rep.{w} k G} {B : _root_.Rep.{w} k H}
    (f : (indShrinkFunctor.{w} k hφ).obj A ⟶ B) :
    A ⟶ (_root_.Rep.resFunctor.{w} φ).obj B :=
  _root_.Rep.ofHom
    ⟨f.hom.toLinearMap ∘ₗ
        (indShrinkEquiv hφ A).symm.toIntertwiningMap.toLinearMap ∘ₗ
        Representation.IndV.mk φ A.ρ 1,
      fun g ↦ LinearMap.ext fun a ↦ by
        conv_lhs =>
          rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
            Representation.IntertwiningMap.toLinearMap_apply,
            Representation.IntertwiningMap.toLinearMap_apply,
            Representation.Equiv.coe_toIntertwiningMap]
        conv_rhs =>
          rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
            Representation.IntertwiningMap.toLinearMap_apply,
            Representation.IntertwiningMap.toLinearMap_apply,
            Representation.Equiv.coe_toIntertwiningMap]
        have h1 : (indShrinkEquiv hφ A).symm
              (Representation.ind φ A.ρ (φ g) (Representation.IndV.mk φ A.ρ 1 a)) =
            ((indShrinkFunctor.{w} k hφ).obj A).ρ (φ g)
              ((indShrinkEquiv hφ A).symm (Representation.IndV.mk φ A.ρ 1 a)) :=
          LinearMap.congr_fun
            ((indShrinkEquiv hφ A).symm.toIntertwiningMap.isIntertwining' (φ g)) _
        have h2 : f.hom (((indShrinkFunctor.{w} k hφ).obj A).ρ (φ g)
              ((indShrinkEquiv hφ A).symm (Representation.IndV.mk φ A.ρ 1 a))) =
            B.ρ (φ g)
              (f.hom ((indShrinkEquiv hφ A).symm (Representation.IndV.mk φ A.ρ 1 a))) :=
          LinearMap.congr_fun (f.hom.isIntertwining' (φ g)) _
        rw [← Representation.ind_apply_map_mk_one, h1, h2]
        rfl⟩

private theorem indShrinkToHom_hom (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))]
    {A : _root_.Rep.{w} k G} {B : _root_.Rep.{w} k H}
    (f : (indShrinkFunctor.{w} k hφ).obj A ⟶ B) (a : A) :
    (indShrinkToHom hφ f).hom a =
      f.hom ((indShrinkEquiv hφ A).symm (Representation.IndV.mk φ A.ρ 1 a)) := by
  have h : (indShrinkToHom hφ f).hom = _ := _root_.Rep.hom_ofHom _
  rw [h]
  rfl

private noncomputable def indShrinkInvHom (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))]
    {A : _root_.Rep.{w} k G} {B : _root_.Rep.{w} k H}
    (g : A ⟶ (_root_.Rep.resFunctor.{w} φ).obj B) :
    (indShrinkFunctor.{w} k hφ).obj A ⟶ B :=
  let liftMap : Representation.IntertwiningMap (_root_.Rep.ind φ A).ρ B.ρ :=
    ⟨Representation.IndV.lift φ g.hom.toLinearMap
        (fun s ↦ LinearMap.ext fun a ↦
          LinearMap.congr_fun (g.hom.isIntertwining' s) a),
      Representation.IndV.lift_comp_ind φ g.hom.toLinearMap _⟩
  let m : Representation.IntertwiningMap ((indShrinkFunctor.{w} k hφ).obj A).ρ B.ρ :=
    liftMap.comp (indShrinkEquiv hφ A).toIntertwiningMap
  _root_.Rep.ofHom m

private theorem indShrinkInvHom_hom (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))]
    {A : _root_.Rep.{w} k G} {B : _root_.Rep.{w} k H}
    (g : A ⟶ (_root_.Rep.resFunctor.{w} φ).obj B) (x : (indShrinkFunctor.{w} k hφ).obj A) :
    (indShrinkInvHom hφ g).hom x =
      Representation.IndV.lift φ g.hom.toLinearMap
        (fun s ↦ LinearMap.ext fun a ↦
          LinearMap.congr_fun (g.hom.isIntertwining' s) a)
        ((indShrinkEquiv hφ A) x) := by
  have h : (indShrinkInvHom hφ g).hom = _ := _root_.Rep.hom_ofHom _
  rw [h]
  rfl

private noncomputable def indShrinkResHomEquiv (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))]
    (A : _root_.Rep.{w} k G) (B : _root_.Rep.{w} k H) :
    ((indShrinkFunctor.{w} k hφ).obj A ⟶ B) ≃
      (A ⟶ (_root_.Rep.resFunctor.{w} φ).obj B) where
  toFun := indShrinkToHom hφ
  invFun := indShrinkInvHom hφ
  left_inv f := by
    apply _root_.Rep.hom_ext
    refine Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := (indShrinkEquiv hφ A).symm.surjective x
    change (indShrinkInvHom hφ (indShrinkToHom hφ f)).hom ((indShrinkEquiv hφ A).symm y) =
      f.hom ((indShrinkEquiv hφ A).symm y)
    rw [indShrinkInvHom_hom, Representation.Equiv.apply_symm_apply]
    let R : Representation.IndV φ A.ρ →ₗ[k] B :=
      f.hom.toLinearMap ∘ₗ (indShrinkEquiv hφ A).symm.toLinearEquiv.toLinearMap
    change _ = R y
    refine LinearMap.congr_fun (Representation.IndV.hom_ext φ A.ρ fun h ↦
      LinearMap.ext fun a ↦ ?_) y
    change Representation.IndV.lift φ (indShrinkToHom hφ f).hom.toLinearMap _
        (Representation.IndV.mk φ A.ρ h a) =
      R (Representation.IndV.mk φ A.ρ h a)
    rw [Representation.IndV.lift_mk]
    dsimp only [R]
    change B.ρ h⁻¹ ((indShrinkToHom hφ f).hom a) =
      f.hom ((indShrinkEquiv hφ A).symm (Representation.IndV.mk φ A.ρ h a))
    have h1 : B.ρ h⁻¹ (f.hom ((indShrinkEquiv hφ A).symm
          (Representation.IndV.mk φ A.ρ 1 a))) =
        f.hom (((indShrinkFunctor.{w} k hφ).obj A).ρ h⁻¹
          ((indShrinkEquiv hφ A).symm (Representation.IndV.mk φ A.ρ 1 a))) :=
      (LinearMap.congr_fun (f.hom.isIntertwining' h⁻¹) _).symm
    have h2 : ((indShrinkFunctor.{w} k hφ).obj A).ρ h⁻¹
          ((indShrinkEquiv hφ A).symm (Representation.IndV.mk φ A.ρ 1 a)) =
        (indShrinkEquiv hφ A).symm
          (Representation.ind φ A.ρ h⁻¹ (Representation.IndV.mk φ A.ρ 1 a)) :=
      (LinearMap.congr_fun
        ((indShrinkEquiv hφ A).symm.toIntertwiningMap.isIntertwining' h⁻¹) _).symm
    rw [indShrinkToHom_hom, h1, h2, Representation.ind_mk, one_mul, inv_inv]
  right_inv g := by
    apply _root_.Rep.hom_ext
    refine Representation.IntertwiningMap.ext <| LinearMap.ext fun a ↦ ?_
    change (indShrinkToHom hφ (indShrinkInvHom hφ g)).hom a = g.hom a
    rw [indShrinkToHom_hom, indShrinkInvHom_hom, Representation.Equiv.apply_symm_apply,
      Representation.IndV.lift_mk, inv_one, map_one]
    rfl

private theorem indShrinkResHomEquiv_symm_apply (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))]
    {A : _root_.Rep.{w} k G} {B : _root_.Rep.{w} k H}
    (g : A ⟶ (_root_.Rep.resFunctor.{w} φ).obj B) (h : H) (a : A) :
    ((indShrinkResHomEquiv hφ A B).symm g).hom
        ((indShrinkEquiv hφ A).symm (Representation.IndV.mk φ A.ρ h a)) =
      B.ρ h⁻¹ (g.hom a) := by
  change (indShrinkInvHom hφ g).hom _ = _
  rw [indShrinkInvHom_hom, Representation.Equiv.apply_symm_apply, Representation.IndV.lift_mk]
  rfl

private theorem indShrinkFunctor_map_symm (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))]
    {A B : _root_.Rep.{w} k G} (f : A ⟶ B) (y : Representation.IndV φ A.ρ) :
    ((indShrinkFunctor.{w} k hφ).map f).hom ((indShrinkEquiv hφ A).symm y) =
      (indShrinkEquiv hφ B).symm ((_root_.Rep.indMap φ f).hom y) := by
  apply (indShrinkEquiv hφ B).injective
  have hcomp := LinearMap.congr_fun
    (congrArg Representation.IntertwiningMap.toLinearMap (indShrinkEquiv_comp_map hφ f))
    ((indShrinkEquiv hφ A).symm y)
  simpa using hcomp

variable (k) in
/-- **Frobenius reciprocity for resized induction in `Rep.{w}`**: `indShrinkFunctor.{w} k hφ` is
left adjoint to `Rep.resFunctor.{w} φ` whenever `Quotient (QuotientGroup.rightRel φ.range)` is
`w`-small (independently of the universe of `k`). -/
noncomputable def indShrinkResAdjunction (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] :
    indShrinkFunctor.{w} k hφ ⊣ _root_.Rep.resFunctor.{w} φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv A B := indShrinkResHomEquiv hφ A B
      homEquiv_naturality_left_symm {A₁ A₂ B} f g := by
        apply _root_.Rep.hom_ext
        refine Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ ?_
        obtain ⟨y, rfl⟩ := (indShrinkEquiv hφ A₁).symm.surjective x
        let L₁ : Representation.IndV φ A₁.ρ →ₗ[k] B :=
          ((indShrinkResHomEquiv hφ A₂ B).symm g).hom.toLinearMap ∘ₗ
            ((indShrinkFunctor.{w} k hφ).map f).hom.toLinearMap ∘ₗ
            (indShrinkEquiv hφ A₁).symm.toIntertwiningMap.toLinearMap
        let L₂ : Representation.IndV φ A₁.ρ →ₗ[k] B :=
          ((indShrinkResHomEquiv hφ A₁ B).symm (f ≫ g)).hom.toLinearMap ∘ₗ
            (indShrinkEquiv hφ A₁).symm.toIntertwiningMap.toLinearMap
        have hL : L₁ = L₂ := Representation.IndV.hom_ext φ A₁.ρ fun h ↦ LinearMap.ext fun a ↦ by
          dsimp only [L₁, L₂]
          conv_lhs => rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
          conv_rhs => rw [LinearMap.comp_apply, LinearMap.comp_apply]
          simp only [Representation.IntertwiningMap.toLinearMap_apply,
            Representation.Equiv.coe_toIntertwiningMap]
          rw [indShrinkFunctor_map_symm, _root_.Rep.indMap_hom_mk,
            indShrinkResHomEquiv_symm_apply, indShrinkResHomEquiv_symm_apply]
          rfl
        exact (LinearMap.congr_fun hL y).symm
      homEquiv_naturality_right {A B₁ B₂} f g := rfl }

/-- Unit of `indShrinkResAdjunction` evaluated at `a : A`. -/
theorem indShrinkResAdjunction_unit_app_hom_apply (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))]
    (A : _root_.Rep.{w} k G) (a : A) :
    ((indShrinkResAdjunction.{w} k hφ).unit.app A).hom a =
      (indShrinkEquiv hφ A).symm (Representation.IndV.mk φ A.ρ 1 a) := by
  dsimp [indShrinkResAdjunction, Adjunction.mkOfHomEquiv, indShrinkResHomEquiv]
  rfl

/-- Counit of `indShrinkResAdjunction` evaluated at an induced generator. -/
theorem indShrinkResAdjunction_counit_app_hom_apply (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))]
    (B : _root_.Rep.{w} k H) (h : H) (b : B) :
    ((indShrinkResAdjunction.{w} k hφ).counit.app B).hom
        ((indShrinkEquiv hφ ((_root_.Rep.resFunctor.{w} φ).obj B)).symm
          (Representation.IndV.mk φ (B.ρ.comp φ) h b)) =
      B.ρ h⁻¹ b := by
  dsimp [indShrinkResAdjunction, Adjunction.mkOfHomEquiv]
  exact indShrinkResHomEquiv_symm_apply hφ (𝟙 ((_root_.Rep.resFunctor.{w} φ).obj B)) h b

/-- Restriction along an injective homomorphism with `w`-small right coset space preserves
injective objects in `Rep.{w}` (independently of the universe of `k`). -/
theorem preservesInjectiveObjects_resFunctor_of_small_quotient (hφ : Function.Injective φ)
    [Small.{w} (Quotient (QuotientGroup.rightRel φ.range))] :
    (_root_.Rep.resFunctor.{w} φ :
      _root_.Rep.{w} k H ⥤ _root_.Rep.{w} k G).PreservesInjectiveObjects :=
  have := preservesMonomorphisms_indShrinkFunctor (k := k) hφ
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (indShrinkResAdjunction.{w} k hφ)

/-- Restriction along an injective homomorphism `φ : G →* H` preserves injective objects in
`Rep.{w}` whenever `H` is `w`-small (independently of the universe of `k`). -/
theorem preservesInjectiveObjects_resFunctor (hφ : Function.Injective φ) [Small.{w} H] :
    (_root_.Rep.resFunctor.{w} φ :
      _root_.Rep.{w} k H ⥤ _root_.Rep.{w} k G).PreservesInjectiveObjects :=
  have : Small.{w} (Quotient (QuotientGroup.rightRel φ.range)) := small_quotient _
  preservesInjectiveObjects_resFunctor_of_small_quotient hφ

end Shrink

section Subgroup

variable {k : Type u} {G : Type v₁} [CommRing k] [Group G] (S : Subgroup G)

/-- Algebraic induction from a subgroup preserves homology. -/
instance preservesHomology_indFunctor_subtype :
    (_root_.Rep.indFunctor.{w} k S.subtype).PreservesHomology :=
  preservesHomology_indFunctor_of_injective S.subtype Subtype.coe_injective

/-- Algebraic induction from a subgroup preserves finite limits. -/
instance preservesFiniteLimits_indFunctor_subtype :
    PreservesFiniteLimits (_root_.Rep.indFunctor.{w} k S.subtype) :=
  preservesFiniteLimits_indFunctor_of_injective S.subtype Subtype.coe_injective

/-- Algebraic induction from a subgroup preserves monomorphisms. -/
instance preservesMonomorphisms_indFunctor_subtype :
    (_root_.Rep.indFunctor.{w} k S.subtype).PreservesMonomorphisms :=
  preservesMonomorphisms_indFunctor_of_injective S.subtype Subtype.coe_injective

/-- Restriction to a subgroup preserves injective objects in `Rep.{w}` whenever `G` is `w`-small
(in particular in every universe `w = max w' v₁ u`, and in `Rep.{0}` for `G : Type 0` over any ring
`k`). -/
instance preservesInjectiveObjects_resFunctor_subtype [Small.{w} G] :
    (_root_.Rep.resFunctor.{w} S.subtype :
      _root_.Rep.{w} k G ⥤ _root_.Rep.{w} k S).PreservesInjectiveObjects :=
  preservesInjectiveObjects_resFunctor Subtype.coe_injective

end Subgroup

end Rep

end TauCeti
