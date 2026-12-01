/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Basic
public import TauCeti.RepresentationTheory.Continuous.TopRep.Limits
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Continuous cochains into inverse limits

Over any topological group, the canonical homogeneous continuous cochain functor preserves
limits of diagrams whose object type is small in the group universe, with no restriction on
the morphism universe. In particular, continuous cochains into an inverse limit
are the inverse limit of continuous cochains, with the comparison commuting with projections
and differentials. The instance
`continuousCochainsFunctorCompForget_preservesLimitsOfSize` gives the same preservation after
forgetting the cochain topologies, under the same size bound.
Use `CategoryTheory.Limits.preservesLimitIso` for the comparison and
`CategoryTheory.Limits.preservesLimitIso_hom_π` for its projections.

`IsLimit.continuousInhomogeneousCochainsInverseLimitEquiv` identifies the inhomogeneous cochain
of the limit with the submodule of families compatible with every transition map, using the
underlying-space projections.
`IsLimit.continuousInhomogeneousCochainsInverseLimitEquiv_continuousInhomogeneousCochainsD`
states that this equivalence sends the limit coboundary to the stagewise coboundaries.
When the stage actions are jointly continuous, `IsLimit.continuous_action_comp` gives joint
continuity of the limit action, so the limit coboundary is defined.

Both comparisons underlie the inverse-limit discussion in K. Rubin, *Euler Systems*, Appendix B,
§2. The inhomogeneous equivalence and its coboundary rule give the cochain comparison
`Cⁱ(G,T) = lim Cⁱ(G,Tₙ)` with stagewise differentials, using the cochains of Definition 2.1.
The homogeneous comparison uses Mathlib's homogeneous cochains, constructed by iterated
coinduction and invariants, and preservation of limits by compact-open mapping spaces.
The degree functors of the coinduced resolution, packaged as `TopRep.resolutionFunctor`,
preserve limits of diagrams whose object type is small in their carrier universe `max v w`,
the maximum of the group and caller carrier universes, again with no restriction on the
morphism universe.
-/

public section

noncomputable section

open CategoryTheory Limits TopRep

universe u v w t₁ t₂ w₁ w₂

namespace TopRep

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Each degree of the coinduced resolution preserves limits of diagrams whose object type
is small in the carrier universe `max v w`, with no restriction on the morphism universe. -/
instance resolutionFunctor_preservesLimitsOfSize [UnivLE.{t₂, max v w}] (n : ℕ) :
    PreservesLimitsOfSize.{t₁, t₂} (resolutionFunctor.{u, v, w} R G n) := by
  induction n with
  | zero =>
    have e : 𝟭 (TopRep.{max v w} R G) ≅ resolutionFunctor R G 0 :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
        -- In degree zero the resolution and its map are the original representation and map.
        change f ≫ 𝟙 _ = 𝟙 _ ≫ f
        simp only [Category.comp_id, Category.id_comp])
    exact preservesLimits_of_natIso e
  | succ n ih =>
    have := ih
    have e : resolutionFunctor R G n ⋙ coind₁Functor R G ≅
        resolutionFunctor R G (n + 1) :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
        let g := _root_.ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) f n
        -- Expose the map of the coinduction abbrev and the successor resolution map.
        change ofHom (ContRepresentation.coind₁Map g.hom) ≫ 𝟙 _ =
          𝟙 _ ≫ ofHom (ContRepresentation.coind₁ResMap (ContinuousMonoidHom.id G) g.hom)
        simp only [Category.comp_id, Category.id_comp]
        exact (congrArg ofHom (ContRepresentation.coind₁ResMap_id _)).symm)
    exact preservesLimits_of_natIso e

end TopRep

namespace TauCeti.ContinuousCohomology

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Degree `n` homogeneous continuous cochains are the invariants of degree `n + 1` of the
coinduced resolution. The component objects are definitionally equal. -/
def resolutionFunctorCompInvariantsIso (n : ℕ) :
    resolutionFunctor R G (n + 1) ⋙ invariantsFunctor R G ≅
      continuousCochainsFunctor R G ⋙ HomologicalComplex.eval _ _ n :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    -- Expose the common degree component so simplification can compute the cochain map.
    change (invariantsFunctor R G).map ((resolutionFunctor R G (n + 1)).map f) ≫ 𝟙 _ =
      𝟙 _ ≫ ((continuousCochainsFunctor R G).map f).f n
    simp only [resolutionFunctor_map, continuousCochainsFunctor_map,
      ← mapHomologicalComplex_map_shiftedResolutionMap,
      Functor.mapHomologicalComplex_map_f, shiftedResolutionMap_f]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

-- The component equations are named rewrites because simplifying their identities across the
-- definitionally equal carriers prevents generic iso cancellation in importing modules.
/-- The degree comparison acts as the identity on the common invariant-vector module. -/
theorem resolutionFunctorCompInvariantsIso_hom_app (n : ℕ) (X : TopRep R G) :
    (resolutionFunctorCompInvariantsIso R G n).hom.app X = 𝟙 _ := (rfl)

/-- The inverse degree comparison acts as the identity on the common invariant-vector module. -/
theorem resolutionFunctorCompInvariantsIso_inv_app (n : ℕ) (X : TopRep R G) :
    (resolutionFunctorCompInvariantsIso R G n).inv.app X = 𝟙 _ := (rfl)

/-- Canonical homogeneous continuous cochains preserve limits of diagrams whose object type
is small in the group universe, with no restriction on the morphism universe. -/
instance continuousCochainsFunctor_preservesLimitsOfSize [UnivLE.{w₂, v}] :
    PreservesLimitsOfSize.{w₁, w₂} (continuousCochainsFunctor R G) where
  preservesLimitsOfShape {_J} _ := HomologicalComplex.preservesLimitsOfShape_of_eval _ fun n ↦
    preservesLimitsOfShape_of_natIso (resolutionFunctorCompInvariantsIso R G n)

/-- Canonical homogeneous continuous cochains preserve small limits. -/
instance continuousCochainsFunctor_preservesLimits :
    PreservesLimits (continuousCochainsFunctor R G) :=
  continuousCochainsFunctor_preservesLimitsOfSize R G

/-- After forgetting their topologies, continuous cochains preserve limits of diagrams whose
object type is small in the group universe, with no restriction on the morphism universe. -/
instance continuousCochainsFunctorCompForget_preservesLimitsOfSize [UnivLE.{w₂, v}] :
    PreservesLimitsOfSize.{w₁, w₂} (continuousCochainsFunctor R G ⋙
      (forget₂ (TopModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex
        (ComplexShape.up ℕ)) where
  preservesLimitsOfShape {J} _ := by
    let : HasLimitsOfSize.{w₁, w₂} (ModuleCat.{v} R) := ModuleCat.hasLimitsOfSize
    apply HomologicalComplex.preservesLimitsOfShape_of_eval
    intro n
    -- Evaluation of a mapped complex is definitionally evaluation followed by the module functor.
    change PreservesLimitsOfShape J
      ((continuousCochainsFunctor R G ⋙ HomologicalComplex.eval _ _ n) ⋙
        forget₂ (TopModuleCat.{v} R) (ModuleCat.{v} R))
    infer_instance

end TauCeti.ContinuousCohomology

namespace CategoryTheory.Limits.IsLimit

open scoped Topology

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [TopologicalSpace G]

section
variable [Monoid G] {J : Type w} [Category.{t₁} J] {F : J ⥤ TopRep.{w} R G}

local notation "U" => TopRep.forgetToTopCat R G

/-- Families of continuous inhomogeneous `n`-cochains compatible with the transition maps of `F`. -/
def _root_.CategoryTheory.Functor.continuousInhomogeneousCochainsSections
    (F : J ⥤ TopRep.{w} R G) (n : ℕ) :
    Submodule R (∀ j, C(Fin n → G, (F.obj j).V)) where
  carrier := {s | ∀ ⦃i j⦄ (a : i ⟶ j) (g : Fin n → G), (F.map a).hom (s i g) = s j g}
  zero_mem' := fun {_ _} a _ ↦ map_zero (F.map a).hom
  add_mem' {s t} hs ht := fun {i _} a g ↦
    (map_add (F.map a).hom (s i g) (t i g)).trans (congrArg₂ (· + ·) (hs a g) (ht a g))
  smul_mem' r {s} hs := fun {i _} a g ↦
    (map_smul (F.map a).hom r (s i g)).trans (congrArg (r • ·) (hs a g))

/-- Membership in `F.continuousInhomogeneousCochainsSections n` is pointwise compatibility. -/
@[simp]
theorem _root_.CategoryTheory.Functor.mem_continuousInhomogeneousCochainsSections
    (F : J ⥤ TopRep.{w} R G) (n : ℕ) {s : ∀ j, C(Fin n → G, (F.obj j).V)} :
    s ∈ F.continuousInhomogeneousCochainsSections n ↔
      ∀ ⦃i j⦄ (a : i ⟶ j) (g : Fin n → G), (F.map a).hom (s i g) = s j g :=
  Iff.rfl

/-- For a limit cone `c` of representations, continuous inhomogeneous `n`-cochains in its
vertex are linearly equivalent to compatible families of continuous cochains. -/
def continuousInhomogeneousCochainsInverseLimitEquiv {c : Cone F} (hc : IsLimit c) (n : ℕ) :
    C(Fin n → G, c.pt.V) ≃ₗ[R] F.continuousInhomogeneousCochainsSections n where
  toEquiv := Equiv.ofBijective
    (fun f ↦ ⟨fun j ↦ ⟨(c.π.app j).hom ∘ f, (c.π.app j).hom.continuous.comp f.continuous⟩,
      (F.mem_continuousInhomogeneousCochainsSections n).2 fun {i j} a g ↦
        congrArg (fun m : c.pt ⟶ F.obj j ↦ m.hom (f g)) (c.w a)⟩)
    (by
      have ht := isLimitOfPreserves U hc
      let V : TopCat.{w} ⥤ Type w := forget _
      let hs := isLimitOfPreserves V ht
      let e := Types.isLimitEquivSections hs
      have hmap {A B : TopRep.{w} R G} (φ : A ⟶ B) (y : A.V) :
          ((forget TopCat).map ((U).map φ)) y = φ.hom y := by
        simp only [ConcreteCategory.hom_ofHom]
        exact TopRep.forgetToTopCat_map_apply φ y
      constructor
      · intro f f' h
        ext g
        apply e.injective
        refine Subtype.ext (funext fun j ↦ ?_)
        have hsection (y : c.pt.V) : (e y).val j = (c.π.app j).hom y :=
          (Types.isLimitEquivSections_apply hs j y).trans (hmap (c.π.app j) y)
        rw [hsection (f g), hsection (f' g)]
        exact congrArg (fun s ↦ s.val j g) h
      · intro s
        let x (g : Fin n → G) : ((F ⋙ U) ⋙ V).sections :=
          ⟨fun j ↦ s.val j g, fun {i _} a ↦ (hmap (F.map a) (s.val i g)).trans (s.property a g)⟩
        let lift : (Fin n → G) → c.pt.V := fun g ↦ e.symm (x g)
        have hcoord (j : J) (g : Fin n → G) : (c.π.app j).hom (lift g) = s.val j g :=
          (hmap (c.π.app j) (lift g)).symm.trans (Types.isLimitEquivSections_symm_apply hs (x g) j)
        have hcont : Continuous lift := ht.continuous_iff_forall_continuous_comp_π.2 fun j ↦
          (s.val j).continuous.congr fun g ↦
            (hcoord j g).symm.trans (TopRep.forgetToTopCat_map_apply (c.π.app j) (lift g)).symm
        exact ⟨⟨lift, hcont⟩, Subtype.ext (funext fun j ↦ ContinuousMap.ext (hcoord j))⟩)
  map_add' f f' := Subtype.ext (funext fun j ↦ ContinuousMap.ext fun g ↦
    map_add (c.π.app j).hom (f g) (f' g))
  map_smul' r f := Subtype.ext (funext fun j ↦ ContinuousMap.ext fun g ↦
    map_smul (c.π.app j).hom r (f g))

/-- The comparison `continuousInhomogeneousCochainsInverseLimitEquiv` takes coordinates by
projecting cochain values. -/
@[simp]
theorem continuousInhomogeneousCochainsInverseLimitEquiv_apply {c : Cone F} (hc : IsLimit c) (n : ℕ)
    (f : C(Fin n → G, c.pt.V)) (j : J) (g : Fin n → G) :
    (continuousInhomogeneousCochainsInverseLimitEquiv hc n f).val j g = (c.π.app j).hom (f g) := by
  rfl

/-- Projecting the cochain reconstructed from compatible sections recovers the given value. -/
@[simp]
theorem continuousInhomogeneousCochainsInverseLimitEquiv_symm_apply {c : Cone F}
    (hc : IsLimit c) (n : ℕ)
    (s : F.continuousInhomogeneousCochainsSections n) (j : J) (g : Fin n → G) :
    TopRep.Hom.hom (A := c.pt) (c.π.app j)
      ((hc.continuousInhomogeneousCochainsInverseLimitEquiv n).symm s g) = s.val j g := by
  rw [← hc.continuousInhomogeneousCochainsInverseLimitEquiv_apply, LinearEquiv.apply_symm_apply]

end

variable [Group G] {J : Type (max v w)} [Category.{t₁} J] {F : J ⥤ TopRep.{max v w} R G}

/-- Under `continuousInhomogeneousCochainsInverseLimitEquiv`, the inhomogeneous coboundary on
the limit is the stagewise inhomogeneous coboundary. To simplify with this rule, supply the stage
continuity hypothesis with `simp (disch := assumption)`. -/
@[simp]
theorem continuousInhomogeneousCochainsInverseLimitEquiv_continuousInhomogeneousCochainsD
    [IsTopologicalGroup G] {c : Cone F}
    (hc : IsLimit c) (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2)
    (n : ℕ) (f : C(Fin n → G, c.pt.V)) (j : J) :
    (continuousInhomogeneousCochainsInverseLimitEquiv hc (n + 1)
      (continuousInhomogeneousCochainsD c.pt (hc.continuous_action_comp (f := id) hF) n f)).val j =
    continuousInhomogeneousCochainsD (F.obj j) (hF j) n
      ((continuousInhomogeneousCochainsInverseLimitEquiv hc n f).val j) := by
  ext g
  simp only [continuousInhomogeneousCochainsInverseLimitEquiv_apply,
    continuousInhomogeneousCochainsD_apply,
    map_add, map_sum, map_zsmul]
  exact congrArg (· + _) (TopRep.hom_comm_apply (c.π.app j) (g 0) (f (Fin.tail g)))

end CategoryTheory.Limits.IsLimit
