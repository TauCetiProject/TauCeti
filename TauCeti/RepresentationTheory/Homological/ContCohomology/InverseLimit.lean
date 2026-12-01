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

For jointly continuous actions, `TauCeti.ContCohomology.continuousCochainsInverseLimitEquiv`
identifies the inhomogeneous cochains with families of cochains compatible with every transition
map. The coordinate differential formula uses `TopRep.continuousInhomogeneousCochainsD_apply`.

This is the cochain comparison underlying the inverse-limit discussion in K. Rubin,
*Euler Systems*, Appendix B, §2. We use Mathlib's homogeneous cochains, constructed by iterated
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

namespace TauCeti.ContCohomology

open scoped Topology

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [TopologicalSpace G]
  {J : Type (max v w)} [Category.{t₁} J]

section
variable [Monoid G] {F : J ⥤ TopRep.{max v w} R G}

local notation "U" => (TopRep.toActionTopModFunc (k := R) (G := G) ⋙
  Action.forget (TopModuleCat R) G) ⋙ forget₂ (TopModuleCat R) TopCat

omit [TopologicalSpace G] in
/-- A map into the vertex of a limit cone `c` of topological representations is continuous if
and only if all its composites with the projections are continuous. -/
theorem _root_.CategoryTheory.Limits.IsLimit.continuous_iff_forall_continuous_comp_π {c : Cone F}
    (hc : IsLimit c) {X : Type*} [TopologicalSpace X] {f : X → c.pt.V} :
    Continuous f ↔ ∀ j, Continuous ((c.π.app j).hom ∘ f) := by
  have ht : IsLimit ((U).mapCone c) := isLimitOfPreserves U hc
  have htop : (inferInstance : TopologicalSpace c.pt.V) =
      ⨅ j, TopologicalSpace.induced (c.π.app j).hom inferInstance :=
    TopCat.induced_of_isLimit _ ht
  exact (Iff.of_eq (congrArg (fun t ↦ Continuous[_, t] f) htop)).trans
    (continuous_iInf_rng.trans (forall_congr' fun j ↦ continuous_induced_rng))

/-- A limit of topological representations with jointly continuous actions has jointly continuous
action: continuity can be tested after each projection of the limit cone `c`. -/
theorem _root_.CategoryTheory.Limits.IsLimit.continuous_action {c : Cone F}
    (hc : IsLimit c) (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2) :
    Continuous fun p : G × c.pt.V ↦ c.pt.ρ p.1 p.2 := by
  apply hc.continuous_iff_forall_continuous_comp_π.2
  intro j
  have heq (p : G × c.pt.V) :
      (c.π.app j).hom (c.pt.ρ p.1 p.2) = (F.obj j).ρ p.1 ((c.π.app j).hom p.2) :=
    TopRep.hom_comm_apply (c.π.app j) p.1 p.2
  have hp : Continuous fun p : G × c.pt.V ↦ (p.1, (c.π.app j).hom p.2) :=
    continuous_fst.prodMk ((c.π.app j).hom.continuous.comp continuous_snd)
  simpa only [Function.comp_def, heq] using (hF j).comp hp

/-- For a limit cone `c` of representations, continuous inhomogeneous `n`-cochains in its
vertex are equivalent to families of continuous cochains compatible with the transition maps. -/
def continuousCochainsInverseLimitEquiv {c : Cone F} (hc : IsLimit c) (n : ℕ) :
    C(Fin n → G, c.pt.V) ≃
      {s : ∀ j, C(Fin n → G, (F.obj j).V) //
        ∀ ⦃i j⦄ (a : i ⟶ j) (g : Fin n → G), (F.map a).hom (s i g) = s j g} :=
  Equiv.ofBijective
    (fun f ↦ ⟨fun j ↦ ⟨(c.π.app j).hom ∘ f, (c.π.app j).hom.continuous.comp f.continuous⟩,
      fun {i j} a g ↦ congrArg (fun m : c.pt ⟶ F.obj j ↦ m.hom (f g)) (c.w a)⟩)
    (by
      have ht : IsLimit ((U).mapCone c) := isLimitOfPreserves U hc
      let V : TopCat.{max v w} ⥤ Type (max v w) := forget _
      let hs := isLimitOfPreserves V ht
      let e := Types.isLimitEquivSections hs
      constructor
      · intro f f' h
        ext g
        apply e.injective
        exact Subtype.ext (funext fun j ↦ congrArg (fun s ↦ s.val j g) h)
      · intro s
        let x (g : Fin n → G) : ((F ⋙ U) ⋙ V).sections :=
          ⟨fun j ↦ s.val j g, fun a ↦ s.property a g⟩
        let lift : (Fin n → G) → c.pt.V := fun g ↦ e.symm (x g)
        have hcoord (j : J) (g : Fin n → G) : (c.π.app j).hom (lift g) = s.val j g :=
          Types.isLimitEquivSections_symm_apply hs (x g) j
        have hcont : Continuous lift := hc.continuous_iff_forall_continuous_comp_π.2
          fun j ↦ by
            have hcomp : (c.π.app j).hom ∘ lift = ⇑(s.val j) := funext (hcoord j)
            rw [hcomp]
            exact (s.val j).continuous
        exact ⟨⟨lift, hcont⟩, Subtype.ext (funext fun j ↦ ContinuousMap.ext (hcoord j))⟩)

/-- The comparison `continuousCochainsInverseLimitEquiv` takes coordinates by projecting
cochain values. -/
@[simp]
theorem continuousCochainsInverseLimitEquiv_apply {c : Cone F} (hc : IsLimit c) (n : ℕ)
    (f : C(Fin n → G, c.pt.V)) (j : J) (g : Fin n → G) :
    (continuousCochainsInverseLimitEquiv hc n f).val j g = (c.π.app j).hom (f g) := by
  rfl

end

variable [Group G] {F : J ⥤ TopRep.{max v w} R G}

/-- Under `continuousCochainsInverseLimitEquiv`, the inhomogeneous coboundary on the limit
is the stagewise inhomogeneous coboundary. -/
theorem continuousCochains_inverseLimit_differential [IsTopologicalGroup G] {c : Cone F}
    (hc : IsLimit c) (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2)
    (n : ℕ) (f : C(Fin n → G, c.pt.V)) (j : J) :
    (continuousCochainsInverseLimitEquiv hc (n + 1)
      (continuousInhomogeneousCochainsD c.pt (hc.continuous_action hF) n f)).val j =
    continuousInhomogeneousCochainsD (F.obj j) (hF j) n
      ((continuousCochainsInverseLimitEquiv hc n f).val j) := by
  ext g
  simp only [continuousCochainsInverseLimitEquiv_apply, continuousInhomogeneousCochainsD_apply,
    map_add, map_sum, map_zsmul]
  exact congrArg (· + _) (TopRep.hom_comm_apply (c.π.app j) (g 0) (f (Fin.tail g)))

end TauCeti.ContCohomology
