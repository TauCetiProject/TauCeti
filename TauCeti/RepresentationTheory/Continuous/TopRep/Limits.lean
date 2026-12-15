/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.Products
public import TauCeti.Topology.Category.TopCat.MappingSpace
public import Mathlib.Topology.Category.TopCat.ULift

/-!
# Limits of topological representations and of coinduced representations

The forgetful functor from topological representations to types preserves limits of diagrams
whose object type is small in the carrier universe (`TopRep.forget_preservesLimitsOfSize`), so
a point of a limit is determined by its projections and every compatible family of points comes
from one. The topology of a limit is induced by its projections
(`TopRep.continuous_iff_of_isLimit`). Hence a compatible family of continuous maps into the
representations of the diagram lifts to a continuous map into the limit
(`TopRep.continuousMapLiftOfIsLimit`), linearly in a parameter
(`TopRep.linearMapLiftOfIsLimit`), and a limit of representations with jointly continuous
action maps has a jointly continuous action map (`TopRep.continuous_ρ_of_isLimit`).

For any topological group, `coind₁Functor` preserves limits of diagrams whose object type is
small in the source representation's carrier universe, with no restriction on the morphism
universe. Its underlying topological space is a compact-open mapping space, which preserves
limits for R₁ source spaces.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u v w t₁ t₂

namespace TopRep

/-! ### Points and topology of a limit -/

section Underlying

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v} [Monoid G]

/-- The underlying topological space of a topological representation, as a functor. -/
private abbrev forgetTopCat : TopRep.{w} R G ⥤ TopCat.{w} :=
  toActionTopModFunc ⋙ Action.forget (TopModuleCat.{w} R) G ⋙ forget₂ (TopModuleCat.{w} R) TopCat

/-- Forgetting to topological spaces and then to types is forgetting to types. -/
private def forgetTopCatCompForgetIso :
    forgetTopCat.{u, v, w} (R := R) (G := G) ⋙ forget TopCat ≅ forget (TopRep.{w} R G) :=
  -- Both functors send a representation to its carrier and a morphism to its underlying function.
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- The underlying topological space of a limit is the limit of the underlying spaces. -/
private theorem forgetTopCat_preservesLimitsOfSize [UnivLE.{t₂, w}] :
    PreservesLimitsOfSize.{t₁, t₂} (forgetTopCat.{u, v, w} (R := R) (G := G)) where
  preservesLimitsOfShape {_J} _ := by
    let : HasLimitsOfSize.{t₁, t₂} (ModuleCat.{w} R) := ModuleCat.hasLimitsOfSize
    infer_instance

/-- The underlying set of a limit of topological representations is the limit of the underlying
sets, for diagrams whose object type is small in the carrier universe. Thus a point of a limit is
determined by its projections (`CategoryTheory.Limits.Concrete.isLimit_ext`), and the points are
the compatible families of points (`CategoryTheory.Limits.Types.isLimitEquivSections`). -/
instance forget_preservesLimitsOfSize [UnivLE.{t₂, w}] :
    PreservesLimitsOfSize.{t₁, t₂} (forget (TopRep.{w} R G)) where
  preservesLimitsOfShape {_J} _ :=
    have := forgetTopCat_preservesLimitsOfSize.{u, v, w, t₁, t₂} (R := R) (G := G)
    preservesLimitsOfShape_of_natIso forgetTopCatCompForgetIso

variable {J : Type t₂} [Category.{t₁} J] {F : J ⥤ TopRep.{w} R G} {c : Cone F}

/-- **The topology of a limit is induced by its projections.** A map into the point of a limit
cone of topological representations is continuous if and only if its composites with all the
projections are continuous. -/
theorem continuous_iff_of_isLimit [UnivLE.{t₂, w}] (hc : IsLimit c) {Y : Type*}
    [TopologicalSpace Y] {f : Y → c.pt.V} :
    Continuous f ↔ ∀ j, Continuous fun y ↦ (c.π.app j).hom (f y) := by
  refine ⟨fun hf j ↦ (c.π.app j).hom.continuous.comp hf, fun hf ↦ ?_⟩
  have := forgetTopCat_preservesLimitsOfSize.{u, v, w, t₁, t₂} (R := R) (G := G)
  -- The underlying topological space of a representation carries, by definition, the topology of
  -- its carrier, so Mathlib's description of the topology of a limit in `TopCat` applies to it.
  have h : (inferInstance : TopologicalSpace c.pt.V) =
      ⨅ j, .induced (c.π.app j).hom (inferInstance : TopologicalSpace (F.obj j).V) :=
    TopCat.induced_of_isLimit _ (isLimitOfPreserves forgetTopCat hc)
  have : @Continuous _ _ _ (⨅ j, TopologicalSpace.induced (c.π.app j).hom inferInstance) f :=
    continuous_iInf_rng.2 fun j ↦ continuous_induced_rng.2 (hf j)
  exact (congrArg (@Continuous Y c.pt.V _ · f) h).mpr this

/-- The point of a limit with prescribed compatible projections, through
`CategoryTheory.Limits.Types.isLimitEquivSections`. -/
private def liftOfIsLimit [UnivLE.{t₂, w}] (hc : IsLimit c) (x : ∀ j, (F.obj j).V)
    (hx : ∀ ⦃i j⦄ (u : i ⟶ j), (F.map u).hom (x i) = x j) : c.pt.V :=
  (Types.isLimitEquivSections (isLimitOfPreserves (forget _) hc)).symm ⟨x, fun u ↦ hx u⟩

private theorem π_liftOfIsLimit [UnivLE.{t₂, w}] (hc : IsLimit c) (x : ∀ j, (F.obj j).V)
    (hx : ∀ ⦃i j⦄ (u : i ⟶ j), (F.map u).hom (x i) = x j) (j : J) :
    (c.π.app j).hom (liftOfIsLimit hc x hx) = x j :=
  Types.isLimitEquivSections_symm_apply (isLimitOfPreserves (forget _) hc) _ j

/-- **Continuous maps into a limit.** A family of continuous maps `Y → F j` compatible with the
transition maps of `F` lifts to a continuous map `Y → c.pt` into the point of a limit cone, whose
composites with the projections are the given maps (`TopRep.π_continuousMapLiftOfIsLimit`). This is
the introduction rule matching `TopRep.continuous_iff_of_isLimit`. -/
def continuousMapLiftOfIsLimit [UnivLE.{t₂, w}] (hc : IsLimit c) {Y : Type*}
    [TopologicalSpace Y] (f : ∀ j, C(Y, (F.obj j).V))
    (hf : ∀ ⦃i j⦄ (u : i ⟶ j) y, (F.map u).hom (f i y) = f j y) : C(Y, c.pt.V) where
  toFun y := liftOfIsLimit hc (fun j ↦ f j y) fun _ _ u ↦ hf u y
  continuous_toFun := (continuous_iff_of_isLimit hc).2 fun j ↦
    (f j).continuous.congr fun y ↦
      (π_liftOfIsLimit hc (fun j ↦ f j y) (fun _ _ u ↦ hf u y) j).symm

/-- The projections of `TopRep.continuousMapLiftOfIsLimit` are the prescribed continuous maps. -/
@[simp]
theorem π_continuousMapLiftOfIsLimit [UnivLE.{t₂, w}] (hc : IsLimit c) {Y : Type*}
    [TopologicalSpace Y] (f : ∀ j, C(Y, (F.obj j).V))
    (hf : ∀ ⦃i j⦄ (u : i ⟶ j) y, (F.map u).hom (f i y) = f j y) (j : J) (y : Y) :
    Hom.hom (A := c.pt) (c.π.app j) (continuousMapLiftOfIsLimit hc f hf y) = f j y :=
  π_liftOfIsLimit hc (fun j ↦ f j y) (fun _ _ u ↦ hf u y) j

/-- **Linear families of continuous maps into a limit.** A linear map into continuous maps
`Y → F j` for each `j`, compatible with the transition maps of `F`, lifts to a linear map into
continuous maps `Y → c.pt`, through `TopRep.continuousMapLiftOfIsLimit`. Its composites with the
projections are the given maps (`TopRep.π_linearMapLiftOfIsLimit`). -/
def linearMapLiftOfIsLimit [UnivLE.{t₂, w}] (hc : IsLimit c) {Y : Type*}
    [TopologicalSpace Y] {M : Type*} [AddCommGroup M] [Module R M]
    (π : ∀ j, M →ₗ[R] C(Y, (F.obj j).V))
    (hπ : ∀ m ⦃i j⦄ (u : i ⟶ j) y, (F.map u).hom (π i m y) = π j m y) :
    M →ₗ[R] C(Y, c.pt.V) where
  toFun m := continuousMapLiftOfIsLimit hc (fun j ↦ π j m) (hπ m)
  map_add' m m' := ContinuousMap.ext fun y ↦ Concrete.isLimit_ext _ hc _ _ fun j ↦ by simp
  map_smul' r m := ContinuousMap.ext fun y ↦ Concrete.isLimit_ext _ hc _ _ fun j ↦ by simp

/-- The projections of `TopRep.linearMapLiftOfIsLimit` are the prescribed linear maps. -/
@[simp]
theorem π_linearMapLiftOfIsLimit [UnivLE.{t₂, w}] (hc : IsLimit c) {Y : Type*}
    [TopologicalSpace Y] {M : Type*} [AddCommGroup M] [Module R M]
    (π : ∀ j, M →ₗ[R] C(Y, (F.obj j).V))
    (hπ : ∀ m ⦃i j⦄ (u : i ⟶ j) y, (F.map u).hom (π i m y) = π j m y) (j : J) (m : M) (y : Y) :
    Hom.hom (A := c.pt) (c.π.app j) (linearMapLiftOfIsLimit hc π hπ m y) = π j m y :=
  π_continuousMapLiftOfIsLimit hc _ _ j y

/-- **The action on a limit is jointly continuous.** If every representation in a diagram has a
jointly continuous action map, so does the point of any limit cone. -/
theorem continuous_ρ_of_isLimit [TopologicalSpace G] [UnivLE.{t₂, w}] (hc : IsLimit c)
    (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2) :
    Continuous fun p : G × c.pt.V ↦ c.pt.ρ p.1 p.2 :=
  (continuous_iff_of_isLimit hc).2 fun j ↦
    ((hF j).comp (continuous_fst.prodMk ((c.π.app j).hom.continuous.comp continuous_snd))).congr
      fun p ↦ ((c.π.app j).hom.isIntertwining p.1 p.2).symm

end Underlying

variable (R : Type u) [Ring R] [TopologicalSpace R]

variable (G : Type v) [Group G]

variable [TopologicalSpace G] [IsTopologicalGroup G]

private def coind₁FunctorCompForgetIsoApp (X : TopRep.{w} R G) :
    TopCat.of C(G, X.V) ≅ TopCat.of C(ULift.{w} G, ULift.{v} X.V) :=
  TopCat.isoOfHomeo
    (Homeomorph.ulift.symm.arrowCongr (TopCat.of X.V).uliftFunctorObjHomeo)

/-- After forgetting the representation and module structures, coinduction is the compact-open
mapping-space functor, with universe lifts on its source and target. The identification holds
over any topological group. -/
def coind₁FunctorCompForgetIso :
    (coind₁Functor.{u, v, w} R G ⋙
      (toActionTopModFunc ⋙ Action.forget (TopModuleCat.{max v w} R) G)) ⋙
        forget₂ (TopModuleCat.{max v w} R) TopCat ≅
    ((toActionTopModFunc ⋙ Action.forget (TopModuleCat.{w} R) G) ⋙
      forget₂ (TopModuleCat.{w} R) TopCat ⋙ TopCat.uliftFunctor.{v}) ⋙
        TopCat.mappingSpace (TopCat.of (ULift.{w} G)) :=
  NatIso.ofComponents (coind₁FunctorCompForgetIsoApp R G) (fun {X Y} f ↦ by
    ext F
    apply ContinuousMap.ext
    intro g
    -- Pin the carrier to its compact-open mapping space before computing the functor map.
    change C(G, X.V) at F
    let liftedMap := TopCat.uliftFunctor.{v}.map
      ((forget₂ (TopModuleCat.{w} R) TopCat).map
        ((toActionTopModFunc ⋙ Action.forget (TopModuleCat.{w} R) G).map f))
    let liftedF := (coind₁FunctorCompForgetIsoApp R G X).hom.hom F
    calc
      -- The component transports a map along the two ulift homeomorphisms.
      _ = ULift.up (ContRepresentation.coind₁Map f.hom F g.down) := (rfl)
      _ = ULift.up (f.hom (F g.down)) := congrArg ULift.up
        (ContRepresentation.coind₁ResMap_apply (ContinuousMonoidHom.id G) f.hom F g.down)
      _ = _ := congrArg (fun K : C(ULift.{w} G, ULift.{v} Y.V) ↦ K g)
        (TopCat.mappingSpace_map_hom_apply (TopCat.of (ULift.{w} G)) liftedMap liftedF).symm)

/-- The forward component lifts a continuous map by evaluating it at the lowered argument. -/
@[simp↓]
theorem coind₁FunctorCompForgetIso_hom_app_hom_apply (X : TopRep.{w} R G)
    (F : C(G, X.V)) (g : ULift.{w} G) :
    DFunLike.coe (F := C(ULift.{w} G, ULift.{v} X.V))
      (((coind₁FunctorCompForgetIso R G).hom.app X).hom F) g = ULift.up (F g.down) := (rfl)

/-- The inverse component lowers a lifted continuous map after evaluating at a lifted argument. -/
@[simp↓]
theorem coind₁FunctorCompForgetIso_inv_app_hom_apply (X : TopRep.{w} R G)
    (F : C(ULift.{w} G, ULift.{v} X.V)) (g : G) :
    DFunLike.coe (F := C(G, X.V))
      (((coind₁FunctorCompForgetIso R G).inv.app X).hom F) g = (F (ULift.up g)).down := (rfl)

/-- Coinduction over any topological group preserves limits of diagrams whose object type is
small in the source representation's carrier universe `w`. -/
instance coind₁Functor_preservesLimitsOfSize [UnivLE.{t₂, w}] :
    PreservesLimitsOfSize.{t₁, t₂} (coind₁Functor.{u, v, w} R G) := by
  refine ⟨fun {J} _ ↦ ?_⟩
  let U : TopRep.{max v w} R G ⥤ TopModuleCat.{max v w} R :=
    toActionTopModFunc ⋙ Action.forget (TopModuleCat.{max v w} R) G
  let U₀ : TopRep.{w} R G ⥤ TopModuleCat.{w} R :=
    toActionTopModFunc ⋙ Action.forget (TopModuleCat.{w} R) G
  let T₀ := forget₂ (TopModuleCat.{w} R) TopCat
  let T := forget₂ (TopModuleCat.{max v w} R) TopCat
  let : HasLimitsOfSize.{t₁, t₂} (ModuleCat.{w} R) := ModuleCat.hasLimitsOfSize
  let : UnivLE.{t₂, max v w} := UnivLE.trans.{t₂, w, max v w}
  let : HasLimitsOfSize.{t₁, t₂} (ModuleCat.{max v w} R) :=
    ModuleCat.hasLimitsOfSize.{t₁, t₂, max v w, u}
  let : PreservesLimitsOfShape J T₀ := inferInstance
  let : PreservesLimitsOfShape J U₀ := inferInstance
  let : ReflectsLimitsOfShape J T := reflectsLimitsOfShape_of_reflectsIsomorphisms
  let : ReflectsLimitsOfShape J U := inferInstance
  have : PreservesLimitsOfShape J ((coind₁Functor R G ⋙ U) ⋙ T) :=
    preservesLimitsOfShape_of_natIso (coind₁FunctorCompForgetIso R G).symm
  have : PreservesLimitsOfShape J (coind₁Functor R G ⋙ U) :=
    preservesLimitsOfShape_of_reflects_of_preserves _ T
  exact preservesLimitsOfShape_of_reflects_of_preserves _ U

/-- Coinduction over any topological group preserves small limits when the source representations
have carrier universe `max v w`, where `v` is the group's universe. Here both the diagram's object
and morphism universes are `max v w`. -/
instance (priority := low) coind₁Functor_preservesLimits :
    PreservesLimits (coind₁Functor.{u, v, max v w} R G) :=
  coind₁Functor_preservesLimitsOfSize.{u, v, max v w, max v w, max v w} R G

end TopRep
