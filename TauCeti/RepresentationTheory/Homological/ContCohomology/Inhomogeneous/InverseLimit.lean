/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Map
public import TauCeti.RepresentationTheory.Continuous.TopRep.Limits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

import TauCeti.Topology.Discrete

/-!
# Continuous inhomogeneous cochains into a limit

Let `F : J ⥤ TopRep k G` be a diagram of topological representations of a topological group `G`
whose action maps `G × F j → F j` are jointly continuous, for instance a tower `T = lim Tₙ` of
topological `G`-modules. A limit of `F` carries the topology induced by its projections, so its
action map is jointly continuous as well (`TopRep.continuous_ρ_of_isLimit`). Postcomposition with
the transition maps makes the complexes `C(G•, F j)` of continuous inhomogeneous cochains into a
diagram of cochain complexes (`TopRep.continuousInhomogeneousCochainsDiagram`), and
postcomposition with the projections of a limit cone gives a cone over it
(`TopRep.continuousInhomogeneousCochainsCone`).

The main result, `TopRep.isLimitContinuousInhomogeneousCochainsCone`, says that this cone is a
limit cone of cochain complexes: `Cⁿ(G, lim F) = lim Cⁿ(G, F j)` compatibly with the
differentials. In degree `n` this is the statement that a continuous map `Gⁿ → lim F` is the same
as a compatible family of continuous maps `Gⁿ → F j`, because the limit carries the topology
induced by its projections. No compactness of `G` and no discreteness of the coefficients is
needed.

When the coefficients are discrete, surjective coefficient maps induce surjections on continuous
inhomogeneous cochains in every degree
(`TopRep.continuousInhomogeneousCochainsMap_f_surjective_of_discrete`). For a tower of finite
discrete modules with surjective transitions, the tower of cochain modules therefore has
surjective transitions. This is the inhomogeneous counterpart of
`TauCeti.ContinuousCohomology.continuousCochainsFunctor_map_f_surjective_of_discrete`.

## References

* K. Rubin, *Euler Systems*, Appendix B, §2, Definition 2.1 and Remark 2.2.
-/

public section

noncomputable section

namespace TopRep

open CategoryTheory Limits

universe u v w t₁ t₂

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G]
  {J : Type t₂} [Category.{t₁} J] {F : J ⥤ TopRep.{max v w} k G} {c : Cone F}

/-! ### Continuous maps into a limit -/

/-- The point of a limit with prescribed compatible projections, through
`CategoryTheory.Limits.Types.isLimitEquivSections`. -/
private def liftOfIsLimit [UnivLE.{t₂, max v w}] (hc : IsLimit c) (x : ∀ j, (F.obj j).V)
    (hx : ∀ ⦃i j⦄ (u : i ⟶ j), (F.map u).hom (x i) = x j) : c.pt.V :=
  (Types.isLimitEquivSections (isLimitOfPreserves (forget _) hc)).symm ⟨x, fun u ↦ hx u⟩

private theorem π_liftOfIsLimit [UnivLE.{t₂, max v w}] (hc : IsLimit c) (x : ∀ j, (F.obj j).V)
    (hx : ∀ ⦃i j⦄ (u : i ⟶ j), (F.map u).hom (x i) = x j) (j : J) :
    (c.π.app j).hom (liftOfIsLimit hc x hx) = x j :=
  Types.isLimitEquivSections_symm_apply (isLimitOfPreserves (forget _) hc) _ j

/-- The continuous map into a limit with prescribed compatible continuous projections. -/
private def continuousMapLiftOfIsLimit [UnivLE.{t₂, max v w}] (hc : IsLimit c) {Y : Type*}
    [TopologicalSpace Y] (f : ∀ j, C(Y, (F.obj j).V))
    (hf : ∀ ⦃i j⦄ (u : i ⟶ j) y, (F.map u).hom (f i y) = f j y) : C(Y, c.pt.V) where
  toFun y := liftOfIsLimit hc (fun j ↦ f j y) fun _ _ u ↦ hf u y
  continuous_toFun := (continuous_iff_of_isLimit hc).2 fun j ↦
    (f j).continuous.congr fun y ↦
      (π_liftOfIsLimit hc (fun j ↦ f j y) (fun _ _ u ↦ hf u y) j).symm

private theorem π_continuousMapLiftOfIsLimit [UnivLE.{t₂, max v w}] (hc : IsLimit c) {Y : Type*}
    [TopologicalSpace Y] (f : ∀ j, C(Y, (F.obj j).V))
    (hf : ∀ ⦃i j⦄ (u : i ⟶ j) y, (F.map u).hom (f i y) = f j y) (j : J) (y : Y) :
    (c.π.app j).hom (continuousMapLiftOfIsLimit hc f hf y) = f j y :=
  π_liftOfIsLimit hc (fun j ↦ f j y) (fun _ _ u ↦ hf u y) j

/-- The linear map into continuous maps to a limit with prescribed compatible projections. -/
private def linearMapLiftOfIsLimit [UnivLE.{t₂, max v w}] (hc : IsLimit c) {Y : Type*}
    [TopologicalSpace Y] {M : Type*} [AddCommGroup M] [Module k M]
    (π : ∀ j, M →ₗ[k] C(Y, (F.obj j).V))
    (hπ : ∀ m ⦃i j⦄ (u : i ⟶ j) y, (F.map u).hom (π i m y) = π j m y) :
    M →ₗ[k] C(Y, c.pt.V) where
  toFun m := continuousMapLiftOfIsLimit hc (fun j ↦ π j m) (hπ m)
  map_add' m m' := ContinuousMap.ext fun y ↦ Concrete.isLimit_ext _ hc _ _ fun j ↦ by
    rw [ContinuousMap.add_apply, map_add, π_continuousMapLiftOfIsLimit,
      π_continuousMapLiftOfIsLimit, π_continuousMapLiftOfIsLimit, map_add,
      ContinuousMap.add_apply]
  map_smul' r m := ContinuousMap.ext fun y ↦ Concrete.isLimit_ext _ hc _ _ fun j ↦ by
    rw [ContinuousMap.smul_apply, map_smul, π_continuousMapLiftOfIsLimit,
      π_continuousMapLiftOfIsLimit, map_smul, ContinuousMap.smul_apply, RingHom.id_apply]

private theorem π_linearMapLiftOfIsLimit [UnivLE.{t₂, max v w}] (hc : IsLimit c) {Y : Type*}
    [TopologicalSpace Y] {M : Type*} [AddCommGroup M] [Module k M]
    (π : ∀ j, M →ₗ[k] C(Y, (F.obj j).V))
    (hπ : ∀ m ⦃i j⦄ (u : i ⟶ j) y, (F.map u).hom (π i m y) = π j m y) (j : J) (m : M) (y : Y) :
    (c.π.app j).hom (linearMapLiftOfIsLimit hc π hπ m y) = π j m y :=
  π_continuousMapLiftOfIsLimit hc _ _ j y

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### The diagram and the cone of cochain complexes -/

variable (F) in
/-- The diagram of complexes of continuous inhomogeneous cochains `C(G•, F j)` of a diagram of
topological representations with jointly continuous action maps, with transition maps given by
postcomposition. The body is exposed so that the object at `j` is, definitionally, the complex
`TopRep.continuousInhomogeneousCochains (F.obj j)`. -/
@[expose] def continuousInhomogeneousCochainsDiagram
    (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2) :
    J ⥤ CochainComplex (ModuleCat.{max v w} k) ℕ where
  obj j := continuousInhomogeneousCochains (F.obj j) (hF j)
  map u := continuousInhomogeneousCochainsMap _ _ (ContinuousMonoidHom.id G) (F.map u) (hF _)
    (hF _)
  map_id j := by
    rw [F.map_id]
    exact continuousInhomogeneousCochainsMap_id (hF j)
  map_comp u u' := by
    rw [F.map_comp]
    -- Restriction along the identity is the identity on representations and their maps.
    exact continuousInhomogeneousCochainsMap_comp (ContinuousMonoidHom.id G)
      (ContinuousMonoidHom.id G) (F.map u) (F.map u') (hF _) (hF _) (hF _)

/-- The object of `TopRep.continuousInhomogeneousCochainsDiagram` at `j` is the complex of
continuous inhomogeneous cochains of `F.obj j`. -/
@[simp]
theorem continuousInhomogeneousCochainsDiagram_obj
    (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2) (j : J) :
    (continuousInhomogeneousCochainsDiagram F hF).obj j =
      continuousInhomogeneousCochains (F.obj j) (hF j) :=
  (rfl)

/-- The transition maps of `TopRep.continuousInhomogeneousCochainsDiagram` postcompose with the
transition maps of the diagram. -/
@[simp]
theorem continuousInhomogeneousCochainsDiagram_map
    (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2) {i j : J} (u : i ⟶ j) :
    (continuousInhomogeneousCochainsDiagram F hF).map u =
      continuousInhomogeneousCochainsMap _ _ (ContinuousMonoidHom.id G) (F.map u) (hF i) (hF j) :=
  (rfl)

variable (F) in
/-- The cone of complexes of continuous inhomogeneous cochains of a cone `c` over `F` whose point
has a jointly continuous action map: its point is `C(G•, c.pt)`, and its projections postcompose
with the projections of `c`. The body is exposed so that its point is, definitionally, the complex
`TopRep.continuousInhomogeneousCochains c.pt`. -/
@[expose] def continuousInhomogeneousCochainsCone
    (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2) (c : Cone F)
    (hc : Continuous fun p : G × c.pt.V ↦ c.pt.ρ p.1 p.2) :
    Cone (continuousInhomogeneousCochainsDiagram F hF) where
  pt := continuousInhomogeneousCochains c.pt hc
  π :=
    { app j := continuousInhomogeneousCochainsMap c.pt (F.obj j) (ContinuousMonoidHom.id G)
        (c.π.app j : c.pt ⟶ F.obj j) hc (hF j)
      naturality i j u := by
        -- The naturality square is the image of `c.w u : c.π.app i ≫ F.map u = c.π.app j`.
        exact (Category.id_comp _).trans <|
          (congrArg (fun f : c.pt ⟶ F.obj j ↦ continuousInhomogeneousCochainsMap c.pt (F.obj j)
            (ContinuousMonoidHom.id G) f hc (hF j)) (c.w u).symm).trans
            -- Restriction along the identity is the identity on representations and their maps.
            (continuousInhomogeneousCochainsMap_comp (ContinuousMonoidHom.id G)
              (ContinuousMonoidHom.id G) (c.π.app i : c.pt ⟶ F.obj i) (F.map u) hc (hF i)
              (hF j)) }

/-- The point of `TopRep.continuousInhomogeneousCochainsCone` is the complex of continuous
inhomogeneous cochains of the point of the cone. -/
@[simp]
theorem continuousInhomogeneousCochainsCone_pt
    (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2) (c : Cone F)
    (hc : Continuous fun p : G × c.pt.V ↦ c.pt.ρ p.1 p.2) :
    (continuousInhomogeneousCochainsCone F hF c hc).pt = continuousInhomogeneousCochains c.pt hc :=
  (rfl)

/-- The projections of `TopRep.continuousInhomogeneousCochainsCone` postcompose with the
projections of the cone. -/
@[simp]
theorem continuousInhomogeneousCochainsCone_π_app
    (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2) (c : Cone F)
    (hc : Continuous fun p : G × c.pt.V ↦ c.pt.ρ p.1 p.2) (j : J) :
    (continuousInhomogeneousCochainsCone F hF c hc).π.app j =
      continuousInhomogeneousCochainsMap c.pt (F.obj j) (ContinuousMonoidHom.id G)
        (c.π.app j : c.pt ⟶ F.obj j) hc (hF j) :=
  (rfl)

/-! ### Continuous cochains into a limit -/

-- Below, `continuousInhomogeneousCochainsMap_f_apply` at `ContinuousMonoidHom.id G` evaluates the
-- cochain map at `fun i ↦ g i`, which is `g` by definition of the identity homomorphism.

/-- In each degree, the cone of continuous inhomogeneous cochains of a limit cone is a limit cone
of modules: a continuous map `Gⁿ → c.pt` is a compatible family of continuous maps `Gⁿ → F j`. -/
private def isLimitEvalContinuousInhomogeneousCochainsCone [UnivLE.{t₂, max v w}]
    (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2) (hc : IsLimit c)
    (hcρ : Continuous fun p : G × c.pt.V ↦ c.pt.ρ p.1 p.2) (n : ℕ) :
    IsLimit ((HomologicalComplex.eval _ _ n).mapCone
      (continuousInhomogeneousCochainsCone F hF c hcρ)) where
  lift s :=
    let π (j : J) : s.pt →ₗ[k] C(Fin n → G, (F.obj j).V) := (s.π.app j).hom
    have hπ (m : s.pt) ⦃i j : J⦄ (u : i ⟶ j) (g : Fin n → G) :
        (F.map u).hom (π i m g) = π j m g := by
      have h : (_ : C(Fin n → G, (F.obj j).V)) = π j m :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (s.w u)) m
      exact (continuousInhomogeneousCochainsMap_f_apply (ContinuousMonoidHom.id G) (F.map u)
        (hF i) (hF j) n (π i m) g).symm.trans (ContinuousMap.congr_fun h g)
    ModuleCat.ofHom (X := s.pt) (Y := ModuleCat.of k C(Fin n → G, c.pt.V))
      (linearMapLiftOfIsLimit hc π hπ)
  fac s j := ModuleCat.hom_ext <| LinearMap.ext fun m ↦ ContinuousMap.ext fun g ↦
    (continuousInhomogeneousCochainsMap_f_apply (ContinuousMonoidHom.id G) (c.π.app j) hcρ (hF j)
      n _ g).trans (π_linearMapLiftOfIsLimit hc _ _ j m g)
  uniq s φ hφ := ModuleCat.hom_ext <| LinearMap.ext fun m ↦ ContinuousMap.ext fun g ↦
    Concrete.isLimit_ext _ hc _ _ fun j ↦ by
      have h : (_ : C(Fin n → G, (F.obj j).V)) = (s.π.app j).hom m :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hφ j)) m
      exact (continuousInhomogeneousCochainsMap_f_apply (ContinuousMonoidHom.id G) (c.π.app j) hcρ
        (hF j) n _ g).symm.trans ((ContinuousMap.congr_fun h g).trans
          (π_linearMapLiftOfIsLimit hc (fun j ↦ (s.π.app j).hom) _ j m g).symm)

/-- **Continuous cochains into a limit are the limit of continuous cochains.** For a limit cone
`c` of topological representations, `C(G•, c.pt)` is the limit of the complexes `C(G•, F j)` of
continuous inhomogeneous cochains, with projections given by postcomposition, as cochain complexes.
In each degree this says that a continuous map `Gⁿ → c.pt` is a compatible family of continuous
maps `Gⁿ → F j`. The joint continuity of the action on `c.pt` is supplied by
`TopRep.continuous_ρ_of_isLimit`. -/
def isLimitContinuousInhomogeneousCochainsCone [UnivLE.{t₂, max v w}]
    (hF : ∀ j, Continuous fun p : G × (F.obj j).V ↦ (F.obj j).ρ p.1 p.2) (hc : IsLimit c)
    (hcρ : Continuous fun p : G × c.pt.V ↦ c.pt.ρ p.1 p.2) :
    IsLimit (continuousInhomogeneousCochainsCone F hF c hcρ) :=
  HomologicalComplex.isLimitOfEval _ _ (isLimitEvalContinuousInhomogeneousCochainsCone hF hc hcρ)

/-! ### Surjectivity for discrete coefficients -/

/-- **Lifting continuous cochains along discrete surjections.** A surjective coefficient map onto a
representation with the discrete topology induces a surjection on continuous inhomogeneous
cochains in every degree: a continuous map `Gⁿ → Y` lifts along `f`. -/
theorem continuousInhomogeneousCochainsMap_f_surjective_of_discrete {X Y : TopRep.{max v w} k G}
    [DiscreteTopology Y.V] (f : X ⟶ Y) (hf : Function.Surjective f.hom)
    (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)
    (hY : Continuous fun p : G × Y.V ↦ Y.ρ p.1 p.2) (n : ℕ) :
    Function.Surjective
      ((continuousInhomogeneousCochainsMap X Y (ContinuousMonoidHom.id G) f hX hY).f n).hom := by
  intro (b : C(Fin n → G, Y.V))
  obtain ⟨e, he, hfe⟩ := TauCeti.exists_continuous_lift hf b.continuous
  exact ⟨(⟨e, he⟩ : C(Fin n → G, X.V)), ContinuousMap.ext fun g ↦
    (continuousInhomogeneousCochainsMap_f_apply (ContinuousMonoidHom.id G) f hX hY n _ g).trans
      (hfe g)⟩

end TopRep
