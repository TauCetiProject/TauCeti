/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import TauCeti.Order.Category.BddDistLat
public import TauCeti.Topology.Spectral.StoneDuality

/-!
# The spectrum of a filtered colimit of lattices

The spectrum `TauCeti.LatticeSpectrum L` of a bounded distributive lattice is contravariantly
functorial in `L`, by pulling prime filters back along bounded lattice homomorphisms
(`TauCeti.LatticeSpectrum.topCatFunctor`, `TauCeti.LatticeSpectrum.spectralSpaceCatFunctor`).
This file shows that it turns filtered colimits of lattices into limits of spaces.

Let `c` be a cocone over a filtered diagram `F` of bounded distributive lattices whose underlying
cocone of types is a colimit, so that every element of the cone point comes from some stage and
two elements of a stage are identified in the cone point exactly when they are identified at a
later stage. Then:

* a prime filter of the cone point is determined by its pullbacks to the stages
  (`TauCeti.LatticeSpectrum.ext_of_comap_eq`), since every element comes from some stage;
* a compatible family of prime filters of the stages glues to a prime filter of the cone point
  (`TauCeti.LatticeSpectrum.glue`, `TauCeti.LatticeSpectrum.comap_glue`), since the cocone is a
  colimit of bounded distributive lattices (`BddDistLat.isColimitOfIsColimitForget`);
* every basic open subset of the spectrum of the cone point is the inverse image of a basic open
  subset of the spectrum of some stage, so the topology of the spectrum of the cone point is
  induced by its maps to the spectra of the stages.

Hence the spectra of the stages, with the pullback maps, have the spectrum of the cone point as
their limit, both as topological spaces (`TauCeti.LatticeSpectrum.isLimitTopCatFunctorMapCone`) and
as spectral spaces (`TauCeti.LatticeSpectrum.isLimitSpectralSpaceCatFunctorMapCone`). This is the
lattice-theoretic input for the fact that a spectral space defined through its lattice of
quasi-compact open subsets commutes with filtered colimits of those lattices. In particular, it is
the lattice-theoretic and topological half of Lemma 7.2.9 of Rodríguez Camargo's notes, which says
that the solid spectrum (Definition 7.2.7 there) commutes with filtered colimits.

## References

* M. Hochster, *Prime ideal structure in commutative rings*, Trans. Amer. Math. Soc. 142 (1969).
* M. Dickmann, N. Schwartz, M. Tressl, *Spectral Spaces*, Cambridge University Press (2019).
* J. E. Rodríguez Camargo, *Notes on Solid Geometry*, arXiv:2603.03012 (2026), Definition 7.2.7
  and Lemma 7.2.9.
-/

public section

universe u v w

open CategoryTheory Limits Opposite Set TopologicalSpace

namespace TauCeti.LatticeSpectrum

variable {J : Type v} [Category.{w} J] {F : J ⥤ BddDistLat.{u}} {c : Cocone F}
  (hc : IsColimit ((forget BddDistLat).mapCocone c))

include hc in
/-- A prime filter of the colimit of a diagram of bounded distributive lattices is determined by
its pullbacks to the stages, since every element of the colimit comes from some stage. -/
theorem ext_of_comap_eq {p q : LatticeSpectrum c.pt}
    (h : ∀ j, comap (c.ι.app j).hom p = comap (c.ι.app j).hom q) : p = q := by
  ext x
  obtain ⟨j, a, rfl⟩ : ∃ (j : J) (a : F.obj j), c.ι.app j a = x :=
    Types.jointly_surjective_of_isColimit hc x
  have h' := congrArg (fun p : LatticeSpectrum (F.obj j) ↦ p.toHom a) (h j)
  simpa only [toHom_comap, BoundedLatticeHom.comp_apply] using h'

variable [IsFilteredOrEmpty J] (p : ∀ j, LatticeSpectrum (F.obj j))
  (hp : ∀ ⦃i j : J⦄ (f : i ⟶ j), comap (F.map f).hom (p j) = p i)

include hp in
/-- A compatible family of prime filters of the stages, as a cocone of bounded lattice
homomorphisms to `Bool`, lifted to the universe of the diagram. -/
private def boolCocone : Cocone F where
  pt := BddDistLat.of (ULift.{u} Bool)
  ι :=
    { app j := BddDistLat.ofHom <|
        ((ULift.orderIso (α := Bool)).symm : BoundedLatticeHom Bool (ULift.{u} Bool)).comp
          (p j).toHom
      naturality i j f := by
        ext a
        have h := congrArg (fun q : LatticeSpectrum (F.obj i) ↦ q.toHom a) (hp f)
        simp only [toHom_comap, BoundedLatticeHom.comp_apply] at h
        simp [h] }

/-- The prime filter of the colimit of a filtered diagram of bounded distributive lattices glued
from a compatible family `p` of prime filters of the stages: an element coming from the stage `j`
lies in it exactly when it comes from an element of `p j` (`TauCeti.LatticeSpectrum.comap_glue`). -/
noncomputable def glue : LatticeSpectrum c.pt where
  toHom := ((ULift.orderIso (α := Bool)) : BoundedLatticeHom (ULift.{u} Bool) Bool).comp
    ((BddDistLat.isColimitOfIsColimitForget hc).desc (boolCocone p hp)).hom

/-- The glued prime filter takes the value of `p j` on the elements coming from the stage `j`.
The codomain of `c.ι.app j` is written as `c.pt`, the simp normal form of
`(Functor.const J).obj c.pt`. -/
@[simp]
theorem toHom_glue_ι_app {j : J} (a : F.obj j) :
    (glue hc p hp).toHom (ConcreteCategory.hom (X := F.obj j) (Y := c.pt) (c.ι.app j) a) =
      (p j).toHom a := by
  have h := ConcreteCategory.congr_hom
    ((BddDistLat.isColimitOfIsColimitForget hc).fac (boolCocone p hp) j) a
  rw [ConcreteCategory.comp_apply] at h
  -- `h` equates two elements of `ULift Bool`. By definition, `glue` applies `ULift.orderIso`,
  -- whose underlying function is `ULift.down`, to the left side, and the leg of `boolCocone` at
  -- `j` applies its inverse `ULift.up` to `(p j).toHom a`; so `ULift.down` turns `h` into the goal.
  exact congrArg ULift.down h

/-- The glued prime filter pulls back to the given prime filter at every stage. -/
@[simp]
theorem comap_glue (j : J) :
    comap (M := c.pt) (c.ι.app j).hom (glue hc p hp) = p j := by
  ext a
  rw [toHom_comap, BoundedLatticeHom.comp_apply, toHom_glue_ι_app]

/-- An element coming from the stage `j` lies in the glued prime filter exactly when it comes from
an element of the prime filter at the stage `j`. -/
theorem glue_mem_basicOpen_iff {j : J} {a : F.obj j} :
    glue hc p hp ∈ basicOpen (c.ι.app j a) ↔ p j ∈ basicOpen a := by
  rw [mem_basicOpen, mem_basicOpen, toHom_glue_ι_app]

omit p hp

/-- The map into the spectrum of the colimit glued from a compatible family of maps into the
spectra of the stages. -/
private noncomputable abbrev glueMap {X : Type*} (π : ∀ j, X → LatticeSpectrum (F.obj j))
    (hπ : ∀ ⦃i j : J⦄ (f : i ⟶ j) (x : X), comap (F.map f).hom (π j x) = π i x) :
    X → LatticeSpectrum c.pt :=
  fun x ↦ glue hc (fun j ↦ π j x) (fun _ _ f ↦ hπ f x)

/-- The map glued from `π` has leg `π j` at the stage `j`. -/
private lemma comap_glueMap {X : Type*} (π : ∀ j, X → LatticeSpectrum (F.obj j))
    (hπ : ∀ ⦃i j : J⦄ (f : i ⟶ j) (x : X), comap (F.map f).hom (π j x) = π i x) (j : J) (x : X) :
    comap (c.ι.app j).hom (glueMap hc π hπ x) = π j x :=
  comap_glue hc _ _ j

/-- A map into the spectrum of the colimit whose leg at every stage `j` is `π j` is the map glued
from `π`. -/
private lemma glueMap_unique {X : Type*} (π : ∀ j, X → LatticeSpectrum (F.obj j))
    (hπ : ∀ ⦃i j : J⦄ (f : i ⟶ j) (x : X), comap (F.map f).hom (π j x) = π i x)
    {m : X → LatticeSpectrum c.pt} (hm : ∀ j x, comap (c.ι.app j).hom (m x) = π j x) :
    m = glueMap hc π hπ :=
  funext fun x ↦ ext_of_comap_eq hc fun j ↦ (hm j x).trans (comap_glueMap hc π hπ j x).symm

/-- Every basic open subset of the spectrum of the colimit is the inverse image of a basic open
subset of the spectrum of some stage. -/
private lemma exists_preimage_glueMap_basicOpen {X : Type*}
    (π : ∀ j, X → LatticeSpectrum (F.obj j))
    (hπ : ∀ ⦃i j : J⦄ (f : i ⟶ j) (x : X), comap (F.map f).hom (π j x) = π i x) (y : c.pt) :
    ∃ j a, glueMap hc π hπ ⁻¹' basicOpen y = π j ⁻¹' basicOpen a := by
  obtain ⟨j, a, rfl⟩ := Types.jointly_surjective_of_isColimit hc y
  exact ⟨j, a, Set.ext fun _ ↦ glue_mem_basicOpen_iff hc _ _⟩

private lemma continuous_glueMap {X : Type*} [TopologicalSpace X]
    (π : ∀ j, X → LatticeSpectrum (F.obj j)) (hπc : ∀ j, Continuous (π j))
    (hπ : ∀ ⦃i j : J⦄ (f : i ⟶ j) (x : X), comap (F.map f).hom (π j x) = π i x) :
    Continuous (glueMap hc π hπ) := by
  refine isTopologicalBasis_basicOpen.continuous_iff.2 ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨j, a, h⟩ := exists_preimage_glueMap_basicOpen hc π hπ y
  exact h ▸ (isOpen_basicOpen a).preimage (hπc j)

/-- The spectra of the stages of a filtered diagram of bounded distributive lattices, with the
maps pulling prime filters back, have the spectrum of the colimit as their limit in topological
spaces. Here the cocone is assumed to be a colimit of the underlying sets. -/
noncomputable def isLimitTopCatFunctorMapCone : IsLimit (topCatFunctor.mapCone c.op) where
  lift s := TopCat.ofHom
    { toFun := glueMap hc (fun j (x : s.pt) ↦ (s.π.app (op j) x : LatticeSpectrum (F.obj j)))
        fun _ _ f x ↦ ConcreteCategory.congr_hom (s.w f.op) x
      continuous_toFun := continuous_glueMap hc _ (fun j ↦ (s.π.app (op j)).hom.continuous) _ }
  fac s j := by
    ext x
    exact comap_glueMap hc (fun j (x : s.pt) ↦ s.π.app (op j) x) _ j.unop x
  uniq s m hm := by
    ext x
    exact congrFun (glueMap_unique hc (fun j (x : s.pt) ↦ s.π.app (op j) x) _
      fun j x ↦ ConcreteCategory.congr_hom (hm (op j)) x) x

/-- The spectra of the stages of a filtered diagram of bounded distributive lattices, with the
spectral maps pulling prime filters back, have the spectrum of the colimit as their limit in
spectral spaces. Here the cocone is assumed to be a colimit of the underlying sets. -/
noncomputable def isLimitSpectralSpaceCatFunctorMapCone :
    IsLimit (spectralSpaceCatFunctor.mapCone c.op) where
  lift s := SpectralSpaceCat.ofHom
    { toFun := glueMap hc (fun j (x : s.pt) ↦ (s.π.app (op j) x : LatticeSpectrum (F.obj j)))
        fun _ _ f x ↦ ConcreteCategory.congr_hom (s.w f.op) x
      spectral' := by
        refine ⟨continuous_glueMap hc _ (fun j ↦ (s.π.app (op j)).hom.spectral'.continuous) _,
          fun U hU hUc ↦ ?_⟩
        obtain ⟨y, rfl⟩ := exists_basicOpen_eq hU hUc
        obtain ⟨j, a, h⟩ := exists_preimage_glueMap_basicOpen hc _ _ y
        exact h ▸ (s.π.app (op j)).hom.spectral'.isCompact_preimage_of_isOpen (isOpen_basicOpen a)
          (isCompact_basicOpen a) }
  fac s j := by
    ext x
    exact comap_glueMap hc (fun j (x : s.pt) ↦ s.π.app (op j) x) _ j.unop x
  uniq s m hm := by
    ext x
    exact congrFun (glueMap_unique hc (fun j (x : s.pt) ↦ s.π.app (op j) x) _
      fun j x ↦ ConcreteCategory.congr_hom (hm (op j)) x) x

end TauCeti.LatticeSpectrum
