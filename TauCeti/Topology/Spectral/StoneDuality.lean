/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Category.BddDistLat
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Sober
public import TauCeti.Topology.Category.SpectralSpaceCat
public import TauCeti.Topology.Spectral.LatticeSpectrum

/-!
# Stone duality for spectral spaces

The quasi-compact open subsets of a spectral space form a bounded distributive lattice, and
preimage along a spectral map is a bounded lattice homomorphism. *Stone duality for spectral
spaces* says that this contravariant functor `TauCeti.SpectralSpaceCat.compactOpensFunctor`, from
the category of spectral spaces and spectral maps to the opposite of the category of bounded
distributive lattices, is an equivalence of categories
(`TauCeti.SpectralSpaceCat.stoneDuality`).

The inverse sends a bounded distributive lattice to its spectrum of prime filters
`TauCeti.LatticeSpectrum`, whose lattice of quasi-compact open sets recovers the lattice
(`TauCeti.LatticeSpectrum.compactOpensOrderIso`), which gives essential surjectivity. Full
faithfulness rests on the description of the points of a spectral space `X` by the prime filters
of its lattice of quasi-compact open sets: the map sending `x` to the prime filter of quasi-compact
open sets containing it is a homeomorphism `TauCeti.LatticeSpectrum.ofPointHomeomorph` from `X`
onto the spectrum of this lattice. Injectivity is the T₀ axiom, since the quasi-compact open sets
form a basis. For surjectivity, a prime filter `F` determines the closed set `Z` of points lying in
no quasi-compact open set outside `F`; quasi-compactness shows that `Z` meets every member of `F`,
which makes `Z` irreducible, and its generic point lies in exactly the members of `F`.

Consequently, for `X` quasi-compact and quasi-separated and `Y` spectral, every bounded lattice
homomorphism from the quasi-compact opens of `Y` to those of `X` is preimage along a unique
spectral map `X → Y` (`SpectralMap.compactOpensComapEquiv`).

## Main definitions

* `TauCeti.LatticeSpectrum.ofPoint x`: the prime filter of quasi-compact open sets containing `x`.
* `TauCeti.LatticeSpectrum.ofPointHomeomorph`: a spectral space is homeomorphic to the spectrum of
  its lattice of quasi-compact open sets.
* `SpectralMap.ofCompactOpensHom`: the spectral map whose preimage map is a given bounded lattice
  homomorphism of quasi-compact opens.
* `SpectralMap.compactOpensComapEquiv`: spectral maps `X → Y` correspond to bounded lattice
  homomorphisms from the quasi-compact opens of `Y` to those of `X`.
* `TauCeti.SpectralSpaceCat.isoLatticeSpectrum`: a spectral space is isomorphic to the spectrum of
  its lattice of quasi-compact open sets.
* `TauCeti.SpectralSpaceCat.compactOpensFunctor`: the functor sending a spectral space to its
  lattice of quasi-compact open sets.
* `TauCeti.SpectralSpaceCat.stoneDuality`: Stone duality, the equivalence of the category of
  spectral spaces with the opposite of the category of bounded distributive lattices.
* `TauCeti.SpectralSpaceCat.stoneDualityInverseObjIso`: the inverse of Stone duality sends a
  lattice to its spectrum.
* `TauCeti.LatticeSpectrum.topCatFunctor`, `TauCeti.LatticeSpectrum.spectralSpaceCatFunctor`: the
  spectrum of bounded distributive lattices, as a contravariant functor to topological spaces and
  to spectral spaces.

## References

* M. H. Stone, *Topological representations of distributive lattices and Brouwerian logics*,
  Časopis pro pěstování matematiky a fysiky 67 (1938).
* M. Hochster, *Prime ideal structure in commutative rings*, Trans. Amer. Math. Soc. 142 (1969).
* M. Dickmann, N. Schwartz, M. Tressl, *Spectral Spaces*, Cambridge University Press (2019),
  Section 3.2.
-/

public section

universe u

open Set TopologicalSpace Topology CategoryTheory Opposite

namespace TauCeti

namespace LatticeSpectrum

section Points

variable {X : Type*} [TopologicalSpace X]

section CompactSpace

variable [CompactSpace X] [QuasiSeparatedSpace X]

/-- The point of the spectrum of the lattice of quasi-compact open subsets of `X` given by
`x : X`: the prime filter of quasi-compact open sets containing `x`. -/
noncomputable def ofPoint (x : X) : LatticeSpectrum (CompactOpens X) where
  toHom :=
    { toFun U := by classical exact decide (x ∈ U)
      map_sup' U V := by
        rw [Bool.eq_iff_iff]
        simp [← SetLike.mem_coe]
      map_inf' U V := by
        rw [Bool.eq_iff_iff]
        simp [← SetLike.mem_coe]
      map_top' := by simp [← SetLike.mem_coe]
      map_bot' := by simp [← SetLike.mem_coe] }

@[simp]
theorem ofPoint_toHom_eq_true_iff {x : X} {U : CompactOpens X} :
    (ofPoint x).toHom U = true ↔ x ∈ U := by
  unfold ofPoint
  simp

@[simp]
theorem preimage_ofPoint_basicOpen (U : CompactOpens X) :
    (ofPoint : X → LatticeSpectrum (CompactOpens X)) ⁻¹' basicOpen U = U := by
  ext x
  simp

theorem continuous_ofPoint : Continuous (ofPoint : X → LatticeSpectrum (CompactOpens X)) :=
  isTopologicalBasis_basicOpen.continuous_iff.2 <| by
    rintro _ ⟨U, rfl⟩
    rw [preimage_ofPoint_basicOpen]
    exact U.isOpen

/-- In a T₀ space with a basis of quasi-compact open sets, a point is determined by the
quasi-compact open sets containing it. -/
theorem ofPoint_injective [PrespectralSpace X] [T0Space X] :
    Function.Injective (ofPoint : X → LatticeSpectrum (CompactOpens X)) := by
  intro x y h
  have hmem (U : CompactOpens X) : x ∈ U ↔ y ∈ U := by
    rw [← ofPoint_toHom_eq_true_iff, h, ofPoint_toHom_eq_true_iff]
  exact CompactOpens.isTopologicalBasis_range_coe.eq_iff.2 <| forall_mem_range.2 hmem

/-- The closed set of points lying in no quasi-compact open set outside the prime filter `p`; in a
spectral space its generic point is the point corresponding to `p`. -/
private def pointLocus (p : LatticeSpectrum (CompactOpens X)) : Set X :=
  ⋂ (U : CompactOpens X) (_ : p.toHom U = false), (U : Set X)ᶜ

private theorem isClosed_pointLocus (p : LatticeSpectrum (CompactOpens X)) :
    IsClosed (pointLocus p) :=
  isClosed_iInter fun U ↦ isClosed_iInter fun _ ↦ U.isOpen.isClosed_compl

private theorem toHom_eq_true_of_mem_pointLocus {p : LatticeSpectrum (CompactOpens X)} {z : X}
    (hz : z ∈ pointLocus p) {U : CompactOpens X} (hzU : z ∈ U) : p.toHom U = true := by
  by_contra hU
  exact mem_iInter₂.1 hz U (Bool.eq_false_iff.2 hU) hzU

/-- Every member of the prime filter `p` meets `pointLocus p`: otherwise, by quasi-compactness, it
lies in a finite union of quasi-compact open sets outside the filter, and so outside the filter. -/
private theorem pointLocus_inter_nonempty {p : LatticeSpectrum (CompactOpens X)}
    {U : CompactOpens X} (hU : p.toHom U = true) : (pointLocus p ∩ U).Nonempty := by
  by_contra hne
  obtain ⟨t, ht⟩ := U.isCompact.elim_finite_subcover
    (fun V : {V : CompactOpens X // p.toHom V = false} ↦ (V.val : Set X))
    (fun V ↦ V.val.isOpen) fun x hx ↦ by
      by_contra hx'
      exact hne ⟨x, mem_iInter₂.2 fun V hV hxV ↦ hx' (mem_iUnion.2 ⟨⟨V, hV⟩, hxV⟩), hx⟩
  have hle : U ≤ t.sup Subtype.val := fun x hx ↦ by
    rw [← SetLike.mem_coe, CompactOpens.coe_finsetSup]
    exact ht hx
  have hsup : p.toHom (t.sup Subtype.val) = false := (map_finset_sup p.toHom t Subtype.val).trans
    ((Finset.sup_eq_bot_iff _ _).2 fun V _ ↦ V.property)
  have := OrderHomClass.mono p.toHom hle
  rw [hU, hsup] at this
  exact absurd this (by decide)

/-- `pointLocus p` is irreducible: its quasi-compact open neighbourhoods of points lie in the
filter, which is closed under intersections. -/
private theorem isIrreducible_pointLocus [PrespectralSpace X]
    (p : LatticeSpectrum (CompactOpens X)) : IsIrreducible (pointLocus p) := by
  refine ⟨by simpa using pointLocus_inter_nonempty (map_top p.toHom),
    fun u v hu hv ⟨z, hzZ, hzu⟩ ⟨w, hwZ, hwv⟩ ↦ ?_⟩
  obtain ⟨_, ⟨V, rfl⟩, hzV, hVu⟩ :=
    CompactOpens.isTopologicalBasis_range_coe.exists_subset_of_mem_open hzu hu
  obtain ⟨_, ⟨W, rfl⟩, hwW, hWv⟩ :=
    CompactOpens.isTopologicalBasis_range_coe.exists_subset_of_mem_open hwv hv
  have hVW : p.toHom (V ⊓ W) = true := by
    simp [toHom_eq_true_of_mem_pointLocus hzZ hzV, toHom_eq_true_of_mem_pointLocus hwZ hwW]
  obtain ⟨y, hyZ, hyVW⟩ := pointLocus_inter_nonempty hVW
  rw [CompactOpens.coe_inf] at hyVW
  exact ⟨y, hyZ, hVu hyVW.1, hWv hyVW.2⟩

end CompactSpace

variable [SpectralSpace X]

/-- In a spectral space, every prime filter of quasi-compact open sets consists of the
quasi-compact open neighbourhoods of a point: the generic point of the closed irreducible set of
points lying in no quasi-compact open set outside the filter. -/
theorem ofPoint_surjective :
    Function.Surjective (ofPoint : X → LatticeSpectrum (CompactOpens X)) := by
  intro p
  obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_pointLocus p) (isClosed_pointLocus p)
  refine ⟨η, LatticeSpectrum.ext <| BoundedLatticeHom.ext fun U ↦ Bool.eq_iff_iff.2 ?_⟩
  rw [ofPoint_toHom_eq_true_iff]
  exact ⟨toHom_eq_true_of_mem_pointLocus hη.mem,
    fun hU ↦ (hη.mem_open_set_iff U.isOpen).2 (pointLocus_inter_nonempty hU)⟩

theorem ofPoint_bijective :
    Function.Bijective (ofPoint : X → LatticeSpectrum (CompactOpens X)) :=
  ⟨ofPoint_injective, ofPoint_surjective⟩

@[simp]
theorem image_ofPoint (U : CompactOpens X) :
    (ofPoint : X → LatticeSpectrum (CompactOpens X)) '' U = basicOpen U := by
  rw [← preimage_ofPoint_basicOpen, image_preimage_eq _ ofPoint_surjective]

theorem isOpenMap_ofPoint : IsOpenMap (ofPoint : X → LatticeSpectrum (CompactOpens X)) :=
  CompactOpens.isTopologicalBasis_range_coe.isOpenMap_iff.2 <| forall_mem_range.2 fun U ↦ by
    rw [image_ofPoint]
    exact isOpen_basicOpen U

variable (X) in
/-- **Hochster**: a spectral space is homeomorphic to the spectrum of its lattice of
quasi-compact open sets, through `x ↦ ofPoint x`. -/
noncomputable def ofPointHomeomorph : X ≃ₜ LatticeSpectrum (CompactOpens X) :=
  (Equiv.ofBijective _ ofPoint_bijective).toHomeomorphOfContinuousOpen continuous_ofPoint
    isOpenMap_ofPoint

@[simp]
theorem ofPointHomeomorph_apply (x : X) : ofPointHomeomorph X x = ofPoint x :=
  (rfl)

@[simp]
theorem ofPoint_ofPointHomeomorph_symm (p : LatticeSpectrum (CompactOpens X)) :
    ofPoint ((ofPointHomeomorph X).symm p) = p :=
  (ofPointHomeomorph X).apply_symm_apply p

end Points

end LatticeSpectrum

end TauCeti

/-! ### Spectral maps and homomorphisms of quasi-compact open sets -/

namespace SpectralMap

open TauCeti TauCeti.LatticeSpectrum

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [QuasiSeparatedSpace X]
  [TopologicalSpace Y]

/-- A spectral map into a T₀ space with a basis of quasi-compact open sets is determined by its
preimage map on quasi-compact open sets. -/
theorem compactOpensComap_injective [CompactSpace Y] [QuasiSeparatedSpace Y] [PrespectralSpace Y]
    [T0Space Y] :
    Function.Injective (compactOpensComap : SpectralMap X Y → _) := by
  intro f g h
  ext x
  exact CompactOpens.isTopologicalBasis_range_coe.eq_iff.2 <| forall_mem_range.2 fun U ↦ by
    simpa using SetLike.ext_iff.1 (DFunLike.congr_fun h U) x

variable [SpectralSpace Y]

/-- The function underlying `SpectralMap.ofCompactOpensHom h`. -/
private noncomputable def ofCompactOpensHomFun
    (h : BoundedLatticeHom (CompactOpens Y) (CompactOpens X)) (x : X) : Y :=
  (ofPointHomeomorph Y).symm ⟨(ofPoint x).toHom.comp h⟩

private theorem ofCompactOpensHomFun_mem_iff
    {h : BoundedLatticeHom (CompactOpens Y) (CompactOpens X)} {x : X} {U : CompactOpens Y} :
    ofCompactOpensHomFun h x ∈ U ↔ x ∈ h U := by
  simp [ofCompactOpensHomFun, ← ofPoint_toHom_eq_true_iff]

private theorem preimage_ofCompactOpensHomFun
    (h : BoundedLatticeHom (CompactOpens Y) (CompactOpens X)) (U : CompactOpens Y) :
    ofCompactOpensHomFun h ⁻¹' U = h U :=
  Set.ext fun _ ↦ ofCompactOpensHomFun_mem_iff

/-- The spectral map `X → Y` whose preimage map on quasi-compact open sets is a given bounded
lattice homomorphism `h`: it sends `x` to the point whose quasi-compact open neighbourhoods are
the `U` with `x ∈ h U`. -/
noncomputable def ofCompactOpensHom (h : BoundedLatticeHom (CompactOpens Y) (CompactOpens X)) :
    SpectralMap X Y where
  toFun := ofCompactOpensHomFun h
  spectral' := by
    refine ⟨CompactOpens.isTopologicalBasis_range_coe.continuous_iff.2 <|
      forall_mem_range.2 fun U ↦ ?_, fun V hVo hVc ↦ ?_⟩
    · rw [preimage_ofCompactOpensHomFun]
      exact (h U).isOpen
    · obtain ⟨U, rfl⟩ : V ∈ range ((↑) : CompactOpens Y → Set Y) := by
        rw [CompactOpens.range_coe]
        exact ⟨hVo, hVc⟩
      rw [preimage_ofCompactOpensHomFun]
      exact (h U).isCompact

@[simp]
theorem ofCompactOpensHom_apply_mem_iff {h : BoundedLatticeHom (CompactOpens Y) (CompactOpens X)}
    {x : X} {U : CompactOpens Y} : ofCompactOpensHom h x ∈ U ↔ x ∈ h U :=
  ofCompactOpensHomFun_mem_iff

@[simp]
theorem compactOpensComap_ofCompactOpensHom
    (h : BoundedLatticeHom (CompactOpens Y) (CompactOpens X)) :
    (ofCompactOpensHom h).compactOpensComap = h :=
  BoundedLatticeHom.ext fun U ↦ CompactOpens.ext <| Set.ext fun x ↦ by simp

@[simp]
theorem ofCompactOpensHom_compactOpensComap (f : SpectralMap X Y) :
    ofCompactOpensHom f.compactOpensComap = f :=
  compactOpensComap_injective (compactOpensComap_ofCompactOpensHom _)

variable (X Y) in
/-- Spectral maps from a quasi-compact quasi-separated space `X` to a spectral space `Y` correspond
to bounded lattice homomorphisms from the quasi-compact open subsets of `Y` to those of `X`, through
preimage. -/
noncomputable def compactOpensComapEquiv :
    SpectralMap X Y ≃ BoundedLatticeHom (CompactOpens Y) (CompactOpens X) where
  toFun f := f.compactOpensComap
  invFun := ofCompactOpensHom
  left_inv := ofCompactOpensHom_compactOpensComap
  right_inv := compactOpensComap_ofCompactOpensHom

@[simp]
theorem compactOpensComapEquiv_apply (f : SpectralMap X Y) :
    compactOpensComapEquiv X Y f = f.compactOpensComap :=
  (rfl)

@[simp]
theorem compactOpensComapEquiv_symm_apply
    (h : BoundedLatticeHom (CompactOpens Y) (CompactOpens X)) :
    (compactOpensComapEquiv X Y).symm h = ofCompactOpensHom h :=
  (rfl)

end SpectralMap

/-! ### The equivalence of categories -/

namespace TauCeti.SpectralSpaceCat

/-- The contravariant functor from spectral spaces to bounded distributive lattices sending a
spectral space to its lattice of quasi-compact open subsets and a spectral map to preimage. -/
@[expose, simps]
def compactOpensFunctor : SpectralSpaceCat.{u} ⥤ BddDistLat.{u}ᵒᵖ where
  obj X := op (BddDistLat.of (CompactOpens X))
  map f := (BddDistLat.ofHom f.hom.compactOpensComap).op
  map_id X := by simp
  map_comp f g := by simp [SpectralMap.compactOpensComap_comp]

instance : compactOpensFunctor.{u}.Faithful where
  map_injective h := hom_ext <| SpectralMap.compactOpensComap_injective <|
    congrArg (fun g ↦ g.unop.hom) h

instance : compactOpensFunctor.{u}.Full where
  map_surjective g := ⟨ofHom (SpectralMap.ofCompactOpensHom g.unop.hom), Quiver.Hom.unop_inj <|
    BddDistLat.hom_ext (SpectralMap.compactOpensComap_ofCompactOpensHom _)⟩

instance : compactOpensFunctor.{u}.EssSurj where
  mem_essImage L :=
    ⟨of (LatticeSpectrum L.unop), ⟨(BddDistLat.Iso.mk LatticeSpectrum.compactOpensOrderIso).op⟩⟩

instance : compactOpensFunctor.{u}.IsEquivalence where

/-- **Stone duality for spectral spaces**: sending a spectral space to its lattice of
quasi-compact open subsets is an equivalence between the category of spectral spaces and spectral
maps and the opposite of the category of bounded distributive lattices. -/
noncomputable def stoneDuality : SpectralSpaceCat.{u} ≌ BddDistLat.{u}ᵒᵖ :=
  compactOpensFunctor.asEquivalence

@[simp]
theorem stoneDuality_functor : stoneDuality.{u}.functor = compactOpensFunctor :=
  (rfl)

/-- The inverse of Stone duality sends a bounded distributive lattice `L` to its spectrum
`TauCeti.LatticeSpectrum L`. -/
noncomputable def stoneDualityInverseObjIso (L : BddDistLat.{u}ᵒᵖ) :
    stoneDuality.inverse.obj L ≅ of (LatticeSpectrum L.unop) :=
  stoneDuality.inverse.mapIso (BddDistLat.Iso.mk LatticeSpectrum.compactOpensOrderIso).op.symm ≪≫
    stoneDuality.unitIso.symm.app (of (LatticeSpectrum L.unop))

end TauCeti.SpectralSpaceCat

/-! ### The spectrum as a functor -/

namespace TauCeti.LatticeSpectrum

/-- The spectrum of bounded distributive lattices, as a contravariant functor to topological
spaces: a bounded lattice homomorphism `f : L → M` induces the map pulling prime filters of `M`
back to prime filters of `L`. -/
@[expose, simps]
def topCatFunctor : BddDistLat.{u}ᵒᵖ ⥤ TopCat.{u} where
  obj L := TopCat.of (LatticeSpectrum L.unop)
  map f := TopCat.ofHom (comap f.unop.hom).toContinuousMap

/-- The spectrum of bounded distributive lattices, as a contravariant functor to spectral spaces:
a bounded lattice homomorphism `f : L → M` induces the spectral map pulling prime filters of `M`
back to prime filters of `L`. -/
@[expose, simps]
def spectralSpaceCatFunctor : BddDistLat.{u}ᵒᵖ ⥤ SpectralSpaceCat.{u} where
  obj L := SpectralSpaceCat.of (LatticeSpectrum L.unop)
  map f := SpectralSpaceCat.ofHom (comap f.unop.hom)

end TauCeti.LatticeSpectrum

namespace TauCeti.SpectralSpaceCat

/-- A spectral space is isomorphic to the spectrum of its lattice of quasi-compact open sets. -/
noncomputable def isoLatticeSpectrum (X : SpectralSpaceCat.{u}) :
    X ≅ of (LatticeSpectrum (CompactOpens X)) where
  hom := ofHom
    { toFun := LatticeSpectrum.ofPointHomeomorph X
      spectral' := (LatticeSpectrum.ofPointHomeomorph X).isProperMap.isSpectralMap }
  inv := ofHom
    { toFun := (LatticeSpectrum.ofPointHomeomorph X).symm
      spectral' := (LatticeSpectrum.ofPointHomeomorph X).symm.isProperMap.isSpectralMap }
  hom_inv_id := by
    ext x
    exact (LatticeSpectrum.ofPointHomeomorph X).symm_apply_apply x
  inv_hom_id := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact (LatticeSpectrum.ofPointHomeomorph X).apply_symm_apply x

@[simp]
theorem isoLatticeSpectrum_hom_apply (X : SpectralSpaceCat.{u}) (x : X) :
    (isoLatticeSpectrum X).hom x = LatticeSpectrum.ofPoint x :=
  (rfl)

@[simp]
theorem isoLatticeSpectrum_inv_apply (X : SpectralSpaceCat.{u})
    (p : LatticeSpectrum (CompactOpens X)) :
    (isoLatticeSpectrum X).inv p = (LatticeSpectrum.ofPointHomeomorph X).symm p :=
  (rfl)

end TauCeti.SpectralSpaceCat
