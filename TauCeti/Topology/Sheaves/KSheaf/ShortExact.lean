/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import TauCeti.Algebra.Homology.Embedding.Restriction.Shift
public import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
public import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
public import TauCeti.CategoryTheory.ObjectProperty.FunctorCategory.Shift
public import TauCeti.Topology.Sets.Compacts
public import TauCeti.Topology.Sheaves.KSheaf.Homotopy
import TauCeti.Topology.Sheaves.KSheaf.Kernel

/-!
# Short exact sequences and mapping cones of homotopy K-sheaves

Homotopy K-sheaves (`TopCat.KPresheaf.IsHomotopyKSheaf`, Pardon, Definition A.2.5) are the
K-presheaves of cochain complexes which satisfy the K-sheaf axioms up to quasi-isomorphism. The
virtual cochain complexes of implicit atlases are built from them by cones and finite totals, so
the class has to be closed under these operations. This file proves that it is closed under
extensions, and that it contains the mapping cones of its morphisms: the case of sequences of
length two of Pardon's Lemma A.2.11.

* **Two out of three** (`CategoryTheory.ShortComplex.ShortExact.isHomotopyKSheaf_X₁`,
  `CategoryTheory.ShortComplex.ShortExact.isHomotopyKSheaf_X₂`,
  `CategoryTheory.ShortComplex.ShortExact.isHomotopyKSheaf_X₃`). In a short exact sequence
  `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of K-presheaves of cochain complexes, if two of the three terms are
  homotopy K-sheaves, so is the third. Each axiom compares the three terms through a morphism of
  short exact sequences of complexes and the long exact cohomology sequences: the three empty
  sections; the mapping cones of the Mayer–Vietoris maps of the three terms, which form a short
  exact sequence (`CochainComplex.mappingCone.shortExact_mapShortComplex`) mapping to the
  sections over the intersection by the natural map `TopCat.KPresheaf.mayerVietorisDesc`
  (`TopCat.KPresheaf.mappingConeMap_comp_mayerVietorisDesc`); and the colimits over compact
  neighbourhoods, which remain short exact because filtered colimits are exact. The last two
  comparisons are stated on their own: the Mayer–Vietoris comparison square by square
  (`CategoryTheory.ShortComplex.ShortExact.quasiIso_mayerVietorisDesc_X₂` and its variants), for
  K-presheaves which satisfy only the first two axioms, with its consequence for mapping cones
  (`TopCat.KPresheaf.quasiIso_mayerVietorisDesc_mappingConeFunctor`); and the colimit comparison
  for one compact set
  (`CategoryTheory.ShortComplex.ShortExact.exists_isColimit_quasiIso_desc_X₂` and its variants),
  for K-presheaves which only satisfy the colimit axiom.
* **Acyclic K-presheaves** (`TopCat.KPresheaf.isHomotopyKSheaf_of_acyclic`). A K-presheaf of
  acyclic complexes is a homotopy K-sheaf, since every map between acyclic complexes is a
  quasi-isomorphism.
* **Mapping cones** (`TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor`). The mapping cone
  `K ↦ cone (τ_K)` of a morphism `τ : F ⟶ G` of homotopy K-sheaves is a homotopy K-sheaf. It sits
  in the short exact sequence `G ⟶ cone τ ⟶ F⟦1⟧`, whose third term, the shift of `F`, is
  the cokernel of `F ⟶ cone (𝟙 F)` into the acyclic mapping cone of the identity
  (`CategoryTheory.NatTrans.shortExact_mappingConeInrShortComplex`). The same argument shows
  that mapping cones inherit the colimit axiom alone
  (`TopCat.KPresheaf.exists_isColimit_quasiIso_desc_mappingConeFunctor`).
* **Finite coproducts** (`TopCat.KPresheaf.isHomotopyKSheaf_of_isColimit_cofan`). A finite
  coproduct of homotopy K-sheaves is a homotopy K-sheaf: a binary coproduct is a biproduct, the
  middle term of a split short exact sequence, and the empty coproduct is zero. As a property of
  K-presheaves (`TopCat.KPresheaf.isHomotopyKSheafProperty`), the homotopy K-sheaves are closed
  under isomorphisms, extensions and finite coproducts, and contain zero.
* **The Mayer–Vietoris property** (`TopCat.KPresheaf.mayerVietorisProperty`). The K-presheaves
  satisfying the Mayer–Vietoris axiom alone are likewise closed under isomorphisms, extensions,
  finite products and shifts (`TopCat.KPresheaf.mayerVietorisProperty_comp_shiftFunctor`), and
  contain zero.
* **The colimit property** (`TopCat.KPresheaf.colimitAxiomProperty`). The K-presheaves satisfying
  the colimit axiom alone are closed under isomorphisms, extensions and shifts
  (`TopCat.KPresheaf.colimitAxiomProperty_comp_shiftFunctor`), and contain zero.
* **Shifts** (`TopCat.KPresheaf.IsHomotopyKSheaf.comp_shiftFunctor`,
  `TopCat.KPresheaf.isHomotopyKSheaf_comp_shiftFunctor_iff`). The shift `K ↦ F(K)⟦n⟧` of a
  homotopy K-sheaf is one for every `n : ℤ`: the shift by `1` is the cokernel of
  `F ⟶ cone (𝟙 F)`, and `F` is the kernel of `cone (𝟙 F) ⟶ F⟦1⟧`. Reading a K-presheaf of chain
  complexes in other cochain degrees is a shift, so it is a homotopy K-sheaf in one reading
  exactly when it is in every other
  (`TopCat.KPresheaf.isHomotopyKSheaf_comp_extendFunctor_embeddingUpIntLE_iff`).

The colimit axiom uses that filtered colimits in `C` are exact and that `X` is weakly locally
compact, as in Pardon's setting of locally compact Hausdorff spaces.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.isHomotopyKSheaf_X₂`: the middle term of a short exact
  sequence of homotopy K-sheaves is a homotopy K-sheaf, and similarly for the outer terms.
* `CategoryTheory.ShortComplex.ShortExact.quasiIso_mayerVietorisDesc_X₂`: the same two out of
  three for the Mayer–Vietoris axiom alone, square by square, and similarly for the outer terms.
* `TopCat.KPresheaf.isHomotopyKSheaf_of_acyclic`: acyclic K-presheaves are homotopy K-sheaves.
* `TopCat.KPresheaf.quasiIso_mayerVietorisDesc_mappingConeFunctor`: the Mayer–Vietoris axiom
  passes to mapping cones, without the colimit axiom.
* `TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor`: mapping cones of morphisms of homotopy
  K-sheaves are homotopy K-sheaves.
* `CategoryTheory.ShortComplex.ShortExact.exists_isColimit_quasiIso_desc_X₂` and
  `TopCat.KPresheaf.exists_isColimit_quasiIso_desc_mappingConeFunctor`: the colimit axiom alone
  is closed under extensions and mapping cones.
* `TopCat.KPresheaf.isHomotopyKSheaf_of_isColimit_cofan`: homotopy K-sheaves are closed under
  finite coproducts.
* `TopCat.KPresheaf.isHomotopyKSheafProperty`: the homotopy K-sheaves as an `ObjectProperty`, with
  instances for closure under isomorphisms, extensions and finite coproducts.
* `TopCat.KPresheaf.mayerVietorisProperty`: the K-presheaves satisfying the Mayer–Vietoris axiom,
  as an `ObjectProperty` closed under isomorphisms, extensions, finite products and shifts.
* `TopCat.KPresheaf.colimitAxiomProperty`: the K-presheaves satisfying the colimit axiom, as an
  `ObjectProperty` closed under isomorphisms, extensions and shifts.
* `TopCat.KPresheaf.IsHomotopyKSheaf.comp_shiftFunctor`: homotopy K-sheaves are closed under
  shifts.
* `TopCat.KPresheaf.isHomotopyKSheaf_comp_extendFunctor_embeddingUpIntLE_iff`: a K-presheaf of
  chain complexes is a homotopy K-sheaf in one reading in cochain degrees exactly when it is in
  every other.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Appendix A.2, Definition A.2.5 and
  Lemma A.2.11.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex CochainComplex

universe w v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] {C : Type u} [Category.{v} C] [Abelian C]

variable {S : ShortComplex (KPresheaf (CochainComplex C ℤ) X)}

omit [T2Space X] in
@[reassoc]
private lemma f_app_comp_g_app (S : ShortComplex (KPresheaf (CochainComplex C ℤ) X))
    (K : (Compacts X)ᵒᵖ) : S.f.app K ≫ S.g.app K = 0 := by
  rw [← NatTrans.comp_app, S.zero, NatTrans.app_zero]

/-- The short complex of sections of `S` over a compact set `K`. -/
private noncomputable abbrev sectionsShortComplex
    (S : ShortComplex (KPresheaf (CochainComplex C ℤ) X)) (K : Compacts X) :
    ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (S.f.app (op K)) (S.g.app (op K)) (f_app_comp_g_app S (op K))

/-- The morphism of short complexes of cochain complexes from the sections over `K₂ ∪ K₃` to the
sums of the sections over `K₂` and over `K₃`, given by the pairs of restrictions. -/
private noncomputable def restrictionHom (S : ShortComplex (KPresheaf (CochainComplex C ℤ) X))
    {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄) :
    sectionsShortComplex S K₄ ⟶ ShortComplex.mk
      (biprod.map (S.f.app (op K₂)) (S.f.app (op K₃)))
      (biprod.map (S.g.app (op K₂)) (S.g.app (op K₃)))
      (by apply biprod.hom_ext' <;> simp [f_app_comp_g_app_assoc]) where
  τ₁ := biprod.lift (S.X₁.map (opHomOfLE h.le₂₄)) (S.X₁.map (opHomOfLE h.le₃₄))
  τ₂ := biprod.lift (S.X₂.map (opHomOfLE h.le₂₄)) (S.X₂.map (opHomOfLE h.le₃₄))
  τ₃ := biprod.lift (S.X₃.map (opHomOfLE h.le₂₄)) (S.X₃.map (opHomOfLE h.le₃₄))
  comm₁₂ := by apply biprod.hom_ext <;> simp
  comm₂₃ := by apply biprod.hom_ext <;> simp

/-- The Mayer–Vietoris maps of the three terms of `S`, as a morphism of short complexes from the
mapping cones of the restrictions to the sections over `K₂ ∩ K₃`. -/
private noncomputable def mayerVietorisHom (S : ShortComplex (KPresheaf (CochainComplex C ℤ) X))
    {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄) :
    mappingCone.mapShortComplex (restrictionHom S h) ⟶ sectionsShortComplex S K₁ where
  τ₁ := S.X₁.mayerVietorisDesc h
  τ₂ := S.X₂.mayerVietorisDesc h
  τ₃ := S.X₃.mayerVietorisDesc h
  comm₁₂ := (mappingConeMap_comp_mayerVietorisDesc S.f h).symm
  comm₂₃ := (mappingConeMap_comp_mayerVietorisDesc S.g h).symm

omit [T2Space X] in
private lemma shortExact_sectionsShortComplex (hS : S.ShortExact) (K : Compacts X) :
    (sectionsShortComplex S K).ShortExact :=
  hS.map_of_exact ((evaluation _ _).obj (op K))

omit [T2Space X] in
private lemma shortExact_restrictionHom_target (hS : S.ShortExact) (K₂ K₃ : Compacts X) :
    (ShortComplex.mk (biprod.map (S.f.app (op K₂)) (S.f.app (op K₃)))
      (biprod.map (S.g.app (op K₂)) (S.g.app (op K₃)))
      (by apply biprod.hom_ext' <;> simp [f_app_comp_g_app_assoc])).ShortExact :=
  (shortExact_sectionsShortComplex hS K₂).biprod (shortExact_sectionsShortComplex hS K₃)

/-- The short exact sequences compared by the Mayer–Vietoris maps of the three terms of `S`. -/
private lemma shortExact_mayerVietorisHom (hS : S.ShortExact) {K₁ K₂ K₃ K₄ : Compacts X}
    (h : Lattice.BicartSq K₁ K₂ K₃ K₄) :
    (mappingCone.mapShortComplex (restrictionHom S h)).ShortExact ∧
      (sectionsShortComplex S K₁).ShortExact :=
  ⟨mappingCone.shortExact_mapShortComplex _ (shortExact_sectionsShortComplex hS K₄)
    (shortExact_restrictionHom_target hS K₂ K₃), shortExact_sectionsShortComplex hS K₁⟩

end TopCat.KPresheaf

/-! ### The Mayer–Vietoris axiom in short exact sequences -/

namespace CategoryTheory.ShortComplex.ShortExact

open TopCat TopCat.KPresheaf HomologySequence

variable {X : TopCat.{w}} [T2Space X] {C : Type u} [Category.{v} C] [Abelian C]
  {S : ShortComplex (KPresheaf (CochainComplex C ℤ) X)} (hS : S.ShortExact)
  {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄)
include hS

/-- In a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of K-presheaves of cochain complexes, if the
Mayer–Vietoris maps of `F₁` and `F₃` for a bicartesian square of compact sets are
quasi-isomorphisms, so is that of `F₂`. -/
theorem quasiIso_mayerVietorisDesc_X₂ (h₁ : _root_.QuasiIso (S.X₁.mayerVietorisDesc h))
    (h₃ : _root_.QuasiIso (S.X₃.mayerVietorisDesc h)) :
    _root_.QuasiIso (S.X₂.mayerVietorisDesc h) :=
  quasiIso_τ₂ (mayerVietorisHom S h) (shortExact_mayerVietorisHom hS h).1
    (shortExact_mayerVietorisHom hS h).2 h₁ h₃

/-- In a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of K-presheaves of cochain complexes, if the
Mayer–Vietoris maps of `F₂` and `F₃` for a bicartesian square of compact sets are
quasi-isomorphisms, so is that of `F₁`. -/
theorem quasiIso_mayerVietorisDesc_X₁ (h₂ : _root_.QuasiIso (S.X₂.mayerVietorisDesc h))
    (h₃ : _root_.QuasiIso (S.X₃.mayerVietorisDesc h)) :
    _root_.QuasiIso (S.X₁.mayerVietorisDesc h) :=
  quasiIso_τ₁ (mayerVietorisHom S h) (shortExact_mayerVietorisHom hS h).1
    (shortExact_mayerVietorisHom hS h).2 h₂ h₃

/-- In a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of K-presheaves of cochain complexes, if the
Mayer–Vietoris maps of `F₁` and `F₂` for a bicartesian square of compact sets are
quasi-isomorphisms, so is that of `F₃`. -/
theorem quasiIso_mayerVietorisDesc_X₃ (h₁ : _root_.QuasiIso (S.X₁.mayerVietorisDesc h))
    (h₂ : _root_.QuasiIso (S.X₂.mayerVietorisDesc h)) :
    _root_.QuasiIso (S.X₃.mayerVietorisDesc h) :=
  quasiIso_τ₃ (mayerVietorisHom S h) (shortExact_mayerVietorisHom hS h).1
    (shortExact_mayerVietorisHom hS h).2 h₁ h₂

end CategoryTheory.ShortComplex.ShortExact

/-! ### Two out of three -/

namespace CategoryTheory.ShortComplex.ShortExact

open TopCat TopCat.KPresheaf HomologySequence

variable {X : TopCat.{w}} [T2Space X] {C : Type u} [Category.{v} C] [Abelian C]
  [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] [WeaklyLocallyCompactSpace X]
  {S : ShortComplex (KPresheaf (CochainComplex C ℤ) X)} (hS : S.ShortExact)
include hS

/-- **The colimit axiom is closed under extensions.** In a short exact sequence
`0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of K-presheaves of cochain complexes, if the maps to `F₁(K)` and `F₃(K)`
from colimits over the compact neighbourhoods of `K` are quasi-isomorphisms, so is the map to
`F₂(K)`. -/
theorem exists_isColimit_quasiIso_desc_X₂ (K : Compacts X)
    (h₁ : ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ S.X₁))
      (hc : IsColimit c), _root_.QuasiIso (hc.desc (S.X₁.coconeOfCompacts K)))
    (h₃ : ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ S.X₃))
      (hc : IsColimit c), _root_.QuasiIso (hc.desc (S.X₃.coconeOfCompacts K))) :
    ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ S.X₂)) (hc : IsColimit c),
      _root_.QuasiIso (hc.desc (S.X₂.coconeOfCompacts K)) :=
  ⟨_, colimit.isColimit _, quasiIso_τ₂ (colimNhdsHom K S) (hS.map_of_exact (colimNhds K))
    (shortExact_sectionsShortComplex hS K) (quasiIso_desc_of_exists_isColimit h₁ _)
    (quasiIso_desc_of_exists_isColimit h₃ _)⟩

/-- In a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of K-presheaves of cochain complexes, if the
maps to `F₂(K)` and `F₃(K)` from colimits over the compact neighbourhoods of `K` are
quasi-isomorphisms, so is the map to `F₁(K)`. -/
theorem exists_isColimit_quasiIso_desc_X₁ (K : Compacts X)
    (h₂ : ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ S.X₂))
      (hc : IsColimit c), _root_.QuasiIso (hc.desc (S.X₂.coconeOfCompacts K)))
    (h₃ : ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ S.X₃))
      (hc : IsColimit c), _root_.QuasiIso (hc.desc (S.X₃.coconeOfCompacts K))) :
    ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ S.X₁)) (hc : IsColimit c),
      _root_.QuasiIso (hc.desc (S.X₁.coconeOfCompacts K)) :=
  ⟨_, colimit.isColimit _, quasiIso_τ₁ (colimNhdsHom K S) (hS.map_of_exact (colimNhds K))
    (shortExact_sectionsShortComplex hS K) (quasiIso_desc_of_exists_isColimit h₂ _)
    (quasiIso_desc_of_exists_isColimit h₃ _)⟩

/-- In a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of K-presheaves of cochain complexes, if the
maps to `F₁(K)` and `F₂(K)` from colimits over the compact neighbourhoods of `K` are
quasi-isomorphisms, so is the map to `F₃(K)`. -/
theorem exists_isColimit_quasiIso_desc_X₃ (K : Compacts X)
    (h₁ : ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ S.X₁))
      (hc : IsColimit c), _root_.QuasiIso (hc.desc (S.X₁.coconeOfCompacts K)))
    (h₂ : ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ S.X₂))
      (hc : IsColimit c), _root_.QuasiIso (hc.desc (S.X₂.coconeOfCompacts K))) :
    ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ S.X₃)) (hc : IsColimit c),
      _root_.QuasiIso (hc.desc (S.X₃.coconeOfCompacts K)) :=
  ⟨_, colimit.isColimit _, quasiIso_τ₃ (colimNhdsHom K S) (hS.map_of_exact (colimNhds K))
    (shortExact_sectionsShortComplex hS K) (quasiIso_desc_of_exists_isColimit h₁ _)
    (quasiIso_desc_of_exists_isColimit h₂ _)⟩

/-- **Homotopy K-sheaves are closed under extensions.** In a short exact sequence
`0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of K-presheaves of cochain complexes, if `F₁` and `F₃` are homotopy
K-sheaves, so is `F₂`. -/
theorem isHomotopyKSheaf_X₂ (h₁ : S.X₁.IsHomotopyKSheaf) (h₃ : S.X₃.IsHomotopyKSheaf) :
    S.X₂.IsHomotopyKSheaf where
  acyclic_bot := (shortExact_sectionsShortComplex hS ⊥).acyclic_X₂ h₁.acyclic_bot h₃.acyclic_bot
  quasiIso_mayerVietorisDesc h :=
    hS.quasiIso_mayerVietorisDesc_X₂ h (h₁.quasiIso_mayerVietorisDesc h)
      (h₃.quasiIso_mayerVietorisDesc h)
  exists_isColimit_quasiIso_desc K := hS.exists_isColimit_quasiIso_desc_X₂ K
    (h₁.exists_isColimit_quasiIso_desc K) (h₃.exists_isColimit_quasiIso_desc K)

/-- In a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of K-presheaves of cochain complexes, if
`F₂` and `F₃` are homotopy K-sheaves, so is `F₁`. -/
theorem isHomotopyKSheaf_X₁ (h₂ : S.X₂.IsHomotopyKSheaf) (h₃ : S.X₃.IsHomotopyKSheaf) :
    S.X₁.IsHomotopyKSheaf where
  acyclic_bot := (shortExact_sectionsShortComplex hS ⊥).acyclic_X₁
    (quasiIso_of_acyclic _ h₂.acyclic_bot h₃.acyclic_bot)
  quasiIso_mayerVietorisDesc h :=
    hS.quasiIso_mayerVietorisDesc_X₁ h (h₂.quasiIso_mayerVietorisDesc h)
      (h₃.quasiIso_mayerVietorisDesc h)
  exists_isColimit_quasiIso_desc K := hS.exists_isColimit_quasiIso_desc_X₁ K
    (h₂.exists_isColimit_quasiIso_desc K) (h₃.exists_isColimit_quasiIso_desc K)

/-- In a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of K-presheaves of cochain complexes, if
`F₁` and `F₂` are homotopy K-sheaves, so is `F₃`. -/
theorem isHomotopyKSheaf_X₃ (h₁ : S.X₁.IsHomotopyKSheaf) (h₂ : S.X₂.IsHomotopyKSheaf) :
    S.X₃.IsHomotopyKSheaf where
  acyclic_bot := (shortExact_sectionsShortComplex hS ⊥).acyclic_X₃
    (quasiIso_of_acyclic _ h₁.acyclic_bot h₂.acyclic_bot)
  quasiIso_mayerVietorisDesc h :=
    hS.quasiIso_mayerVietorisDesc_X₃ h (h₁.quasiIso_mayerVietorisDesc h)
      (h₂.quasiIso_mayerVietorisDesc h)
  exists_isColimit_quasiIso_desc K := hS.exists_isColimit_quasiIso_desc_X₃ K
    (h₁.exists_isColimit_quasiIso_desc K) (h₂.exists_isColimit_quasiIso_desc K)

end CategoryTheory.ShortComplex.ShortExact

/-! ### The Mayer–Vietoris axiom for acyclic K-presheaves and mapping cones -/

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] {C : Type u} [Category.{v} C] [Abelian C]

/-- If a K-presheaf of cochain complexes is acyclic at the four corners of a bicartesian square of
compact sets, its Mayer–Vietoris map for the square is a quasi-isomorphism, being a map between
acyclic complexes. -/
theorem quasiIso_mayerVietorisDesc_of_acyclic {F : KPresheaf (CochainComplex C ℤ) X}
    {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄)
    (h₁ : (F.obj (op K₁)).Acyclic) (h₂ : (F.obj (op K₂)).Acyclic)
    (h₃ : (F.obj (op K₃)).Acyclic) (h₄ : (F.obj (op K₄)).Acyclic) :
    QuasiIso (F.mayerVietorisDesc h) :=
  quasiIso_of_acyclic _
    ((quasiIso_iff_acyclic_mappingCone _).1
      (quasiIso_of_acyclic _ h₄ ((acyclic_biprod_iff _ _).2 ⟨h₂, h₃⟩))) h₁

omit [T2Space X] in
/-- The mapping cone `K ↦ cone (𝟙 F(K))` of the identity of a K-presheaf of cochain complexes is
acyclic at every compact set. -/
theorem acyclic_mappingConeFunctor_id_obj (F : KPresheaf (CochainComplex C ℤ) X)
    (K : Compacts X) : ((NatTrans.mappingConeFunctor (𝟙 F)).obj (op K)).Acyclic :=
  (quasiIso_iff_acyclic_mappingCone (𝟙 (F.obj (op K)))).1 inferInstance

/-- **The Mayer–Vietoris axiom for mapping cones.** If the Mayer–Vietoris maps of the K-presheaves
`F` and `G` for a bicartesian square of compact sets are quasi-isomorphisms, so is that of the
mapping cone `K ↦ cone (τ_K)` of a morphism `τ : F ⟶ G`. -/
theorem quasiIso_mayerVietorisDesc_mappingConeFunctor {F G : KPresheaf (CochainComplex C ℤ) X}
    (τ : F ⟶ G) {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄)
    [hF : QuasiIso (F.mayerVietorisDesc h)] [hG : QuasiIso (G.mayerVietorisDesc h)] :
    QuasiIso (mayerVietorisDesc (NatTrans.mappingConeFunctor τ) h) :=
  -- `cone τ` is an extension of `F⟦1⟧` by `G`, and `F⟦1⟧` is the cokernel of `F ⟶ cone (𝟙 F)`,
  -- whose middle term is acyclic
  (NatTrans.shortExact_mappingConeInrShortComplex τ).quasiIso_mayerVietorisDesc_X₂ h hG
    ((NatTrans.shortExact_mappingConeInrShortComplex (𝟙 F)).quasiIso_mayerVietorisDesc_X₃ h hF
      (quasiIso_mayerVietorisDesc_of_acyclic h (acyclic_mappingConeFunctor_id_obj F _)
        (acyclic_mappingConeFunctor_id_obj F _) (acyclic_mappingConeFunctor_id_obj F _)
        (acyclic_mappingConeFunctor_id_obj F _)))

end TopCat.KPresheaf

/-! ### The Mayer–Vietoris property -/

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] {C : Type u} [Category.{v} C] [Abelian C]

variable (X C) in
/-- The K-presheaves of cochain complexes satisfying the Mayer–Vietoris axiom, the second
homotopy K-sheaf axiom of Pardon (Definition A.2.5): the Mayer–Vietoris map of every bicartesian
square of compact sets is a quasi-isomorphism. -/
def mayerVietorisProperty : ObjectProperty (KPresheaf (CochainComplex C ℤ) X) :=
  fun F ↦ ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄ (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
    QuasiIso (F.mayerVietorisDesc h)

@[simp]
lemma mayerVietorisProperty_iff (F : KPresheaf (CochainComplex C ℤ) X) :
    mayerVietorisProperty X C F ↔ ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄
      (h : Lattice.BicartSq K₁ K₂ K₃ K₄), QuasiIso (F.mayerVietorisDesc h) :=
  Iff.rfl

instance : (mayerVietorisProperty X C).IsClosedUnderIsomorphisms :=
  ⟨fun e hF _ _ _ _ h ↦ have := hF h; quasiIso_mayerVietorisDesc_of_iso e h⟩

open ZeroObject in
instance : (mayerVietorisProperty X C).ContainsZero :=
  ⟨⟨0, isZero_zero _, fun _ _ _ _ h ↦ quasiIso_mayerVietorisDesc_of_acyclic h
    (acyclic_of_isZero _ ((isZero_zero _).obj _)) (acyclic_of_isZero _ ((isZero_zero _).obj _))
    (acyclic_of_isZero _ ((isZero_zero _).obj _)) (acyclic_of_isZero _ ((isZero_zero _).obj _))⟩⟩

instance : (mayerVietorisProperty X C).IsClosedUnderExtensions :=
  ⟨fun hS h₁ h₃ _ _ _ _ h ↦ hS.quasiIso_mayerVietorisDesc_X₂ h (h₁ h) (h₃ h)⟩

/-- A binary product is a biproduct, an extension of its two factors. -/
instance : (mayerVietorisProperty X C).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ h₁ h₂ ↦
    ObjectProperty.prop_biprod _ h₁ h₂

instance : (mayerVietorisProperty X C).IsClosedUnderFiniteProducts :=
  .mk'

/-- The K-presheaf `K ↦ F(K)⟦n⟧` satisfies the Mayer–Vietoris axiom when `F` does, for every
`n : ℤ`: the shift by `1` is the cokernel of `F ⟶ cone (𝟙 F)`, and `F` is the kernel of
`cone (𝟙 F) ⟶ F⟦1⟧`, whose middle term is acyclic. -/
theorem mayerVietorisProperty_comp_shiftFunctor {F : KPresheaf (CochainComplex C ℤ) X}
    (hF : mayerVietorisProperty X C F) (n : ℤ) :
    mayerVietorisProperty X C (F ⋙ shiftFunctor (CochainComplex C ℤ) n) := by
  have hcone (F : KPresheaf (CochainComplex C ℤ) X) :
      mayerVietorisProperty X C (NatTrans.mappingConeFunctor (𝟙 F)) := fun _ _ _ _ h ↦
    quasiIso_mayerVietorisDesc_of_acyclic h (acyclic_mappingConeFunctor_id_obj F _)
      (acyclic_mappingConeFunctor_id_obj F _) (acyclic_mappingConeFunctor_id_obj F _)
      (acyclic_mappingConeFunctor_id_obj F _)
  refine (mayerVietorisProperty X C).prop_comp_shiftFunctor (fun F hF _ _ _ _ h ↦ ?_)
    (fun F hF _ _ _ _ h ↦ ?_) hF n
  · exact (NatTrans.shortExact_mappingConeInrShortComplex (𝟙 F)).quasiIso_mayerVietorisDesc_X₃ h
      (hF h) (hcone F h)
  · exact (NatTrans.shortExact_mappingConeInrShortComplex (𝟙 F)).quasiIso_mayerVietorisDesc_X₁ h
      (hcone F h) (hF h)

end TopCat.KPresheaf

/-! ### Acyclic K-presheaves and mapping cones -/

namespace TopCat.KPresheaf

open ZeroObject

variable {X : TopCat.{w}} [T2Space X] {C : Type u} [Category.{v} C] [Abelian C]
  [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] [WeaklyLocallyCompactSpace X]

/-- A K-presheaf of acyclic cochain complexes is a homotopy K-sheaf: each of the axioms asks for a
map between acyclic complexes to be a quasi-isomorphism, the colimits of acyclic complexes over the
compact neighbourhoods of a compact set being acyclic because filtered colimits commute with
cohomology. -/
theorem isHomotopyKSheaf_of_acyclic {F : KPresheaf (CochainComplex C ℤ) X}
    (hF : ∀ K : Compacts X, (F.obj (op K)).Acyclic) : F.IsHomotopyKSheaf where
  acyclic_bot := hF ⊥
  quasiIso_mayerVietorisDesc h :=
    quasiIso_mayerVietorisDesc_of_acyclic h (hF _) (hF _) (hF _) (hF _)
  exists_isColimit_quasiIso_desc K := by
    refine ⟨_, colimit.isColimit _, quasiIso_of_acyclic _ (fun n ↦ ?_) (hF K)⟩
    rw [exactAt_iff_isZero_homology]
    exact (IsZero.iff_id_eq_zero _).2
      ((isColimitOfPreserves (homologyFunctor C (ComplexShape.up ℤ) n)
        (colimit.isColimit _)).hom_ext fun L ↦ ((hF _ n).isZero_homology).eq_of_src _ _)

/-- The mapping cone `K ↦ cone (𝟙 F(K))` of the identity is a homotopy K-sheaf, being acyclic. -/
private theorem isHomotopyKSheaf_mappingConeFunctor_id (F : KPresheaf (CochainComplex C ℤ) X) :
    IsHomotopyKSheaf (NatTrans.mappingConeFunctor (𝟙 F)) :=
  isHomotopyKSheaf_of_acyclic (acyclic_mappingConeFunctor_id_obj F)

variable {F : KPresheaf (CochainComplex C ℤ) X}

/-- The shift by `1` of a homotopy K-sheaf is a homotopy K-sheaf: it is the cokernel of
`F ⟶ cone (𝟙 F)`, whose middle term is acyclic. -/
private theorem IsHomotopyKSheaf.comp_shiftFunctor_one (hF : F.IsHomotopyKSheaf) :
    IsHomotopyKSheaf (F ⋙ shiftFunctor (CochainComplex C ℤ) (1 : ℤ)) :=
  (NatTrans.shortExact_mappingConeInrShortComplex (𝟙 F)).isHomotopyKSheaf_X₃ hF
    (isHomotopyKSheaf_mappingConeFunctor_id F)

/-- A K-presheaf whose shift by `1` is a homotopy K-sheaf is a homotopy K-sheaf: it is the kernel
of `cone (𝟙 F) ⟶ F⟦1⟧`, whose middle term is acyclic. -/
private theorem IsHomotopyKSheaf.of_comp_shiftFunctor_one
    (hF : IsHomotopyKSheaf (F ⋙ shiftFunctor (CochainComplex C ℤ) (1 : ℤ))) :
    F.IsHomotopyKSheaf :=
  (NatTrans.shortExact_mappingConeInrShortComplex (𝟙 F)).isHomotopyKSheaf_X₁
    (isHomotopyKSheaf_mappingConeFunctor_id F) hF

variable {G : KPresheaf (CochainComplex C ℤ) X} (τ : F ⟶ G)

/-- **The colimit axiom for mapping cones.** For a morphism `τ : F ⟶ G` of K-presheaves of
cochain complexes, if the maps to `F(K)` and `G(K)` from colimits over the compact neighbourhoods
of `K` are quasi-isomorphisms, so is the map to `cone (τ_K)`. -/
theorem exists_isColimit_quasiIso_desc_mappingConeFunctor (K : Compacts X)
    (hF : ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ F))
      (hc : IsColimit c), QuasiIso (hc.desc (F.coconeOfCompacts K)))
    (hG : ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ G))
      (hc : IsColimit c), QuasiIso (hc.desc (G.coconeOfCompacts K))) :
    ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙
        NatTrans.mappingConeFunctor τ))
      (hc : IsColimit c), QuasiIso (hc.desc (coconeOfCompacts (NatTrans.mappingConeFunctor τ) K)) :=
  -- the shift `F⟦1⟧` of `F` is the cokernel of `F ⟶ cone (𝟙 F)`, whose middle term is acyclic
  (NatTrans.shortExact_mappingConeInrShortComplex τ).exists_isColimit_quasiIso_desc_X₂ K hG
    ((NatTrans.shortExact_mappingConeInrShortComplex (𝟙 F)).exists_isColimit_quasiIso_desc_X₃ K hF
      ((isHomotopyKSheaf_mappingConeFunctor_id F).exists_isColimit_quasiIso_desc K))

/-- **Pardon, Lemma A.2.11, for mapping cones.** The mapping cone `K ↦ cone (τ_K)` of a morphism
`τ : F ⟶ G` of homotopy K-sheaves is a homotopy K-sheaf. -/
theorem isHomotopyKSheaf_mappingConeFunctor (hF : F.IsHomotopyKSheaf) (hG : G.IsHomotopyKSheaf) :
    IsHomotopyKSheaf (NatTrans.mappingConeFunctor τ) :=
  -- the shift `F⟦1⟧` of `F` is the cokernel of `F ⟶ cone (𝟙 F)`, whose middle term is acyclic
  (NatTrans.shortExact_mappingConeInrShortComplex τ).isHomotopyKSheaf_X₂ hG
    hF.comp_shiftFunctor_one

end TopCat.KPresheaf

/-! ### The colimit property -/

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Abelian C]

variable (X C) in
/-- The K-presheaves of cochain complexes satisfying the colimit axiom, the third homotopy K-sheaf
axiom of Pardon (Definition A.2.5): for every compact set `K`, the map to `F(K)` from a colimit of
the `F(K')` over the compact neighbourhoods `K'` of `K` is a quasi-isomorphism. -/
def colimitAxiomProperty : ObjectProperty (KPresheaf (CochainComplex C ℤ) X) :=
  fun F ↦ ∀ K : Compacts X,
    ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ F)) (hc : IsColimit c),
      QuasiIso (hc.desc (F.coconeOfCompacts K))

@[simp]
lemma colimitAxiomProperty_iff (F : KPresheaf (CochainComplex C ℤ) X) :
    colimitAxiomProperty X C F ↔ ∀ K : Compacts X,
      ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ F)) (hc : IsColimit c),
        QuasiIso (hc.desc (F.coconeOfCompacts K)) :=
  Iff.rfl

instance : (colimitAxiomProperty X C).IsClosedUnderIsomorphisms :=
  ⟨fun e hF K ↦ exists_isColimit_quasiIso_desc_of_iso e K (hF K)⟩

variable [T2Space X] [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
  [WeaklyLocallyCompactSpace X]

open ZeroObject in
instance : (colimitAxiomProperty X C).ContainsZero :=
  ⟨⟨0, isZero_zero _, IsHomotopyKSheaf.exists_isColimit_quasiIso_desc <|
    isHomotopyKSheaf_of_acyclic fun K ↦
      HomologicalComplex.acyclic_of_isZero _ ((isZero_zero _).obj (op K))⟩⟩

instance : (colimitAxiomProperty X C).IsClosedUnderExtensions :=
  ⟨fun hS h₁ h₃ K ↦ hS.exists_isColimit_quasiIso_desc_X₂ K (h₁ K) (h₃ K)⟩

/-- The K-presheaf `K ↦ F(K)⟦n⟧` satisfies the colimit axiom when `F` does, for every `n : ℤ`: the
shift by `1` is the cokernel of `F ⟶ cone (𝟙 F)`, and `F` is the kernel of `cone (𝟙 F) ⟶ F⟦1⟧`,
whose middle term is acyclic. -/
theorem colimitAxiomProperty_comp_shiftFunctor {F : KPresheaf (CochainComplex C ℤ) X}
    (hF : colimitAxiomProperty X C F) (n : ℤ) :
    colimitAxiomProperty X C (F ⋙ shiftFunctor (CochainComplex C ℤ) n) := by
  refine (colimitAxiomProperty X C).prop_comp_shiftFunctor (fun F hF K ↦ ?_)
    (fun F hF K ↦ ?_) hF n
  · exact (NatTrans.shortExact_mappingConeInrShortComplex (𝟙 F)).exists_isColimit_quasiIso_desc_X₃
      K (hF K) ((isHomotopyKSheaf_mappingConeFunctor_id F).exists_isColimit_quasiIso_desc K)
  · exact (NatTrans.shortExact_mappingConeInrShortComplex (𝟙 F)).exists_isColimit_quasiIso_desc_X₁
      K ((isHomotopyKSheaf_mappingConeFunctor_id F).exists_isColimit_quasiIso_desc K) (hF K)

end TopCat.KPresheaf

/-! ### Finite coproducts -/

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] {C : Type u} [Category.{v} C] [Abelian C]
  [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] [WeaklyLocallyCompactSpace X]

variable (X C) in
/-- The homotopy K-sheaves, as a property of K-presheaves of cochain complexes. -/
def isHomotopyKSheafProperty : ObjectProperty (KPresheaf (CochainComplex C ℤ) X) :=
  fun F ↦ F.IsHomotopyKSheaf

omit [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] [WeaklyLocallyCompactSpace X] in
@[simp]
lemma isHomotopyKSheafProperty_iff (F : KPresheaf (CochainComplex C ℤ) X) :
    isHomotopyKSheafProperty X C F ↔ F.IsHomotopyKSheaf :=
  Iff.rfl

instance : (isHomotopyKSheafProperty X C).IsClosedUnderIsomorphisms :=
  ⟨fun e hF ↦ IsHomotopyKSheaf.of_iso e hF⟩

open ZeroObject in
instance : (isHomotopyKSheafProperty X C).ContainsZero :=
  ⟨⟨0, isZero_zero _, isHomotopyKSheaf_of_acyclic fun K ↦
    HomologicalComplex.acyclic_of_isZero _ ((isZero_zero _).obj (op K))⟩⟩

instance : (isHomotopyKSheafProperty X C).IsClosedUnderExtensions :=
  ⟨fun hS h₁ h₃ ↦ hS.isHomotopyKSheaf_X₂ h₁ h₃⟩

/-- A binary coproduct is a biproduct, an extension of its two summands. -/
instance : (isHomotopyKSheafProperty X C).IsClosedUnderBinaryCoproducts :=
  .mk' <| by
    rintro _ ⟨F, hF⟩
    exact ObjectProperty.prop_of_iso _
      (biprod.isoCoprod _ _ ≪≫ HasColimit.isoOfNatIso (diagramIsoPair F).symm)
      (ObjectProperty.prop_biprod _ (hF ⟨.left⟩) (hF ⟨.right⟩))

instance : (isHomotopyKSheafProperty X C).IsClosedUnderFiniteCoproducts :=
  .mk'

/-- **Finite coproducts of homotopy K-sheaves are homotopy K-sheaves.** If a K-presheaf of cochain
complexes is the coproduct of finitely many homotopy K-sheaves, it is a homotopy K-sheaf. -/
theorem isHomotopyKSheaf_of_isColimit_cofan {J : Type*} [Finite J]
    {F : J → KPresheaf (CochainComplex C ℤ) X} {c : Cofan F} (hc : IsColimit c)
    (hF : ∀ j, (F j).IsHomotopyKSheaf) : c.pt.IsHomotopyKSheaf :=
  (isHomotopyKSheafProperty X C).prop_of_isColimit_cofan hc hF

end TopCat.KPresheaf

/-! ### Shifts -/

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] {C : Type u} [Category.{v} C] [Abelian C]
  [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] [WeaklyLocallyCompactSpace X]
  {F : KPresheaf (CochainComplex C ℤ) X}

/-- The shift `K ↦ F(K)⟦n⟧` of a homotopy K-sheaf is a homotopy K-sheaf, for every `n : ℤ`. -/
theorem IsHomotopyKSheaf.comp_shiftFunctor (hF : F.IsHomotopyKSheaf) (n : ℤ) :
    IsHomotopyKSheaf (F ⋙ shiftFunctor (CochainComplex C ℤ) n) :=
  (isHomotopyKSheafProperty X C).prop_comp_shiftFunctor
    (fun _ h ↦ IsHomotopyKSheaf.comp_shiftFunctor_one h)
    (fun _ h ↦ IsHomotopyKSheaf.of_comp_shiftFunctor_one h) hF n

/-- A K-presheaf of cochain complexes is a homotopy K-sheaf exactly when its shift by `n` is. -/
theorem isHomotopyKSheaf_comp_shiftFunctor_iff (n : ℤ) :
    IsHomotopyKSheaf (F ⋙ shiftFunctor (CochainComplex C ℤ) n) ↔ F.IsHomotopyKSheaf :=
  ⟨fun h ↦ (h.comp_shiftFunctor (-n)).of_iso (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F
      (CategoryTheory.shiftFunctorCompIsoId (CochainComplex C ℤ) n (-n) (by omega)) ≪≫
    F.rightUnitor),
    fun h ↦ h.comp_shiftFunctor n⟩

/-- Reading a K-presheaf of chain complexes in the cochain degrees `M - •` instead of `N - •` is
a shift, so it is a homotopy K-sheaf in one reading exactly when it is in the other. -/
theorem isHomotopyKSheaf_comp_extendFunctor_embeddingUpIntLE_iff
    (G : KPresheaf (ChainComplex C ℕ) X) (M N : ℤ) :
    IsHomotopyKSheaf (G ⋙ (ComplexShape.embeddingUpIntLE M).extendFunctor C) ↔
      IsHomotopyKSheaf (G ⋙ (ComplexShape.embeddingUpIntLE N).extendFunctor C) := by
  have key (M N : ℤ)
      (h : IsHomotopyKSheaf (G ⋙ (ComplexShape.embeddingUpIntLE N).extendFunctor C)) :
      IsHomotopyKSheaf (G ⋙ (ComplexShape.embeddingUpIntLE M).extendFunctor C) :=
    (h.comp_shiftFunctor (N - M)).of_iso (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G
      (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift C (N - M) (by omega)).symm)
  exact ⟨key N M, key M N⟩

end TopCat.KPresheaf
