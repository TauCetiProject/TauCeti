/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Reindex
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Restrict

/-!
# The inclusion of virtual cochain complexes along a cut of codimension `n`

Let `𝒞 = (𝒜.restrictThickening hC Y hY).restrictRegLocus hR` be the restriction of an implicit
atlas `𝒜` on `X` to a subthickening `C_I ⊆ X_I` over `Y ⊆ X`, with regular loci `R_I ⊆ C_I`. When
`𝒞` is a transverse cut with `n` normal coordinates (`TauCeti.ImplicitAtlas.Core.transverseCut`),
such as the fiber product `Z = X₁ ×_M X₂` of two implicit atlases over an `n`-manifold `M` inside
their product (`TauCeti.ImplicitAtlas.fiberProd`), `𝒞` has virtual dimension `d`, while `𝒜` has
virtual dimension `d' = d + n`. The inclusion of deformation pairs `D^𝒞_(I,J,B) → D^𝒜_(I,J,B)`
induces the inclusion `C_vir^𝒞(−; B) ⟶ C_vir^𝒜(−; B)` of virtual cochain complexes formed in the
same dimension `d` (`TauCeti.ImplicitAtlas.Core.virtualComplexInclusion`), Pardon's raw
reindexing, whose boundary is unshifted. The virtual complex of `𝒜` in its own dimension `d'` is
the native shift `C_vir^(d)(−; B)[-n]` of the one formed in the dimension `d`
(`TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso`). This file composes the two into a chain map

`ι : C_vir^𝒞(−; B)[-n] ⟶ C_vir^𝒜(−; B)`

from the virtual complex of `𝒞` in its dimension `d`, shifted by `-n`, to that of `𝒜` in its
dimension `d'`: it raises the cochain degree by the codimension `n`.

* `TauCeti.ImplicitAtlas.Core.virtualComplexReindexInclusion`: the map of K-presheaves on `Y`,
  with compact sets of `Y` read in `X` through the pullback along `Y → X`.
* `TauCeti.ImplicitAtlas.Core.virtualComplexReindexInclusionTop`: for compact `X` and `Y`, the map
  of the virtual complexes of the whole spaces, `C_vir^𝒞(Y; B)[-n] ⟶ C_vir^𝒜(X; B)`. Followed by
  the restriction from `X` to `Y` it is the component at `Y` of the map of K-presheaves
  (`TauCeti.ImplicitAtlas.Core.virtualComplexReindexInclusionTop_comp_map`).
* **The sign.** In the degree `q`, the map of the whole spaces is `(-1)^(n (q - d'))` times the
  map of flag totals induced by the inclusions of the partial virtual complexes, between the terms
  of chain degree `d' + m_B - q` of the two flag totals
  (`TauCeti.ImplicitAtlas.Core.virtualComplexReindexInclusionTop_f`). Since `q - d'` is the degree
  `q - n` of the source minus its virtual dimension `d`, this is the sign `(-1)^(n (q_Z - d_Z))`
  inserted in the degree `q_Z` of the fiber product to compare the raw reindexing with the native
  shift. It is `+1` in the virtual dimension.

Its commutation with the global traces is in
`TauCeti.Topology.ImplicitAtlas.Trace.Codimension`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definitions 4.2.5–4.2.6 (the
  partial and global virtual cochain complexes) and the introduction to Section 5, which names the
  fiber-product property of virtual classes.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module Opposite

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X]

namespace Core

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {C : ∀ I : Finset A, Set (T I)}
  {hC : 𝒜.IsSubthickening C} {Y : Set X} {hY : C ∅ = 𝒜.baseHomeomorph ⁻¹' Y}
  {R : ∀ I : Finset A, Set (C I)} (hR : (𝒜.restrictThickening hC Y hY).IsRegLocusShrinking R)
  (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-! ### The map of K-presheaves -/

/-- **The inclusion of virtual cochain complexes along a cut of codimension `n`.** For
`d + n = d'`, the map of K-presheaves on `Y`
`C_vir^𝒞(−; B)[-n] ⟶ C_vir^𝒜(−; B)` from the virtual complex of the restriction `𝒞` of `𝒜`,
formed in the dimension `d` and shifted by `-n`, to that of `𝒜` formed in the dimension `d'`, with
compact sets of `Y` read in `X`: the shifted inclusion of the virtual complexes formed in the same
dimension `d` (`TauCeti.ImplicitAtlas.Core.virtualComplexInclusion`), followed by the reindexing
`C_vir^(d)(−; B)[-n] ≅ C_vir^(d')(−; B)` of `𝒜`
(`TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso`). For the fiber product of two atlases
over an `n`-manifold, inside their product, this is the comparison of the virtual complex of the
fiber product with that of the product in its own virtual dimension. -/
def virtualComplexReindexInclusion (B : Finset A) {d d' : ℤ} (n : ℤ) (h : d + n = d') :
    ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).virtualComplex k hΓ d B ⋙
        shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n) ⟶
      (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).obj
        (𝒜.virtualComplex k hΓ d' B) :=
  -- The pullback of `C_vir^𝒜(−; B) ⋙ [-n]` is, by the exposed definition of the pullback, the
  -- pullback of `C_vir^𝒜(−; B)` followed by the shift.
  Functor.whiskerRight (virtualComplexInclusion hR k hΓ d B)
      (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)) ≫
    (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).map
      (𝒜.virtualComplexReindexIso k hΓ B n h).inv

variable {k hΓ}

/-- The component of the inclusion along a cut of codimension `n` at a compact `K ⊆ Y` is the
shifted inclusion of the virtual complexes of `K` in the dimension `d`, followed by the inverse
reindexing of the virtual complex of `𝒜` at `K` read in `X`. -/
theorem virtualComplexReindexInclusion_app (B : Finset A) {d d' : ℤ} (n : ℤ) (h : d + n = d')
    (K : (Compacts (TopCat.of Y))ᵒᵖ) :
    (virtualComplexReindexInclusion hR k hΓ B n h).app K =
      (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).map
          ((virtualComplexInclusion hR k hΓ d B).app K) ≫
        ((TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).map
          (𝒜.virtualComplexReindexIso k hΓ B n h).inv).app K :=
  (rfl)

/-- **The inclusion along a cut of codimension `n` is the shifted inclusion after reindexing**:
followed by the reindexing `C_vir^(d')(−; B) ≅ C_vir^(d)(−; B)[-n]` of `𝒜`, it is the inclusion of
the virtual complexes formed in the same dimension `d`, shifted by `-n`. -/
@[reassoc]
theorem virtualComplexReindexInclusion_comp_pullback_map_virtualComplexReindexIso_hom
    (B : Finset A) {d d' : ℤ} (n : ℤ) (h : d + n = d') :
    virtualComplexReindexInclusion hR k hΓ B n h ≫
        (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).map
          (𝒜.virtualComplexReindexIso k hΓ B n h).hom =
      Functor.whiskerRight (virtualComplexInclusion hR k hΓ d B)
        (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)) :=
  -- The pullback of `C_vir^𝒜(−; B) ⋙ [-n]` is the pullback of `C_vir^𝒜(−; B)` followed by the shift
  -- only up to unfolding, so the composite is not reassociated by `rw`; it is compared
  -- componentwise.
  NatTrans.ext (funext fun _ ↦ (Category.assoc _ _ _).trans
    ((_ ≫= (𝒜.virtualComplexReindexIso k hΓ B n h).inv_hom_id_app _).trans (Category.comp_id _)))

/-! ### The whole spaces -/

variable [CompactSpace X] [CompactSpace Y]

variable (k hΓ) in
/-- **The inclusion of the virtual cochain complexes of the whole spaces along a cut of
codimension `n`**, `C_vir^𝒞(Y; B)[-n] ⟶ C_vir^𝒜(X; B)`, for compact `X` and `Y` and `d + n = d'`:
the shifted inclusion of the virtual complexes of the whole spaces formed in the same dimension `d`
(`TauCeti.ImplicitAtlas.Core.virtualComplexInclusionTop`), followed by the reindexing
`C_vir^(d)(X; B)[-n] ≅ C_vir^(d')(X; B)` of `𝒜`. It raises the cochain degree by `n`, and in the
degree `q` it carries the sign `(-1)^(n (q - d'))`
(`TauCeti.ImplicitAtlas.Core.virtualComplexReindexInclusionTop_f`). -/
def virtualComplexReindexInclusionTop (B : Finset A) {d d' : ℤ} (n : ℤ) (h : d + n = d') :
    (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).obj
        ((((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).virtualComplex k hΓ d B).obj
          (op ⊤)) ⟶
      (𝒜.virtualComplex k hΓ d' B).obj (op ⊤) :=
  (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).map
      (virtualComplexInclusionTop hR k hΓ d B) ≫
    (𝒜.virtualComplexReindexIso k hΓ B n h).inv.app (op ⊤)

/-- The inclusion of the virtual complexes of the whole spaces along a cut of codimension `n` is the
shifted inclusion in the dimension `d`, followed by the inverse reindexing of `C_vir^𝒜(X; B)`. -/
theorem virtualComplexReindexInclusionTop_def (B : Finset A) {d d' : ℤ} (n : ℤ)
    (h : d + n = d') :
    virtualComplexReindexInclusionTop hR k hΓ B n h =
      (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).map
          (virtualComplexInclusionTop hR k hΓ d B) ≫
        (𝒜.virtualComplexReindexIso k hΓ B n h).inv.app (op ⊤) :=
  (rfl)

/-- **On the whole spaces, the inclusion along a cut of codimension `n` is the shifted inclusion
after reindexing**: followed by the reindexing `C_vir^(d')(X; B) ≅ C_vir^(d)(X; B)[-n]`, it is the
inclusion of the virtual complexes of the whole spaces in the dimension `d`, shifted by `-n`. -/
@[reassoc]
theorem virtualComplexReindexInclusionTop_comp_virtualComplexReindexIso_hom_app (B : Finset A)
    {d d' : ℤ} (n : ℤ) (h : d + n = d') :
    virtualComplexReindexInclusionTop hR k hΓ B n h ≫
        (𝒜.virtualComplexReindexIso k hΓ B n h).hom.app (op ⊤) =
      (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).map
        (virtualComplexInclusionTop hR k hΓ d B) := by
  rw [virtualComplexReindexInclusionTop_def, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

/-- The inclusion of the virtual complexes of the whole spaces along a cut of codimension `n`,
followed by the restriction of `C_vir^𝒜(−; B)` from `X` to the image of `Y`, is the component at `Y`
of the map of K-presheaves: the reindexing of `𝒜` is natural in the compact set, and so is the
inclusion in the dimension `d`
(`TauCeti.ImplicitAtlas.Core.virtualComplexInclusionTop_comp_map`). -/
theorem virtualComplexReindexInclusionTop_comp_map (B : Finset A) {d d' : ℤ} (n : ℤ)
    (h : d + n = d') :
    virtualComplexReindexInclusionTop hR k hΓ B n h ≫
        (𝒜.virtualComplex k hΓ d' B).map (opHomOfLE le_top) =
      (virtualComplexReindexInclusion hR k hΓ B n h).app (op ⊤) := by
  rw [virtualComplexReindexInclusionTop_def, Category.assoc,
    ← (𝒜.virtualComplexReindexIso k hΓ B n h).inv.naturality, Functor.comp_map,
    ← Functor.map_comp_assoc, virtualComplexInclusionTop_comp_map,
    virtualComplexReindexInclusion_app, TopCat.KPresheaf.pullback_map_app]
  -- The two sides differ only in how the image of `⊤` in `X` is written: through the functor of
  -- `Compacts.map_mono` on the left, through `Compacts.map` on the right.
  rfl

/-- **The inclusion along a cut of codimension `n` in each degree.** For `d + n = d'`, in the degree
`q = d' + m_B - i` of `C_vir^𝒜(X; B)`, the inclusion of the virtual complexes of the whole spaces
is `(-1)^(n (q - d'))` times the map of flag totals in chain degree `i` induced by the inclusions of
the partial virtual complexes `R^𝒞_IJ(Y) ⟶ R^𝒜_IJ(X)`, read through the identifications of the
terms of degree `q - n` of `C_vir^𝒞(Y; B)` and of degree `q` of `C_vir^𝒜(X; B)` with the terms of
chain degree `i` of the flag totals. In the fiber-product dimension `q - n = d`, where the virtual
class is read off, the sign is `+1`. -/
theorem virtualComplexReindexInclusionTop_f (B : Finset A) {d d' : ℤ} (n : ℤ) (h : d + n = d')
    {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q)
    (hq' : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q + -n) :
    (virtualComplexReindexInclusionTop hR k hΓ B n h).f q =
      (n * (q - d')).negOnePow •
        ((((((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualChainDiagram k hΓ
            d B).obj (op ⊤)).total.extendXIso _ hq').hom ≫
          (IntervalDiagram.totalMap (partialVirtualChainDiagramInclusionTop hR k hΓ d B ≫
            (𝒜.partialVirtualChainDiagramIso k hΓ d' d B).inv.app (op ⊤))).f i ≫
          (((𝒜.partialVirtualChainDiagram k hΓ d' B).obj (op ⊤)).total.extendXIso _ hq).inv) := by
  -- The identifications of the terms of degree `q - n` of `C_vir^𝒜(X; B)` cancel.
  have key :
      ((((((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualChainDiagram k hΓ d
            B).obj (op ⊤)).total.extendXIso _ hq').hom ≫
          (IntervalDiagram.totalMap (partialVirtualChainDiagramInclusionTop hR k hΓ d B)).f i ≫
          (((𝒜.partialVirtualChainDiagram k hΓ d B).obj (op ⊤)).total.extendXIso _ hq').inv) ≫
        ((n * (q - d')).negOnePow •
          ((((𝒜.partialVirtualChainDiagram k hΓ d B).obj (op ⊤)).total.extendXIso _ hq').hom ≫
            (IntervalDiagram.totalMap
              ((𝒜.partialVirtualChainDiagramIso k hΓ d' d B).inv.app (op ⊤))).f i ≫
            (((𝒜.partialVirtualChainDiagram k hΓ d' B).obj (op ⊤)).total.extendXIso _ hq).inv)) =
      (n * (q - d')).negOnePow •
        ((((((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualChainDiagram k hΓ
            d B).obj (op ⊤)).total.extendXIso _ hq').hom ≫
          (IntervalDiagram.totalMap (partialVirtualChainDiagramInclusionTop hR k hΓ d B ≫
            (𝒜.partialVirtualChainDiagramIso k hΓ d' d B).inv.app (op ⊤))).f i ≫
          (((𝒜.partialVirtualChainDiagram k hΓ d' B).obj (op ⊤)).total.extendXIso _ hq).inv) := by
    rw [Linear.comp_units_smul]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, IntervalDiagram.totalMap_comp,
      HomologicalComplex.comp_f]
  -- In degree `q`, the shifted inclusion is the inclusion in degree `q - n`, an extended map of
  -- flag totals. The terms of the virtual complexes agree with those of the flag totals only up to
  -- unfolding, so the formulas are substituted by congruence rather than by `rw`.
  rw [virtualComplexReindexInclusionTop_def, virtualComplexInclusionTop_def,
    HomologicalComplex.comp_f]
  exact (congrArg₂ (· ≫ ·)
    ((CochainComplex.shiftFunctor_map_f' _ _ _).trans (HomologicalComplex.extendMap_f _ _ hq'))
    (virtualComplexReindexIso_inv_app_f 𝒜 k hΓ B n h (op ⊤) hq hq')).trans key

end Core

end TauCeti.ImplicitAtlas
