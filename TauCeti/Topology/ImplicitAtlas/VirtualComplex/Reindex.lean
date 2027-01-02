/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.Restriction.Shift
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Basic
import TauCeti.Algebra.Homology.Embedding.StupidTrunc
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Reindexing the virtual cochain complex along the virtual dimension

Let `𝒜` be an implicit atlas on `X`, through its core `TauCeti.ImplicitAtlas.Core`, let `B` be a
finite set of indices and `m_B = dim E_B`. The virtual cochain complex `C_vir(−; B)` is built with
the virtual dimension `d` as a parameter, and `d` enters only through the grading: the partial
complex `R_IJ(K)^q = C_(d + m_B - q)(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)` is the complex of
invariant chains of the deformation pair of `K`, placed in the cochain degrees `d + m_B - •`. For
`d + n = d'`, the complex formed in the dimension `d'` therefore has in degree `q` the term that
the complex formed in the dimension `d` has in degree `q - n`, and the two are compared through
the native shift of cochain complexes:

`C_vir^(d')(−; B) ≅ C_vir^d(−; B)[-n]`.

This is how one atlas is read in two dimensions. The fiber product `Z = X ×_M Y` of two atlases
over a manifold `M` of dimension `n` has virtual dimension `d_Z = d_X + d_Y - n`, and its virtual
complexes map to those of the product atlas formed in the same dimension `d_Z`; this file compares
the latter with the complexes of the product atlas in its own dimension `d_Z + n`.

* `TauCeti.ImplicitAtlas.Core.partialVirtualChainDiagramIso`: the diagrams of partial virtual
  complexes in chain degrees formed in any two dimensions are isomorphic. On each interval both
  are the invariant chains of the deformation pair in their homological grading, read back from
  the cochain degrees through `ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso`.
* `TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso`: the isomorphism of K-presheaves
  `C_vir^(d')(−; B) ≅ C_vir^d(−; B)[-n]`, induced on the flag totals by this isomorphism of
  diagrams. In degree `q` it is `(-1)^(n (q - d'))` times the identification of both terms with
  the same summand of the flag total
  (`TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso_hom_app_f`), and so is its inverse
  (`TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso_inv_app_f`). The sign is `+1` in the
  virtual dimension `q = d'`, which is where the virtual class is read off; for `d = 0` it is the
  sign `(-1)^(n (q - n))` of the reindexing of invariant chains
  (`TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso`). On the top partial complex `R_BB`
  the reindexing is that of the invariant chains of the deformation pair, up to the sign
  `(-1)^(n d)` between the two normalizations
  (`TauCeti.ImplicitAtlas.Core.virtualComplexTopι_app_comp_virtualComplexReindexIso_hom_app`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definitions 4.2.5–4.2.6 (the
  partial and global virtual cochain complexes).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X]

namespace Core

variable (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) (k : Type u) [CommRing k]
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- **The diagrams of partial virtual complexes in two dimensions.** For any integers `d` and `d'`
and a finite set `B` of indices, the interval diagrams of partial virtual complexes in chain
degrees formed in the virtual dimensions `d` and `d'` are isomorphic, naturally in the compact set:
on each interval `I ⊆ J ⊆ B` both are the invariant chains of the deformation pair
`C_•(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)`, read back from the cochain degrees
`d + m_B - •` and `d' + m_B - •` respectively, with the same weighted interval arrows. -/
def partialVirtualChainDiagramIso (d d' : ℤ) (B : Finset A) :
    𝒜.partialVirtualChainDiagram k hΓ d B ≅ 𝒜.partialVirtualChainDiagram k hΓ d' B :=
  let eN := ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  let eN' := ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  let ε := eN.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k) ≪≫
    (eN'.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)).symm
  NatIso.ofComponents (fun K ↦ NatIso.ofComponents (fun x ↦ ε.app _) fun _ ↦ by
      -- An interval arrow is the restriction of a weighted map of extended invariant chains; the
      -- restriction of `c • φ` is by definition `c` times the restriction of `φ`, so the square is
      -- `c` times a naturality square of `ε`.
      simp only [partialVirtualChainDiagram_obj_map, partialVirtualDiagram_map,
        partialVirtualComplexArrow_def, NatTrans.app_smul, partialVirtualComplexMap_app,
        invariantChainsFunctor_map]
      exact (Linear.smul_comp (R := k) ..).trans
        ((congrArg _ (ε.hom.naturality _)).trans (Linear.comp_smul (R := k) ..).symm))
    fun _ ↦ NatTrans.ext (funext fun _ ↦ ε.hom.naturality _)

/-- The component of the isomorphism of diagrams at a compact set `K` and an interval `I ⊆ J`
reads the partial virtual complex `R_IJ(K)` of dimension `d`, in chain degrees, as the invariant
chains of the deformation pair, and these as the partial virtual complex of dimension `d'`. -/
@[simp]
theorem partialVirtualChainDiagramIso_hom_app_app (d d' : ℤ) (B : Finset A)
    (K : (Compacts (TopCat.of X))ᵒᵖ) (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    ((𝒜.partialVirtualChainDiagramIso k hΓ d d' B).hom.app K).app x =
      (ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)
          (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).hom.app
            (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
              (𝒜.deformationPairFunctor x.unop.fst.val x.unop.snd.property K.unop))) ≫
        (ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)
          (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).inv.app _ :=
  (rfl)

/-- **Reindexing the virtual cochain complex along the virtual dimension.** For `d + n = d'`, the
virtual cochain complex `C_vir(−; B)` formed in the virtual dimension `d'` is the native shift
`C_vir(−; B)[-n]` of the one formed in the dimension `d`, as K-presheaves: both have in the degree
`q` the term of chain degree `d' + m_B - q` of the flag total of the invariant chains of the
deformation pairs.
The comparison is induced on the flag totals by `partialVirtualChainDiagramIso` and multiplies the
degree `q` by `(-1)^(n (q - d'))` (`virtualComplexReindexIso_hom_app_f`), which is `+1` in the
virtual dimension `q = d'`. -/
def virtualComplexReindexIso (B : Finset A) {d d' : ℤ} (n : ℤ) (h : d + n = d') :
    𝒜.virtualComplex k hΓ d' B ≅
      𝒜.virtualComplex k hΓ d B ⋙ shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n) :=
  (n * d').negOnePow • (Functor.isoWhiskerRight (𝒜.partialVirtualChainDiagramIso k hΓ d' d B)
      (IntervalDiagram.totalFunctor _ _ ⋙
        (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor _) ≪≫
    Functor.isoWhiskerLeft
      (𝒜.partialVirtualChainDiagram k hΓ d B ⋙ IntervalDiagram.totalFunctor _ _)
      (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift (ModuleCat.{u} k) (-n)
        (by rw [← h]; ring)))

/-- The component of the reindexing at a compact set `K` is `(-1)^(n d')` times the extension to
cochain degrees of the map of flag totals induced by `partialVirtualChainDiagramIso`, followed by
the comparison of the readings of the flag total in the cochain degrees `d' + m_B - •` and
`d + m_B - •` (`CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift`). -/
theorem virtualComplexReindexIso_hom_app (B : Finset A) {d d' : ℤ} (n : ℤ) (h : d + n = d')
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.virtualComplexReindexIso k hΓ B n h).hom.app K =
      (n * d').negOnePow • (HomologicalComplex.extendMap
          (IntervalDiagram.totalMap ((𝒜.partialVirtualChainDiagramIso k hΓ d' d B).hom.app K))
          (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) ≫
        (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift (ModuleCat.{u} k) (-n)
          (by rw [← h]; ring)).hom.app ((𝒜.partialVirtualChainDiagram k hΓ d B).obj K).total) :=
  (rfl)

/-- **The reindexing in each degree.** In the degree `q = d' + m_B - i`, the reindexing of the
virtual cochain complex of `K` is `(-1)^(n (q - d'))` times the composite of the identification of
the term of degree `q` of `C_vir^(d')(K; B)` with the term of chain degree `i` of its flag total,
the map of flag totals induced by `partialVirtualChainDiagramIso` in chain degree `i`, and the
identification with the term of degree `q - n` of `C_vir^d(K; B)`. -/
theorem virtualComplexReindexIso_hom_app_f (B : Finset A) {d d' : ℤ} (n : ℤ) (h : d + n = d')
    (K : (Compacts (TopCat.of X))ᵒᵖ) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q)
    (hq' : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q + -n) :
    ((𝒜.virtualComplexReindexIso k hΓ B n h).hom.app K).f q =
      (n * (q - d')).negOnePow •
        ((((𝒜.partialVirtualChainDiagram k hΓ d' B).obj K).total.extendXIso _ hq).hom ≫
        (IntervalDiagram.totalMap ((𝒜.partialVirtualChainDiagramIso k hΓ d' d B).hom.app K)).f i ≫
          (((𝒜.partialVirtualChainDiagram k hΓ d B).obj K).total.extendXIso _ hq').inv) := by
  have hsign : (n * (q - d')).negOnePow = (n * d').negOnePow * (q * -n).negOnePow :=
    ((Int.negOnePow_mul_negOnePow_eq_iff ..).2 ⟨n * d' - n * q, by ring⟩).symm
  rw [virtualComplexReindexIso_hom_app, HomologicalComplex.units_smul_f_apply,
    HomologicalComplex.comp_f, HomologicalComplex.extendMap_f _ _ hq,
    CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift_hom_app_f _ _ _ _ hq hq', hsign,
    mul_smul]
  simp only [Linear.comp_units_smul, Category.assoc, Iso.inv_hom_id_assoc]
  -- The left side is typed with the term of degree `q` of the shifted complex, which is by
  -- definition the term of degree `q + -n` of the right side.
  rfl

/-- **The inverse reindexing in each degree.** In the degree `q = d' + m_B - i`, the inverse of the
reindexing `C_vir^(d')(K; B) ≅ C_vir^d(K; B)[-n]` is `(-1)^(n (q - d'))` times the composite of the
identification of the term of degree `q - n` of `C_vir^d(K; B)` with the term of chain degree `i` of
its flag total, the map of flag totals induced by the inverse of `partialVirtualChainDiagramIso` in
chain degree `i`, and the identification with the term of degree `q` of `C_vir^(d')(K; B)`. -/
theorem virtualComplexReindexIso_inv_app_f (B : Finset A) {d d' : ℤ} (n : ℤ) (h : d + n = d')
    (K : (Compacts (TopCat.of X))ᵒᵖ) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q)
    (hq' : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q + -n) :
    ((𝒜.virtualComplexReindexIso k hΓ B n h).inv.app K).f q =
      (n * (q - d')).negOnePow •
        ((((𝒜.partialVirtualChainDiagram k hΓ d B).obj K).total.extendXIso _ hq').hom ≫
          (IntervalDiagram.totalMap ((𝒜.partialVirtualChainDiagramIso k hΓ d' d B).inv.app K)).f i ≫
          (((𝒜.partialVirtualChainDiagram k hΓ d' B).obj K).total.extendXIso _ hq).inv) := by
  -- The inverse in degree `q` is that of the isomorphism of terms in degree `q`.
  refine Iso.inv_ext (f := (HomologicalComplex.eval _ _ q).mapIso
    ((𝒜.virtualComplexReindexIso k hΓ B n h).app K)) ?_
  -- The signs square to `1`, the identifications of the terms of degree `q - n` cancel, and so do
  -- the maps of flag totals induced by the two halves of `partialVirtualChainDiagramIso`.
  have key : ((n * (q - d')).negOnePow •
        ((((𝒜.partialVirtualChainDiagram k hΓ d' B).obj K).total.extendXIso _ hq).hom ≫
          (IntervalDiagram.totalMap ((𝒜.partialVirtualChainDiagramIso k hΓ d' d B).hom.app K)).f i ≫
          (((𝒜.partialVirtualChainDiagram k hΓ d B).obj K).total.extendXIso _ hq').inv)) ≫
      ((n * (q - d')).negOnePow •
        ((((𝒜.partialVirtualChainDiagram k hΓ d B).obj K).total.extendXIso _ hq').hom ≫
          (IntervalDiagram.totalMap ((𝒜.partialVirtualChainDiagramIso k hΓ d' d B).inv.app K)).f i ≫
          (((𝒜.partialVirtualChainDiagram k hΓ d' B).obj K).total.extendXIso _ hq).inv)) =
        𝟙 _ := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← HomologicalComplex.comp_f_assoc,
      ← IntervalDiagram.totalMap_comp, Iso.hom_inv_id_app, IntervalDiagram.totalMap_id,
      HomologicalComplex.id_f, Category.id_comp, Iso.hom_inv_id]
  -- The terms of the virtual complexes agree with those of the flag totals only up to unfolding, so
  -- `rw` cannot substitute the formula of `virtualComplexReindexIso_hom_app_f`; it is substituted
  -- by congruence instead.
  exact (congrArg (· ≫ _) (virtualComplexReindexIso_hom_app_f 𝒜 k hΓ B n h K hq hq')).trans key

/-- The inclusion of the top partial complex `R_BB(K)` of dimension `e` is the extension to cochain
degrees of the identification of the invariant chains of the deformation pair of `K` with
`R_BB(K)` in chain degrees, followed by the inclusion of the value at `(B, B)` in the flag total. -/
private lemma virtualComplexTopι_app_eq_extendMap (e : ℤ) (B : Finset A)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.virtualComplexTopι k hΓ e B).app K = HomologicalComplex.extendMap
      ((ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)
          (ComplexShape.embeddingUpIntLE (e + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).inv.app
            (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
              (𝒜.deformationPairFunctor B (subset_refl B) K.unop))) ≫
        ((𝒜.partialVirtualChainDiagram k hΓ e B).obj K).vertexι ⊤)
      (ComplexShape.embeddingUpIntLE (e + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) := by
  -- `R_BB(K)` is by definition the extension of the invariant chains of the deformation pair, so
  -- the objects of the composites agree only up to unfolding: the rewrites need `erw`, and the
  -- two sides of the final goal differ only in these objects.
  rw [virtualComplexTopι_app]
  erw [HomologicalComplex.πStupidTrunc_extend, HomologicalComplex.extendMap_comp]
  rfl

/-- **The reindexing on the top partial complex.** On the summand `R_BB(K)` of the one-vertex flag
`(B)` (`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`), the reindexing of the virtual cochain
complex is the reindexing of the invariant chains of the deformation pair of `K`
(`TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso`), up to the sign `(-1)^(n d)` between the
normalizations of the two signs, at the virtual dimension and at `0`. -/
theorem virtualComplexTopι_app_comp_virtualComplexReindexIso_hom_app (B : Finset A) {d d' : ℤ}
    (n : ℤ) (h : d + n = d') (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.virtualComplexTopι k hΓ d' B).app K ≫ (𝒜.virtualComplexReindexIso k hΓ B n h).hom.app K =
      (n * d).negOnePow • ((invariantChainsFunctorReindexIso ρ k B n (by rw [← h]; ring)).hom.app
          ((𝒜.deformationPairPresheaf B (subset_refl B)).obj K) ≫
        (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).map
          ((𝒜.virtualComplexTopι k hΓ d B).app K)) := by
  have hsign : (n * d).negOnePow * n.negOnePow = (n * d').negOnePow :=
    h ▸ Int.negOnePow_mul_mul_negOnePow n d
  -- On the invariant chains of the deformation pair of `K`, the inclusion of `R_BB(K)` in the
  -- flag total of the dimension `d'`, followed by the map of flag totals, is that of the
  -- dimension `d`.
  have hv : ((ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)
        (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).inv.app
          (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            (𝒜.deformationPairFunctor B (subset_refl B) K.unop))) ≫
        ((𝒜.partialVirtualChainDiagram k hΓ d' B).obj K).vertexι ⊤) ≫
          IntervalDiagram.totalMap ((𝒜.partialVirtualChainDiagramIso k hΓ d' d B).hom.app K) =
      (ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).inv.app
          (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            (𝒜.deformationPairFunctor B (subset_refl B) K.unop))) ≫
        ((𝒜.partialVirtualChainDiagram k hΓ d B).obj K).vertexι ⊤ := by
    -- The objects of the composites agree only up to unfolding: the rewrites need `erw`, and the
    -- two sides of the final goal differ only in these objects.
    erw [Category.assoc, IntervalDiagram.vertexι_totalMap,
      partialVirtualChainDiagramIso_hom_app_app, Category.assoc, Iso.inv_hom_id_app_assoc]
    rfl
  -- The comparison of the readings of a chain complex in two cochain gradings is natural.
  have hn := (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift (ModuleCat.{u} k) (-n)
    (show d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + -n = d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) by
      rw [← h]; ring)).hom.naturality
  simp only [Functor.comp_map, ComplexShape.Embedding.extendFunctor_map] at hn
  rw [virtualComplexReindexIso_hom_app, invariantChainsFunctorReindexIso_hom_app, ← hsign,
    mul_smul]
  rw [virtualComplexTopι_app_eq_extendMap, virtualComplexTopι_app_eq_extendMap]
  -- As in `hv`, the objects of the composites agree only up to unfolding.
  erw [Linear.comp_units_smul, Linear.comp_units_smul, ← Category.assoc,
    ← HomologicalComplex.extendMap_comp, hv, hn, Linear.units_smul_comp]
  rfl

end Core

end TauCeti.ImplicitAtlas
