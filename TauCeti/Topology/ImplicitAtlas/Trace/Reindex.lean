/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Trace.Basic
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Reindex
import TauCeti.Algebra.Ring.NegOnePow

/-!
# The global trace under reindexing of the virtual dimension

Let `𝒜` be an implicit atlas on a compact space `X`, through its core
`TauCeti.ImplicitAtlas.Core`, let `B` be a finite set of indices and `d + n = d'`. The virtual
cochain complex formed in the virtual dimension `d'` is the native shift by `-n` of the one formed
in the dimension `d` (`TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso`), and likewise for the
target `T_B^q = C_(d + m_B - q)(E_B, E_B ∖ 0; o_(E_B)^∨)^(Γ_B)` of the global trace
(`TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso`). This file proves that the global
traces of the two dimensions correspond under these reindexings.

* `TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso_hom_app_comp_globalTrace`: the square of
  chain maps formed by the two reindexings and the global traces commutes up to the sign
  `(-1)^(n d)`, the quotient of the sign `(-1)^(n (q - d'))` of the virtual complexes, normalized
  at the virtual dimension, by the sign `(-1)^(n (q - n))` of the invariant chains.
* In cohomology in the virtual dimension the signs cancel, and the reindexing
  `H_vir^(d')(X; B) ≅ H_vir^d(X; B)` intertwines the traces `τ_B : H_vir(X; B) ⟶ H^0(B_B)` of the
  two dimensions exactly
  (`homologyMap_virtualComplexReindexIso_hom_app_comp_shiftIso_hom_app_comp_globalTraceHomology`).
* The same squares read with the inverse reindexings
  (`TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso_inv_app_comp_globalTrace`, and
  `homologyMap_virtualComplexReindexIso_inv_app_comp_globalTraceHomology` in the namespace
  `TauCeti.ImplicitAtlas.Core`), in the form used to compose the reindexing with the inclusion of a
  restricted atlas (`TauCeti.Topology.ImplicitAtlas.Trace.Codimension`).

These are the trace squares needed to compare the virtual complexes of a fiber product
`Z = X ×_M Y` of virtual dimension `d_Z`, mapped into those of the product atlas formed in the
dimension `d_Z`, with the complexes of the product atlas in its own dimension `d_Z + dim M`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, equation (4.2.12) (the global
  trace) and Definition 5.1.1 (the virtual class).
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
  {X : Type u} [TopologicalSpace X] [CompactSpace X]

namespace Core

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {k : Type u} [CommRing k]
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- Read in chain degrees and then in the invariant chains of the obstruction pair, the trace of
`R_IJ(X)` is the weighted pushforward along the projection to the obstruction pair, after the
identification of the chains of `R_IJ(X)` with the invariant chains of the deformation pair. -/
private lemma restrictionMap_partialVirtualTrace_comp (e : ℤ) (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    HomologicalComplex.restrictionMap
        (𝒜.partialVirtualTrace k hΓ e x.unop.fst.val x.unop.snd.property)
        (ComplexShape.embeddingUpIntLE (e + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) ≫
      (ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)
        (ComplexShape.embeddingUpIntLE (e + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).hom.app
          (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            (obstructionPair ρ B))) =
    (↑(∏ α ∈ x.unop.snd.val, (hΓ α).unit)⁻¹ : k) •
      ((ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)
        (ComplexShape.embeddingUpIntLE (e + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).hom.app
          (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            (𝒜.deformationPairFunctor x.unop.fst.val x.unop.snd.property
              (⊤ : Compacts (TopCat.of X))))) ≫
        lim.map (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
          (𝒜.deformationPairToObstructionPair x.unop.fst.val x.unop.snd.property))) := by
  rw [partialVirtualTrace_def]
  exact (Linear.smul_comp (R := k) ..).trans
    (congrArg _ ((ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso
      (ModuleCat.{u} k) _).hom.naturality _))

/-- In chain degrees, the map of flag totals induced by `partialVirtualChainDiagramIso`, followed by
the trace of the dimension `d` read in the invariant chains of the obstruction pair, is the trace of
the dimension `d'` read there: the two cocones of traces agree after precomposition. -/
private lemma totalMap_partialVirtualChainDiagramIso_hom_app_comp_totalDesc (B : Finset A)
    (d d' : ℤ) :
    IntervalDiagram.totalMap
      ((𝒜.partialVirtualChainDiagramIso k hΓ d' d B).hom.app (op ⊤)) ≫
        IntervalDiagram.totalDesc (𝒜.partialVirtualTraceCocone k hΓ d B) ≫
          (ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)
            (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).hom.app
              (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
                (obstructionPair ρ B))) =
    IntervalDiagram.totalDesc (𝒜.partialVirtualTraceCocone k hΓ d' B) ≫
      (ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)
        (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).hom.app
          (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            (obstructionPair ρ B))) := by
  have hc :
      ((Cocone.precompose ((𝒜.partialVirtualChainDiagramIso k hΓ d' d B).hom.app (op ⊤))).obj
        ((𝒜.partialVirtualTraceCocone k hΓ d B).extend
          ((ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)
            (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).hom.app
              (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
                (obstructionPair ρ B)))))).ι =
      ((𝒜.partialVirtualTraceCocone k hΓ d' B).extend
        ((ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)
          (ComplexShape.embeddingUpIntLE (d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).hom.app
            (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
              (obstructionPair ρ B))))).ι := by
    -- On each interval both legs are the weighted pushforward `c • g` after the identification
    -- of the chains of `R_IJ(X)` with the invariant chains of the deformation pair; on the left
    -- this identification is reached through the dimension `d`, where it cancels. The legs of the
    -- extended cocones are these composites only after unfolding `Cocone.extend`, which neither
    -- `rw`, `erw` nor `simp` performs here, so the steps are composed as terms.
    refine NatTrans.ext (funext fun x ↦ ?_)
    refine (congrArg (((𝒜.partialVirtualChainDiagramIso k hΓ d' d B).hom.app (op ⊤)).app x ≫ ·)
      (restrictionMap_partialVirtualTrace_comp hΓ d B x)).trans
        ((Linear.comp_smul (R := k) ..).trans (Eq.trans (congrArg _ ?_)
          (restrictionMap_partialVirtualTrace_comp hΓ d' B x).symm))
    rw [partialVirtualChainDiagramIso_hom_app_app]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_app_assoc _ _ _))
  erw [IntervalDiagram.totalDesc_comp, IntervalDiagram.totalMap_totalDesc,
    IntervalDiagram.totalDesc_comp]
  -- Both cocones have the point `T_B` in chain degrees, so they agree once their legs do.
  exact congrArg (β := ((𝒜.partialVirtualChainDiagram k hΓ d' B).obj (op ⊤)).total ⟶
      limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) (obstructionPair ρ B)))
    (fun ι ↦ IntervalDiagram.totalDesc (Cocone.mk _ ι)) hc

/-- **The reindexing commutes with the global traces.** For `d + n = d'` and a compact space `X`,
the reindexing `C_vir^(d')(X; B) ≅ C_vir^d(X; B)[-n]` followed by the shifted global trace of the
dimension `d` is the global trace of the dimension `d'` followed by the reindexing
`T_B^(d') ≅ T_B^d[-n]` of the invariant chains of the obstruction pair
(`TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso`), up to the sign `(-1)^(n d)`: the
reindexing of the virtual complex carries the sign `(-1)^(n (q - d'))` in degree `q`, normalized
at the virtual dimension, and that of the invariant chains the sign `(-1)^(n (q - n))`. -/
theorem virtualComplexReindexIso_hom_app_comp_globalTrace (B : Finset A) {d d' : ℤ} (n : ℤ)
    (h : d + n = d') :
    (𝒜.virtualComplexReindexIso k hΓ B n h).hom.app (op ⊤) ≫
        (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).map (𝒜.globalTrace k hΓ d B) =
      (n * d).negOnePow • (𝒜.globalTrace k hΓ d' B ≫
        (invariantChainsFunctorReindexIso ρ k B n (by rw [← h]; ring)).hom.app
          (obstructionPair ρ B)) := by
  have hsign : (n * d).negOnePow * n.negOnePow = (n * d').negOnePow :=
    h ▸ Int.negOnePow_mul_mul_negOnePow n d
  -- The comparison of the readings of a chain complex in two cochain gradings is natural.
  have hn := (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift (ModuleCat.{u} k) (-n)
    (show d' + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + -n = d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) by
      rw [← h]; ring)).hom.naturality
  simp only [Functor.comp_map, ComplexShape.Embedding.extendFunctor_map] at hn
  rw [virtualComplexReindexIso_hom_app, globalTrace_eq_extendMap, globalTrace_eq_extendMap,
    invariantChainsFunctorReindexIso_hom_app, ← hsign, mul_smul]
  -- The objects of the composites agree only up to unfolding: the rewrites need `erw`, and the two
  -- sides of the final goal differ only in these objects. The maps of flag totals compose to the
  -- trace of the dimension `d'`.
  erw [Linear.units_smul_comp, Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc,
    ← hn, ← Category.assoc, ← HomologicalComplex.extendMap_comp,
    totalMap_partialVirtualChainDiagramIso_hom_app_comp_totalDesc]
  rfl

/-- **The inverse reindexing commutes with the global traces.** For `d + n = d'` and a compact space
`X`, the inverse reindexing `C_vir^d(X; B)[-n] ≅ C_vir^(d')(X; B)` followed by the global trace of
the dimension `d'` is the shifted global trace of the dimension `d` followed by the inverse
reindexing `T_B^d[-n] ≅ T_B^(d')` of the invariant chains of the obstruction pair, up to the sign
`(-1)^(n d)` of `virtualComplexReindexIso_hom_app_comp_globalTrace`. -/
theorem virtualComplexReindexIso_inv_app_comp_globalTrace (B : Finset A) {d d' : ℤ} (n : ℤ)
    (h : d + n = d') :
    (𝒜.virtualComplexReindexIso k hΓ B n h).inv.app (op ⊤) ≫ 𝒜.globalTrace k hΓ d' B =
      (n * d).negOnePow •
        ((shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).map (𝒜.globalTrace k hΓ d B) ≫
          (invariantChainsFunctorReindexIso ρ k B n (by rw [← h]; ring)).inv.app
            (obstructionPair ρ B)) := by
  -- Read backwards, the square of `virtualComplexReindexIso_hom_app_comp_globalTrace` expresses the
  -- trace of the dimension `d'`, followed by the reindexing of `T_B`, through that of `d`.
  have hT : 𝒜.globalTrace k hΓ d' B ≫
        (invariantChainsFunctorReindexIso ρ k B n (by rw [← h]; ring)).hom.app
          (obstructionPair ρ B) =
      (n * d).negOnePow • ((𝒜.virtualComplexReindexIso k hΓ B n h).hom.app (op ⊤) ≫
        (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).map (𝒜.globalTrace k hΓ d B)) := by
    rw [virtualComplexReindexIso_hom_app_comp_globalTrace, smul_smul, Int.units_mul_self,
      one_smul]
  rw [← Linear.units_smul_comp]
  refine (Iso.eq_comp_inv ((invariantChainsFunctorReindexIso ρ k B n (by rw [← h]; ring)).app
    (obstructionPair ρ B))).2 ?_
  rw [Iso.app_hom, Category.assoc, hT, Linear.comp_units_smul, Iso.inv_hom_id_app_assoc]

/-- **The reindexing preserves the trace on cohomology in the virtual dimension.** For `d + n = d'`
and a compact space `X`, the map `H_vir^(d')(X; B) ⟶ H_vir^d(X; B)` induced by the reindexing
`C_vir^(d')(X; B) ≅ C_vir^d(X; B)[-n]` and the identification of the cohomology of a shift, followed
by `τ_B : H_vir^d(X; B) ⟶ H^0(B_B)` in the dimension `d`, is `τ_B` in the dimension `d'`. The signs
of the two reindexings agree in the virtual dimension, so no sign remains. -/
theorem homologyMap_virtualComplexReindexIso_hom_app_comp_shiftIso_hom_app_comp_globalTraceHomology
    (B : Finset A) {d d' : ℤ} (n : ℤ) (h : d + n = d') :
    HomologicalComplex.homologyMap ((𝒜.virtualComplexReindexIso k hΓ B n h).hom.app (op ⊤)) d' ≫
        ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).shiftIso (-n) d' d
          (by lia)).hom.app _ ≫ 𝒜.globalTraceHomology k hΓ d B =
      𝒜.globalTraceHomology k hΓ d' B := by
  have hO :=
    homologyMap_invariantChainsFunctorReindexIso_hom_app_obstructionPair_comp_shiftIso_hom_app
      ρ hΓ B n (n := d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (by rw [← h]; ring)
      (add_sum_finrank_sub_finrank_pi d' B) (add_sum_finrank_sub_finrank_pi d B) (by lia)
  -- the identification of the cohomology of a shift is natural
  have hN : ((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).shiftIso
        (-n) d' d (by lia)).hom.app ((𝒜.virtualComplex k hΓ d B).obj (op ⊤)) ≫
          HomologicalComplex.homologyMap (𝒜.globalTrace k hΓ d B) d =
      HomologicalComplex.homologyMap
          ((shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).map
            (𝒜.globalTrace k hΓ d B)) d' ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).shiftIso
          (-n) d' d (by lia)).hom.app
            ((invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj
              (obstructionPair ρ B)) :=
    (((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).shiftIso
      (-n) d' d (by lia)).hom.naturality (𝒜.globalTrace k hΓ d B)).symm
  -- the chain-level trace square, in cohomology
  have hR : HomologicalComplex.homologyMap
        ((𝒜.virtualComplexReindexIso k hΓ B n h).hom.app (op ⊤)) d' ≫
          HomologicalComplex.homologyMap
            ((shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).map
              (𝒜.globalTrace k hΓ d B)) d' =
      (n * d).negOnePow • (HomologicalComplex.homologyMap (𝒜.globalTrace k hΓ d' B) d' ≫
        HomologicalComplex.homologyMap
          ((invariantChainsFunctorReindexIso ρ k B n (by rw [← h]; ring)).hom.app
            (obstructionPair ρ B)) d') := by
    rw [← HomologicalComplex.homologyMap_comp, virtualComplexReindexIso_hom_app_comp_globalTrace,
      Units.smul_def, HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_comp,
      Units.smul_def]
  rw [globalTraceHomology_def, globalTraceHomology_def, reassoc_of% hN, reassoc_of% hR,
    Linear.units_smul_comp, Category.assoc, reassoc_of% hO, Linear.units_smul_comp,
    Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- **The inverse reindexing preserves the trace on cohomology in the virtual dimension.** For
`d + n = d'` and a compact space `X`, the map `H^(d')(C_vir^d(X; B)[-n]) ⟶ H_vir^(d')(X; B)` induced
by the inverse reindexing, followed by `τ_B` in the dimension `d'`, is the identification of the
cohomology of a shift followed by `τ_B` in the dimension `d`. -/
theorem homologyMap_virtualComplexReindexIso_inv_app_comp_globalTraceHomology (B : Finset A)
    {d d' : ℤ} (n : ℤ) (h : d + n = d') :
    HomologicalComplex.homologyMap ((𝒜.virtualComplexReindexIso k hΓ B n h).inv.app (op ⊤)) d' ≫
        𝒜.globalTraceHomology k hΓ d' B =
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).shiftIso (-n) d' d
          (by lia)).hom.app _ ≫ 𝒜.globalTraceHomology k hΓ d B := by
  rw [← homologyMap_virtualComplexReindexIso_hom_app_comp_shiftIso_hom_app_comp_globalTraceHomology
      hΓ B n h,
    ← HomologicalComplex.homologyMap_comp_assoc, Iso.inv_hom_id_app,
    HomologicalComplex.homologyMap_id, Category.id_comp]

end Core

end TauCeti.ImplicitAtlas
