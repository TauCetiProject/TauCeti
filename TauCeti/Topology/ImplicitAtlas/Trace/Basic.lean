/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.ObstructionComplex
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Basic
import TauCeti.Algebra.Homology.Embedding.StupidTrunc

/-!
# The global relative trace of an implicit atlas

Let `𝒜` be an implicit atlas of virtual dimension `d` on a compact space `X`, with or without
boundary, through its core `TauCeti.ImplicitAtlas.Core`, let `B` be a finite
set of indices and `m_B = dim E_B`. Pardon's **global relative trace** (Pardon, equation (4.2.12))
is a chain map from the virtual cochain complex of the whole space to the invariant chains of the
obstruction space,

`C_vir(X; B) ⟶ T_B`, `T_B^q = C_(d + m_B - q)(E_B, E_B ∖ 0; o_(E_B)^∨)^(Γ_B)`.

It pushes chains on the deformation spaces forward to `E_B` along the projection
`(e, t, x) ↦ e`. Since the support of `X` in a deformation space is exactly the zero set of `e`,
this projection is a map of pairs `(D_(I,J,B), D_(I,J,B) ∖ Z_X) ⟶ (E_B, E_B ∖ 0)`
(`TauCeti.ImplicitAtlas.Core.deformationPairToObstructionPair`). For a proper compact subset `K ⊆ X`
a point with `e = 0` over `X ∖ K` lies outside `Z_K` but goes to `0`, so the trace exists only on
the virtual complex of `X` itself.

On the partial complex of an interval `I ⊆ J` the trace is the weighted pushforward
`|Γ_J|⁻¹ · pr_e*` (`TauCeti.ImplicitAtlas.Core.partialVirtualTrace`). The interval arrows
`R_IJ ⟶ R_I'J'` carry the weights `|Γ_(J ∖ J')|⁻¹`, and since
`|Γ_J'|⁻¹ · |Γ_(J ∖ J')|⁻¹ = |Γ_J|⁻¹`, the weighted pushforwards form a cocone over the interval
diagram of partial complexes
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow_app_comp_partialVirtualTrace`). Pardon takes
the unweighted pushforward, which is not compatible with the weighted arrows; the weights here
repair this. A cocone over an interval diagram induces a chain map on its flag total, equal to the
legs on the flags with one vertex and to zero on the longer flags
(`TauCeti.IntervalDiagram.totalDesc`); this is the global trace
`TauCeti.ImplicitAtlas.Core.globalTrace`. Read in the invariant chains of the obstruction pair,
which do not depend on `d`, it is the extension of the map of flag totals
(`TauCeti.ImplicitAtlas.Core.globalTrace_eq_extendMap`). On the top partial complex `R_BB` it is
`|Γ_B|⁻¹ · pr_e*` (`TauCeti.ImplicitAtlas.Core.virtualComplexTopι_app_globalTrace`).

In degree `d` the trace and the identification of the cohomology of `T_B` in degree `d` with the
top local homology `H_(m_B)(E_B, E_B ∖ 0; o_(E_B)^∨)`, which is also the cohomology of the
obstruction complex `B_B` in degree `0`, give the map
`τ_B : H_vir^d(X; B) ⟶ H^0(B_B)` from which the virtual class of the atlas is read off
(`TauCeti.ImplicitAtlas.Core.globalTraceHomology`, Pardon, Definition 5.1.1). It is the map on
cohomology of the trace followed by the reindexing `T_B ≅ B_B[-d]`, whose sign `(-1)^(d(q - d))`
is `+1` in degree `q = d`.

The trace is built from the core of an atlas (`TauCeti.ImplicitAtlas.Core`), with the virtual
dimension `d` as a parameter. For an implicit atlas without boundary the relative and absolute
virtual complexes of Pardon coincide. For an atlas with boundary
(`TauCeti.ImplicitAtlasWithBoundary`) the trace is defined on the relative virtual complex
`C_vir(X rel ∂; B)`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, equation (4.2.12) and footnote 17
  (the global trace) and Definition 5.1.1 (the virtual class).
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

omit [DecidableEq A] in
/-- The degree equation behind `τ_B`: since `m_B = dim (∏_(α ∈ B) E_α) = ∑_(α ∈ B) dim E_α`, the
shift `n + m_B` minus `m_B` is `n`. For `n = d` it identifies the cohomology of `T_B` in degree `d`
with the top local homology of `E_B` (`TauCeti.ImplicitAtlas.Core.globalTraceHomology`). -/
lemma add_sum_finrank_sub_finrank_pi (n : ℤ) (B : Finset A) :
    n + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) - finrank ℝ ((α : B) → E α) = n := by
  rw [Module.finrank_pi_fintype, Nat.cast_sum,
    Finset.sum_coe_sort B fun α ↦ (finrank ℝ (E α) : ℤ), add_sub_cancel_right]

namespace Core

variable (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-! ### The projection to the obstruction space -/

variable [CompactSpace X]

/-- **The projection of a deformation pair to the obstruction pair.** For `I` and `J ⊆ B`, the
projection `(e, t, x) ↦ e` of the deformation space `D_(I,J,B)` to `E_B` is an equivariant map of
pairs `(D_(I,J,B), D_(I,J,B) ∖ Z_X) ⟶ (E_B, E_B ∖ 0)`: a point with `e = 0` lies in the support
`Z_X` of the whole space (`mem_deformationSupport_iff_of_eq_zero`). The whole space is taken as
the greatest compact set `⊤`, at which the virtual complex is evaluated. -/
def deformationPairToObstructionPair (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜.deformationPairFunctor I hJB (⊤ : Compacts (TopCat.of X)) ⟶ obstructionPair ρ B where
  app _ := TopPair.ofSubsetMap
    (TopCat.ofHom ⟨fun p : 𝒜.deformationSpace I hJB ↦ p.val.1,
      continuous_fst.comp continuous_subtypeVal⟩)
    fun _ hp h ↦ hp ((mem_deformationSupport_iff_of_eq_zero h).2 (by simp))
  naturality x y g := by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    dsimp only [deformationPairFunctor_map]
    rw [Representation.complZeroPairAction_map, ContinuousLinearEquiv.complZeroPairIso_hom]
    -- both composites send `(e, t, x)` to `g • e`
    refine TopPair.ofSubsetMap_comp_ofSubsetMap_eq (h := ConcreteCategory.hom_ext _ _ fun p ↦ ?_) ..
    simp only [deformationSpace_smul_def, ConcreteCategory.comp_apply, TopCat.hom_ofHom,
      ContinuousMap.coe_mk, val_deformationAction_apply, ContinuousMap.coe_ofClass,
      ContinuousLinearEquiv.coe_coe, Representation.toContinuousLinearEquiv_apply]
    ext α
    rw [Representation.externalPi_apply]

variable {𝒜}

/-- The projection of a deformation pair to the obstruction pair sends `(e, t, x)` to `e`. -/
-- Not `@[simp]`: the type of `p` mentions `↑⊤`, which `simp` rewrites to `Set.univ`.
theorem deformationPairToObstructionPair_app_fst_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (Y : SingleObj ((α : B) → Γ α)) (p : 𝒜.deformationSpace I hJB) :
    TopPair.Hom.fst ((𝒜.deformationPairToObstructionPair I hJB).app Y) p = p.val.1 :=
  TopPair.ofSubsetMap_fst_apply (X := TopCat.of (𝒜.deformationSpace I hJB)) _ _ p

/-- **The comparison maps of deformation pairs commute with the projections to the obstruction
pair**: for `I ⊆ I' ⊆ J' ⊆ J ⊆ B` the comparison map `(e, t, x) ↦ (e, t, ψ_J'J(x))` does not change
the obstruction coordinate `e`. -/
-- Not `@[simp]`: the left-hand side mentions `↑⊤`, which `simp` rewrites to `Set.univ`.
@[reassoc]
theorem deformationPairArrow_comp_deformationPairToObstructionPair {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationPairArrow hII' hI'J' hJ'J hJB (⊤ : Compacts (TopCat.of X)) ≫
        𝒜.deformationPairToObstructionPair I' (hJ'J.trans hJB) =
      𝒜.deformationPairToObstructionPair I hJB := by
  refine NatTrans.ext (funext fun Y ↦ TopPair.hom_ext_of_fst _
    (ConcreteCategory.hom_ext _ _ fun p ↦ funext fun α ↦ ?_))
  have h := deformationPairArrow_app_fst_apply (𝒜 := 𝒜) hII' hI'J' hJ'J hJB
    (⊤ : Compacts (TopCat.of X)) Y p
  have h' := deformationPairToObstructionPair_app_fst_apply I hJB Y p
  rw [NatTrans.comp_app, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, h,
    deformationPairToObstructionPair_app_fst_apply, h']
  exact val_deformationMap_fst_of_mem p 0 α α.property

/-! ### The weighted pushforward on the partial complexes -/

variable (𝒜)
variable (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

/-- **The trace on a partial virtual complex** `R_IJ(X) ⟶ T_B`, for `I ⊆ J ⊆ B` (Pardon,
equation (4.2.12)): the weighted pushforward `|Γ_J|⁻¹ · pr_e*` of invariant relative chains along
the projection `(e, t, x) ↦ e` of the deformation pair of the whole space `X` to the obstruction
pair `(E_B, E_B ∖ 0)`, with `|Γ_J|⁻¹ = ∏_(α ∈ J) |Γ_α|⁻¹`. The target
`T_B^q = C_(d + m_B - q)(E_B, E_B ∖ 0; o_(E_B)^∨)^(Γ_B)` is the complex of invariant chains of the
obstruction pair in the cochain degrees of the partial complexes. -/
def partialVirtualTrace (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (𝒜.partialVirtualComplex k d I hJB).obj (op ⊤) ⟶
      (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj
        (obstructionPair ρ B) :=
  (↑(∏ α ∈ J, (hΓ α).unit)⁻¹ : k) •
    (invariantChainsFunctor ρ k B _).map (𝒜.deformationPairToObstructionPair I hJB)

variable {𝒜 k d}

/-- The trace on a partial virtual complex is the pushforward along the projection to the
obstruction pair, weighted by `|Γ_J|⁻¹`. -/
theorem partialVirtualTrace_def (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜.partialVirtualTrace k hΓ d I hJB = (↑(∏ α ∈ J, (hΓ α).unit)⁻¹ : k) •
      (invariantChainsFunctor ρ k B _).map (𝒜.deformationPairToObstructionPair I hJB) :=
  (rfl)

/-- **The weighted traces form a cocone over the interval arrows.** For `I ⊆ I' ⊆ J' ⊆ J ⊆ B`,
the interval arrow `R_IJ(X) ⟶ R_I'J'(X)`, weighted by `|Γ_(J ∖ J')|⁻¹`, followed by the trace
`|Γ_J'|⁻¹ · pr_e*` on `R_I'J'(X)`, is the trace `|Γ_J|⁻¹ · pr_e*` on `R_IJ(X)`: the comparison
maps preserve the obstruction coordinate, and `|Γ_J'| · |Γ_(J ∖ J')| = |Γ_J|`. -/
@[reassoc (attr := simp)]
theorem partialVirtualComplexArrow_app_comp_partialVirtualTrace {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    (𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB).app (op ⊤) ≫
        𝒜.partialVirtualTrace k hΓ d I' (hJ'J.trans hJB) =
      𝒜.partialVirtualTrace k hΓ d I hJB := by
  have h := congrArg (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
    (𝒜.deformationPairArrow_comp_deformationPairToObstructionPair hII' hI'J' hJ'J hJB)
  rw [Functor.map_comp] at h
  -- the comparison followed by the trace of `R_I'J'` is the pushforward weighted by `|Γ_J'|⁻¹`
  have h₁ : (𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB).app (op ⊤) ≫
      𝒜.partialVirtualTrace k hΓ d I' (hJ'J.trans hJB) = (↑(∏ α ∈ J', (hΓ α).unit)⁻¹ : k) •
        (invariantChainsFunctor ρ k B _).map (𝒜.deformationPairToObstructionPair I hJB) := by
    rw [partialVirtualComplexMap_app, partialVirtualTrace_def, ← h]
    exact Linear.comp_smul _ _ _ _ _ _
  -- the weights multiply: `|Γ_(J ∖ J')| · |Γ_J'| = |Γ_J|`
  have hw : (↑(∏ α ∈ J \ J', (hΓ α).unit)⁻¹ * ↑(∏ α ∈ J', (hΓ α).unit)⁻¹ : k) =
      ↑(∏ α ∈ J, (hΓ α).unit)⁻¹ := by
    rw [← Units.val_mul, ← mul_inv, Finset.prod_sdiff hJ'J]
  rw [partialVirtualComplexArrow_def, NatTrans.app_smul, Linear.smul_comp, h₁,
    partialVirtualTrace_def, ← hw]
  exact smul_smul _ _ _

/-! ### The global trace -/

variable (𝒜 k d) in
/-- **The cocone of traces** over the interval diagram of partial virtual complexes of the whole
space `X` in chain degrees: its point is `T_B` in the chain degrees `d + m_B - •`, and its leg at
an interval `I ⊆ J` is the trace `|Γ_J|⁻¹ · pr_e*` of `R_IJ(X)`
(`TauCeti.ImplicitAtlas.Core.partialVirtualTrace`). -/
-- The body is exposed so that the point and the legs are definitionally the restricted traces:
-- the statement of `partialVirtualTraceCocone_ι_app` typechecks only then.
@[expose]
def partialVirtualTraceCocone (B : Finset A) :
    Cocone ((𝒜.partialVirtualChainDiagram k hΓ d B).obj (op ⊤)) where
  pt := ((invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj
    (obstructionPair ρ B)).restriction
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))
  ι.app x := HomologicalComplex.restrictionMap
    (𝒜.partialVirtualTrace k hΓ d x.unop.fst.val x.unop.snd.property)
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))
  -- The arrows of the diagram are the restrictions of the weighted interval arrows
  -- (`partialVirtualChainDiagram_obj_map`, `partialVirtualDiagram_map`), which the traces absorb.
  ι.naturality _ _ _ := ((HomologicalComplex.restrictionMap_comp ..).symm.trans
      (congrArg (HomologicalComplex.restrictionMap · _)
        (partialVirtualComplexArrow_app_comp_partialVirtualTrace hΓ _ _ _ _))).trans
    (Category.comp_id _).symm

/-- The leg of the cocone of traces at an interval `I ⊆ J` is the trace of `R_IJ(X)` in chain
degrees. -/
@[simp]
theorem partialVirtualTraceCocone_ι_app (B : Finset A) (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (𝒜.partialVirtualTraceCocone k hΓ d B).ι.app x = HomologicalComplex.restrictionMap
      (𝒜.partialVirtualTrace k hΓ d x.unop.fst.val x.unop.snd.property)
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

variable (𝒜 k d) in
/-- **The global relative trace** `C_vir(X; B) ⟶ T_B` of an implicit atlas on a compact space `X`
(Pardon, equation (4.2.12)), for a finite set `B` of indices: the chain map from the virtual
cochain complex of `X` to the invariant chains
`T_B^q = C_(d + m_B - q)(E_B, E_B ∖ 0; o_(E_B)^∨)^(Γ_B)` of the obstruction pair, given on the
partial complex `R_II(X)` of each one-vertex flag `(I)` by the trace `|Γ_I|⁻¹ · pr_e*`, and zero on
the longer flags. It is induced on the flag total by the cocone of traces
(`TauCeti.IntervalDiagram.totalDesc`), in chain degrees and extended to cochain degrees. -/
def globalTrace (B : Finset A) :
    (𝒜.virtualComplex k hΓ d B).obj (op ⊤) ⟶
      (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj
        (obstructionPair ρ B) :=
  HomologicalComplex.extendMap (IntervalDiagram.totalDesc (𝒜.partialVirtualTraceCocone k hΓ d B))
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) ≫
    (asIso (((invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj
      (obstructionPair ρ B)).πStupidTrunc
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))))).inv

/-- The global trace is the extension to cochain degrees of the chain map induced on the flag total
by the cocone of traces, read in `T_B` through its isomorphism with the extension of its
restriction to chain degrees. -/
theorem globalTrace_def (B : Finset A) :
    𝒜.globalTrace k hΓ d B =
      HomologicalComplex.extendMap
          (IntervalDiagram.totalDesc (𝒜.partialVirtualTraceCocone k hΓ d B))
          (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) ≫
        (asIso (((invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj
          (obstructionPair ρ B)).πStupidTrunc
            (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))))).inv :=
  (rfl)

/-- **The global trace into the invariant chains of the obstruction pair.** The global trace is the
extension to cochain degrees of the chain map induced on the flag total by the cocone of traces,
followed by the identification of the restriction of `T_B` to chain degrees with the invariant
chains of the obstruction pair, a complex of chains independent of `d`. -/
theorem globalTrace_eq_extendMap (B : Finset A) :
    𝒜.globalTrace k hΓ d B = HomologicalComplex.extendMap
      (IntervalDiagram.totalDesc (𝒜.partialVirtualTraceCocone k hΓ d B) ≫
        (ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso (ModuleCat.{u} k)
          (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))).hom.app
            (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
              (obstructionPair ρ B))))
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) := by
  -- `T_B` is by definition the extension of the invariant chains of the obstruction pair, so the
  -- objects of the composites agree only up to unfolding: the rewrites need `erw`, and the two
  -- sides of the final goal differ only in these objects.
  rw [globalTrace_def, asIso_inv]
  erw [IsIso.comp_inv_eq, HomologicalComplex.πStupidTrunc_extend,
    ← HomologicalComplex.extendMap_comp, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rfl

/-- **The global trace on the top partial complex.** On the summand `R_BB(X)` of the one-vertex
flag `(B)`, the global trace is the trace `|Γ_B|⁻¹ · pr_e*` of `R_BB(X)`. -/
@[reassoc (attr := simp)]
theorem virtualComplexTopι_app_globalTrace (B : Finset A) :
    (𝒜.virtualComplexTopι k hΓ d B).app (op ⊤) ≫ 𝒜.globalTrace k hΓ d B =
      𝒜.partialVirtualTrace k hΓ d B (subset_refl B) := by
  rw [virtualComplexTopι_app, globalTrace_def]
  -- On the top value the chain map induced by the cocone is its leg, the restricted trace.
  have h := congrArg (HomologicalComplex.extendMap · (ComplexShape.embeddingUpIntLE
    (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))))
    (IntervalDiagram.vertexι_totalDesc (𝒜.partialVirtualTraceCocone k hΓ d B) ⊤)
  simp only [HomologicalComplex.extendMap_comp] at h
  -- `πStupidTrunc` is natural, so the extended restricted trace is the trace read in `T_B`.
  have hN := HomologicalComplex.πStupidTrunc_naturality
    (𝒜.partialVirtualTrace k hΓ d B (subset_refl B))
    (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))
  -- The intermediate complexes agree only up to unfolding the truncations and the diagram, so
  -- `rw` cannot reassociate; the two squares are pasted by unification instead.
  have hT := (asIso (((invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj
    (obstructionPair ρ B)).πStupidTrunc
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))))).hom_inv_id
  exact (Category.assoc _ _ _).trans ((_ ≫= ((Category.assoc _ _ _).symm.trans (h =≫ _))).trans
    ((Category.assoc _ _ _).symm.trans ((hN =≫ _).trans ((Category.assoc _ _ _).trans
      ((_ ≫= hT).trans (Category.comp_id _))))))

/-! ### The trace on cohomology in the virtual dimension -/

variable (𝒜 k d) in
/-- **The trace on cohomology in the virtual dimension** `τ_B : H_vir^d(X; B) ⟶ H^0(B_B)`, for an
implicit atlas of virtual dimension `d` on a compact space `X` and a finite set `B` of indices
(Pardon, Definition 5.1.1): the map induced in degree `d` by the global trace
`C_vir(X; B) ⟶ T_B`, followed by the identification of `H^d(T_B)` and of the cohomology `H^0(B_B)`
of the obstruction complex with the top local homology `H_(m_B)(E_B, E_B ∖ 0; o_(E_B)^∨)`. The
complexes `T_B` and `B_B` are the same invariant chains in the cochain degrees `d + m_B - •` and
`m_B - •`, so this is the map induced by the trace and the reindexing `T_B ≅ B_B[-d]`, whose sign
is `+1` in degree `d`. -/
def globalTraceHomology (B : Finset A) :
    ((𝒜.virtualComplex k hΓ d B).obj (op ⊤)).homology d ⟶ (obstructionComplex ρ k B).homology 0 :=
  HomologicalComplex.homologyMap (𝒜.globalTrace k hΓ d B) d ≫
    (invariantChainsFunctorObstructionPairHomologyIso ρ hΓ B _
      (add_sum_finrank_sub_finrank_pi (E := E) d B)).hom ≫
    (obstructionComplexHomologyZeroIso ρ hΓ B).inv

/-- The trace on cohomology in the virtual dimension is the map induced by the global trace,
followed by the identifications of `H^d(T_B)` and `H^0(B_B)` with the top local homology of `E_B`.
-/
theorem globalTraceHomology_def (B : Finset A) :
    𝒜.globalTraceHomology k hΓ d B =
      HomologicalComplex.homologyMap (𝒜.globalTrace k hΓ d B) d ≫
        (invariantChainsFunctorObstructionPairHomologyIso ρ hΓ B _
          (add_sum_finrank_sub_finrank_pi (E := E) d B)).hom ≫
        (obstructionComplexHomologyZeroIso ρ hΓ B).inv :=
  (rfl)

end Core

end TauCeti.ImplicitAtlas
