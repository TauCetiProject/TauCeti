/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic

/-!
# The absolute virtual cochain complex of an implicit atlas with boundary

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on `X`
(`TauCeti.ImplicitAtlasWithBoundary`), and let `B` be a finite set of indices, with
`m_B = dim E_B`. Its virtual cochain complex `C_vir(K rel ∂; B)`
(`TauCeti.ImplicitAtlas.Core.virtualComplex`) is the flag total of the interval diagram of the
relative partial complexes `R_IJ(K)`, and computes the virtual cohomology of `X` relative to its
boundary. Pardon's **absolute virtual cochain complex** `C_vir(K; B)` is the flag total of the
interval diagram of the absolute partial complexes `cone (i_*)_IJ(K)`
(`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualDiagram`), the mapping cones of the
inclusions of the chains on the physical boundary:

`C_vir(K; B)^q = ⨁ₚ ⨁_{I₀ ⊊ ⋯ ⊊ Iₚ ⊆ B} cone (i_*)_(I₀, Iₚ)(K)^(q + p)`.

As for the relative complex, the absolute partial complexes for `B` are concentrated in cochain
degrees `q ≤ d + m_B`, so the total is formed in the chain degrees `d + m_B - q` and extended back
to `ℤ`.

* `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualChainDiagram`: for each compact `K`, the
  interval diagram of the absolute partial complexes of `K` in chain degrees, as a presheaf on the
  compact sets.
* `TauCeti.ImplicitAtlasWithBoundary.absoluteVirtualComplex`: the K-presheaf of cochain complexes
  `K ↦ C_vir(K; B)`.
* `TauCeti.ImplicitAtlasWithBoundary.virtualComplexToAbsolute`: the restriction
  `C_vir(K rel ∂; B) ⟶ C_vir(K; B)` from the relative to the absolute virtual complex, induced on
  the totals by the restrictions `R_IJ ⟶ cone (i_*)_IJ` of Pardon's (4.2.6).
* **Atlases without boundary.** When the thickenings `X_J`, `J ⊆ B`, have empty boundary, the
  restriction is an isomorphism
  (`TauCeti.ImplicitAtlasWithBoundary.isIso_virtualComplexToAbsolute_app_of_boundary_eq_empty`):
  for an atlas without boundary the relative and absolute virtual complexes agree.
* **Homotopy K-sheaf.** On a locally compact Hausdorff space, and for coefficients in which the
  orders of the isotropy groups are units, `C_vir(−; B)` is a homotopy K-sheaf
  (`TauCeti.ImplicitAtlasWithBoundary.isHomotopyKSheaf_absoluteVirtualComplex`), by Pardon's
  Lemma A.8.1, since the absolute partial complexes are homotopy K-sheaves.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.5 (the relative and
  absolute partial complexes), equation (4.2.6), Definition 4.2.6 (the virtual cochain complexes)
  and Lemma A.8.1.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type u) [CommRing k]
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-! ### The absolute virtual cochain complex -/

-- The body is exposed so that the values and maps are definitionally the restricted absolute
-- partial complexes and interval arrows: the statements of
-- `absolutePartialVirtualChainDiagram_obj_obj` and its companions typecheck only then.
/-- **The absolute partial virtual complexes in chain degrees.** For a finite set `B` of indices
and a compact set `K`, the interval diagram on the subsets of `B` whose value on `I ⊆ J` is the
absolute partial virtual complex `cone (i_*)_IJ(K)` restricted along
`ComplexShape.embeddingUpIntLE (d + m_B)`, with the weighted interval arrows. It is a presheaf on
the compact sets of `X`, through the restrictions of the absolute partial complexes. -/
@[expose]
def absolutePartialVirtualChainDiagram (B : Finset A) :
    (Compacts (TopCat.of X))ᵒᵖ ⥤ IntervalDiagram (Set.Iic B) (ChainComplex (ModuleCat.{u} k) ℕ) :=
  (𝒜.absolutePartialVirtualDiagram k hΓ B ⋙ (Functor.whiskeringRight _ _ _).obj
    ((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).restrictionFunctor
      (ModuleCat.{u} k))).flip

/-- The value of the diagram of `K` on an interval `I ⊆ J` is the absolute partial virtual complex
`cone (i_*)_IJ(K)` in chain degrees. -/
@[simp]
theorem absolutePartialVirtualChainDiagram_obj_obj (B : Finset A)
    (K : (Compacts (TopCat.of X))ᵒᵖ) (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    ((𝒜.absolutePartialVirtualChainDiagram k hΓ B).obj K).obj x =
      ((𝒜.absolutePartialVirtualComplex k x.unop.fst.val x.unop.snd.property).obj K).restriction
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-- The arrows of the diagram of `K` are the weighted interval arrows of the absolute partial
complexes in chain degrees. -/
theorem absolutePartialVirtualChainDiagram_obj_map (B : Finset A)
    (K : (Compacts (TopCat.of X))ᵒᵖ) {x y : (NonemptyInterval (Set.Iic B))ᵒᵖ} (f : x ⟶ y) :
    ((𝒜.absolutePartialVirtualChainDiagram k hΓ B).obj K).map f =
      HomologicalComplex.restrictionMap
        (((𝒜.absolutePartialVirtualDiagram k hΓ B).map f).app K)
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-- For `K ⊆ L`, the map of diagrams from `L` to `K` is the restriction of the absolute partial
complexes on every interval. -/
theorem absolutePartialVirtualChainDiagram_map_app (B : Finset A)
    {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    ((𝒜.absolutePartialVirtualChainDiagram k hΓ B).map h).app x =
      HomologicalComplex.restrictionMap
        ((𝒜.absolutePartialVirtualComplex k x.unop.fst.val x.unop.snd.property).map h)
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

-- The body is exposed so that the values and restrictions are definitionally the extended totals
-- (`absoluteVirtualComplex_obj`, `absoluteVirtualComplex_map`).
/-- **The absolute virtual cochain complex** `C_vir(−; B)` of an implicit atlas with boundary of
virtual dimension `d`, for a finite set `B` of indices (Pardon, Definition 4.2.6): the K-presheaf of
cochain complexes on `X` whose value on a compact set `K` is the flag total of the interval diagram
of absolute partial virtual complexes `cone (i_*)_IJ(K)`, `I ⊆ J ⊆ B`, with the weighted interval
arrows. The total is formed in the chain degrees `d + m_B - q` and extended to the cochain degrees
`q ∈ ℤ`, so that a flag of length `p` lowers the cochain degree by `p`. -/
@[expose]
def absoluteVirtualComplex (B : Finset A) :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  𝒜.absolutePartialVirtualChainDiagram k hΓ B ⋙ IntervalDiagram.totalFunctor _ _ ⋙
    (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor _

/-- The absolute virtual cochain complex of a compact set `K` is the total of the diagram of
absolute partial virtual complexes of `K` in chain degrees, extended to cochain degrees. -/
@[simp]
theorem absoluteVirtualComplex_obj (B : Finset A) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.absoluteVirtualComplex k hΓ B).obj K =
      ((𝒜.absolutePartialVirtualChainDiagram k hΓ B).obj K).total.extend
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-- The restrictions of the absolute virtual cochain complex are induced on the totals by the
restrictions of the absolute partial virtual complexes. -/
theorem absoluteVirtualComplex_map (B : Finset A) {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) :
    (𝒜.absoluteVirtualComplex k hΓ B).map h =
      HomologicalComplex.extendMap
        (IntervalDiagram.totalMap ((𝒜.absolutePartialVirtualChainDiagram k hΓ B).map h))
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-! ### The restriction from the relative to the absolute virtual complex -/

/-- **The restriction from the relative to the absolute partial complexes in chain degrees**: on
each compact set `K` and each interval `I ⊆ J` of subsets of `B`, the restriction to chain degrees
of the inclusion `R_IJ(K) ⟶ cone (i_*)_IJ(K)`
(`TauCeti.ImplicitAtlasWithBoundary.partialVirtualDiagramToAbsolute`). -/
def partialVirtualChainDiagramToAbsolute (B : Finset A) :
    𝒜.partialVirtualChainDiagram k hΓ d B ⟶ 𝒜.absolutePartialVirtualChainDiagram k hΓ B :=
  (flipFunctor _ _ _).map (Functor.whiskerRight (𝒜.partialVirtualDiagramToAbsolute k hΓ B) _)

/-- The component of the restriction in chain degrees at a compact set `K` and an interval
`I ⊆ J` is the restriction to chain degrees of the inclusion `R_IJ(K) ⟶ cone (i_*)_IJ(K)`. -/
@[simp]
theorem partialVirtualChainDiagramToAbsolute_app_app (B : Finset A)
    (K : (Compacts (TopCat.of X))ᵒᵖ) (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    ((𝒜.partialVirtualChainDiagramToAbsolute k hΓ B).app K).app x =
      HomologicalComplex.restrictionMap
        ((𝒜.partialVirtualComplexToAbsolute k x.unop.fst.val x.unop.snd.property).app K)
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  congrArg (fun f ↦ HomologicalComplex.restrictionMap (NatTrans.app f K) _)
    (partialVirtualDiagramToAbsolute_app (𝒜 := 𝒜) (k := k) hΓ B x)

/-- **The restriction from the relative to the absolute virtual complex**
`C_vir(K rel ∂; B) ⟶ C_vir(K; B)`, the map of K-presheaves induced on the flag totals by the
restrictions `R_IJ ⟶ cone (i_*)_IJ` of Pardon's (4.2.6), which commute with the interval
arrows. -/
def virtualComplexToAbsolute (B : Finset A) :
    𝒜.virtualComplex k hΓ d B ⟶ 𝒜.absoluteVirtualComplex k hΓ B :=
  Functor.whiskerRight (𝒜.partialVirtualChainDiagramToAbsolute k hΓ B)
    (IntervalDiagram.totalFunctor _ _ ⋙
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor _)

/-- On a compact set `K`, the restriction from the relative to the absolute virtual complex is the
map of extended totals induced by the restrictions of the partial complexes of `K`. -/
theorem virtualComplexToAbsolute_app (B : Finset A) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.virtualComplexToAbsolute k hΓ B).app K =
      HomologicalComplex.extendMap
        (IntervalDiagram.totalMap ((𝒜.partialVirtualChainDiagramToAbsolute k hΓ B).app K))
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-- **For an empty boundary the relative and absolute virtual complexes agree.** If the boundaries
`∂X_J` of the thickenings vanish for all `J ⊆ B`, as for an implicit atlas without boundary, the
restriction `C_vir(K rel ∂; B) ⟶ C_vir(K; B)` is an isomorphism on every compact set `K`, since
every restriction `R_IJ(K) ⟶ cone (i_*)_IJ(K)` is
(`isIso_partialVirtualComplexToAbsolute_app_of_boundary_eq_empty`). -/
theorem isIso_virtualComplexToAbsolute_app_of_boundary_eq_empty (B : Finset A)
    (hB : ∀ J ⊆ B, 𝒜.boundary J = ∅) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    IsIso ((𝒜.virtualComplexToAbsolute k hΓ B).app K) := by
  have (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
      IsIso (((𝒜.partialVirtualChainDiagramToAbsolute k hΓ B).app K).app x) := by
    have := 𝒜.isIso_partialVirtualComplexToAbsolute_app_of_boundary_eq_empty k x.unop.fst.val
      x.unop.snd.property (hB _ x.unop.snd.property) K
    rw [partialVirtualChainDiagramToAbsolute_app_app]
    exact Functor.map_isIso ((ComplexShape.embeddingUpIntLE _).restrictionFunctor _) _
  have := NatIso.isIso_of_isIso_app ((𝒜.partialVirtualChainDiagramToAbsolute k hΓ B).app K)
  rw [virtualComplexToAbsolute_app]
  exact Functor.map_isIso ((IntervalDiagram.totalFunctor _ _ ⋙
    (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor _)) _

/-! ### The absolute virtual complex is a homotopy K-sheaf -/

/-- The values of the diagram of absolute partial complexes in chain degrees on an interval
`I ⊆ J`, read back in cochain degrees `d + m_B - •`, are the absolute partial complexes, which are
concentrated in the cochain degrees `≤ d + m_B`. -/
private def absolutePartialVirtualChainDiagramCompEvaluationIso (B : Finset A)
    (x : NonemptyInterval (Set.Iic B)) :
    𝒜.absolutePartialVirtualComplex k x.fst.val x.snd.property ≅
      𝒜.absolutePartialVirtualChainDiagram k hΓ B ⋙ (evaluation _ _).obj (op x) ⋙
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor _ :=
  let e := ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  let F := 𝒜.absolutePartialVirtualComplex k x.fst.val x.snd.property
  -- The boundary chains are concentrated in degrees `≤ d + m_B`, and so is their cone.
  have (K : (Compacts (TopCat.of X))ᵒᵖ) :
      IsIso ((Functor.whiskerLeft F (e.πStupidTruncNatTrans (ModuleCat.{u} k))).app K) :=
    have : ((𝒜.boundaryPartialComplex k x.fst.val x.snd.property).obj K).IsStrictlyLE
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) :=
      isStrictlySupported_invariantChainsFunctor_obj k B _ _
    have : ((𝒜.partialVirtualComplex k d x.fst.val x.snd.property).obj K).IsStrictlyLE
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) :=
      isStrictlySupported_invariantChainsFunctor_obj k B _ _
    have : (F.obj K).IsStrictlySupported e :=
      CochainComplex.isStrictlyLE_mappingCone _ (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) _
    inferInstanceAs (IsIso ((F.obj K).πStupidTrunc e))
  have : IsIso (Functor.whiskerLeft F (e.πStupidTruncNatTrans (ModuleCat.{u} k))) :=
    NatIso.isIso_of_isIso_app _
  -- the values of the diagram are the absolute partial complexes, restricted to chain degrees
  have h : F ⋙ e.stupidTruncFunctor (ModuleCat.{u} k) =
      𝒜.absolutePartialVirtualChainDiagram k hΓ B ⋙ (evaluation _ _).obj (op x) ⋙
        e.extendFunctor _ := by
    rw [← Functor.assoc, absolutePartialVirtualChainDiagram, flip_comp_evaluation]
    rfl
  (Functor.rightUnitor F).symm ≪≫
    asIso (Functor.whiskerLeft F (e.πStupidTruncNatTrans (ModuleCat.{u} k))) ≪≫ eqToIso h

include hΓ in
/-- **The absolute virtual cochain complex is a homotopy K-sheaf** (Pardon, Lemma A.8.1). For an
implicit atlas with boundary on a locally compact Hausdorff space and coefficients in a commutative
ring in which the orders of the isotropy groups are units, the absolute virtual cochain complex
`K ↦ C_vir(K; B)` of a finite set `B` of indices is a homotopy K-sheaf: it is the flag total of the
interval diagram of the absolute partial virtual complexes, which are homotopy K-sheaves
(`isHomotopyKSheaf_absolutePartialVirtualComplex`). -/
theorem isHomotopyKSheaf_absoluteVirtualComplex [T2Space X] [LocallyCompactSpace X]
    (B : Finset A) : (𝒜.absoluteVirtualComplex k hΓ B).IsHomotopyKSheaf := by
  -- the subsets of `B` are finitely many
  have : Finite (Set.Iic B) := (B.powerset.finite_toSet.subset fun I hI ↦
    Finset.mem_coe.2 (Finset.mem_powerset.2 hI)).to_subtype
  refine TopCat.KPresheaf.isHomotopyKSheaf_comp_intervalDiagramTotalFunctor_comp_extendFunctor
    (𝒜.absolutePartialVirtualChainDiagram k hΓ B) (fun x M ↦ ?_) _
  -- Reading the values in the cochain degrees `M - •` instead of `d + m_B - •` is a shift.
  refine (TopCat.KPresheaf.isHomotopyKSheaf_comp_extendFunctor_embeddingUpIntLE_iff
    (𝒜.absolutePartialVirtualChainDiagram k hΓ B ⋙ (evaluation _ _).obj (op x)) M
    (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).2 ?_
  exact (𝒜.isHomotopyKSheaf_absolutePartialVirtualComplex hΓ x.fst.val x.snd.property).of_iso
    (𝒜.absolutePartialVirtualChainDiagramCompEvaluationIso k hΓ B x)

end TauCeti.ImplicitAtlasWithBoundary
