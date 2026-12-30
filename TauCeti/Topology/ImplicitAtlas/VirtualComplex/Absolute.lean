/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Basic
import Mathlib.Data.Finset.Interval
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
to `ℤ` (`TopCat.KPresheaf.intervalDiagramTotal`).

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
  Lemma A.8.1 (`TopCat.KPresheaf.isHomotopyKSheaf_intervalDiagramTotal`), since the absolute
  partial complexes are homotopy K-sheaves concentrated in the cochain degrees `≤ d + m_B`.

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

-- The body is exposed so that the values and restrictions are definitionally the extended totals
-- (`absoluteVirtualComplex_obj`, `absoluteVirtualComplex_map`).
/-- **The absolute virtual cochain complex** `C_vir(−; B)` of an implicit atlas with boundary of
virtual dimension `d`, for a finite set `B` of indices (Pardon, Definition 4.2.6): the K-presheaf of
cochain complexes on `X` whose value on a compact set `K` is the flag total of the interval diagram
of absolute partial virtual complexes `cone (i_*)_IJ(K)`, `I ⊆ J ⊆ B`, with the weighted interval
arrows. The total is formed in the chain degrees `d + m_B - q` and extended to the cochain degrees
`q ∈ ℤ`, so that a flag of length `p` lowers the cochain degree by `p`
(`TopCat.KPresheaf.intervalDiagramTotal`). -/
@[expose]
def absoluteVirtualComplex (B : Finset A) :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  TopCat.KPresheaf.intervalDiagramTotal (𝒜.absolutePartialVirtualDiagram k hΓ B)
    (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))

/-- The absolute virtual cochain complex of a compact set `K` is the total of the diagram of
absolute partial virtual complexes of `K` in chain degrees, extended to cochain degrees. -/
@[simp]
theorem absoluteVirtualComplex_obj (B : Finset A) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.absoluteVirtualComplex k hΓ B).obj K =
      ((TopCat.KPresheaf.intervalDiagramRestriction (𝒜.absolutePartialVirtualDiagram k hΓ B)
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj K).total.extend
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-- The restrictions of the absolute virtual cochain complex are induced on the totals by the
restrictions of the absolute partial virtual complexes. -/
theorem absoluteVirtualComplex_map (B : Finset A) {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) :
    (𝒜.absoluteVirtualComplex k hΓ B).map h =
      HomologicalComplex.extendMap
        (IntervalDiagram.totalMap
          ((TopCat.KPresheaf.intervalDiagramRestriction (𝒜.absolutePartialVirtualDiagram k hΓ B)
            (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map h))
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-! ### The restriction from the relative to the absolute virtual complex -/

/-- **The restriction from the relative to the absolute virtual complex**
`C_vir(K rel ∂; B) ⟶ C_vir(K; B)`, the map of K-presheaves induced on the flag totals by the
restrictions `R_IJ ⟶ cone (i_*)_IJ` of Pardon's (4.2.6), which commute with the interval
arrows. -/
def virtualComplexToAbsolute (B : Finset A) :
    𝒜.virtualComplex k hΓ d B ⟶ 𝒜.absoluteVirtualComplex k hΓ B :=
  TopCat.KPresheaf.intervalDiagramTotalMap _ (𝒜.partialVirtualDiagramToAbsolute k hΓ B)

/-- The inclusion of the relative complex is the map of totals induced by the cone
inclusions on all intervals. -/
theorem virtualComplexToAbsolute_eq (B : Finset A) :
    𝒜.virtualComplexToAbsolute k hΓ B =
      TopCat.KPresheaf.intervalDiagramTotalMap (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
        (𝒜.partialVirtualDiagramToAbsolute k hΓ B) :=
  (rfl)

/-- On a compact set `K`, the restriction from the relative to the absolute virtual complex is the
map of extended totals induced by the restrictions of the partial complexes of `K`. -/
theorem virtualComplexToAbsolute_app (B : Finset A) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.virtualComplexToAbsolute k hΓ B).app K =
      HomologicalComplex.extendMap
        (IntervalDiagram.totalMap ((TopCat.KPresheaf.intervalDiagramRestrictionMap
          (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (𝒜.partialVirtualDiagramToAbsolute k hΓ B)).app K))
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  TopCat.KPresheaf.intervalDiagramTotalMap_app _ _ K

/-- **For an empty boundary the relative and absolute virtual complexes agree.** If the boundaries
`∂X_J` of the thickenings vanish for all `J ⊆ B`, as for an implicit atlas without boundary, the
restriction `C_vir(K rel ∂; B) ⟶ C_vir(K; B)` is an isomorphism on every compact set `K`, since
every restriction `R_IJ(K) ⟶ cone (i_*)_IJ(K)` is
(`isIso_partialVirtualComplexToAbsolute_app_of_boundary_eq_empty`). -/
theorem isIso_virtualComplexToAbsolute_app_of_boundary_eq_empty (B : Finset A)
    (hB : ∀ J ⊆ B, 𝒜.boundary J = ∅) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    IsIso ((𝒜.virtualComplexToAbsolute k hΓ B).app K) :=
  TopCat.KPresheaf.isIso_intervalDiagramTotalMap_app _ _ K fun x ↦ by
    rw [partialVirtualDiagramToAbsolute_app]
    exact 𝒜.isIso_partialVirtualComplexToAbsolute_app_of_boundary_eq_empty k x.unop.fst.val
      x.unop.snd.property (hB _ x.unop.snd.property) K

/-! ### The absolute virtual complex is a homotopy K-sheaf -/

include hΓ in
/-- **The absolute virtual cochain complex is a homotopy K-sheaf** (Pardon, Lemma A.8.1). For an
implicit atlas with boundary on a locally compact Hausdorff space and coefficients in a commutative
ring in which the orders of the isotropy groups are units, the absolute virtual cochain complex
`K ↦ C_vir(K; B)` of a finite set `B` of indices is a homotopy K-sheaf: it is the flag total of the
interval diagram of the absolute partial virtual complexes, which are homotopy K-sheaves
(`isHomotopyKSheaf_absolutePartialVirtualComplex`) concentrated in the cochain degrees
`≤ d + m_B`, as mapping cones of complexes that are. -/
theorem isHomotopyKSheaf_absoluteVirtualComplex [T2Space X] [LocallyCompactSpace X]
    (B : Finset A) : (𝒜.absoluteVirtualComplex k hΓ B).IsHomotopyKSheaf := by
  refine TopCat.KPresheaf.isHomotopyKSheaf_intervalDiagramTotal _ _
    (fun x ↦
      𝒜.isHomotopyKSheaf_absolutePartialVirtualComplex hΓ x.unop.fst.val x.unop.snd.property)
    fun x K ↦ ?_
  rw [absolutePartialVirtualDiagram_obj, absolutePartialVirtualComplex_obj]
  -- The boundary and relative chains are invariant chains, concentrated in degrees `≤ d + m_B`,
  -- and so is the cone of the inclusion of the boundary chains.
  have : ((𝒜.boundaryPartialComplex k x.unop.fst.val x.unop.snd.property).obj K).IsStrictlyLE
      (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) := by
    rw [boundaryPartialComplex_def, Functor.comp_obj]
    exact isStrictlySupported_invariantChainsFunctor_obj k B _ _
  have : ((𝒜.partialVirtualComplex k d x.unop.fst.val x.unop.snd.property).obj K).IsStrictlyLE
      (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) := by
    rw [partialVirtualComplex, Functor.comp_obj]
    exact isStrictlySupported_invariantChainsFunctor_obj k B _ _
  exact CochainComplex.isStrictlyLE_mappingCone _ (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
    (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) _

end TauCeti.ImplicitAtlasWithBoundary
