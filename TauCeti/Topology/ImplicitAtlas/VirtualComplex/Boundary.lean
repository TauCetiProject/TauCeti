/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.Shift
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Absolute
public import TauCeti.Topology.Sheaves.KSheaf.IntervalDiagram.TopDegree
public import Mathlib.Data.Finset.Interval
import TauCeti.Topology.Sheaves.KSheaf.IntervalDiagram.ShortExact

/-!
# The boundary sequence of virtual complexes

For an implicit atlas of virtual dimension `d` with boundary `i : ∂X → X`, the virtual
complexes of any finite set of indices `B` form a short exact sequence of K-presheaves

`0 ⟶ C_vir(− rel ∂; B) ⟶ C_vir(−; B) ⟶ i_* C_vir(−; ∂𝒜, B) ⟶ 0`.

Here the last complex is formed from the boundary atlas in dimension `d - 1`. On a compact
`K` its support is `K ∩ ∂X`. The quotient on each interval uses the signed shift comparison
of `boundaryPartialVirtualComplexShiftIso`. Taking flag totals preserves exactness at a
common upper bound `d + m_B`. In the quotient the top row is zero, so
`boundaryVirtualComplexIso` lowers that bound by one to recover the boundary atlas total.
This step preserves cochain degrees and introduces no further shift sign.

The result `shortExact_virtualComplexToAbsolute` gives the virtual side of the boundary
sequence in J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces
of pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Proposition 4.4.2. It requires
neither local orientability nor a covering hypothesis on `B`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module TopCat.KPresheaf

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
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A)

/-- The total of the boundary diagram formed at the ambient upper bound identifies with
the pushforward of the virtual complex of the boundary atlas in dimension `d - 1`. -/
def boundaryVirtualComplexIso :
    intervalDiagramTotal (𝒜.boundaryPartialVirtualDiagram k hΓ B)
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) ≅
      (pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
        𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).obj
          (𝒜.boundaryAtlas.virtualComplex k hΓ (d - 1) B) := by
  let m := ∑ α ∈ B, (finrank ℝ (E α) : ℤ)
  have h : d - 1 + m + 1 = d + m := by omega
  have := isIso_intervalDiagramTotalDrop (𝒜.boundaryPartialVirtualDiagram k hΓ B) h
    (fun i K ↦ by
      rw [boundaryPartialVirtualDiagram_obj, boundaryPartialVirtualComplex_obj,
        partialVirtualComplex, Functor.comp_obj]
      exact CochainComplex.isZero_of_isStrictlyLE _ (d - 1 + m) _ (by omega))
  -- Pushforward is precomposition by proper preimage. The flag total is formed
  -- pointwise, so at the lower bound it is definitionally the pushed-forward total.
  let e := asIso (intervalDiagramTotalDrop (𝒜.boundaryPartialVirtualDiagram k hΓ B) h)
  exact e

/-- The boundary comparison on a compact set forgets the zero row of its flag total. -/
theorem boundaryVirtualComplexIso_hom_app (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryVirtualComplexIso k hΓ B).hom.app K =
      (intervalDiagramTotalDrop (𝒜.boundaryPartialVirtualDiagram k hΓ B)
        (N := d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
        (M := d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (by omega)).app K := (rfl)

/-- Restriction of the absolute virtual complex to the boundary atlas, induced by
the interval projections from the cones to the shifted boundary chains. -/
def absoluteVirtualComplexToBoundary :
    𝒜.absoluteVirtualComplex k hΓ B ⟶
      (pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
        𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).obj
          (𝒜.boundaryAtlas.virtualComplex k hΓ (d - 1) B) :=
  intervalDiagramTotalMap _ (𝒜.absolutePartialVirtualDiagramToBoundary k hΓ B) ≫
    (𝒜.boundaryVirtualComplexIso k hΓ B).hom

/-- On each compact set the projection is the total of the interval projections
followed by the boundary comparison. -/
theorem absoluteVirtualComplexToBoundary_app (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.absoluteVirtualComplexToBoundary k hΓ B).app K =
      (intervalDiagramTotalMap (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
        (𝒜.absolutePartialVirtualDiagramToBoundary k hΓ B)).app K ≫
        (𝒜.boundaryVirtualComplexIso k hΓ B).hom.app K := (rfl)

/-- The inclusion of the relative complex is the map of totals induced by the cone
inclusions on all intervals. -/
theorem virtualComplexToAbsolute_eq :
    𝒜.virtualComplexToAbsolute k hΓ B =
      intervalDiagramTotalMap (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
        (𝒜.partialVirtualDiagramToAbsolute k hΓ B) :=
  NatTrans.ext (funext fun K ↦ (𝒜.virtualComplexToAbsolute_app k hΓ B K).trans
    (intervalDiagramTotalMap_app _ _ _).symm)

/-- The restriction of the relative complex to the boundary vanishes. -/
@[reassoc (attr := simp)]
theorem virtualComplexToAbsolute_comp_absoluteVirtualComplexToBoundary :
    𝒜.virtualComplexToAbsolute k hΓ B ≫ 𝒜.absoluteVirtualComplexToBoundary k hΓ B = 0 := by
  rw [virtualComplexToAbsolute_eq, absoluteVirtualComplexToBoundary]
  -- The middle object is written both as the absolute complex and as a flag total.
  erw [← Category.assoc, ← intervalDiagramTotalMap_comp,
    partialVirtualDiagramToAbsolute_comp_absolutePartialVirtualDiagramToBoundary,
    intervalDiagramTotalMap_zero, zero_comp]

/-- **Boundary short exact sequence of virtual cochain complexes.** The relative complex
is the kernel of restriction from the absolute complex to the pushforward of the boundary
atlas complex, and that restriction is an epimorphism. -/
theorem shortExact_virtualComplexToAbsolute :
    (ShortComplex.mk _ _
      (𝒜.virtualComplexToAbsolute_comp_absoluteVirtualComplexToBoundary k hΓ B)).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_
    ((𝒜.shortExact_partialVirtualDiagramToAbsolute k hΓ B).intervalDiagramTotal
      (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (𝒜.boundaryVirtualComplexIso k hΓ B)
    ?_ (Category.id_comp _)
  exact (Category.id_comp _).trans ((𝒜.virtualComplexToAbsolute_eq k hΓ B).trans
    (Category.comp_id _).symm)

end TauCeti.ImplicitAtlasWithBoundary
