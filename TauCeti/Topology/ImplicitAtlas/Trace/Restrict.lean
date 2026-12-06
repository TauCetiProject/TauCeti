/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Restrict
public import TauCeti.Topology.ImplicitAtlas.Trace.Basic

/-!
# The traces of a restricted implicit atlas

Let `𝒞 = (𝒜.restrictThickening hC Y hY).restrictRegLocus hR` be the restriction of an implicit
atlas `𝒜` on a compact space `X` to a subthickening `C_I ⊆ X_I` over a compact `Y ⊆ X`, with
regular loci `R_I ⊆ C_I`, such as a transverse cut or the fiber product of two implicit atlases
inside their product. The inclusion of deformation spaces
(`TauCeti.ImplicitAtlas.Core.deformationInclusion`) keeps the obstruction coordinate `e`. So on
the deformation pairs of the whole spaces `Y` and `X` it commutes with the projections
`(e, t, x) ↦ e` to the obstruction pair `(E_B, E_B ∖ 0)`
(`TauCeti.ImplicitAtlas.Core.deformationPairInclusion_comp_deformationPairToObstructionPair`), and
the inclusion of the partial virtual complexes of the whole spaces
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusionTop`) commutes with the partial traces
`|Γ_J|⁻¹ · pr_e*` (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusionTop_comp_
partialVirtualTrace`), which have the same weights and the same target for `𝒞` and for `𝒜`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, equation (4.2.12) (the global
  trace) and the introduction to Section 5, which names the fiber-product property of virtual
  classes.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] [CompactSpace X]

namespace Core

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {C : ∀ I : Finset A, Set (T I)}
  {hC : 𝒜.IsSubthickening C} {Y : Set X} {hY : C ∅ = 𝒜.baseHomeomorph ⁻¹' Y} [CompactSpace Y]
  {R : ∀ I : Finset A, Set (C I)} (hR : (𝒜.restrictThickening hC Y hY).IsRegLocusShrinking R)

/-- **The inclusion of deformation pairs commutes with the projections to the obstruction pair**
`(e, t, x) ↦ e` (`TauCeti.ImplicitAtlas.Core.deformationPairToObstructionPair`), on the deformation
pairs of the whole spaces `Y` and `X`: the inclusion does not change the obstruction
coordinate. -/
@[reassoc]
theorem deformationPairInclusion_comp_deformationPairToObstructionPair (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) :
    deformationPairInclusion hR I hJB (by simp) ≫
        𝒜.deformationPairToObstructionPair I hJB =
      ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationPairToObstructionPair I
        hJB := by
  refine NatTrans.ext (funext fun y ↦ TopPair.hom_ext_of_fst _
    (ConcreteCategory.hom_ext _ _ fun p ↦ ?_))
  have h₁ := deformationPairInclusion_app_fst_apply hR I hJB
    (K' := ((⊤ : Compacts (TopCat.of Y)) : Set Y)) (K := ((⊤ : Compacts (TopCat.of X)) : Set X))
    (by simp) y p
  have h₂ := deformationPairToObstructionPair_app_fst_apply I hJB y
    (deformationInclusion hR I hJB p)
  have h₃ := deformationPairToObstructionPair_app_fst_apply
    (𝒜 := (𝒜.restrictThickening hC Y hY).restrictRegLocus hR) I hJB y p
  rw [NatTrans.comp_app, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, h₁, h₂, h₃]
  exact congrArg Prod.fst (val_deformationInclusion_apply hR p)

variable (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

/-- **The inclusion of partial virtual complexes commutes with the traces**
(`TauCeti.ImplicitAtlas.Core.partialVirtualTrace`): on the partial virtual complexes of the whole
spaces, the trace `|Γ_J|⁻¹ · pr_e*` of `𝒜` after the inclusion is the trace of the restriction.
Both land in the invariant chains of the same obstruction pair `(E_B, E_B ∖ 0)`, with the same
weight, since the groups and obstruction spaces of the restriction are those of `𝒜`. -/
@[reassoc]
theorem partialVirtualComplexInclusionTop_comp_partialVirtualTrace (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) :
    partialVirtualComplexInclusionTop hR k d I hJB ≫ 𝒜.partialVirtualTrace k hΓ d I hJB =
      ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualTrace k hΓ d I hJB := by
  have h := congrArg (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
    (deformationPairInclusion_comp_deformationPairToObstructionPair hR I hJB)
  rw [Functor.map_comp] at h
  rw [partialVirtualComplexInclusionTop_def, partialVirtualTrace_def, partialVirtualTrace_def, ← h]
  exact Linear.comp_smul _ _ _ _ _ _

end Core

end TauCeti.ImplicitAtlas
