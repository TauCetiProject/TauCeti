/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.EquivariantChains.Shuffle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Congr
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.DualLine
public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Prod
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic

/-!
# The shuffle product of the invariant chains of the deformation pairs of a product atlas

Let `𝒜₁` and `𝒜₂` be the cores of implicit atlases on `X₁` and `X₂`, indexed by `A₁` and `A₂`,
and let `𝒜₁.prod 𝒜₂` be the core of their product on `X₁ × X₂`, indexed by `A₁ ⊕ A₂`. For finite
`I`, `J ⊆ B` in `A₁ ⊕ A₂`, with left parts `I₁`, `J₁`, `B₁` and right parts `I₂`, `J₂`, `B₂`, and
for `K₁ ⊆ X₁` and `K₂ ⊆ X₂`, Pardon's partial virtual complexes are invariant relative chains on
the deformation pairs

`(D¹, D¹ ∖ Z_(K₁))`, `(D², D² ∖ Z_(K₂))` and `(D, D ∖ Z_(K₁ × K₂))`

of `D¹ = D¹_(I₁,J₁,B₁)`, `D² = D²_(I₂,J₂,B₂)` and `D = D_(I,J,B)`
(`TauCeti.ImplicitAtlas.Core.deformationPairFunctor`), with the actions of the isotropy groups
`Γ₁_(B₁)`, `Γ₂_(B₂)` and `Γ_B`. Splitting a point of `D` into its two parts is a homeomorphism
`D ≃ D¹ × D²` (`TauCeti.ImplicitAtlas.Core.deformationSpaceProdHomeomorph`) which carries the
support `Z_(K₁ × K₂)` to `Z_(K₁) × Z_(K₂)`, so its inverse is a map of pairs

`(D¹ × D², (D¹ ∖ Z_(K₁)) × D² ∪ D¹ × (D² ∖ Z_(K₂))) ⟶ (D, D ∖ Z_(K₁ × K₂))`

(`TauCeti.ImplicitAtlas.Core.deformationPairProd`). Splitting an element of `Γ_B` into its two
parts is an isomorphism `Γ_B ≃ Γ₁_(B₁) × Γ₂_(B₂)` (`MulEquiv.piFinsetSum`), and the map of pairs
intertwines the action of `g ∈ Γ_B` on `D` with the product of the actions of its two parts on `D¹`
and `D²` (`TauCeti.ImplicitAtlas.Core.deformationPairProd_smul`).

So for actions `L₁`, `L₂` and `L` of `Γ₁_(B₁)`, `Γ₂_(B₂)` and `Γ_B` on coefficient objects, and a
coefficient map `c : L₁ ⊗ L₂ ⟶ L` equivariant along the two projections, the shuffle map of the
product of the deformation pairs, followed by `c` and by this map of pairs, induces a chain map of
invariant chains (`TauCeti.ImplicitAtlas.Core.deformationInvariantShuffle`)

`C(D¹, D¹ ∖ Z_(K₁); L₁)^(Γ₁_(B₁)) ⊗ C(D², D² ∖ Z_(K₂); L₂)^(Γ₂_(B₂)) ⟶
  C(D, D ∖ Z_(K₁ × K₂); L)^(Γ_B)`,

an instance of the shuffle product of invariant chains `TopPair.invariantShufflePair`.

**The coefficients.** The partial virtual complexes have coefficients in the dual orientation lines
`(k ⊗ o_(E_B))^∨` of the obstruction spaces, on which `g ∈ Γ_B` acts by the sign of its
determinant on `E_B` (`TauCeti.ImplicitAtlas.partialVirtualCoefficients`). The obstruction space
of the product atlas splits as `E_B ≃ E₁_(B₁) × E₂_(B₂)`
(`TauCeti.ImplicitAtlas.obstructionSumEquiv`), and the identification of dual orientation lines
induced by the cross product (`TauCeti.dualOrientationModuleCross`), carried along it
(`TauCeti.dualOrientationModuleCongr`), is a map
`(k ⊗ o_(E₁_(B₁)))^∨ ⊗ (k ⊗ o_(E₂_(B₂)))^∨ ⟶ (k ⊗ o_(E_B))^∨`
(`TauCeti.ImplicitAtlas.obstructionDualOrientationCross`). The sign of the determinant of `g` on
`E_B` is the product of the signs for its two parts
(`TauCeti.ImplicitAtlas.det_externalPi_sumElimRep`), so this map is equivariant along the
projections (`TauCeti.ImplicitAtlas.tensorHom_comp_obstructionDualOrientationCross`) and serves as
`c`. The resulting chain map (`TauCeti.ImplicitAtlas.Core.partialVirtualShuffle`) carries the chains
of Pardon's partial virtual complexes of the factors to those of the product, before they are
placed in cochain degrees.

## Main definitions

* `TauCeti.ImplicitAtlas.Core.deformationPairProd`: the identification of the product of the
  deformation pairs of the factors with the deformation pair of the product atlas.
* `TauCeti.ImplicitAtlas.Core.deformationInvariantShuffle`: the shuffle product of the invariant
  chains of the deformation pairs.
* `TauCeti.ImplicitAtlas.obstructionDualOrientationCross`: the cross product of the dual
  orientation lines of the obstruction spaces.
* `TauCeti.ImplicitAtlas.Core.partialVirtualShuffle`: the shuffle product of the invariant chains
  with coefficients in the dual orientation lines.

## Main results

* `TauCeti.ImplicitAtlas.Core.deformationPairProd_smul`: the identification is equivariant.
* `TauCeti.ImplicitAtlas.Core.deformationInvariantShuffle_π`: the shuffle product of the invariant
  chains, read in the relative chain complexes.
* `TauCeti.ImplicitAtlas.tensorHom_comp_obstructionDualOrientationCross`: the cross product of the
  dual orientation lines is equivariant.
* `TauCeti.ImplicitAtlas.Core.partialVirtualShuffle_π`: the shuffle product of the partial
  virtual chains, read in the relative chain complexes.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.1 (orientation lines),
  Definition 4.2.5 (the partial complexes) and Definitions 6.3.1–6.3.2 (product implicit atlases
  and the product of their virtual cochain complexes, by the relative shuffle map).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct
open Finset (toLeft_subset_toLeft toRight_subset_toRight)

universe u v

namespace TauCeti.ImplicitAtlas

/-! ### The cross product of the dual orientation lines of the obstruction spaces -/

section Coefficients

variable {A₁ A₂ : Type u} {Γ₁ : A₁ → Type u} [∀ a, Group (Γ₁ a)] {Γ₂ : A₂ → Type u}
  [∀ b, Group (Γ₂ b)] {E₁ : A₁ → Type u} [∀ a, NormedAddCommGroup (E₁ a)]
  [∀ a, NormedSpace ℝ (E₁ a)] [∀ a, FiniteDimensional ℝ (E₁ a)] {E₂ : A₂ → Type u}
  [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)] [∀ b, FiniteDimensional ℝ (E₂ b)]
  (k : Type u) [CommRing k] (B : Finset (A₁ ⊕ A₂))

/-- **The cross product of the dual orientation lines of the obstruction spaces of a product
atlas** (Pardon, Definition 6.3.2): for a finite `B ⊆ A₁ ⊕ A₂` with left part `B₁ = B.toLeft` and
right part `B₂ = B.toRight`, the map
`(k ⊗ o_(E₁_(B₁)))^∨ ⊗ (k ⊗ o_(E₂_(B₂)))^∨ ⟶ (k ⊗ o_(E_B))^∨`
given by the identification of dual orientation lines induced by the cross product
(`TauCeti.dualOrientationModuleCross`), carried along the splitting
`E_B ≃ E₁_(B₁) × E₂_(B₂)` of the obstruction spaces (`TauCeti.ImplicitAtlas.obstructionSumEquiv`).
It is equivariant along the splitting `Γ_B ≃ Γ₁_(B₁) × Γ₂_(B₂)`
(`TauCeti.ImplicitAtlas.tensorHom_comp_obstructionDualOrientationCross`),
so it is the coefficient map of the shuffle product of the invariant chains of a product atlas
(`TauCeti.ImplicitAtlas.Core.partialVirtualShuffle`). -/
def obstructionDualOrientationCross :
    dualOrientationModule k ((a : B.toLeft) → E₁ a) ⊗
        dualOrientationModule k ((b : B.toRight) → E₂ b) ⟶
      dualOrientationModule k ((α : B) → Sum.elim E₁ E₂ α) :=
  dualOrientationModuleCross k _ _ ≫
    (dualOrientationModuleCongr k (obstructionSumEquiv (E₁ := E₁) (E₂ := E₂) B).symm).hom

/-- The cross product of the dual orientation lines of the obstruction spaces sends `f ⊗ g` to the
functional with value `f x * g y` at the element corresponding to `x ⊗ y`, through the cross
product of orientation lines (`TauCeti.baseChangeOrientationModuleCrossEquiv`) and the splitting of
the obstruction spaces. -/
@[simp]
theorem obstructionDualOrientationCross_apply
    (f : Module.Dual k (k ⊗[ℤ] orientationModule ((a : B.toLeft) → E₁ a)))
    (g : Module.Dual k (k ⊗[ℤ] orientationModule ((b : B.toRight) → E₂ b)))
    (x : k ⊗[ℤ] orientationModule ((a : B.toLeft) → E₁ a))
    (y : k ⊗[ℤ] orientationModule ((b : B.toRight) → E₂ b)) :
    (obstructionDualOrientationCross (E₁ := E₁) (E₂ := E₂) k B).hom (f ⊗ₜ g)
        (LinearEquiv.baseChange ℤ k _ _
            (orientationModuleCongr (obstructionSumEquiv (E₁ := E₁) (E₂ := E₂) B).symm)
          (baseChangeOrientationModuleCrossEquiv k _ _ (x ⊗ₜ[k] y))) =
      f x * g y := by
  rw [obstructionDualOrientationCross, ModuleCat.hom_comp, LinearMap.comp_apply,
    dualOrientationModuleCongr_hom_apply,
    dualOrientationModuleCross_apply_baseChangeOrientationModuleCrossEquiv]

/-- **The cross product of the dual orientation lines is equivariant.** An element `g ∈ Γ_B`
acts on `(k ⊗ o_(E_B))^∨` by the sign of its determinant on `E_B`, which is the product of the
signs of the determinants of its left and right parts on `E₁_(B₁)` and `E₂_(B₂)`
(`TauCeti.ImplicitAtlas.det_externalPi_sumElimRep`). So the cross product
`TauCeti.ImplicitAtlas.obstructionDualOrientationCross` intertwines the action of the two parts of
`g` on the dual orientation lines of the factors with the action of `g`: it is a coefficient map
equivariant along the splitting `Γ_B ≃ Γ₁_(B₁) × Γ₂_(B₂)` (`MulEquiv.piFinsetSum`). -/
theorem tensorHom_comp_obstructionDualOrientationCross
    {ρ₁ : ∀ a, Representation ℝ (Γ₁ a) (E₁ a)}
    {ρ₂ : ∀ b, Representation ℝ (Γ₂ b) (E₂ b)} (g : (α : B) → Sum.elim Γ₁ Γ₂ α) :
    ((partialVirtualCoefficients ρ₁ k B.toLeft).map (X := SingleObj.star _)
          (Y := SingleObj.star _)
          ((MulEquiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight) g).1 ⊗ₘ
        (partialVirtualCoefficients ρ₂ k B.toRight).map (X := SingleObj.star _)
          (Y := SingleObj.star _)
          ((MulEquiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight) g).2) ≫
      obstructionDualOrientationCross (E₁ := E₁) (E₂ := E₂) k B =
    obstructionDualOrientationCross (E₁ := E₁) (E₂ := E₂) k B ≫
      (partialVirtualCoefficients (sumElimRep ρ₁ ρ₂) k B).map (X := SingleObj.star _)
        (Y := SingleObj.star _) g := by
  -- Each element acts on a dual orientation line by the sign of its determinant
  -- (`Representation.dualOrientationLine_map_eq_sign_det_smul`), so the square commutes as soon as
  -- the sign for `g` on `E_B` is the product of the signs for its two parts. The square is stated
  -- for the two parts with their own types; it is applied by unification, since
  -- `Sum.elim Γ₁ Γ₂ (.inl a)` is `Γ₁ a` only up to unfolding.
  have key : ∀ (g₁ : (a : B.toLeft) → Γ₁ a) (g₂ : (b : B.toRight) → Γ₂ b)
      (g' : (α : B) → Sum.elim Γ₁ Γ₂ α),
      (SignType.sign (LinearMap.det (Representation.externalPi (fun a : B.toLeft ↦ ρ₁ a) g₁)) :
          ℤ) * SignType.sign (LinearMap.det (Representation.externalPi (fun b : B.toRight ↦ ρ₂ b)
            g₂)) =
        SignType.sign (LinearMap.det (Representation.externalPi (fun α : B ↦ sumElimRep ρ₁ ρ₂ α)
          g')) →
      ((partialVirtualCoefficients ρ₁ k B.toLeft).map (X := SingleObj.star _)
          (Y := SingleObj.star _) g₁ ⊗ₘ
        (partialVirtualCoefficients ρ₂ k B.toRight).map (X := SingleObj.star _)
          (Y := SingleObj.star _) g₂) ≫ obstructionDualOrientationCross (E₁ := E₁) (E₂ := E₂) k B =
        obstructionDualOrientationCross (E₁ := E₁) (E₂ := E₂) k B ≫
          (partialVirtualCoefficients (sumElimRep ρ₁ ρ₂) k B).map (X := SingleObj.star _)
            (Y := SingleObj.star _) g' := by
    intro g₁ g₂ g' h
    rw [Representation.dualOrientationLine_map_eq_sign_det_smul,
      Representation.dualOrientationLine_map_eq_sign_det_smul,
      Representation.dualOrientationLine_map_eq_sign_det_smul, ← h, zsmul_tensorHom,
      tensorHom_zsmul, id_tensorHom_id, smul_smul, mul_comm]
    -- The source of the cross product is the tensor product of the dual orientation lines only up
    -- to unfolding `Representation.dualOrientationLine`, so the scalar is moved across it in term
    -- mode rather than by `rw`.
    exact (Preadditive.zsmul_comp ..).trans <| (congrArg (_ • ·)
      ((Category.id_comp _).trans (Category.comp_id _).symm)).trans (Preadditive.comp_zsmul ..).symm
  exact key _ _ g (by
    rw [det_externalPi_sumElimRep, sign_mul, SignType.coe_mul, MulEquiv.coe_piFinsetSum])

end Coefficients

namespace Core

variable {A₁ A₂ : Type u} [DecidableEq A₁] [DecidableEq A₂]
  {Γ₁ : A₁ → Type u} [∀ a, Group (Γ₁ a)] [∀ a, Finite (Γ₁ a)]
  {E₁ : A₁ → Type u} [∀ a, NormedAddCommGroup (E₁ a)] [∀ a, NormedSpace ℝ (E₁ a)]
  [∀ a, FiniteDimensional ℝ (E₁ a)] {ρ₁ : ∀ a, Representation ℝ (Γ₁ a) (E₁ a)}
  {T₁ : Finset A₁ → Type u} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  {act₁ : ∀ I : Finset A₁, ((a : I) → Γ₁ a) →* (T₁ I ≃ₜ T₁ I)}
  {X₁ : Type u} [TopologicalSpace X₁]
  {Γ₂ : A₂ → Type u} [∀ b, Group (Γ₂ b)] [∀ b, Finite (Γ₂ b)]
  {E₂ : A₂ → Type u} [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)]
  [∀ b, FiniteDimensional ℝ (E₂ b)] {ρ₂ : ∀ b, Representation ℝ (Γ₂ b) (E₂ b)}
  {T₂ : Finset A₂ → Type u} [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₂ : ∀ I : Finset A₂, ((b : I) → Γ₂ b) →* (T₂ I ≃ₜ T₂ I)}
  {X₂ : Type u} [TopologicalSpace X₂]
  (𝒜₁ : ImplicitAtlas.Core Γ₁ E₁ ρ₁ T₁ act₁ X₁) (𝒜₂ : ImplicitAtlas.Core Γ₂ E₂ ρ₂ T₂ act₂ X₂)
  (I : Finset (A₁ ⊕ A₂)) {J B : Finset (A₁ ⊕ A₂)} (hJB : J ⊆ B) (K₁ : Set X₁) (K₂ : Set X₂)

/-- **The deformation pair of a product atlas is the product of the deformation pairs** (Pardon,
Definitions 4.2.1 and 6.3.1): gluing the two parts of a point, the inverse of the splitting
`D_(I,J,B) ≃ D¹_(I₁,J₁,B₁) × D²_(I₂,J₂,B₂)`
(`TauCeti.ImplicitAtlas.Core.deformationSpaceProdHomeomorph`), is a map of pairs
`(D¹ × D², (D¹ ∖ Z_(K₁)) × D² ∪ D¹ × (D² ∖ Z_(K₂))) ⟶ (D, D ∖ Z_(K₁ × K₂))`, since a point lies in
the support `Z_(K₁ × K₂)` exactly when both of its parts lie in the supports of the factors
(`TauCeti.ImplicitAtlas.Core.mem_deformationSupport_prod_iff`). -/
def deformationPairProd :
    TopPair.ofSubset (X := TopCat.of (𝒜₁.deformationSpace I.toLeft (toLeft_subset_toLeft hJB)) ⊗
        TopCat.of (𝒜₂.deformationSpace I.toRight (toRight_subset_toRight hJB)))
      (CartesianMonoidalCategory.fst
          (TopCat.of (𝒜₁.deformationSpace I.toLeft (toLeft_subset_toLeft hJB)))
          (TopCat.of (𝒜₂.deformationSpace I.toRight (toRight_subset_toRight hJB))) ⁻¹'
          (𝒜₁.deformationSupport I.toLeft (toLeft_subset_toLeft hJB) K₁)ᶜ ∪
        CartesianMonoidalCategory.snd
          (TopCat.of (𝒜₁.deformationSpace I.toLeft (toLeft_subset_toLeft hJB)))
          (TopCat.of (𝒜₂.deformationSpace I.toRight (toRight_subset_toRight hJB))) ⁻¹'
          (𝒜₂.deformationSupport I.toRight (toRight_subset_toRight hJB) K₂)ᶜ) ⟶
      TopPair.ofSubset (X := TopCat.of ((𝒜₁.prod 𝒜₂).deformationSpace I hJB))
        ((𝒜₁.prod 𝒜₂).deformationSupport I hJB (K₁ ×ˢ K₂))ᶜ :=
  TopPair.ofSubsetMap
    (TopCat.ofHom ⟨fun p ↦ (𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB).symm p,
      (𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB).symm.continuous⟩)
    fun p hp hZ ↦ by
      -- The underlying function of the map is the inverse of the splitting homeomorphism.
      have hZ' : (𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB).symm p ∈
          (𝒜₁.prod 𝒜₂).deformationSupport I hJB (K₁ ×ˢ K₂) := hZ
      rw [mem_deformationSupport_prod_iff, Homeomorph.apply_symm_apply] at hZ'
      exact hp.elim (· hZ'.1) (· hZ'.2)

/-- The underlying map of `TauCeti.ImplicitAtlas.Core.deformationPairProd` glues the two parts of a
point, by the inverse of `TauCeti.ImplicitAtlas.Core.deformationSpaceProdHomeomorph`. -/
theorem deformationPairProd_fst_apply
    (p : ↑(TopCat.of (𝒜₁.deformationSpace I.toLeft (toLeft_subset_toLeft hJB)) ⊗
      TopCat.of (𝒜₂.deformationSpace I.toRight (toRight_subset_toRight hJB)))) :
    TopPair.Hom.fst (𝒜₁.deformationPairProd 𝒜₂ I hJB K₁ K₂) p =
      (𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB).symm p :=
  TopPair.ofSubsetMap_fst_apply _ _ p

/-- **The identification of the deformation pairs is equivariant**: elements `g₁ ∈ Γ₁_(B₁)` and
`g₂ ∈ Γ₂_(B₂)` act on the product of the deformation spaces of the factors as the element of `Γ_B`
glued from them (`MulEquiv.piFinsetSum`) acts on the deformation space `D_(I,J,B)` of the product
atlas (`TauCeti.ImplicitAtlas.Core.deformationSpaceProdHomeomorph_deformationAction`). -/
theorem deformationPairProd_smul (g₁ : (a : B.toLeft) → Γ₁ a) (g₂ : (b : B.toRight) → Γ₂ b)
    (x : 𝒜₁.deformationSpace I.toLeft (toLeft_subset_toLeft hJB))
    (y : 𝒜₂.deformationSpace I.toRight (toRight_subset_toRight hJB)) :
    TopPair.Hom.fst (𝒜₁.deformationPairProd 𝒜₂ I hJB K₁ K₂) (g₁ • x, g₂ • y) =
      TopPair.Hom.fst (((𝒜₁.prod 𝒜₂).deformationPairFunctor I hJB (K₁ ×ˢ K₂)).map
          (X := SingleObj.star _) (Y := SingleObj.star _)
          ((MulEquiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight).symm (g₁, g₂)))
        (TopPair.Hom.fst (𝒜₁.deformationPairProd 𝒜₂ I hJB K₁ K₂) (x, y)) := by
  -- The elements `(g₁ • x, g₂ • y)` and `(x, y)` of `D¹ × D²` are points of the product of the
  -- underlying spaces of the pairs, so the maps are applied by `Eq.trans` rather than `rw`.
  refine (deformationPairProd_fst_apply 𝒜₁ 𝒜₂ I hJB K₁ K₂ _).trans (Eq.trans ?_
    ((congrArg _ (deformationPairProd_fst_apply 𝒜₁ 𝒜₂ I hJB K₁ K₂ (x, y))).trans
      ((𝒜₁.prod 𝒜₂).deformationPairFunctor_map_fst_apply I hJB (K₁ ×ˢ K₂) _ _)).symm)
  -- Split both sides.
  refine (𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB).injective ?_
  rw [Homeomorph.apply_symm_apply, MulEquiv.coe_piFinsetSum_symm,
    deformationSpaceProdHomeomorph_deformationAction, Homeomorph.apply_symm_apply,
    deformationSpace_smul_def, deformationSpace_smul_def]

/-- The deformation pair functor is `TopPair.ofSubsetActionFunctor`
(`TauCeti.ImplicitAtlas.Core.deformationPairFunctor_def`), which is how
`TopPair.invariantShufflePair` takes its factors, so the limit of the invariant chains of a
deformation pair also exists in that form. -/
private theorem hasLimit_diagonalChainAction_ofSubsetActionFunctor {C : Type*} [Category* C]
    [Preadditive C] [HasCoproducts.{u} C] (I' : Finset A₁) {J' B' : Finset A₁} (h : J' ⊆ B')
    (K : Set X₁) (L : SingleObj ((a : B') → Γ₁ a) ⥤ C)
    [HasLimit (TopPair.diagonalChainAction L (𝒜₁.deformationPairFunctor I' h K))] :
    HasLimit (TopPair.diagonalChainAction L (TopPair.ofSubsetActionFunctor
      (TopCat.of (𝒜₁.deformationSpace I' h)) _ (𝒜₁.deformationSupport I' h K)ᶜ
      fun g p hp ↦ (deformationAction_mem_deformationSupport_iff g p).not.2 hp)) := by
  rw [← deformationPairFunctor_def]
  infer_instance

section Shuffle

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{u} C]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  {L₁ : SingleObj ((a : B.toLeft) → Γ₁ a) ⥤ C} {L₂ : SingleObj ((b : B.toRight) → Γ₂ b) ⥤ C}
  (L : SingleObj ((α : B) → Sum.elim Γ₁ Γ₂ α) ⥤ C)
  {c : L₁.obj (SingleObj.star _) ⊗ L₂.obj (SingleObj.star _) ⟶ L.obj (SingleObj.star _)}
  (hc : ∀ g : (α : B) → Sum.elim Γ₁ Γ₂ α,
    (L₁.map (X := SingleObj.star _) (Y := SingleObj.star _)
        ((MulEquiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight) g).1 ⊗ₘ
      L₂.map (X := SingleObj.star _) (Y := SingleObj.star _)
        ((MulEquiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight) g).2) ≫ c =
    c ≫ L.map (X := SingleObj.star _) (Y := SingleObj.star _) g)
  [HasLimit (TopPair.diagonalChainAction L₁
    (𝒜₁.deformationPairFunctor I.toLeft (toLeft_subset_toLeft hJB) K₁))]
  [HasLimit (TopPair.diagonalChainAction L₂
    (𝒜₂.deformationPairFunctor I.toRight (toRight_subset_toRight hJB) K₂))]
  [HasLimit (TopPair.diagonalChainAction L
    ((𝒜₁.prod 𝒜₂).deformationPairFunctor I hJB (K₁ ×ˢ K₂)))]

/-- **The shuffle product of the invariant chains of the deformation pairs** of a product atlas
(Pardon, Definition 6.3.2): for actions `L₁`, `L₂` and `L` of `Γ₁_(B₁)`, `Γ₂_(B₂)` and `Γ_B` on
coefficient objects and a coefficient map `c : L₁ ⊗ L₂ ⟶ L` equivariant along the projections
`Γ_B → Γ₁_(B₁)` and `Γ_B → Γ₂_(B₂)` (the components of `MulEquiv.piFinsetSum`), the chain map

`C(D¹, D¹ ∖ Z_(K₁); L₁)^(Γ₁_(B₁)) ⊗ C(D², D² ∖ Z_(K₂); L₂)^(Γ₂_(B₂)) ⟶
  C(D, D ∖ Z_(K₁ × K₂); L)^(Γ_B)`

induced by the shuffle map of the product of the deformation pairs, followed by `c` and by the
identification `TauCeti.ImplicitAtlas.Core.deformationPairProd` of that product with the
deformation pair of the product atlas (`TopPair.invariantShufflePair`). -/
def deformationInvariantShuffle :
    limit (TopPair.diagonalChainAction L₁
        (𝒜₁.deformationPairFunctor I.toLeft (toLeft_subset_toLeft hJB) K₁)) ⊗
      limit (TopPair.diagonalChainAction L₂
        (𝒜₂.deformationPairFunctor I.toRight (toRight_subset_toRight hJB) K₂)) ⟶
      limit (TopPair.diagonalChainAction L
        ((𝒜₁.prod 𝒜₂).deformationPairFunctor I hJB (K₁ ×ˢ K₂))) :=
  haveI := hasLimit_diagonalChainAction_ofSubsetActionFunctor 𝒜₁ I.toLeft
    (toLeft_subset_toLeft hJB) K₁ L₁
  haveI := hasLimit_diagonalChainAction_ofSubsetActionFunctor 𝒜₂ I.toRight
    (toRight_subset_toRight hJB) K₂ L₂
  -- The projections are the components of `MulEquiv.piFinsetSum`, so `hc` applies to them as
  -- stated, and the element glued from the two parts of `g` is `g` (`MulEquiv.symm_apply_apply`).
  -- As `Sum.elim Γ₁ Γ₂ (.inl a)` is `Γ₁ a` only up to unfolding, `rw` cannot rewrite the
  -- projections, so they are matched by unification.
  TopPair.invariantShufflePair
    (fun g p hp ↦ (deformationAction_mem_deformationSupport_iff (K := K₁) g p).not.2 hp)
    (fun g p hp ↦ (deformationAction_mem_deformationSupport_iff (K := K₂) g p).not.2 hp) L
    ((𝒜₁.prod 𝒜₂).deformationPairFunctor I hJB (K₁ ×ˢ K₂))
    (φ₁ := (MonoidHom.fst _ _).comp
      (MulEquiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight).toMonoidHom)
    (φ₂ := (MonoidHom.snd _ _).comp
      (MulEquiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight).toMonoidHom)
    hc fun g x y ↦ (𝒜₁.deformationPairProd_smul 𝒜₂ I hJB K₁ K₂ _ _ x y).trans
      (congrArg (fun g' ↦ TopPair.Hom.fst (((𝒜₁.prod 𝒜₂).deformationPairFunctor I hJB
          (K₁ ×ˢ K₂)).map (X := SingleObj.star _) (Y := SingleObj.star _) g')
        (TopPair.Hom.fst (𝒜₁.deformationPairProd 𝒜₂ I hJB K₁ K₂) (x, y)))
        ((MulEquiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight).symm_apply_apply g))

/-- **The shuffle product of the invariant chains of the deformation pairs, read in the relative
chain complexes**: the inclusion of the `Γ_B`-invariant chains after
`TauCeti.ImplicitAtlas.Core.deformationInvariantShuffle` is the tensor product of the inclusions of
the `Γ₁_(B₁)`- and `Γ₂_(B₂)`-invariant chains, followed by the shuffle map of the product of the
deformation pairs, the coefficient map of `c` and the chain map of
`TauCeti.ImplicitAtlas.Core.deformationPairProd`. -/
@[reassoc]
theorem deformationInvariantShuffle_π :
    𝒜₁.deformationInvariantShuffle 𝒜₂ I hJB K₁ K₂ L hc ≫
        limit.π _ (SingleObj.star _) ≫ eqToHom (TopPair.diagonalChainAction_obj_eq L
          (P := (𝒜₁.prod 𝒜₂).deformationPairFunctor I hJB (K₁ ×ˢ K₂)) (SingleObj.star _)) =
      ((limit.π _ (SingleObj.star _) ≫ eqToHom (TopPair.diagonalChainAction_obj_eq L₁
          (P := 𝒜₁.deformationPairFunctor I.toLeft (toLeft_subset_toLeft hJB) K₁)
          (SingleObj.star _))) ⊗ₘ
        (limit.π _ (SingleObj.star _) ≫ eqToHom (TopPair.diagonalChainAction_obj_eq L₂
          (P := 𝒜₂.deformationPairFunctor I.toRight (toRight_subset_toRight hJB) K₂)
          (SingleObj.star _)))) ≫
        TopPair.shufflePairMap _ _ c (𝒜₁.deformationPairProd 𝒜₂ I hJB K₁ K₂) := by
  have := hasLimit_diagonalChainAction_ofSubsetActionFunctor 𝒜₁ I.toLeft
    (toLeft_subset_toLeft hJB) K₁ L₁
  have := hasLimit_diagonalChainAction_ofSubsetActionFunctor 𝒜₂ I.toRight
    (toRight_subset_toRight hJB) K₂ L₂
  exact TopPair.invariantShufflePair_π _ _ _ _ _ _

end Shuffle

section PartialVirtual

variable (k : Type u) [CommRing k]

/-- **The shuffle product of the partial virtual chains of a product atlas** (Pardon,
Definition 6.3.2): the shuffle product of the invariant chains of the deformation pairs
(`TauCeti.ImplicitAtlas.Core.deformationInvariantShuffle`) with coefficients in the dual
orientation lines of the obstruction spaces (`TauCeti.ImplicitAtlas.partialVirtualCoefficients`)
and the cross product of dual orientation lines
(`TauCeti.ImplicitAtlas.obstructionDualOrientationCross`) as coefficient map,

`C(D¹, D¹ ∖ Z_(K₁); o_(E₁_(B₁))^∨)^(Γ₁_(B₁)) ⊗ C(D², D² ∖ Z_(K₂); o_(E₂_(B₂))^∨)^(Γ₂_(B₂)) ⟶
  C(D, D ∖ Z_(K₁ × K₂); o_(E_B)^∨)^(Γ_B)`.

These are the chains of the partial virtual complexes of the factors and of the product, before
they are placed in cochain degrees. -/
def partialVirtualShuffle :
    limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ₁ k B.toLeft)
        (𝒜₁.deformationPairFunctor I.toLeft (toLeft_subset_toLeft hJB) K₁)) ⊗
      limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ₂ k B.toRight)
        (𝒜₂.deformationPairFunctor I.toRight (toRight_subset_toRight hJB) K₂)) ⟶
      limit (TopPair.diagonalChainAction (partialVirtualCoefficients (sumElimRep ρ₁ ρ₂) k B)
        ((𝒜₁.prod 𝒜₂).deformationPairFunctor I hJB (K₁ ×ˢ K₂))) :=
  𝒜₁.deformationInvariantShuffle 𝒜₂ I hJB K₁ K₂
    (partialVirtualCoefficients (sumElimRep ρ₁ ρ₂) k B)
    (tensorHom_comp_obstructionDualOrientationCross k B)

/-- The shuffle product of the partial virtual chains of a product atlas, read in the relative
chain complexes with coefficients in the dual orientation lines: the shuffle map of the product of
the deformation pairs, followed by the cross product of dual orientation lines
`TauCeti.ImplicitAtlas.obstructionDualOrientationCross` and the chain map of
`TauCeti.ImplicitAtlas.Core.deformationPairProd`. -/
@[reassoc]
theorem partialVirtualShuffle_π :
    𝒜₁.partialVirtualShuffle 𝒜₂ I hJB K₁ K₂ k ≫
        limit.π _ (SingleObj.star _) ≫ eqToHom (TopPair.diagonalChainAction_obj_eq
          (partialVirtualCoefficients (sumElimRep ρ₁ ρ₂) k B)
          (P := (𝒜₁.prod 𝒜₂).deformationPairFunctor I hJB (K₁ ×ˢ K₂)) (SingleObj.star _)) =
      ((limit.π _ (SingleObj.star _) ≫ eqToHom (TopPair.diagonalChainAction_obj_eq
          (partialVirtualCoefficients ρ₁ k B.toLeft)
          (P := 𝒜₁.deformationPairFunctor I.toLeft (toLeft_subset_toLeft hJB) K₁)
          (SingleObj.star _))) ⊗ₘ
        (limit.π _ (SingleObj.star _) ≫ eqToHom (TopPair.diagonalChainAction_obj_eq
          (partialVirtualCoefficients ρ₂ k B.toRight)
          (P := 𝒜₂.deformationPairFunctor I.toRight (toRight_subset_toRight hJB) K₂)
          (SingleObj.star _)))) ≫
        TopPair.shufflePairMap _ _ (obstructionDualOrientationCross (E₁ := E₁) (E₂ := E₂) k B)
          (𝒜₁.deformationPairProd 𝒜₂ I hJB K₁ K₂) :=
  𝒜₁.deformationInvariantShuffle_π 𝒜₂ I hJB K₁ K₂ _ _

end PartialVirtual

end Core

end TauCeti.ImplicitAtlas
