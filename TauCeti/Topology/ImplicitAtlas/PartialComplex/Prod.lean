/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.EquivariantChains.Shuffle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Equiv
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.DualLine
public import TauCeti.LinearAlgebra.Pi.Sum
public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Prod
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic
public import TauCeti.Topology.ImplicitAtlas.Prod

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

The coefficients of the partial virtual complexes are the dual orientation lines
`(k ⊗ o(E_B))^∨` of the obstruction spaces (`TauCeti.ImplicitAtlas.partialVirtualCoefficients`),
on which an element of the isotropy group acts by the sign of its determinant. For them the
coefficient map is the **cross product of the dual orientation lines**
(`TauCeti.ImplicitAtlas.partialVirtualCoefficientsCross`)

`(k ⊗ o(E₁_(B₁)))^∨ ⊗ (k ⊗ o(E₂_(B₂)))^∨ ⟶ (k ⊗ o(E_B))^∨`:

the identification of dual orientation lines induced by the cross product of local homology
(`TauCeti.dualOrientationModuleCross`), for `E₁_(B₁) × E₂_(B₂)`, followed by the identification
of dual orientation lines (`LinearEquiv.dualOrientationModuleIso`) along the splitting
`E_B ≃ E₁_(B₁) × E₂_(B₂)` of the obstruction space of the product atlas into its two parts
(`LinearEquiv.piFinsetSum`). It is equivariant along the two projections
(`TauCeti.ImplicitAtlas.partialVirtualCoefficientsCross_comm`): every element acts by the sign of
its determinant, and the determinant of `g ∈ Γ_B` on `E_B` is the product of the determinants of
its two parts (`TauCeti.ImplicitAtlas.det_externalPi_sumElimRep`). With it, the shuffle product
of the invariant chains with coefficients in the dual orientation lines
(`TauCeti.ImplicitAtlas.Core.partialVirtualShuffle`) is the chain map of Pardon's product of
partial virtual complexes, before the chains are placed in cochain degrees.

## Main definitions

* `TauCeti.ImplicitAtlas.Core.deformationPairProd`: the identification of the product of the
  deformation pairs of the factors with the deformation pair of the product atlas.
* `TauCeti.ImplicitAtlas.Core.deformationInvariantShuffle`: the shuffle product of the invariant
  chains of the deformation pairs.
* `TauCeti.ImplicitAtlas.partialVirtualCoefficientsCross`: the cross product of the dual
  orientation lines of the obstruction spaces.
* `TauCeti.ImplicitAtlas.Core.partialVirtualShuffle`: the shuffle product of the invariant chains
  with coefficients in the dual orientation lines.

## Main results

* `TauCeti.ImplicitAtlas.Core.deformationPairProd_smul`: the identification is equivariant.
* `TauCeti.ImplicitAtlas.Core.deformationInvariantShuffle_π`: the shuffle product of the invariant
  chains, read in the relative chain complexes.
* `TauCeti.ImplicitAtlas.partialVirtualCoefficientsCross_comm`: the cross product of the dual
  orientation lines is equivariant.
* `TauCeti.ImplicitAtlas.Core.partialVirtualShuffle_π`: the shuffle product with coefficients in
  the dual orientation lines, read in the relative chain complexes.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.5 (the partial
  complexes) and Definitions 6.3.1–6.3.2 (product implicit atlases and the product of their
  virtual cochain complexes, by the relative shuffle map).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Finset (toLeft_subset_toLeft toRight_subset_toRight)
open Module
open scoped TensorProduct

universe u v

namespace TauCeti.ImplicitAtlas

/-! ### The cross product of the dual orientation lines -/

section Coefficients

variable {A₁ A₂ : Type u}
  {Γ₁ : A₁ → Type u} [∀ a, Group (Γ₁ a)]
  {E₁ : A₁ → Type u} [∀ a, NormedAddCommGroup (E₁ a)] [∀ a, NormedSpace ℝ (E₁ a)]
  [∀ a, FiniteDimensional ℝ (E₁ a)] (ρ₁ : ∀ a, Representation ℝ (Γ₁ a) (E₁ a))
  {Γ₂ : A₂ → Type u} [∀ b, Group (Γ₂ b)]
  {E₂ : A₂ → Type u} [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)]
  [∀ b, FiniteDimensional ℝ (E₂ b)] (ρ₂ : ∀ b, Representation ℝ (Γ₂ b) (E₂ b))
  (k : Type u) [CommRing k] (B : Finset (A₁ ⊕ A₂))

/-- **The cross product of the dual orientation lines of a product atlas** (Pardon, Definitions
4.2.5 and 6.3.2): the coefficient map

`(k ⊗ o(E₁_(B₁)))^∨ ⊗ (k ⊗ o(E₂_(B₂)))^∨ ⟶ (k ⊗ o(E_B))^∨`

of the partial virtual complexes (`TauCeti.ImplicitAtlas.partialVirtualCoefficients`), for a
finite `B ⊆ A₁ ⊕ A₂` with left part `B₁` and right part `B₂`. It is the identification of dual
orientation lines induced by the cross product of local homology,
`(k ⊗ o(E₁_(B₁)))^∨ ⊗ (k ⊗ o(E₂_(B₂)))^∨ ⟶ (k ⊗ o(E₁_(B₁) × E₂_(B₂)))^∨`
(`TauCeti.dualOrientationModuleCross`), followed by the identification of dual orientation lines
(`LinearEquiv.dualOrientationModuleIso`) along the splitting `E_B ≃ E₁_(B₁) × E₂_(B₂)` of the
obstruction space of the product atlas into its two parts (`LinearEquiv.piFinsetSum`). It is
equivariant along the splitting `Γ_B ≃ Γ₁_(B₁) × Γ₂_(B₂)`
(`TauCeti.ImplicitAtlas.partialVirtualCoefficientsCross_comm`). -/
def partialVirtualCoefficientsCross :
    (partialVirtualCoefficients ρ₁ k B.toLeft).obj (SingleObj.star _) ⊗
        (partialVirtualCoefficients ρ₂ k B.toRight).obj (SingleObj.star _) ⟶
      (partialVirtualCoefficients (sumElimRep ρ₁ ρ₂) k B).obj (SingleObj.star _) :=
  dualOrientationModuleCross k ((a : B.toLeft) → E₁ a) ((b : B.toRight) → E₂ b) ≫
    ((LinearEquiv.piFinsetSum ℝ (Sum.elim E₁ E₂) B B.toLeft B.toRight).dualOrientationModuleIso
      k).inv

/-- The cross product of the dual orientation lines of a product atlas sends `φ ⊗ ψ` to the
functional whose value at `y ∈ k ⊗ o(E_B)` is the value of the cross product
`TauCeti.dualOrientationModuleCross` of `φ` and `ψ` at the image of `y` under the splitting
`E_B ≃ E₁_(B₁) × E₂_(B₂)`. -/
theorem partialVirtualCoefficientsCross_apply
    (φ : (partialVirtualCoefficients ρ₁ k B.toLeft).obj (SingleObj.star _))
    (ψ : (partialVirtualCoefficients ρ₂ k B.toRight).obj (SingleObj.star _))
    (y : k ⊗[ℤ] orientationModule ((α : B) → Sum.elim E₁ E₂ α)) :
    DFunLike.coe (F := Dual k (k ⊗[ℤ] orientationModule ((α : B) → Sum.elim E₁ E₂ α)))
        ((partialVirtualCoefficientsCross ρ₁ ρ₂ k B).hom (φ ⊗ₜ ψ)) y =
      (dualOrientationModuleCross k ((a : B.toLeft) → E₁ a) ((b : B.toRight) → E₂ b)).hom
        (φ ⊗ₜ ψ) ((LinearEquiv.piFinsetSum ℝ (Sum.elim E₁ E₂) B B.toLeft
          B.toRight).orientationModuleEquiv.baseChange ℤ k _ _ y) := by
  rw [partialVirtualCoefficientsCross]
  exact LinearEquiv.dualOrientationModuleIso_inv_apply k _ _ y

/-- **The cross product of the dual orientation lines of a product atlas is equivariant**: an
element `g` of `Γ_B` acts on the dual orientation line of `E_B` as its two parts
`g₁ ∈ Γ₁_(B₁)` and `g₂ ∈ Γ₂_(B₂)` (the components of `MulEquiv.piFinsetSum`) act on the tensor
product of the dual orientation lines of `E₁_(B₁)` and `E₂_(B₂)`. Each acts by the sign of its
determinant, and the determinant of `g` on `E_B` is the product of the determinants of `g₁` and
`g₂` (`TauCeti.ImplicitAtlas.det_externalPi_sumElimRep`). This is the equivariance hypothesis of
the shuffle product of invariant chains of a product atlas
(`TauCeti.ImplicitAtlas.Core.deformationInvariantShuffle`). -/
theorem partialVirtualCoefficientsCross_comm (g : (α : B) → Sum.elim Γ₁ Γ₂ α) :
    ((partialVirtualCoefficients ρ₁ k B.toLeft).map (X := SingleObj.star _)
          (Y := SingleObj.star _)
          ((MulEquiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight) g).1 ⊗ₘ
        (partialVirtualCoefficients ρ₂ k B.toRight).map (X := SingleObj.star _)
          (Y := SingleObj.star _)
          ((MulEquiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight) g).2) ≫
        partialVirtualCoefficientsCross ρ₁ ρ₂ k B =
      partialVirtualCoefficientsCross ρ₁ ρ₂ k B ≫
        (partialVirtualCoefficients (sumElimRep ρ₁ ρ₂) k B).map (X := SingleObj.star _)
          (Y := SingleObj.star _) g := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun φ ψ ↦ ?_)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  set p := (MulEquiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight) g
  have hp : p = (Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight) g :=
    congrFun (MulEquiv.coe_piFinsetSum _ _ _ _ _ _) g
  -- Each element acts on a dual orientation line by the sign of its determinant.
  have h₁ : ((partialVirtualCoefficients ρ₁ k B.toLeft).map
      (X := SingleObj.star _) (Y := SingleObj.star _) p.1).hom φ =
      (SignType.sign (LinearMap.det (Representation.externalPi (fun a : B.toLeft ↦ ρ₁ a) p.1)) :
        ℤ) • φ :=
    (LinearMap.congr_fun (Representation.dualOrientationLine_map k _ _) φ).trans
      (Representation.dual_baseChange_orientation_apply_eq_sign_det_smul _ _ φ)
  have h₂ : ((partialVirtualCoefficients ρ₂ k B.toRight).map
      (X := SingleObj.star _) (Y := SingleObj.star _) p.2).hom ψ =
      (SignType.sign (LinearMap.det (Representation.externalPi (fun b : B.toRight ↦ ρ₂ b) p.2)) :
        ℤ) • ψ :=
    (LinearMap.congr_fun (Representation.dualOrientationLine_map k _ _) ψ).trans
      (Representation.dual_baseChange_orientation_apply_eq_sign_det_smul _ _ ψ)
  have h : ∀ x, ((partialVirtualCoefficients (sumElimRep ρ₁ ρ₂) k B).map
      (X := SingleObj.star _) (Y := SingleObj.star _) g).hom x =
      (SignType.sign (LinearMap.det (Representation.externalPi (fun b : B.toLeft ↦ ρ₁ b) p.1)) *
        SignType.sign (LinearMap.det (Representation.externalPi (fun b : B.toRight ↦ ρ₂ b) p.2)) :
          ℤ) • x := fun x ↦ by
    rw [← SignType.coe_mul, ← sign_mul]
    exact (LinearMap.congr_fun (Representation.dualOrientationLine_map k _ _) x).trans <|
      (Representation.dual_baseChange_orientation_apply_eq_sign_det_smul _ _ x).trans
      (congrArg (fun d : ℝ ↦ ((SignType.sign d : ℤ)) • x)
        ((det_externalPi_sumElimRep B g).trans (by rw [hp])))
  rw [h₁, h₂, h, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_zsmul, map_zsmul,
    mul_smul]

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

/-- **The shuffle product of the chains of the partial virtual complexes of a product atlas**
(Pardon, Definition 6.3.2): the shuffle product of the invariant chains of the deformation pairs
(`TauCeti.ImplicitAtlas.Core.deformationInvariantShuffle`) with coefficients in the dual
orientation lines of the obstruction spaces (`TauCeti.ImplicitAtlas.partialVirtualCoefficients`),
paired by their cross product (`TauCeti.ImplicitAtlas.partialVirtualCoefficientsCross`),

`C(D¹, D¹ ∖ Z_(K₁); o(E₁_(B₁))^∨)^(Γ₁_(B₁)) ⊗ C(D², D² ∖ Z_(K₂); o(E₂_(B₂))^∨)^(Γ₂_(B₂)) ⟶
  C(D, D ∖ Z_(K₁ × K₂); o(E_B)^∨)^(Γ_B)`.

These are the invariant chains of which the partial virtual complexes of the factors and of the
product atlas consist, in their homological grading, before they are placed in cochain
degrees. -/
def partialVirtualShuffle :
    limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ₁ k B.toLeft)
        (𝒜₁.deformationPairFunctor I.toLeft (toLeft_subset_toLeft hJB) K₁)) ⊗
      limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ₂ k B.toRight)
        (𝒜₂.deformationPairFunctor I.toRight (toRight_subset_toRight hJB) K₂)) ⟶
      limit (TopPair.diagonalChainAction (partialVirtualCoefficients (sumElimRep ρ₁ ρ₂) k B)
        ((𝒜₁.prod 𝒜₂).deformationPairFunctor I hJB (K₁ ×ˢ K₂))) :=
  𝒜₁.deformationInvariantShuffle 𝒜₂ I hJB K₁ K₂ _ (partialVirtualCoefficientsCross_comm ρ₁ ρ₂ k B)

/-- **The shuffle product of the chains of the partial virtual complexes, read in the relative
chain complexes**: the inclusion of the `Γ_B`-invariant chains after
`TauCeti.ImplicitAtlas.Core.partialVirtualShuffle` is the tensor product of the inclusions of the
`Γ₁_(B₁)`- and `Γ₂_(B₂)`-invariant chains, followed by the shuffle map of the product of the
deformation pairs, the coefficient map of the cross product of the dual orientation lines
(`TauCeti.ImplicitAtlas.partialVirtualCoefficientsCross`) and the chain map of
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
        TopPair.shufflePairMap _ _ (partialVirtualCoefficientsCross ρ₁ ρ₂ k B)
          (𝒜₁.deformationPairProd 𝒜₂ I hJB K₁ K₂) :=
  𝒜₁.deformationInvariantShuffle_π 𝒜₂ I hJB K₁ K₂ _ _

end PartialVirtual

end Core

end TauCeti.ImplicitAtlas
