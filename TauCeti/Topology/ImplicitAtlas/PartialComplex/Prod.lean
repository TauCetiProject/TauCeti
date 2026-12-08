/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.EquivariantChains.Shuffle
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
parts is an isomorphism `Γ_B ≃ Γ₁_(B₁) × Γ₂_(B₂)` (`MulEquiv.piFinsetSum`), whose two components
are the projections `TauCeti.ImplicitAtlas.isotropyProdFst` and
`TauCeti.ImplicitAtlas.isotropyProdSnd`, and the map of pairs intertwines the action of `g ∈ Γ_B`
on `D` with the product of the actions of its two parts on `D¹` and `D²`
(`TauCeti.ImplicitAtlas.Core.deformationPairProd_smul`).

So for actions `L₁`, `L₂` and `L` of `Γ₁_(B₁)`, `Γ₂_(B₂)` and `Γ_B` on coefficient objects, and a
coefficient map `c : L₁ ⊗ L₂ ⟶ L` equivariant along the two projections, the shuffle map of the
product of the deformation pairs, followed by `c` and by this map of pairs, induces a chain map of
invariant chains (`TauCeti.ImplicitAtlas.Core.deformationInvariantShuffle`)

`C(D¹, D¹ ∖ Z_(K₁); L₁)^(Γ₁_(B₁)) ⊗ C(D², D² ∖ Z_(K₂); L₂)^(Γ₂_(B₂)) ⟶
  C(D, D ∖ Z_(K₁ × K₂); L)^(Γ_B)`,

an instance of the shuffle product of invariant chains `TopPair.invariantShufflePair`. With the
dual orientation lines of the obstruction spaces as coefficients and the cross product of dual
orientation lines as `c`, these are the chains of Pardon's product of partial virtual complexes,
before they are placed in cochain degrees.

## Main definitions

* `TauCeti.ImplicitAtlas.isotropyProdFst`, `TauCeti.ImplicitAtlas.isotropyProdSnd`: the
  projections `Γ_B → Γ₁_(B₁)` and `Γ_B → Γ₂_(B₂)`.
* `TauCeti.ImplicitAtlas.Core.deformationPairProd`: the identification of the product of the
  deformation pairs of the factors with the deformation pair of the product atlas.
* `TauCeti.ImplicitAtlas.Core.deformationInvariantShuffle`: the shuffle product of the invariant
  chains of the deformation pairs.

## Main results

* `TauCeti.ImplicitAtlas.Core.deformationPairProd_smul`: the identification is equivariant.
* `TauCeti.ImplicitAtlas.Core.deformationInvariantShuffle_π`: the shuffle product of the invariant
  chains, read in the relative chain complexes.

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

universe u v

namespace TauCeti.ImplicitAtlas

section Isotropy

variable {A₁ A₂ : Type*} (Γ₁ : A₁ → Type v) (Γ₂ : A₂ → Type v) [∀ a, Group (Γ₁ a)]
  [∀ b, Group (Γ₂ b)] (B : Finset (A₁ ⊕ A₂))

/-- The left part `Γ_B → Γ₁_(B₁)` of an element of the isotropy group of a finite set `B` of charts
of a product atlas, through the splitting `Γ_B ≃ Γ₁_(B₁) × Γ₂_(B₂)` (`Equiv.piFinsetSum`). -/
def isotropyProdFst :
    ((α : B) → Sum.elim Γ₁ Γ₂ α) →* ((a : B.toLeft) → Γ₁ a) where
  toFun g := ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight) g).1
  map_one' := (rfl)
  map_mul' _ _ := (rfl)

/-- The right part `Γ_B → Γ₂_(B₂)` of an element of the isotropy group of a finite set `B` of
charts of a product atlas, through the splitting `Γ_B ≃ Γ₁_(B₁) × Γ₂_(B₂)`
(`Equiv.piFinsetSum`). -/
def isotropyProdSnd :
    ((α : B) → Sum.elim Γ₁ Γ₂ α) →* ((b : B.toRight) → Γ₂ b) where
  toFun g := ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight) g).2
  map_one' := (rfl)
  map_mul' _ _ := (rfl)

variable {Γ₁ Γ₂ B}

@[simp]
theorem isotropyProdFst_apply (g : (α : B) → Sum.elim Γ₁ Γ₂ α) :
    isotropyProdFst Γ₁ Γ₂ B g = ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight) g).1 :=
  (rfl)

@[simp]
theorem isotropyProdSnd_apply (g : (α : B) → Sum.elim Γ₁ Γ₂ α) :
    isotropyProdSnd Γ₁ Γ₂ B g = ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight) g).2 :=
  (rfl)

/-- An element of `Γ_B` is glued from its left and right parts. -/
theorem piFinsetSum_symm_isotropyProdFst_isotropyProdSnd (g : (α : B) → Sum.elim Γ₁ Γ₂ α) :
    (Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight).symm
      (isotropyProdFst Γ₁ Γ₂ B g, isotropyProdSnd Γ₁ Γ₂ B g) = g := by
  rw [isotropyProdFst_apply, isotropyProdSnd_apply]
  exact (Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight).symm_apply_apply g

end Isotropy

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

/-- **The identification of the deformation pairs is equivariant**: an element `g ∈ Γ_B` acts on
the deformation space `D_(I,J,B)` of the product atlas as its left part `g₁ ∈ Γ₁_(B₁)` and its right
part `g₂ ∈ Γ₂_(B₂)` act on the product of the deformation spaces of the factors
(`TauCeti.ImplicitAtlas.Core.deformationSpaceProdHomeomorph_deformationAction`). -/
theorem deformationPairProd_smul (g : (α : B) → Sum.elim Γ₁ Γ₂ α)
    (x : 𝒜₁.deformationSpace I.toLeft (toLeft_subset_toLeft hJB))
    (y : 𝒜₂.deformationSpace I.toRight (toRight_subset_toRight hJB)) :
    TopPair.Hom.fst (𝒜₁.deformationPairProd 𝒜₂ I hJB K₁ K₂)
        (isotropyProdFst Γ₁ Γ₂ B g • x, isotropyProdSnd Γ₁ Γ₂ B g • y) =
      TopPair.Hom.fst (((𝒜₁.prod 𝒜₂).deformationPairFunctor I hJB (K₁ ×ˢ K₂)).map
          (X := SingleObj.star _) (Y := SingleObj.star _) g)
        (TopPair.Hom.fst (𝒜₁.deformationPairProd 𝒜₂ I hJB K₁ K₂) (x, y)) := by
  -- The elements `(g₁ • x, g₂ • y)` and `(x, y)` of `D¹ × D²` are points of the product of the
  -- underlying spaces of the pairs, so the maps are applied by `Eq.trans` rather than `rw`.
  refine (deformationPairProd_fst_apply 𝒜₁ 𝒜₂ I hJB K₁ K₂ _).trans (Eq.trans ?_
    ((congrArg _ (deformationPairProd_fst_apply 𝒜₁ 𝒜₂ I hJB K₁ K₂ (x, y))).trans
      ((𝒜₁.prod 𝒜₂).deformationPairFunctor_map_fst_apply I hJB (K₁ ×ˢ K₂) g _)).symm)
  -- Split both sides; the element `g` is glued from its two parts.
  refine (𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB).injective ?_
  rw [Homeomorph.apply_symm_apply, ← piFinsetSum_symm_isotropyProdFst_isotropyProdSnd g,
    deformationSpaceProdHomeomorph_deformationAction, Homeomorph.apply_symm_apply]
  rfl

section Shuffle

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{u} C]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  {L₁ : SingleObj ((a : B.toLeft) → Γ₁ a) ⥤ C} {L₂ : SingleObj ((b : B.toRight) → Γ₂ b) ⥤ C}
  (L : SingleObj ((α : B) → Sum.elim Γ₁ Γ₂ α) ⥤ C)
  {c : L₁.obj (SingleObj.star _) ⊗ L₂.obj (SingleObj.star _) ⟶ L.obj (SingleObj.star _)}
  (hc : ∀ g : (α : B) → Sum.elim Γ₁ Γ₂ α,
    (L₁.map (X := SingleObj.star _) (Y := SingleObj.star _) (isotropyProdFst Γ₁ Γ₂ B g) ⊗ₘ
      L₂.map (X := SingleObj.star _) (Y := SingleObj.star _) (isotropyProdSnd Γ₁ Γ₂ B g)) ≫ c =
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
`Γ_B → Γ₁_(B₁)` and `Γ_B → Γ₂_(B₂)`, the chain map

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
  -- The deformation pairs are actions on pairs of subsets (`TopPair.ofSubsetActionFunctor`), which
  -- is how the shuffle product of invariant chains takes its factors; their limits are restated in
  -- that form.
  haveI : HasLimit (TopPair.diagonalChainAction L₁ (TopPair.ofSubsetActionFunctor
      (TopCat.of (𝒜₁.deformationSpace I.toLeft (toLeft_subset_toLeft hJB))) _
      (𝒜₁.deformationSupport I.toLeft (toLeft_subset_toLeft hJB) K₁)ᶜ
      fun g p hp ↦ (deformationAction_mem_deformationSupport_iff g p).not.2 hp)) := ‹_›
  haveI : HasLimit (TopPair.diagonalChainAction L₂ (TopPair.ofSubsetActionFunctor
      (TopCat.of (𝒜₂.deformationSpace I.toRight (toRight_subset_toRight hJB))) _
      (𝒜₂.deformationSupport I.toRight (toRight_subset_toRight hJB) K₂)ᶜ
      fun g p hp ↦ (deformationAction_mem_deformationSupport_iff g p).not.2 hp)) := ‹_›
  TopPair.invariantShufflePair
    (fun g p hp ↦ (deformationAction_mem_deformationSupport_iff (K := K₁) g p).not.2 hp)
    (fun g p hp ↦ (deformationAction_mem_deformationSupport_iff (K := K₂) g p).not.2 hp) L
    ((𝒜₁.prod 𝒜₂).deformationPairFunctor I hJB (K₁ ×ˢ K₂)) hc
    (𝒜₁.deformationPairProd_smul 𝒜₂ I hJB K₁ K₂)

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
  -- The limits are restated as in `TauCeti.ImplicitAtlas.Core.deformationInvariantShuffle`.
  have : HasLimit (TopPair.diagonalChainAction L₁ (TopPair.ofSubsetActionFunctor
      (TopCat.of (𝒜₁.deformationSpace I.toLeft (toLeft_subset_toLeft hJB))) _
      (𝒜₁.deformationSupport I.toLeft (toLeft_subset_toLeft hJB) K₁)ᶜ
      fun g p hp ↦ (deformationAction_mem_deformationSupport_iff g p).not.2 hp)) := ‹_›
  have : HasLimit (TopPair.diagonalChainAction L₂ (TopPair.ofSubsetActionFunctor
      (TopCat.of (𝒜₂.deformationSpace I.toRight (toRight_subset_toRight hJB))) _
      (𝒜₂.deformationSupport I.toRight (toRight_subset_toRight hJB) K₂)ᶜ
      fun g p hp ↦ (deformationAction_mem_deformationSupport_iff g p).not.2 hp)) := ‹_›
  exact TopPair.invariantShufflePair_π _ _ _ _ hc _

end Shuffle

end Core

end TauCeti.ImplicitAtlas
