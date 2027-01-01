/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.EulerClass
import TauCeti.LinearAlgebra.Basis.Diagonal
import TauCeti.RepresentationTheory.Compact.Commutative

/-!
# Euler classes of associated bundles through weight bases

Let `P → B` be a principal `G`-bundle and let `G` act continuously and complex linearly on a
complex space `V` of dimension `r + 1`. A *weight basis* of `V` is a basis `b₀, …, b_r` together
with continuous characters `χ₀, …, χ_r : G → U(1)` such that `g • bⱼ = χⱼ(g) bⱼ`. Its coordinates
identify `V` equivariantly with the diagonal representation `ℂ_{χ₀} × ⋯ × ℂ_{χ_r}`, so the
product formula `TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_pi_line`
transports to `V`:

`e(P ×_G V) = c₁(P ×_{χ₀} ℂ) ⌣ ⋯ ⌣ c₁(P ×_{χ_r} ℂ)`

(`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear_of_basis`).

When `G` is a compact commutative group, every such representation has a weight basis
(`Representation.exists_basis_apply_eq_smul_of_continuous`), so the Euler class of `P ×_G V` is
always a cup product of first Chern classes of continuous characters of `G`
(`TauCeti.PrincipalBundle.exists_complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear`).
For a torus and the finite stages of its universal bundle, this is the computation of the
equivariant Euler class of a representation as the product of its weights; see
`TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.EulerClass`.

## Main results

* `TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear_of_basis`:
  the Euler class of `P ×_G V` is the product of the first Chern classes of the characters of a
  weight basis of `V`.
* `TauCeti.PrincipalBundle.exists_complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear`:
  for a compact commutative group, the Euler class of `P ×_G V` is a product of first Chern classes
  of some continuous characters of `G`.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2 (equivariant Euler classes as products of weights).
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter II (representations of tori).
-/

public section

noncomputable section

open Bundle CategoryTheory Module

namespace TauCeti.PrincipalBundle

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {B : Type} [TopologicalSpace B] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {r : ℕ}

section Basis

variable {G : Type*} [Group G] [TopologicalSpace G]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]

/-- **The Euler class of a representation with a weight basis.** Let `b₀, …, b_r` be a basis of a
complex representation `V` of `G` and `χ₀, …, χ_r : G → U(1)` continuous characters with
`g • bⱼ = χⱼ(g) bⱼ`. Then the bundle `P ×_G V` has Euler class
`e(P ×_G V) = c₁(P ×_{χ₀} ℂ) ⌣ ⋯ ⌣ c₁(P ×_{χ_r} ℂ)`. -/
theorem complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear_of_basis
    (b : Basis (Fin (r + 1)) ℂ V) (χ : Fin (r + 1) → G →ₜ* Circle)
    (hb : ∀ (g : G) j, g • b j = (χ j g : ℂ) • b j) (hV : finrank ℂ V = r + 1) :
    complexEulerClass V (AssociatedBundle G P V) hV =
      (TopCat.of B).degreeTwoCupMultilinear r fun j ↦ characterFirstChernClass P (χ j) := by
  -- In the basis `b`, the `j`-th coordinate of `g • v` is `χⱼ(g)` times that of `v`, so the
  -- coordinates of `b` identify `V` equivariantly with `ℂ^(r + 1)`, on whose `j`-th factor `G`
  -- acts through `χⱼ`.
  let act (j : Fin (r + 1)) : DistribMulAction G ℂ := (χ j).distribMulActionComplex
  let _ : DistribMulAction G (Fin (r + 1) → ℂ) := @Pi.distribMulAction _ (fun _ ↦ ℂ) G _ _ act
  have : SMulCommClass G ℂ (Fin (r + 1) → ℂ) :=
    @Pi.smulCommClass _ _ _ (fun _ ↦ ℂ) (fun j ↦ (act j).toSMul) _
      fun j ↦ (χ j).smulCommClass_distribMulActionComplex
  have : ContinuousSMul G (Fin (r + 1) → ℂ) :=
    @instContinuousSMulForall _ _ _ (fun _ ↦ ℂ) _ (fun j ↦ (act j).toSMul)
      fun j ↦ (χ j).continuousSMul_distribMulActionComplex
  let L : V ≃L[ℂ] (Fin (r + 1) → ℂ) := b.equivFun.toContinuousLinearEquiv
  -- `L` reads coordinates by `b.repr`, and the action on the product is `act j` on the `j`-th
  -- factor.
  have hL (g : G) (v : V) : L (g • v) = g • L v := by
    funext j
    refine (b.repr_apply_eq_mul_of_apply_eq_smul b
      (g := DistribSMul.toLinearMap ℂ V g) (w := fun j ↦ (χ j g : ℂ)) (hb g) v j).trans ?_
    exact ((χ j).distribMulActionComplex_smul g (L v j)).symm
  have hpi : finrank ℂ (Fin (r + 1) → ℂ) = r + 1 := by simp
  exact (complexEulerClass_associatedBundle_congr P L hL hV hpi).trans
    (complexEulerClass_associatedBundle_pi_line P (L := fun _ ↦ ℂ) (act := act) χ
      (fun _ ↦ finrank_self ℂ) (fun j ↦ (χ j).distribMulActionComplex_smul_eq_circle_smul) hpi)

end Basis

section Compact

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]

/-- **The Euler class of a representation of a compact commutative group is a product of weights.**
For a compact commutative group `G` acting continuously and complex linearly on `V` of complex
dimension `r + 1`, there are continuous characters `χ₀, …, χ_r : G → U(1)` such that
`e(P ×_G V) = c₁(P ×_{χ₀} ℂ) ⌣ ⋯ ⌣ c₁(P ×_{χ_r} ℂ)`. The proof takes for `χ` the characters of a
weight basis of `V`. -/
theorem exists_complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear
    (hV : finrank ℂ V = r + 1) :
    ∃ χ : Fin (r + 1) → G →ₜ* Circle,
      complexEulerClass V (AssociatedBundle G P V) hV =
        (TopCat.of B).degreeTwoCupMultilinear r fun j ↦ characterFirstChernClass P (χ j) := by
  obtain ⟨b, χ, hχ⟩ :=
    (Representation.ofDistribMulAction ℂ G V).exists_basis_apply_eq_smul_of_continuous
      fun f v ↦ (LinearMap.continuous_of_finiteDimensional f).comp
        (continuous_id.smul continuous_const)
  refine ⟨fun j ↦ χ (finCongr hV.symm j),
    complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear_of_basis P
      (b.reindex (finCongr hV)) _ (fun g j ↦ ?_) hV⟩
  -- A character of the Pontryagin dual is a continuous monoid homomorphism `G →ₜ* S¹`.
  rw [Basis.reindex_apply]
  exact hχ g _

end Compact

end TauCeti.PrincipalBundle
