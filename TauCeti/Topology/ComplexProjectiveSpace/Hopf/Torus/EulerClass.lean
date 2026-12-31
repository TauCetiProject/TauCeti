/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character
public import TauCeti.Topology.VectorBundle.Associated.EulerClass
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.LinearAlgebra.Multilinear.Basic
import TauCeti.RepresentationTheory.Compact.Commutative
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.VectorBundle.Associated.EulerClass.Weight

/-!
# Equivariant Euler classes of torus representations on the finite models

Let `T = (S¹)^ι` be the torus of a finite type `ι`, and let `ETₙ = (S²ⁿ⁺¹)^ι → BTₙ = (CPⁿ)^ι` be
its `n`-th finite model (`TauCeti.ComplexProjectiveSpace.torusModelPrincipalBundle`), on which `T`
acts on the right by `x · t = t • x`. For a finite-dimensional complex representation `V` of `T`,
the associated bundle `ETₙ ×_T V → (CPⁿ)^ι` is the `n`-th Borel construction of `V` over a point,
and its Euler class `e(ETₙ ×_T V) ∈ H^{2 dim V}((CPⁿ)^ι; ℤ)` (`TauCeti.complexEulerClass`) is the
equivariant Euler class of `V` at the `n`-th stage. This file computes it for sums of weight lines.

Write `pᵢ : (CPⁿ)^ι → CPⁿ` for the projections, `c = c₁(S²ⁿ⁺¹ ×_{U(1)} ℂ) ∈ H²(CPⁿ; ℤ)` for the
first Chern class of the Hopf line (`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`), and
`uᵢ = pᵢ^* c`. The line `ℂ_a` of the character `t ↦ ∏ᵢ tᵢ ^ aᵢ` of weight `a ∈ ℤ^ι` has Euler class
`∑ᵢ aᵢ uᵢ` (`TauCeti.ComplexProjectiveSpace.complexEulerClass_torusModel_characterLine_prod_zpow`),
and adding it to a representation `V` multiplies the Euler class by that weight:

`e(ETₙ ×_T (ℂ_a × V)) = (∑ᵢ aᵢ uᵢ) ⌣ e(ETₙ ×_T V)`

(`TauCeti.ComplexProjectiveSpace.complexEulerClass_torusModel_characterLine_prod_zpow_prod`); for
two lines this is
`TauCeti.ComplexProjectiveSpace.complexEulerClass_torusModel_characterLine_prod_characterLine`.
In general, the diagonal representation `ℂ_{a⁰} × ⋯ × ℂ_{aʳ}` with weights `a⁰, …, aʳ ∈ ℤ^ι`, on
which `t` acts on the `j`-th coordinate by `∏ᵢ tᵢ ^ aʲᵢ`, has Euler class the product of its
weights

`e(ETₙ ×_T (ℂ_{a⁰} × ⋯ × ℂ_{aʳ})) = ∏ⱼ (∑ᵢ aʲᵢ uᵢ)`,

the iterated cup product `TopCat.degreeTwoCupMultilinear` of the weights
(`TauCeti.ComplexProjectiveSpace.complexEulerClass_torusModel_pi_characterLine`). It vanishes as
soon as one weight is zero
(`TauCeti.ComplexProjectiveSpace.complexEulerClass_torusModel_pi_characterLine_eq_zero`): a
coordinate on which the torus acts trivially carries a nowhere vanishing section.

Every finite-dimensional complex representation `V` of `T` on which `T` acts continuously splits
into weight lines: it has a basis `b₀, …, b_r` on which `t` acts by `t • bⱼ = (∏ᵢ tᵢ ^ aʲᵢ) bⱼ` for
integer weights `aʲ ∈ ℤ^ι` (`Representation.exists_basis_apply_eq_prod_zpow_smul_of_continuous`).
So the equivariant Euler class of every such `V` is the product of its weights,
`e(ETₙ ×_T V) = ∏ⱼ (∑ᵢ aʲᵢ uᵢ)`, computed from any weight basis
(`TauCeti.ComplexProjectiveSpace.complexEulerClass_torusModel_eq_degreeTwoCupMultilinear_of_basis`;
for some integer weights,
`TauCeti.ComplexProjectiveSpace.exists_complexEulerClass_torusModel_eq_degreeTwoCupMultilinear`).
For the isotropy representation at an isolated fixed point of a torus action these products of
weights are the normal Euler classes that localization inverts.

Over a single `CPⁿ` every first Chern class is a multiple of `c`. So for a principal `G`-bundle
`P → CPⁿ`, for any topological group `G`, and a representation `V` with a basis of weight vectors
whose characters have lines of classes `a₀ c, …, a_r c`, the product of the weights is a multiple of
a power of `c`: `e(P ×_G V) = (∏ⱼ aⱼ) cʳ⁺¹`
(`TauCeti.ComplexProjectiveSpace.uliftIntegralCohomologyEquiv_complexEulerClass_associatedBundle`).

Under the convention `x · t = t • x` the line of the coordinate character `t ↦ tᵢ` is the pulled
back tautological line `pᵢ^* O(-1)`, so `uᵢ = -pᵢ^* h` for the positive hyperplane class
`h = c₁(O(1))`: a weight line of character `t ↦ ∏ᵢ tᵢ ^ aᵢ` has Euler class
`∑ᵢ aᵢ uᵢ = -∑ᵢ aᵢ pᵢ^* h`, so that the weight-two line of the circle has Euler class `2 u = -2 h`,
not `2 h`.

The finite models are compatible: the inclusion `ETₙ → ETₙ₊₁` is equivariant over the coordinatewise
inclusion `(CPⁿ)^ι → (CPⁿ⁺¹)^ι`, so for every representation the Euler class on the `n`-th model is
the pullback of the Euler class on the next one
(`TauCeti.ComplexProjectiveSpace.complexEulerClass_torusModel_eq_map_inclusion`).

## Main results

* `TauCeti.ComplexProjectiveSpace.complexEulerClass_torusModel_characterLine_prod_zpow`: the weight
  line of weight `a` has Euler class `∑ᵢ aᵢ uᵢ`.
* `TauCeti.ComplexProjectiveSpace.complexEulerClass_torusModel_characterLine_prod_zpow_prod`:
  adding the weight line of weight `a` multiplies the Euler class by `∑ᵢ aᵢ uᵢ`.
* `TauCeti.ComplexProjectiveSpace.complexEulerClass_torusModel_characterLine_prod_characterLine`:
  the sum of the weight lines of weights `a` and `b` has Euler class
  `(∑ᵢ aᵢ uᵢ) ⌣ (∑ᵢ bᵢ uᵢ)`.
* `TauCeti.ComplexProjectiveSpace.complexEulerClass_torusModel_pi_characterLine`: the diagonal
  representation with weights `a⁰, …, aʳ` has Euler class `∏ⱼ (∑ᵢ aʲᵢ uᵢ)`.
* `TauCeti.ComplexProjectiveSpace.complexEulerClass_torusModel_pi_characterLine_eq_zero`: it
  vanishes when one of the weights is zero.
* `TauCeti.ComplexProjectiveSpace.complexEulerClass_torusModel_eq_degreeTwoCupMultilinear_of_basis`:
  a representation with a weight basis of weights `a⁰, …, aʳ` has Euler class `∏ⱼ (∑ᵢ aʲᵢ uᵢ)`.
* `TauCeti.ComplexProjectiveSpace.exists_complexEulerClass_torusModel_eq_degreeTwoCupMultilinear`:
  every finite-dimensional complex representation of the torus has Euler class `∏ⱼ (∑ᵢ aʲᵢ uᵢ)`
  for some integer weights `a⁰, …, aʳ`.
* `TauCeti.ComplexProjectiveSpace.uliftIntegralCohomologyEquiv_complexEulerClass_associatedBundle`:
  the Euler class of a bundle over `CPⁿ` associated with a representation is the product of its
  weights times a power of `c`.
* `TauCeti.ComplexProjectiveSpace.complexEulerClass_torusModel_eq_map_inclusion`: the Euler
  classes of a representation on the finite models are compatible with their inclusions.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2 (equivariant Euler classes as products of weights).
* F. C. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical Notes
  31, Princeton University Press, 1984, Part I, §5 (equivariant Euler classes of normal bundles).
-/

public section

noncomputable section

open Bundle CategoryTheory Metric Module

namespace TauCeti.ComplexProjectiveSpace

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {ι : Type} {n : ℕ} [Finite ι]

/-- **The Euler class of a weight line.** On the finite torus model `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`, the line
of the character `t ↦ ∏ᵢ tᵢ ^ aᵢ` of weight `a ∈ ℤ^ι` has Euler class `∑ᵢ aᵢ pᵢ^* c`. -/
theorem complexEulerClass_torusModel_characterLine_prod_zpow [Fintype ι] (a : ι → ℤ)
    (h : finrank ℂ (CharacterLine (∏ i, torusCoordinate i ^ a i)) = 0 + 1) :
    complexEulerClass (CharacterLine (∏ i, torusCoordinate i ^ a i))
        (AssociatedBundle (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n))
          (CharacterLine (∏ i, torusCoordinate i ^ a i))) h =
      ∑ i, a i • TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
        (hopfLineFirstChernClass n) := by
  rw [PrincipalBundle.complexEulerClass_associatedBundle_characterLine,
    characterFirstChernClass_torusModel_prod_zpow]

section Representation

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [DistribMulAction (ι → sphere (0 : ℂ) 1) V]
  [SMulCommClass (ι → sphere (0 : ℂ) 1) ℂ V] [ContinuousSMul (ι → sphere (0 : ℂ) 1) V]
  {r' r : ℕ}

/-- **Adding a weight line multiplies the equivariant Euler class by its weight.** On the finite
torus model `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`, for a complex representation `V` of the torus of complex
dimension `r' + 1` and the line `ℂ_a` of the character `t ↦ ∏ᵢ tᵢ ^ aᵢ` of weight `a ∈ ℤ^ι`,
`e(ETₙ ×_T (ℂ_a × V)) = (∑ᵢ aᵢ pᵢ^* c) ⌣ e(ETₙ ×_T V)`. -/
theorem complexEulerClass_torusModel_characterLine_prod_zpow_prod [Fintype ι] (a : ι → ℤ)
    (hV' : finrank ℂ V = r' + 1)
    (hV : finrank ℂ (CharacterLine (∏ i, torusCoordinate i ^ a i) × V) = r + 1) :
    complexEulerClass (CharacterLine (∏ i, torusCoordinate i ^ a i) × V)
        (AssociatedBundle (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n))
          (CharacterLine (∏ i, torusCoordinate i ^ a i) × V)) hV =
      (TopCat.of ((i : ι) → ComplexProjectiveSpace n)).singularCup ℤ
        (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom 2 (2 * r' + 2)
        (2 * r + 2) (by rw [finrank_prod, CharacterLine.finrank_eq_one, hV'] at hV; omega)
        (∑ i, a i • TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
          (hopfLineFirstChernClass n))
        (complexEulerClass V
          (AssociatedBundle (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) V) hV') := by
  rw [PrincipalBundle.complexEulerClass_associatedBundle_characterLine_prod _ _ hV' hV,
    characterFirstChernClass_torusModel_prod_zpow]

/-- **The finite models are compatible.** For a complex representation `V` of the torus, the Euler
class of `ETₙ ×_T V → (CPⁿ)^ι` is the pullback, along the coordinatewise inclusion
`(CPⁿ)^ι → (CPⁿ⁺¹)^ι`, of the Euler class of `ETₙ₊₁ ×_T V → (CPⁿ⁺¹)^ι`. -/
theorem complexEulerClass_torusModel_eq_map_inclusion (hV : finrank ℂ V = r + 1) :
    complexEulerClass V
        (AssociatedBundle (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) V) hV =
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.piMap fun _ : ι ↦ inclusion n))
        (2 * r + 2)
        (complexEulerClass V
          (AssociatedBundle (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι (n + 1))) V) hV) :=
  complexEulerClass_associatedBundle_eq_singularCohomologyMap _ _ _ torusModelInclusionFiber
    torusModelInclusionFiber_op_smul continuous_torusModelInclusionFiber hV

/-- **The equivariant Euler class of a representation is the product of the weights of a weight
basis.** On the finite torus model `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`, let `V` be a complex representation of
the torus with a basis `b₀, …, b_r` on which `t` acts by `t • bⱼ = (∏ᵢ tᵢ ^ aʲᵢ) bⱼ`. Then
`e(ETₙ ×_T V) = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)`, the iterated cup product of its weights. -/
theorem complexEulerClass_torusModel_eq_degreeTwoCupMultilinear_of_basis [Fintype ι]
    (b : Basis (Fin (r + 1)) ℂ V) (a : Fin (r + 1) → ι → ℤ)
    (hb : ∀ (t : ι → sphere (0 : ℂ) 1) j, t • b j = (∏ i, (t i : ℂ) ^ a j i) • b j)
    (hV : finrank ℂ V = r + 1) :
    complexEulerClass V
        (AssociatedBundle (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) V) hV =
      (TopCat.of ((i : ι) → ComplexProjectiveSpace n)).degreeTwoCupMultilinear r fun j ↦
        ∑ i, a j i • TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
          (hopfLineFirstChernClass n) := by
  -- The basis vector `bⱼ` has the weight of the character `∏ᵢ χᵢ ^ aʲᵢ`.
  have hb' (t : ι → sphere (0 : ℂ) 1) (j : Fin (r + 1)) :
      t • b j = ((∏ i, torusCoordinate i ^ a j i) t : ℂ) • b j := by
    refine (hb t j).trans (congrArg (· • b j) ?_)
    simp only [_root_.prod_apply, Circle.coe_prod, ContinuousMonoidHom.zpow_apply,
      torusCoordinate_apply]
    -- `torusCoordinate i t` is `t i` read in `Circle`, the unit sphere of `ℂ` by definition, so
    -- its powers are those of `t i`.
    exact Finset.prod_congr rfl fun i _ ↦ (Circle.coe_zpow _ _).symm
  rw [PrincipalBundle.complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear_of_basis _ b
    _ hb' hV]
  simp only [characterFirstChernClass_torusModel_prod_zpow]

/-- **The equivariant Euler class of a torus representation is a product of weights.** On the
finite torus model `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`, every complex representation `V` of the torus of complex
dimension `r + 1` on which the torus acts continuously has Euler class `∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` for
some integer weights `a⁰, …, aʳ ∈ ℤ^ι`. The proof takes for `a` the weights of a weight basis of
`V`. -/
theorem exists_complexEulerClass_torusModel_eq_degreeTwoCupMultilinear [Fintype ι]
    (hV : finrank ℂ V = r + 1) :
    ∃ a : Fin (r + 1) → ι → ℤ,
      complexEulerClass V
          (AssociatedBundle (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) V) hV =
        (TopCat.of ((i : ι) → ComplexProjectiveSpace n)).degreeTwoCupMultilinear r fun j ↦
          ∑ i, a j i • TopCat.singularCohomologyMap
            (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
            (hopfLineFirstChernClass n) := by
  -- `Circle` is the unit sphere of `ℂ` by definition, so the torus `ι → sphere (0 : ℂ) 1` is
  -- `ι → Circle`.
  obtain ⟨b, a, hb⟩ := Representation.exists_basis_apply_eq_prod_zpow_smul_of_continuous
    (Representation.ofDistribMulAction ℂ (ι → sphere (0 : ℂ) 1) V)
    fun f v ↦ (LinearMap.continuous_of_finiteDimensional f).comp
      (show Continuous fun t : ι → sphere (0 : ℂ) 1 ↦ t • v from
        continuous_id.smul continuous_const)
  exact ⟨fun j ↦ a (finCongr hV.symm j),
    complexEulerClass_torusModel_eq_degreeTwoCupMultilinear_of_basis (b.reindex (finCongr hV)) _
      (fun t j ↦ by rw [Basis.reindex_apply]; exact hb t _) hV⟩

end Representation

/-- **The equivariant Euler class of a sum of two weight lines.** On the finite torus model
`(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`, the sum `ℂ_a × ℂ_b` of the lines of the characters of weights `a` and `b`
has Euler class `(∑ᵢ aᵢ pᵢ^* c) ⌣ (∑ᵢ bᵢ pᵢ^* c)`, the product of the two weights. -/
theorem complexEulerClass_torusModel_characterLine_prod_characterLine [Fintype ι] (a b : ι → ℤ)
    (h : finrank ℂ (CharacterLine (∏ i, torusCoordinate i ^ a i) ×
      CharacterLine (∏ i, torusCoordinate i ^ b i)) = 1 + 1) :
    complexEulerClass (CharacterLine (∏ i, torusCoordinate i ^ a i) ×
        CharacterLine (∏ i, torusCoordinate i ^ b i))
        (AssociatedBundle (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n))
          (CharacterLine (∏ i, torusCoordinate i ^ a i) ×
            CharacterLine (∏ i, torusCoordinate i ^ b i))) h =
      (TopCat.of ((i : ι) → ComplexProjectiveSpace n)).singularCup ℤ
        (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl
        (∑ i, a i • TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
          (hopfLineFirstChernClass n))
        (∑ i, b i • TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
          (hopfLineFirstChernClass n)) := by
  exact (complexEulerClass_torusModel_characterLine_prod_zpow_prod a (r' := 0)
    (CharacterLine.finrank_eq_one _) h).trans
    (congrArg _ (complexEulerClass_torusModel_characterLine_prod_zpow b _))

/-- **The equivariant Euler class of a diagonal representation is the product of its weights.** On
the finite torus model `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`, the representation `ℂ_{a⁰} × ⋯ × ℂ_{aʳ}` of the
torus, on which `t` acts on the `j`-th coordinate by `∏ᵢ tᵢ ^ aʲᵢ`, has Euler class
`∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)`, the iterated cup product of its weights. -/
theorem complexEulerClass_torusModel_pi_characterLine [Fintype ι] {r : ℕ}
    (a : Fin (r + 1) → ι → ℤ)
    (h : finrank ℂ ((j : Fin (r + 1)) → CharacterLine (∏ i, torusCoordinate i ^ a j i)) = r + 1) :
    complexEulerClass ((j : Fin (r + 1)) → CharacterLine (∏ i, torusCoordinate i ^ a j i))
        (AssociatedBundle (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n))
          ((j : Fin (r + 1)) → CharacterLine (∏ i, torusCoordinate i ^ a j i))) h =
      (TopCat.of ((i : ι) → ComplexProjectiveSpace n)).degreeTwoCupMultilinear r fun j ↦
        ∑ i, a j i • TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
          (hopfLineFirstChernClass n) := by
  rw [PrincipalBundle.complexEulerClass_associatedBundle_pi_characterLine]
  simp only [characterFirstChernClass_torusModel_prod_zpow]

/-- **A zero weight kills the equivariant Euler class.** On the finite torus model, if one of the
weights `aʲ` of the diagonal representation `ℂ_{a⁰} × ⋯ × ℂ_{aʳ}` is zero, so that the torus acts
trivially on that coordinate, its Euler class vanishes. -/
theorem complexEulerClass_torusModel_pi_characterLine_eq_zero [Fintype ι] {r : ℕ}
    (a : Fin (r + 1) → ι → ℤ) {j : Fin (r + 1)} (hj : a j = 0)
    (h : finrank ℂ ((j : Fin (r + 1)) → CharacterLine (∏ i, torusCoordinate i ^ a j i)) = r + 1) :
    complexEulerClass ((j : Fin (r + 1)) → CharacterLine (∏ i, torusCoordinate i ^ a j i))
        (AssociatedBundle (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n))
          ((j : Fin (r + 1)) → CharacterLine (∏ i, torusCoordinate i ^ a j i))) h = 0 :=
  PrincipalBundle.complexEulerClass_associatedBundle_pi_characterLine_eq_zero _ _ (j := j)
    (by simp [hj]) h

section Weights

variable {N r : ℕ} {G : Type} [Group G] [TopologicalSpace G]
  {P : ComplexProjectiveSpace N → Type} [TopologicalSpace (TotalSpace G P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]

/-- **The Euler class of an associated bundle over `CPᴺ` in terms of weights.** Let `P` be a
principal `G`-bundle over `CPᴺ` and `V` a complex representation of `G` with a basis `b₀, …, b_r`
on which `G` acts through characters `χ₀, …, χ_r`. If the line of `χⱼ` has first Chern class `aⱼ c`,
for `c` the first Chern class of the Hopf line, then `e(P ×_G V) = (∏ⱼ aⱼ) cʳ⁺¹`, read in unit
coefficients. For the Hopf bundle and `χⱼ(z) = z ^ aⱼ` this is the equivariant Euler class of the
representation of the circle with weights `a₀, …, a_r`. -/
theorem uliftIntegralCohomologyEquiv_complexEulerClass_associatedBundle
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] (b : Basis (Fin (r + 1)) ℂ V)
    (χ : Fin (r + 1) → G →ₜ* Circle)
    (hb : ∀ (g : G) j, g • b j = (χ j g : ℂ) • b j) (a : Fin (r + 1) → ℤ)
    (ha : ∀ j, PrincipalBundle.characterFirstChernClass P (χ j) = a j • hopfLineFirstChernClass N)
    (hV : finrank ℂ V = r + 1) :
    (TopCat.of (ComplexProjectiveSpace N)).uliftIntegralCohomologyEquiv (2 * r + 2)
        (complexEulerClass V (AssociatedBundle G P V) hV) =
      (∏ j, a j) • TopCat.singularCohomologyPow (k := ℤ)
        ((TopCat.of (ComplexProjectiveSpace N)).uliftIntegralCohomologyEquiv 2
          (hopfLineFirstChernClass N)) (r + 1) (by omega : (r + 1) * 2 = 2 * r + 2) := by
  rw [PrincipalBundle.complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear_of_basis
    P b χ hb hV, funext ha, MultilinearMap.map_zsmul_univ, map_zsmul,
    TopCat.uliftIntegralCohomologyEquiv_degreeTwoCupMultilinear_const]

end Weights

end TauCeti.ComplexProjectiveSpace
