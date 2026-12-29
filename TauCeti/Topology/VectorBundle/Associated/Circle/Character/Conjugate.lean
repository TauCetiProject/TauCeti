/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character

/-!
# Point classes of lines of characters under charge conjugation

Let `P → B` and `P' → B'` be principal bundles with groups `G` and `G'`, and let `χ : G → U(1)`
and `χ' : G' → U(1)` be continuous characters. Suppose that a continuous map `φ : P → P'` covering
`g : B → B'` satisfies

`φ (p • u) = φ p • θ u`, where `χ' (θ u) = (χ u)⁻¹`.

Then `g` pulls the point class `μ' = c₁(P' ×_χ' ℂ)` back to `-μ`, where `μ = c₁(P ×_χ ℂ)`
(`TauCeti.PrincipalBundle.characterFirstChernClass`). This is
`TauCeti.PrincipalBundle.singularCohomologyMap_characterFirstChernClass_eq_neg`. This file reads it
in the integral cohomology ring: `g^* (μ'ᵏ) = (-1)ᵏ μᵏ`, and if homology classes `z` of `B` and
`z'` of `B'` satisfy `g_* z = ε z'`, then

`ε ⟨μ'ᵏ, z'⟩ = (-1)ᵏ ⟨μᵏ, z⟩`.

For `z` and `z'` the images of the fundamental classes of two moduli spaces of dimension `2 k`,
which need not be connected, and `ε = ±1` the effect of the map between them on orientations, this
compares the two point pairings. In particular one vanishes exactly when the other does.

The example to keep in mind is charge conjugation in Seiberg–Witten theory, with `G` and `G'` the
group of gauge transformations, `χ` and `χ'` both evaluation at a point, and `θ u = u⁻¹`. There `μ`
is the class of the universal line on a slice; the universal line itself is treated in
`TauCeti.Topology.VectorBundle.Associated.Circle.UniversalLine.Conjugate`.

## Main results

* `TauCeti.PrincipalBundle.`
  `singularCohomologyMap_singularCohomologyPow_characterFirstChernClass_eq_neg_one_pow_smul`:
  `g^* (μ'ᵏ) = (-1)ᵏ μᵏ`.
* `TauCeti.PrincipalBundle.smul_singularKronecker_singularCohomologyPow_characterFirstChernClass`:
  `ε ⟨μ'ᵏ, z'⟩ = (-1)ᵏ ⟨μᵏ, z⟩` when `g_* z = ε z'`.
* `TauCeti.PrincipalBundle.`
  `singularKronecker_singularCohomologyPow_characterFirstChernClass_ne_zero_iff`: for `ε ≠ 0`,
  `⟨μ'ᵏ, z'⟩ ≠ 0` if and only if `⟨μᵏ, z⟩ ≠ 0`.

## References

* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6 (the
  universal line, and the involution of the Seiberg–Witten invariants).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory MulOpposite AlgebraicTopology

namespace TauCeti.PrincipalBundle

variable {G G' B B' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  [TopologicalSpace B] [TopologicalSpace B']
  {P : B → Type} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {P' : B' → Type} [TopologicalSpace (TotalSpace G' P')] [∀ b, TopologicalSpace (P' b)]
  [FiberBundle G' P'] [∀ b, MulAction G'ᵐᵒᵖ (P' b)] [PrincipalBundle G' P']
  {g : C(B, B')} {φ : ∀ b, P b → P' (g b)} {θ : G → G'}
  {χ : G →ₜ* Circle} {χ' : G' →ₜ* Circle}

/- Cup powers are stated over an arbitrary commutative ring, so for `ℤ` they carry the `ℤ`-linear
structure `ModuleCat.instLinear` of a category of modules, the structure of the codomain of
`TopCat.uliftIntegralCohomologyEquiv`. -/
attribute [local instance 1100] ModuleCat.instLinear

/-- The point classes of
`TauCeti.PrincipalBundle.singularCohomologyMap_characterFirstChernClass_eq_neg`, read in the
integral cohomology ring, pull back to their negatives. -/
private theorem singularCohomologyMap_uliftIntegralCohomologyEquiv_characterFirstChernClass_eq_neg
    (hφ : ∀ b (p : P b) (u : G), φ b (op u • p) = op (θ u) • φ b p)
    (hθ : ∀ u, χ' (θ u) = (χ u)⁻¹)
    (hφc : Continuous fun y : TotalSpace G P ↦ TotalSpace.mk' G' (g y.proj) (φ y.proj y.snd)) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) 2
        ((TopCat.of B').uliftIntegralCohomologyEquiv 2 (characterFirstChernClass P' χ')) =
      -(TopCat.of B).uliftIntegralCohomologyEquiv 2 (characterFirstChernClass P χ) := by
  rw [← TopCat.uliftIntegralCohomologyEquiv_naturality,
    singularCohomologyMap_characterFirstChernClass_eq_neg P P' hφ hθ hφc, map_neg]

/-- **Powers of the point class under charge conjugation.** In the situation of
`TauCeti.PrincipalBundle.singularCohomologyMap_characterFirstChernClass_eq_neg`, the classes
`μ = c₁(P ×_χ ℂ)` and `μ' = c₁(P' ×_χ' ℂ)`, read in the integral cohomology ring, satisfy
`g^* (μ'ᵏ) = (-1)ᵏ μᵏ`. -/
theorem singularCohomologyMap_singularCohomologyPow_characterFirstChernClass_eq_neg_one_pow_smul
    (hφ : ∀ b (p : P b) (u : G), φ b (op u • p) = op (θ u) • φ b p)
    (hθ : ∀ u, χ' (θ u) = (χ u)⁻¹)
    (hφc : Continuous fun y : TotalSpace G P ↦ TotalSpace.mk' G' (g y.proj) (φ y.proj y.snd))
    (k : ℕ) {n : ℕ} (hn : k * 2 = n) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) n
        (TopCat.singularCohomologyPow ((TopCat.of B').uliftIntegralCohomologyEquiv 2
          (characterFirstChernClass P' χ')) k hn) =
      (-1 : ℤ) ^ k • TopCat.singularCohomologyPow ((TopCat.of B).uliftIntegralCohomologyEquiv 2
        (characterFirstChernClass P χ)) k hn :=
  TopCat.singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul
    (singularCohomologyMap_uliftIntegralCohomologyEquiv_characterFirstChernClass_eq_neg hφ hθ hφc)
    k hn

variable {k n : ℕ} {ε : ℤ}
  {z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of B)}
  {z' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
    (TopCat.of B')}

/-- **Point pairings under charge conjugation.** In the situation of
`TauCeti.PrincipalBundle.singularCohomologyMap_characterFirstChernClass_eq_neg`, let `z` and `z'`
be integral homology classes of `B` and `B'` of degree `n = 2 k` with `g_* z = ε z'`. Then
`ε ⟨μ'ᵏ, z'⟩ = (-1)ᵏ ⟨μᵏ, z⟩`. For `z` and `z'` the images of the fundamental classes of two moduli
spaces exchanged by charge conjugation, `ε = ±1` is its effect on their orientations. -/
theorem smul_singularKronecker_singularCohomologyPow_characterFirstChernClass
    (hφ : ∀ b (p : P b) (u : G), φ b (op u • p) = op (θ u) • φ b p)
    (hθ : ∀ u, χ' (θ u) = (χ u)⁻¹)
    (hφc : Continuous fun y : TotalSpace G P ↦ TotalSpace.mk' G' (g y.proj) (φ y.proj y.snd))
    (hn : k * 2 = n)
    (hz : (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
      (TopCat.ofHom g)).hom z = ε • z') :
    ε • ((TopCat.of B').singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of B').uliftIntegralCohomologyEquiv 2
          (characterFirstChernClass P' χ')) k hn)).hom z' =
      (-1 : ℤ) ^ k • ((TopCat.of B).singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of B).uliftIntegralCohomologyEquiv 2
          (characterFirstChernClass P χ)) k hn)).hom z :=
  TopCat.smul_singularKronecker_singularCohomologyPow_eq_neg_one_pow_smul
    (singularCohomologyMap_uliftIntegralCohomologyEquiv_characterFirstChernClass_eq_neg hφ hθ hφc)
    k hn hz

/-- **Nonvanishing of point pairings under charge conjugation.** In the situation of
`TauCeti.PrincipalBundle.smul_singularKronecker_singularCohomologyPow_characterFirstChernClass`,
if `ε ≠ 0` then `⟨μ'ᵏ, z'⟩ ≠ 0` if and only if `⟨μᵏ, z⟩ ≠ 0`. -/
theorem singularKronecker_singularCohomologyPow_characterFirstChernClass_ne_zero_iff
    (hφ : ∀ b (p : P b) (u : G), φ b (op u • p) = op (θ u) • φ b p)
    (hθ : ∀ u, χ' (θ u) = (χ u)⁻¹)
    (hφc : Continuous fun y : TotalSpace G P ↦ TotalSpace.mk' G' (g y.proj) (φ y.proj y.snd))
    (hn : k * 2 = n) (hε : ε ≠ 0)
    (hz : (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
      (TopCat.ofHom g)).hom z = ε • z') :
    ((TopCat.of B').singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of B').uliftIntegralCohomologyEquiv 2
          (characterFirstChernClass P' χ')) k hn)).hom z' ≠ 0 ↔
      ((TopCat.of B).singularKronecker ℤ n
        (TopCat.singularCohomologyPow ((TopCat.of B).uliftIntegralCohomologyEquiv 2
          (characterFirstChernClass P χ)) k hn)).hom z ≠ 0 :=
  TopCat.singularKronecker_singularCohomologyPow_ne_zero_iff
    (singularCohomologyMap_uliftIntegralCohomologyEquiv_characterFirstChernClass_eq_neg hφ hθ hφc)
    k hn (.of_ne_zero hε) hz

end TauCeti.PrincipalBundle
