/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.CrossRatio
public import TauCeti.RingTheory.PolylogLieCoalgebra.Relations

/-!
# The weight-four presentation `L₄(F)`

Goncharov and Rudenko define the weight-four part `L₄(F)` of their polylogarithmic Lie coalgebra
of a field `F` by generators and relations. The generators are the single symbols `S₄(x)` and the
double symbols `D₃₁(x, y)` for `x, y ∈ Fˣ`, the raw symbols `TauCeti.RawPolylogSymbols.single` and
`TauCeti.RawPolylogSymbols.double`. The relations are

* for every seven pairwise distinct points `x₁, …, x₇` of `ℙ¹(F)`, the *heptagon relation*
  ```text
  Q₄(x₁,…,x₇) = Cyc₇( −D₃₁(s(x₁,x₂,x₃,x₄), s(x₄,x₆,x₇,x₁))
                      + D₃₁(s(x₁,x₂,x₃,x₄), s(x₄,x₅,x₇,x₁))
                      − D₃₁(s(x₁,x₂,x₃,x₄), s(x₄,x₅,x₆,x₁))
                      − S₄(s(x₁,x₂,x₄,x₆)) + 3·S₄(Z(x₁,…,x₆)) ),
  ```
  where `Cyc₇` is the full sum over the seven cyclic rotations of the points,
  `s(a, b, c, d) = (a − b)(c − d) / ((a − d)(c − b))` and
  `Z(x₁,…,x₆) = −(x₁ − x₂)(x₃ − x₄)(x₅ − x₆) / ((x₂ − x₃)(x₄ − x₅)(x₆ − x₁))` is the six-point
  function of the first six points;
* every specialization of these relations along a one-parameter family over `F(t)`, iterated.

Unlike the weight-three presentation `TauCeti.PolylogWeightThree`, no symmetry of the double
symbols is imposed. Goncharov and Rudenko show that `D₃₁` is antisymmetric modulo single symbols
as a consequence of the relations; this file does not prove it.

As in weight three, the points are points of the projective line `ℙ F (Fin 2 → F)`, so a point at
infinity is allowed, and `s` and `Z` are evaluated in homogeneous coordinates. In terms of
`Projectivization.crossRatio`, which is normalized by `crossRatio 0 ∞ 1 x = x`, the function `s`
is `s(a, b, c, d) = crossRatio c a b d` (for finite points by
`Projectivization.crossRatio_mk_one`), and `Z(x₁,…,x₆) = s(x₁,x₂,x₃,x₄) · s(x₁,x₄,x₅,x₆)`.
For pairwise distinct points all these values are nonzero, and the symbols
`TauCeti.RawPolylogSymbols.single₀` and `TauCeti.RawPolylogSymbols.double₀` of nonzero arguments
are the generators.

The relations, closed under specialization, are
`TauCeti.RawPolylogSymbols.specializedRelations` of the generating relations
`TauCeti.RawPolylogSymbols.weightFourGeneratingRelations` in weight four, and `L₄(F)` is the
quotient `TauCeti.PolylogWeightFour F`, the presented group `TauCeti.PolylogPresentation` of these
relations. Its API applies to `L₄(F)`: the classes `TauCeti.PolylogPresentation.single x` of
`S₄(x)` and `TauCeti.PolylogPresentation.double x y` of `D₃₁(x, y)`; a linear map out of `Raw(F)`
descends to `L₄(F)` exactly when it kills every relation
(`TauCeti.PolylogPresentation.exists_comp_mk_eq_iff`), uniquely
(`TauCeti.PolylogPresentation.hom_ext`); the `t`-adic specialization in weight four descends to a
map `L₄(F(t)) → L₄(F)` (`TauCeti.PolylogPresentation.specialization`); and a field embedding `f`
induces the map `TauCeti.PolylogPresentation.map hG f`, where `hG` is
`TauCeti.RawPolylogSymbols.map_mem_specializedRelations_of_mem_weightFourGeneratingRelations`.

## Main definitions

* `TauCeti.RawPolylogSymbols.weightFourGenericRelation x`: the heptagon relation `Q₄` of a
  configuration `x` of seven points of the projective line.
* `TauCeti.RawPolylogSymbols.weightFourGeneratingRelations F`: the relations `Q₄` of
  configurations of seven pairwise distinct points.
* `TauCeti.PolylogWeightFour F`: the quotient `L₄(F)`.

## Main results

* `TauCeti.PolylogWeightFour.mk_weightFourGenericRelation`: `Q₄` vanishes in `L₄(F)`.
* `TauCeti.RawPolylogSymbols.map_mem_specializedRelations_weightFourGeneratingRelations`: field
  embeddings preserve the relations, specializations included.

## References

* A. B. Goncharov and D. Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ_F(4)*, §1.2, Definition 1.11 and relation (32).
-/

public section

noncomputable section

universe u

open Function
open scoped LinearAlgebra.Projectivization

namespace TauCeti

namespace RawPolylogSymbols

section Generic

variable {F K : Type*} [Field F] [Field K]

/-- The summand of the cyclic sum in the heptagon relation `Q₄` of seven points `x 0, …, x 6` of
the projective line:
`−D₃₁(s₀₁₂₃, s₃₅₆₀) + D₃₁(s₀₁₂₃, s₃₄₆₀) − D₃₁(s₀₁₂₃, s₃₄₅₀) − S₄(s₀₁₃₅) + 3 S₄(Z₀₁₂₃₄₅)`, where
`s_abcd = s(x a, x b, x c, x d) = Projectivization.crossRatio (x c) (x a) (x b) (x d)` and
`Z₀₁₂₃₄₅ = s₀₁₂₃ · s₀₃₄₅` is the six-point function of the first six points. -/
def weightFourCyclicTerm (x : Fin 7 → ℙ F (Fin 2 → F)) : RawPolylogSymbols F :=
  -double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
      (Projectivization.crossRatio (x 6) (x 3) (x 5) (x 0)) +
    double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
      (Projectivization.crossRatio (x 6) (x 3) (x 4) (x 0)) -
    double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
      (Projectivization.crossRatio (x 5) (x 3) (x 4) (x 0)) -
    single₀ (Projectivization.crossRatio (x 3) (x 0) (x 1) (x 5)) +
    (3 : ℚ) • single₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3) *
      Projectivization.crossRatio (x 4) (x 0) (x 3) (x 5))

/-- The weight-four **generic relation** `Q₄` of seven points `x 0, …, x 6` of the projective
line, the heptagon relation: the sum of `TauCeti.RawPolylogSymbols.weightFourCyclicTerm` over the
seven cyclic rotations of the points. -/
def weightFourGenericRelation (x : Fin 7 → ℙ F (Fin 2 → F)) : RawPolylogSymbols F :=
  ∑ k : Fin 7, weightFourCyclicTerm (fun i ↦ x (i + k))

theorem weightFourCyclicTerm_def (x : Fin 7 → ℙ F (Fin 2 → F)) :
    weightFourCyclicTerm x =
      -double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
          (Projectivization.crossRatio (x 6) (x 3) (x 5) (x 0)) +
        double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
          (Projectivization.crossRatio (x 6) (x 3) (x 4) (x 0)) -
        double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
          (Projectivization.crossRatio (x 5) (x 3) (x 4) (x 0)) -
        single₀ (Projectivization.crossRatio (x 3) (x 0) (x 1) (x 5)) +
        (3 : ℚ) • single₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3) *
          Projectivization.crossRatio (x 4) (x 0) (x 3) (x 5)) :=
  (rfl)

theorem weightFourGenericRelation_def (x : Fin 7 → ℙ F (Fin 2 → F)) :
    weightFourGenericRelation x = ∑ k : Fin 7, weightFourCyclicTerm (fun i ↦ x (i + k)) :=
  (rfl)

/-- A field embedding carries the cyclic summand of `Q₄` of seven points to the cyclic summand of
their images. -/
theorem map_weightFourCyclicTerm (f : F →+* K) (x : Fin 7 → ℙ F (Fin 2 → F)) :
    map (f : F →* K) (weightFourCyclicTerm x) = weightFourCyclicTerm (f.mapProjective ∘ x) := by
  simp [weightFourCyclicTerm, map_single₀ (f := (f : F →* K)) (map_zero f),
    map_double₀ (f := (f : F →* K)) (map_zero f)]

/-- A field embedding carries the heptagon relation `Q₄` of seven points to the heptagon relation
of their images. -/
theorem map_weightFourGenericRelation (f : F →+* K) (x : Fin 7 → ℙ F (Fin 2 → F)) :
    map (f : F →* K) (weightFourGenericRelation x) =
      weightFourGenericRelation (f.mapProjective ∘ x) := by
  simp only [weightFourGenericRelation, map_sum, map_weightFourCyclicTerm]
  simp [Function.comp_def]

end Generic

variable {F K : Type u} [Field F] [Field K]

variable (F) in
/-- The generating relations of `L₄(F)`: the heptagon relations `Q₄` of configurations of seven
pairwise distinct points of the projective line. -/
def weightFourGeneratingRelations : Set (RawPolylogSymbols F) :=
  {r | ∃ p : Fin 7 → ℙ F (Fin 2 → F), Injective p ∧ weightFourGenericRelation p = r}

theorem mem_weightFourGeneratingRelations_iff {r : RawPolylogSymbols F} :
    r ∈ weightFourGeneratingRelations F ↔
      ∃ p : Fin 7 → ℙ F (Fin 2 → F), Injective p ∧ weightFourGenericRelation p = r :=
  Iff.rfl

theorem weightFourGenericRelation_mem_weightFourGeneratingRelations {p : Fin 7 → ℙ F (Fin 2 → F)}
    (hp : Injective p) : weightFourGenericRelation p ∈ weightFourGeneratingRelations F :=
  ⟨p, hp, rfl⟩

/-- Field embeddings carry the generating relations of `L₄` to relations: they carry `Q₄` of
distinct points to `Q₄` of their images. This is the hypothesis of
`TauCeti.PolylogPresentation.map`. -/
theorem map_mem_specializedRelations_of_mem_weightFourGeneratingRelations (f : F →+* K)
    {r : RawPolylogSymbols F} (hr : r ∈ weightFourGeneratingRelations F) :
    map (f : F →* K) r ∈ specializedRelations .four weightFourGeneratingRelations K := by
  obtain ⟨p, hp, rfl⟩ := hr
  rw [map_weightFourGenericRelation f p]
  exact subset_specializedRelations
    (weightFourGenericRelation_mem_weightFourGeneratingRelations
      (f.mapProjective_injective.comp hp))

/-- **Field embeddings preserve the weight-four relations**, specializations included. -/
theorem map_mem_specializedRelations_weightFourGeneratingRelations (f : F →+* K)
    {r : RawPolylogSymbols F}
    (hr : r ∈ specializedRelations .four weightFourGeneratingRelations F) :
    map (f : F →* K) r ∈ specializedRelations .four weightFourGeneratingRelations K :=
  specializedRelations_le_comap_map
    map_mem_specializedRelations_of_mem_weightFourGeneratingRelations f hr

end RawPolylogSymbols

open RawPolylogSymbols PolylogPresentation

/-- The **weight-four polylogarithmic group** `L₄(F)` of Goncharov and Rudenko: the raw symbol
module modulo the heptagon relations `Q₄` of configurations of seven distinct points of the
projective line and all their iterated weight-four specializations. It is the presented group
`TauCeti.PolylogPresentation` of the generating relations
`TauCeti.RawPolylogSymbols.weightFourGeneratingRelations` in weight four, whose API (classes
`single` and `double`, descent `lift`, specialization, maps induced by field embeddings) applies to
it. -/
abbrev PolylogWeightFour (F : Type u) [Field F] : Type u :=
  PolylogPresentation .four weightFourGeneratingRelations F

namespace PolylogWeightFour

variable {F : Type u} [Field F]

/-- The heptagon relation `Q₄` of seven pairwise distinct points of the projective line vanishes
in `L₄(F)`. -/
@[simp]
theorem mk_weightFourGenericRelation {p : Fin 7 → ℙ F (Fin 2 → F)} (hp : Injective p) :
    mk .four weightFourGeneratingRelations F (weightFourGenericRelation p) = 0 :=
  mk_eq_zero_of_isSpecializedRelation
    (.of (weightFourGenericRelation_mem_weightFourGeneratingRelations hp))

end PolylogWeightFour

end TauCeti
