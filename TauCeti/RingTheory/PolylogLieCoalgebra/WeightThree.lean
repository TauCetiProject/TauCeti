/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolylogLieCoalgebra.Relations
public import TauCeti.RingTheory.PolylogLieCoalgebra.SixPoint

/-!
# The weight-three presentation `L₃(F)`

Goncharov and Rudenko define the weight-three part `L₃(F)` of their polylogarithmic Lie coalgebra
of a field `F` by generators and relations. The generators are the single symbols `S₃(x)` and the
double symbols `D₂₁(x, y)` for `x, y ∈ Fˣ`, the raw symbols `TauCeti.RawPolylogSymbols.single` and
`TauCeti.RawPolylogSymbols.double`. The relations are

* the symmetry `D₂₁(x, y) = D₂₁(y, x)`;
* for every six pairwise distinct points `x₁, …, x₆` of `ℙ¹(F)`, the relation
  ```text
  Q₃(x₁,…,x₆) = Cyc₆( D₂₁(s(x₁,x₂,x₃,x₄), s(x₄,x₅,x₆,x₁)) − S₃(s(x₁,x₂,x₄,x₅))
                      + 2·S₃(s(x₁,x₃,x₄,x₅)) ) − 4·S₃(Z(x₁,…,x₆)),
  ```
  where `Cyc₆` is the full sum over the six cyclic rotations of the points,
  `s(a, b, c, d) = (a − b)(c − d) / ((a − d)(c − b))` and
  `Z(x₁,…,x₆) = −(x₁ − x₂)(x₃ − x₄)(x₅ − x₆) / ((x₂ − x₃)(x₄ − x₅)(x₆ − x₁))`;
* every specialization of these relations along a one-parameter family over `F(t)`, iterated.

The points are points of the projective line `ℙ F (Fin 2 → F)`, so a point at infinity is
allowed, and `s` and `Z` are evaluated in homogeneous coordinates. In terms of
`Projectivization.crossRatio`, which is normalized by `crossRatio 0 ∞ 1 x = x`, the function `s`
is `s(a, b, c, d) = crossRatio c a b d` (for finite points by
`Projectivization.crossRatio_mk_one`), and `Z(x₁,…,x₆) = s(x₁,x₂,x₃,x₄) · s(x₁,x₄,x₅,x₆)`.
For pairwise distinct points all these values are nonzero, and the symbols
`TauCeti.RawPolylogSymbols.single₀` and `TauCeti.RawPolylogSymbols.double₀` of nonzero arguments
are the generators.

The relations, closed under specialization, are
`TauCeti.RawPolylogSymbols.specializedRelations` of the generating relations
`TauCeti.RawPolylogSymbols.weightThreeGeneratingRelations` in weight three, and `L₃(F)` is the
quotient `TauCeti.PolylogWeightThree F`, the presented group `TauCeti.PolylogPresentation` of these
relations. Its API applies to `L₃(F)`: the classes `TauCeti.PolylogPresentation.single x` of
`S₃(x)` and `TauCeti.PolylogPresentation.double x y` of `D₂₁(x, y)`; a linear map out of `Raw(F)`
descends to `L₃(F)` exactly when it kills every relation
(`TauCeti.PolylogPresentation.exists_comp_mk_eq_iff`), uniquely
(`TauCeti.PolylogPresentation.hom_ext`); the `t`-adic specialization descends to a map
`L₃(F(t)) → L₃(F)` (`TauCeti.PolylogPresentation.specialization`); and a field embedding `f`
induces the map `TauCeti.PolylogPresentation.map hG f`, where `hG` is
`TauCeti.RawPolylogSymbols.map_mem_specializedRelations_of_mem_weightThreeGeneratingRelations`.

## Main definitions

* `TauCeti.RawPolylogSymbols.weightThreeGenericRelation x`: the relation `Q₃` of a configuration
  `x` of six points of the projective line.
* `TauCeti.RawPolylogSymbols.weightThreeGeneratingRelations F`: the symmetry relations and the
  relations `Q₃` of configurations of six pairwise distinct points.
* `TauCeti.PolylogWeightThree F`: the quotient `L₃(F)`.

## Main results

* `TauCeti.PolylogWeightThree.double_comm`: `D₂₁(x, y) = D₂₁(y, x)` in `L₃(F)`.
* `TauCeti.PolylogWeightThree.single_inv`: `S₃(x⁻¹) = S₃(x)` in `L₃(F)` over any field.
* `TauCeti.PolylogWeightThree.mk_weightThreeGenericRelation`: `Q₃` vanishes in `L₃(F)`.
* `TauCeti.RawPolylogSymbols.map_mem_specializedRelations_weightThreeGeneratingRelations`: field
  embeddings preserve the relations, specializations included.

## References

* A. B. Goncharov and D. Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ_F(4)*, §1.2, Definition 1.10 and relation (28).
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

/-- The summand of the cyclic sum in the relation `Q₃` of six points `x 0, …, x 5` of the
projective line: `D₂₁(s₀₁₂₃, s₃₄₅₀) − S₃(s₀₁₃₄) + 2 S₃(s₀₂₃₄)`, where
`s_abcd = s(x a, x b, x c, x d) = Projectivization.crossRatio (x c) (x a) (x b) (x d)`. -/
def weightThreeCyclicTerm (x : Fin 6 → ℙ F (Fin 2 → F)) : RawPolylogSymbols F :=
  double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
      (Projectivization.crossRatio (x 5) (x 3) (x 4) (x 0)) -
    single₀ (Projectivization.crossRatio (x 3) (x 0) (x 1) (x 4)) +
    (2 : ℚ) • single₀ (Projectivization.crossRatio (x 3) (x 0) (x 2) (x 4))

/-- The weight-three **generic relation** `Q₃` of six points `x 0, …, x 5` of the projective line:
the sum of `TauCeti.RawPolylogSymbols.weightThreeCyclicTerm` over the six cyclic rotations of the
points, minus `4 S₃(Z)`, where `Z = s(x 0, x 1, x 2, x 3) · s(x 0, x 3, x 4, x 5)` is the six-point
function. -/
def weightThreeGenericRelation (x : Fin 6 → ℙ F (Fin 2 → F)) : RawPolylogSymbols F :=
  ∑ k : Fin 6, weightThreeCyclicTerm (fun i ↦ x (i + k)) -
    (4 : ℚ) • single₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3) *
      Projectivization.crossRatio (x 4) (x 0) (x 3) (x 5))

theorem weightThreeCyclicTerm_def (x : Fin 6 → ℙ F (Fin 2 → F)) :
    weightThreeCyclicTerm x =
      double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
          (Projectivization.crossRatio (x 5) (x 3) (x 4) (x 0)) -
        single₀ (Projectivization.crossRatio (x 3) (x 0) (x 1) (x 4)) +
        (2 : ℚ) • single₀ (Projectivization.crossRatio (x 3) (x 0) (x 2) (x 4)) :=
  (rfl)

theorem weightThreeGenericRelation_def (x : Fin 6 → ℙ F (Fin 2 → F)) :
    weightThreeGenericRelation x =
      ∑ k : Fin 6, weightThreeCyclicTerm (fun i ↦ x (i + k)) -
        (4 : ℚ) • single₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3) *
          Projectivization.crossRatio (x 4) (x 0) (x 3) (x 5)) :=
  (rfl)

/-- A field embedding carries the cyclic summand of `Q₃` of six points to the cyclic summand of
their images. -/
theorem map_weightThreeCyclicTerm (f : F →+* K) (x : Fin 6 → ℙ F (Fin 2 → F)) :
    map (f : F →* K) (weightThreeCyclicTerm x) = weightThreeCyclicTerm (f.mapProjective ∘ x) := by
  simp [weightThreeCyclicTerm, map_single₀ (f := (f : F →* K)) (map_zero f),
    map_double₀ (f := (f : F →* K)) (map_zero f)]

/-- A field embedding carries the relation `Q₃` of six points to the relation `Q₃` of their
images. -/
theorem map_weightThreeGenericRelation (f : F →+* K) (x : Fin 6 → ℙ F (Fin 2 → F)) :
    map (f : F →* K) (weightThreeGenericRelation x) =
      weightThreeGenericRelation (f.mapProjective ∘ x) := by
  simp only [weightThreeGenericRelation, map_sub, map_sum, map_smul, map_weightThreeCyclicTerm,
    map_single₀ (f := (f : F →* K)) (map_zero f)]
  simp [Function.comp_def]

end Generic

variable {F K : Type u} [Field F] [Field K]

variable (F) in
/-- The generating relations of `L₃(F)`: the symmetry relations `D₂₁(x, y) − D₂₁(y, x)` and the
relations `Q₃` of configurations of six pairwise distinct points of the projective line. -/
def weightThreeGeneratingRelations : Set (RawPolylogSymbols F) :=
  {r | (∃ x y : Fˣ, double x y - double y x = r) ∨
    ∃ p : Fin 6 → ℙ F (Fin 2 → F), Injective p ∧ weightThreeGenericRelation p = r}

theorem mem_weightThreeGeneratingRelations_iff {r : RawPolylogSymbols F} :
    r ∈ weightThreeGeneratingRelations F ↔ (∃ x y : Fˣ, double x y - double y x = r) ∨
      ∃ p : Fin 6 → ℙ F (Fin 2 → F), Injective p ∧ weightThreeGenericRelation p = r :=
  Iff.rfl

theorem double_sub_double_mem_weightThreeGeneratingRelations (x y : Fˣ) :
    double x y - double y x ∈ weightThreeGeneratingRelations F :=
  .inl ⟨x, y, rfl⟩

theorem weightThreeGenericRelation_mem_weightThreeGeneratingRelations {p : Fin 6 → ℙ F (Fin 2 → F)}
    (hp : Injective p) : weightThreeGenericRelation p ∈ weightThreeGeneratingRelations F :=
  .inr ⟨p, hp, rfl⟩

/-- Field embeddings carry the generating relations of `L₃` to relations: they carry symmetry
relations to symmetry relations and `Q₃` of distinct points to `Q₃` of their images. This is the
hypothesis of `TauCeti.PolylogPresentation.map`. -/
theorem map_mem_specializedRelations_of_mem_weightThreeGeneratingRelations (f : F →+* K)
    {r : RawPolylogSymbols F} (hr : r ∈ weightThreeGeneratingRelations F) :
    map (f : F →* K) r ∈ specializedRelations .three weightThreeGeneratingRelations K := by
  refine subset_specializedRelations ?_
  obtain ⟨x, y, rfl⟩ | ⟨p, hp, rfl⟩ := hr
  · simpa using double_sub_double_mem_weightThreeGeneratingRelations (Units.map f.toMonoidHom x)
      (Units.map f.toMonoidHom y)
  · rw [map_weightThreeGenericRelation f p]
    exact weightThreeGenericRelation_mem_weightThreeGeneratingRelations
      (f.mapProjective_injective.comp hp)

/-- **Field embeddings preserve the weight-three relations**, specializations included. -/
theorem map_mem_specializedRelations_weightThreeGeneratingRelations (f : F →+* K)
    {r : RawPolylogSymbols F}
    (hr : r ∈ specializedRelations .three weightThreeGeneratingRelations F) :
    map (f : F →* K) r ∈ specializedRelations .three weightThreeGeneratingRelations K :=
  specializedRelations_le_comap_map
    map_mem_specializedRelations_of_mem_weightThreeGeneratingRelations f hr

end RawPolylogSymbols

open RawPolylogSymbols PolylogPresentation

/-- The **weight-three polylogarithmic group** `L₃(F)` of Goncharov and Rudenko: the raw symbol
module modulo the symmetry of double symbols, the relations `Q₃` of configurations of six distinct
points of the projective line, and all their iterated specializations. It is the presented group
`TauCeti.PolylogPresentation` of the generating relations
`TauCeti.RawPolylogSymbols.weightThreeGeneratingRelations` in weight three, whose API (classes
`single` and `double`, descent `lift`, specialization, maps induced by field embeddings) applies to
it. -/
abbrev PolylogWeightThree (F : Type u) [Field F] : Type u :=
  PolylogPresentation .three weightThreeGeneratingRelations F

namespace PolylogWeightThree

variable {F : Type u} [Field F]

/-- The double symbol is symmetric in `L₃(F)`. -/
theorem double_comm (x y : Fˣ) :
    (PolylogPresentation.double x y : PolylogWeightThree F) = PolylogPresentation.double y x := by
  rw [← sub_eq_zero, ← mk_double, ← mk_double, ← map_sub]
  exact mk_eq_zero_of_isSpecializedRelation
    (.of (double_sub_double_mem_weightThreeGeneratingRelations x y))

/-- The relation `Q₃` of six pairwise distinct points of the projective line vanishes in
`L₃(F)`. -/
@[simp]
theorem mk_weightThreeGenericRelation {p : Fin 6 → ℙ F (Fin 2 → F)} (hp : Injective p) :
    mk .three weightThreeGeneratingRelations F (weightThreeGenericRelation p) = 0 :=
  mk_eq_zero_of_isSpecializedRelation
    (.of (weightThreeGenericRelation_mem_weightThreeGeneratingRelations hp))

private theorem single_inv_of_infinite [Infinite F] (z : Fˣ) :
    (PolylogPresentation.single z⁻¹ : PolylogWeightThree F) = PolylogPresentation.single z := by
  obtain ⟨x, hx, hz⟩ := exists_sixPointRatio_eq z.ne_zero
  have hrot : Injective (fun i ↦ x (i + 1)) := hx.comp (Equiv.addRight 1).injective
  have hs : (∑ k : Fin 6, weightThreeCyclicTerm (fun i ↦ x (i + k + 1))) =
      ∑ k : Fin 6, weightThreeCyclicTerm (fun i ↦ x (i + k)) := by
    simp only [add_assoc]
    exact Equiv.sum_comp (Equiv.addRight 1) (fun k ↦ weightThreeCyclicTerm (fun i ↦ x (i + k)))
  have h := mk_weightThreeGenericRelation hrot
  have h' := mk_weightThreeGenericRelation hx
  simp only [weightThreeGenericRelation_def, ← sixPointRatio_def (fun i ↦ x (i + 1)),
    ← sixPointRatio_def x, hs, sixPointRatio_rotate hx,
    hz, ← Units.val_inv_eq_inv_val, single₀_coe, map_sub, map_smul,
    PolylogPresentation.mk_single, sub_eq_zero] at h h'
  exact smul_right_injective _ (by norm_num : (4 : ℚ) ≠ 0) (h.symm.trans h')

/-- Inversion of single symbols in the weight-three presentation, including over finite
fields by specializing the identity on constant arguments over `F(t)`. -/
@[simp]
theorem single_inv (z : Fˣ) :
    (PolylogPresentation.single z⁻¹ : PolylogWeightThree F) = PolylogPresentation.single z := by
  let : Infinite (RatFunc F) := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  let f := ((RatFunc.C : F →+* RatFunc F) : F →* RatFunc F)
  have h := single_inv_of_infinite (Units.map f z)
  rw [← map_inv, ← PolylogPresentation.mk_single, ← PolylogPresentation.mk_single,
    ← RawPolylogSymbols.map_single,
    ← RawPolylogSymbols.map_single] at h
  simpa only [f, PolylogPresentation.specialization_mk, specialization_map_C,
    PolylogPresentation.mk_single] using congrArg PolylogPresentation.specialization h

end PolylogWeightThree

end TauCeti
