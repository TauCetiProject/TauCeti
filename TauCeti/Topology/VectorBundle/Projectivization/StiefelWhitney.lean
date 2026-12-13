/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Map

/-!
# Stiefel–Whitney classes from the projective relation

Let `E → B` be a real vector bundle of rank `n` with fibre inner products over a compact base `B`,
`P(E)` its projectivization, with projection `π : P(E) → B`, and `a ∈ H¹(P(E); 𝔽₂)` the line class
of `P(E)`, the mod `2` Euler class of its tautological line bundle
(`TauCeti.ProjectiveBundle.modTwoLineClass`). By the Leray–Hirsch theorem the classes
`1, a, …, aⁿ⁻¹` are a basis of `H*(P(E); 𝔽₂)` over `H*(B; 𝔽₂)`
(`TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyPow_modTwoLineClass_bijective`). So for
`n ≥ 1` the class `aⁿ` has unique coordinates in this basis: there are unique classes
`wᵢ(E) ∈ Hⁱ(B; 𝔽₂)`, `1 ≤ i ≤ n`, with

`aⁿ = ∑_{i = 1}^{n} π^* wᵢ(E) ⌣ aⁿ⁻ⁱ`,

which over `𝔽₂` is the relation `aⁿ + w₁(E) aⁿ⁻¹ + ⋯ + wₙ(E) = 0` (Hatcher, *Vector Bundles and
K-Theory*, §3.1). These are the **Stiefel–Whitney classes** of `E`
(`TauCeti.stiefelWhitneyClass`). The class `w₀(E)` is `1`, and `wᵢ(E) = 0` for `i` above the rank
(`TauCeti.stiefelWhitneyClass_eq_zero_of_finrank_lt`); in rank `0` the projectivization is empty,
no coefficient is read from it, and every positive class vanishes.

The classes are characterized by the relation: they satisfy it
(`TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum`), and any classes satisfying it are the
Stiefel–Whitney classes (`TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum_iff`). In particular
all the positive classes vanish exactly when `aⁿ = 0`
(`TauCeti.singularCohomologyPow_modTwoLineClass_eq_zero_iff`). In the mod `2` cohomology ring
`⨁ n, Hⁿ(P(E); 𝔽₂)` the relation says that `∑_{i ≤ n} π^* wᵢ(E) aⁿ⁻ⁱ` vanishes
(`TauCeti.stiefelWhitneyRelation_projHom_modTwoLineClass`), and any classes `dₖ` with `d₀ = 1` for
which `∑_{k ≤ n} π^* dₖ aⁿ⁻ᵏ` vanishes are the Stiefel–Whitney classes
(`TauCeti.eq_stiefelWhitneyClass_of_sum_eq_zero`). For a line bundle the projection
`P(E) → B` is a homeomorphism and the relation reads `a = π^* w₁(E)`: the first Stiefel–Whitney
class of a line bundle `E` pulls back to the mod `2` Euler class of the tautological line bundle,
whose fibres are the fibres of `E`
(`TauCeti.singularCohomologyMap_projHom_stiefelWhitneyClass_one`). So a line bundle with a
nowhere-vanishing section, such as the trivial line bundle, has `w₁ = 0`
(`TauCeti.stiefelWhitneyClass_one_eq_zero_of_forall_ne_zero`).

The classes are natural. A bundle isometry `Φ b : E' b ≃ₗᵢ E (g b)` over a continuous map
`g : B' → B` of compact spaces induces a map of projectivizations over `g` pulling the line class
back to the line class (`TauCeti.ProjectiveBundle.singularCohomologyMap_map_modTwoLineClass`), so
it carries the projective relation of `E` to that of `E'`, and `g^* wᵢ(E) = wᵢ(E')`
(`TauCeti.singularCohomologyMap_stiefelWhitneyClass`). In particular isometric bundles have the same
classes (`TauCeti.stiefelWhitneyClass_eq_of_linearIsometryEquiv`), the classes of a pullback are the
pull-backs of the classes (`TauCeti.stiefelWhitneyClass_pullback`), and a trivial bundle, pulled
back from a point, has no positive classes (`TauCeti.stiefelWhitneyClass_trivial_eq_zero`), nor
does a bundle with a continuous orthonormal frame
(`TauCeti.stiefelWhitneyClass_eq_zero_of_linearIsometryEquiv`).

The projectivization is built from an auxiliary inner product space `V` of the dimension of the
model fibre, and the classes are defined through it. They do not depend on `V`
(`TauCeti.stiefelWhitneyClass_modelSpace_eq` in
`TauCeti.Topology.VectorBundle.Projectivization.ModelChange`); the Whitney sum formula
is not proved here. For a line bundle presented by a
`TauCeti.FiniteRankBundleCore`, `TauCeti.FiniteRankBundleCore.firstStiefelWhitneyClass` defines
`w₁` as the pull-back of the generator of `H¹(RP∞; 𝔽₂)` along a classifying map; the two
definitions are not compared here.

## Main definitions

* `TauCeti.stiefelWhitneyClass F E V i`: the `i`-th Stiefel–Whitney class `wᵢ(E) ∈ Hⁱ(B; 𝔽₂)`.
* `TauCeti.stiefelWhitneyRelation F E V g α`: the class `∑_{i ≤ n} g^* wᵢ(E) αⁿ⁻ⁱ` of the mod `2`
  cohomology ring of `Y`, for `g : Y → B` and `α ∈ H¹(Y; 𝔽₂)`.

## Main results

* `TauCeti.stiefelWhitneyClass_zero`: `w₀(E) = 1`.
* `TauCeti.stiefelWhitneyClass_eq_zero_of_finrank_lt`: `wᵢ(E) = 0` above the rank.
* `TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum`: the projective relation
  `aⁿ = ∑ π^* wᵢ(E) ⌣ aⁿ⁻ⁱ`.
* `TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum_iff`: the Stiefel–Whitney classes are the
  only classes satisfying it.
* `TauCeti.singularCohomologyPow_modTwoLineClass_eq_zero_iff`: the positive classes all vanish
  exactly when `aⁿ = 0`.
* `TauCeti.of_modTwoLineClass_pow_eq_sum_iff`: the characterization by the projective relation,
  in the cohomology ring of `P(E)`.
* `TauCeti.singularCohomologyAlgHom_stiefelWhitneyRelation`: naturality of
  `TauCeti.stiefelWhitneyRelation`.
* `TauCeti.stiefelWhitneyRelation_projHom_modTwoLineClass`: `∑_{i ≤ n} π^* wᵢ(E) aⁿ⁻ⁱ = 0`.
* `TauCeti.eq_stiefelWhitneyClass_of_sum_eq_zero`: classes `dₖ` with `d₀ = 1` and
  `∑_{k ≤ n} π^* dₖ aⁿ⁻ᵏ = 0` are the Stiefel–Whitney classes.
* `TauCeti.singularCohomologyMap_projHom_stiefelWhitneyClass_one`: for a line bundle,
  `π^* w₁(E) = a`.
* `TauCeti.stiefelWhitneyClass_one_eq_zero_of_forall_ne_zero`: a line bundle with a
  nowhere-vanishing section has `w₁ = 0`.
* `TauCeti.singularCohomologyMap_stiefelWhitneyClass`: naturality, `g^* wᵢ(E) = wᵢ(E')` for a
  bundle isometry `E' → E` over `g`.
* `TauCeti.stiefelWhitneyClass_eq_of_linearIsometryEquiv`: isometric bundles have the same classes.
* `TauCeti.stiefelWhitneyClass_pullback`: `wᵢ(g^* E) = g^* wᵢ(E)`.
* `TauCeti.stiefelWhitneyClass_trivial_eq_zero`: a trivial bundle has `wᵢ = 0` for `i > 0`.
* `TauCeti.stiefelWhitneyClass_eq_zero_of_linearIsometryEquiv`: a bundle with a continuous
  orthonormal frame has `wᵢ = 0` for `i > 0`.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (the definition of the Stiefel–Whitney classes by the projective relation).
* A. Grothendieck, *La théorie des classes de Chern*, Bull. Soc. Math. France 86 (1958), 137–154
  (the projective definition of characteristic classes).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §4, Axiom 2 (naturality).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module
open scoped LinearAlgebra.Projectivization DirectSum

namespace TauCeti

open ProjectiveBundle

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)]

/-! ### The Leray–Hirsch coordinates of the top power of the line class -/

/-- The summand of the Leray–Hirsch decomposition of `H^{N + 1}(P(E); 𝔽₂)` for a bundle of rank
`N + 1` holding the coefficient of `a^{N - i}`, a class of degree `i + 1` of the base. -/
private abbrev lerayHirschIndex (N i : ℕ) (hi : i ≤ N) :
    Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = N + 1}, {_u : Unit // pq.val.1 ≤ N} :=
  ⟨⟨(N - i, i + 1), by dsimp only; omega⟩, ⟨(), Nat.sub_le N i⟩⟩

private theorem lerayHirschIndex_injective {N i i' : ℕ} {hi : i ≤ N} {hi' : i' ≤ N}
    (h : lerayHirschIndex N i hi = lerayHirschIndex N i' hi') : i = i' := by
  have := congrArg (fun j ↦ j.1.val.2) h
  simpa [lerayHirschIndex] using this

/-- Every summand of the Leray–Hirsch decomposition in degree `N + 1` is one of the
`lerayHirschIndex N i`: the power of `a` in it is at most `N`, so the base degree is positive. -/
private theorem exists_eq_lerayHirschIndex {N : ℕ}
    (j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = N + 1}, {_u : Unit // pq.val.1 ≤ N}) :
    ∃ (i : ℕ) (hi : i ≤ N), j = lerayHirschIndex N i hi := by
  obtain ⟨⟨⟨d, q⟩, h⟩, ⟨⟨⟩, hd⟩⟩ := j
  obtain ⟨i, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by simp at h hd; omega⟩
  obtain rfl : d = N - i := by simp at h; omega
  exact ⟨i, by simp at h hd; omega, rfl⟩

/-- The Leray–Hirsch vector whose coordinate in degree `i + 1` is `c i`. -/
private def lerayHirschVector {N : ℕ}
    (c : ∀ i : Fin (N + 1), (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) (i + 1)) :
    ⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = N + 1}, {_u : Unit // pq.val.1 ≤ N},
      (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
        (𝟙_ (ModuleCat.{0} (ZMod 2))) j.1.val.2 :=
  ∑ i : Fin (N + 1), DirectSum.lof (ZMod 2) _
    (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = N + 1}, {_u : Unit // pq.val.1 ≤ N} ↦
      (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
        (𝟙_ (ModuleCat.{0} (ZMod 2))) j.1.val.2)
    (lerayHirschIndex N i (by omega)) (c i)

private theorem lerayHirschVector_apply {N : ℕ}
    (c : ∀ i : Fin (N + 1), (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) (i + 1)) (i : Fin (N + 1)) :
    lerayHirschVector c (lerayHirschIndex N i (by omega)) = c i := by
  rw [lerayHirschVector, DirectSum.sum_apply, Finset.sum_eq_single i]
  · exact DirectSum.lof_apply _ _ _
  · intro i' _ hi'
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]
    exact fun h ↦ hi' (Fin.ext (lerayHirschIndex_injective h).symm)
  · simp

/-- The Leray–Hirsch map sends the vector with coordinates `c i` to `∑ π^* c i ⌣ a^{N - i}`. -/
private theorem lerayHirsch_lerayHirschVector {N : ℕ}
    (c : ∀ i : Fin (N + 1), (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) (i + 1)) :
    TopCat.lerayHirsch (projHom ℝ F E V) (N + 1)
        (fun d (_ : {_u : Unit // d ≤ N}) ↦
          TopCat.singularCohomologyPow (modTwoLineClass F E V) d (mul_one d))
        (lerayHirschVector c) =
      ∑ i : Fin (N + 1), (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))).singularCup
        (ZMod 2) (λ_ _).inv (λ_ _).hom (i + 1) (N - i) (N + 1) (by omega)
        (TopCat.singularCohomologyMap (projHom ℝ F E V) (i + 1) (c i))
        (TopCat.singularCohomologyPow (modTwoLineClass F E V) (N - i) (mul_one _)) := by
  rw [lerayHirschVector, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ TopCat.lerayHirsch_lof _ _ _ _ _ _ _ _

variable [CompactSpace B]

variable (F E V) in
/-- The coordinates of `a^{N + 1}` in the Leray–Hirsch basis `1, a, …, aᴺ` of the cohomology of the
projectivization of a bundle of rank `N + 1` over a compact base. -/
private def lerayHirschCoordinates {N : ℕ} (hN : finrank ℝ F = N + 1) :
    ⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = N + 1}, {_u : Unit // pq.val.1 ≤ N},
      (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
        (𝟙_ (ModuleCat.{0} (ZMod 2))) j.1.val.2 :=
  (LinearEquiv.ofBijective _
    (lerayHirsch_singularCohomologyPow_modTwoLineClass_bijective (E := E) (V := V) hN
      (N + 1))).symm (TopCat.singularCohomologyPow (modTwoLineClass F E V) (N + 1) (mul_one _))

private theorem lerayHirsch_lerayHirschCoordinates {N : ℕ} (hN : finrank ℝ F = N + 1) :
    TopCat.lerayHirsch (projHom ℝ F E V) (N + 1)
        (fun d (_ : {_u : Unit // d ≤ N}) ↦
          TopCat.singularCohomologyPow (modTwoLineClass F E V) d (mul_one d))
        (lerayHirschCoordinates F E V hN) =
      TopCat.singularCohomologyPow (modTwoLineClass F E V) (N + 1) (mul_one _) :=
  LinearEquiv.apply_ofBijective_symm_apply _ _

/-! ### The Stiefel–Whitney classes -/

variable (F E V) in
/-- The `i`-th **Stiefel–Whitney class** `wᵢ(E) ∈ Hⁱ(B; 𝔽₂)` of a real vector bundle `E` of rank
`n` with fibre inner products over a compact base `B`. For `1 ≤ i ≤ n` it is the coefficient of
`aⁿ⁻ⁱ` in the expansion `aⁿ = ∑_{i = 1}^{n} π^* wᵢ(E) ⌣ aⁿ⁻ⁱ` of the `n`-th power of the line class
`a` of the projectivization `P(E)` in the Leray–Hirsch basis `1, a, …, aⁿ⁻¹`
(`TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum`); `w₀(E) = 1`, and `wᵢ(E) = 0` for `i > n`.
The projectivization is formed with the auxiliary model space `V`. -/
def stiefelWhitneyClass : (i : ℕ) →
    (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) i
  | 0 => (TopCat.of B).singularCohomologyZeroOne
  | i + 1 =>
    if h : i + 1 ≤ finrank ℝ F then
      lerayHirschCoordinates F E V (N := finrank ℝ F - 1) (by omega)
        (lerayHirschIndex (finrank ℝ F - 1) i (by omega))
    else 0

/-- The Stiefel–Whitney class `w₀(E)` is the unit `1 ∈ H⁰(B; 𝔽₂)`. -/
@[simp]
theorem stiefelWhitneyClass_zero :
    stiefelWhitneyClass F E V 0 = (TopCat.of B).singularCohomologyZeroOne := (rfl)

/-- The Stiefel–Whitney classes vanish above the rank. -/
theorem stiefelWhitneyClass_eq_zero_of_finrank_lt {i : ℕ} (h : finrank ℝ F < i) :
    stiefelWhitneyClass F E V i = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [stiefelWhitneyClass]
  split_ifs with h'
  · omega
  · rfl

/-- The Leray–Hirsch coordinate of `a^{N + 1}` in degree `i + 1` is `w_{i + 1}(E)`. -/
private theorem lerayHirschCoordinates_lerayHirschIndex {N : ℕ} (hN : finrank ℝ F = N + 1)
    (i : ℕ) (hi : i ≤ N) :
    lerayHirschCoordinates F E V hN (lerayHirschIndex N i hi) =
      stiefelWhitneyClass F E V (i + 1) := by
  obtain rfl : N = finrank ℝ F - 1 := by omega
  rw [stiefelWhitneyClass]
  split_ifs with h'
  · rfl
  · omega

private theorem lerayHirschCoordinates_eq_lerayHirschVector {N : ℕ}
    (hN : finrank ℝ F = N + 1) :
    lerayHirschCoordinates F E V hN =
      lerayHirschVector fun i : Fin (N + 1) ↦ stiefelWhitneyClass F E V (i + 1) := by
  ext j
  obtain ⟨i, hi, rfl⟩ := exists_eq_lerayHirschIndex j
  rw [lerayHirschCoordinates_lerayHirschIndex hN,
    lerayHirschVector_apply (fun i : Fin (N + 1) ↦ stiefelWhitneyClass F E V (i + 1)) ⟨i, by omega⟩]

/-- **The projective relation.** For a real vector bundle `E` of rank `N + 1` over a compact base,
with line class `a` of its projectivization `P(E)` and projection `π : P(E) → B`,

`a^{N + 1} = ∑_{i = 0}^{N} π^* w_{i + 1}(E) ⌣ a^{N - i}`.

Over `𝔽₂` this is `a^{N + 1} + w₁(E) aᴺ + ⋯ + w_{N + 1}(E) = 0`. -/
theorem singularCohomologyPow_modTwoLineClass_eq_sum {N : ℕ} (hN : finrank ℝ F = N + 1) :
    TopCat.singularCohomologyPow (modTwoLineClass F E V) (N + 1) (mul_one _) =
      ∑ i : Fin (N + 1), (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))).singularCup
        (ZMod 2) (λ_ _).inv (λ_ _).hom (i + 1) (N - i) (N + 1) (by omega)
        (TopCat.singularCohomologyMap (projHom ℝ F E V) (i + 1)
          (stiefelWhitneyClass F E V (i + 1)))
        (TopCat.singularCohomologyPow (modTwoLineClass F E V) (N - i) (mul_one _)) := by
  rw [← lerayHirsch_lerayHirschCoordinates hN, lerayHirschCoordinates_eq_lerayHirschVector hN,
    lerayHirsch_lerayHirschVector]

/-- **The Stiefel–Whitney classes are characterized by the projective relation.** For a real vector
bundle `E` of rank `N + 1` over a compact base, classes `cᵢ₊₁ ∈ Hⁱ⁺¹(B; 𝔽₂)` satisfy
`a^{N + 1} = ∑_{i = 0}^{N} π^* cᵢ₊₁ ⌣ a^{N - i}` exactly when they are the Stiefel–Whitney classes
`w_{i + 1}(E)`. -/
theorem singularCohomologyPow_modTwoLineClass_eq_sum_iff {N : ℕ} (hN : finrank ℝ F = N + 1)
    (c : ∀ i : Fin (N + 1), (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) (i + 1)) :
    TopCat.singularCohomologyPow (modTwoLineClass F E V) (N + 1) (mul_one _) =
        ∑ i : Fin (N + 1), (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))).singularCup
          (ZMod 2) (λ_ _).inv (λ_ _).hom (i + 1) (N - i) (N + 1) (by omega)
          (TopCat.singularCohomologyMap (projHom ℝ F E V) (i + 1) (c i))
          (TopCat.singularCohomologyPow (modTwoLineClass F E V) (N - i) (mul_one _)) ↔
      ∀ i : Fin (N + 1), c i = stiefelWhitneyClass F E V (i + 1) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · -- Both families are the coordinates of `a^{N + 1}`, which the Leray–Hirsch map determines.
    have hv : lerayHirschVector c = lerayHirschCoordinates F E V hN :=
      (lerayHirsch_singularCohomologyPow_modTwoLineClass_bijective (E := E) (V := V) hN
        (N + 1)).1
        (by rw [lerayHirsch_lerayHirschVector, ← h, lerayHirsch_lerayHirschCoordinates])
    rw [← lerayHirschVector_apply c i, hv, lerayHirschCoordinates_lerayHirschIndex]
  · rw [singularCohomologyPow_modTwoLineClass_eq_sum hN]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]

/-- **The positive Stiefel–Whitney classes all vanish exactly when `a^{N + 1} = 0`**, for a real
vector bundle of rank `N + 1` over a compact base and the line class `a` of its projectivization. -/
theorem singularCohomologyPow_modTwoLineClass_eq_zero_iff {N : ℕ} (hN : finrank ℝ F = N + 1) :
    TopCat.singularCohomologyPow (modTwoLineClass F E V) (N + 1) (mul_one _) = 0 ↔
      ∀ i : Fin (N + 1), stiefelWhitneyClass F E V (i + 1) = 0 := by
  have h := singularCohomologyPow_modTwoLineClass_eq_sum_iff (E := E) (V := V) hN fun _ ↦ 0
  simp only [map_zero, LinearMap.zero_apply, Finset.sum_const_zero] at h
  exact h.trans (forall_congr' fun _ ↦ eq_comm)

/-! ### The projective relation in the cohomology ring -/

section RingRelation

variable (F E V) in
/-- **The projective relation of `E` in a cohomology ring.** For `E` of rank `n`, a map
`g : Y → B` and a class `α ∈ H¹(Y; 𝔽₂)`, the class `∑_{i ≤ n} g^* wᵢ(E) αⁿ⁻ⁱ` of the mod `2`
cohomology ring of `Y`. For the projection `π : P(E) → B` and the line class `a` it vanishes
(`TauCeti.stiefelWhitneyRelation_projHom_modTwoLineClass`), which over `𝔽₂` is the projective
relation `aⁿ = ∑_{i = 1}^{n} π^* wᵢ(E) aⁿ⁻ⁱ`. -/
def stiefelWhitneyRelation {Y : TopCat.{0}} (g : Y ⟶ TopCat.of B)
    (α : Y.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 1) :
    ⨁ n, (Y.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type) :=
  ∑ i ∈ Finset.range (finrank ℝ F + 1),
    TopCat.singularCohomologyAlgHom g (DirectSum.of _ i (stiefelWhitneyClass F E V i)) *
      DirectSum.of _ 1 α ^ (finrank ℝ F - i)

/-- The projective relation of `E` transported along `g` and evaluated at `α` is
`∑_{i ≤ n} g^* wᵢ(E) αⁿ⁻ⁱ`. -/
theorem stiefelWhitneyRelation_def {Y : TopCat.{0}} (g : Y ⟶ TopCat.of B)
    (α : Y.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 1) :
    stiefelWhitneyRelation F E V g α =
      ∑ i ∈ Finset.range (finrank ℝ F + 1),
        TopCat.singularCohomologyAlgHom g (DirectSum.of _ i (stiefelWhitneyClass F E V i)) *
          DirectSum.of _ 1 α ^ (finrank ℝ F - i) :=
  (rfl)

/-- **Naturality of the projective relation.** Pulled back along `f : Z → Y`, the relation
transported along `g : Y → B` and evaluated at `α` is the relation transported along `f ≫ g` and
evaluated at `f^* α`. -/
theorem singularCohomologyAlgHom_stiefelWhitneyRelation {Y Z : TopCat.{0}} (f : Z ⟶ Y)
    (g : Y ⟶ TopCat.of B)
    (α : Y.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 1) :
    TopCat.singularCohomologyAlgHom f (stiefelWhitneyRelation F E V g α) =
      stiefelWhitneyRelation F E V (f ≫ g) (TopCat.singularCohomologyMap f 1 α) := by
  simp only [stiefelWhitneyRelation_def, map_sum, map_mul, map_pow,
    TopCat.singularCohomologyAlgHom_of, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply]

omit [CompactSpace B] in
/-- The mod `2` cohomology ring of the projectivization of a bundle of rank zero, which is empty,
is trivial. -/
private theorem subsingleton_singularCohomology_of_finrank_eq_zero (hF : finrank ℝ F = 0) :
    Subsingleton (⨁ n, ((TopCat.of (TotalSpace (ℙ ℝ V)
      (ProjectiveBundle ℝ F E V))).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) := by
  have : IsEmpty (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))) :=
    isEmpty_totalSpace_of_finrank_eq_zero hF
  refine ⟨fun x y ↦ DirectSum.ext fun n ↦ ?_⟩
  have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty
    (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
    (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))) n)
  exact Subsingleton.elim _ _

/-- **The projective relation in the cohomology ring.** For `E` of rank `N + 1`, classes
`cᵢ₊₁ ∈ Hⁱ⁺¹(B; 𝔽₂)` satisfy `a^{N + 1} = ∑_{i ≤ N} π^* cᵢ₊₁ a^{N - i}` in the mod `2` cohomology
ring of `P(E)` exactly when they are the Stiefel–Whitney classes `w_{i + 1}(E)`: the form of
`TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum_iff` in the cohomology ring. -/
theorem of_modTwoLineClass_pow_eq_sum_iff {N : ℕ} (hN : finrank ℝ F = N + 1)
    (c : ∀ i : Fin (N + 1), (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) (i + 1)) :
    DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N + 1) =
        ∑ i : Fin (N + 1), TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
          (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
            (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) (i + 1) (c i)) *
            DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N - i) ↔
      ∀ i : Fin (N + 1), c i = stiefelWhitneyClass F E V (i + 1) := by
  rw [← singularCohomologyPow_modTwoLineClass_eq_sum_iff hN c,
    ← (DirectSum.of_injective (β := fun n ↦ ((TopCat.of (TotalSpace (ℙ ℝ V)
      (ProjectiveBundle ℝ F E V))).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) (N + 1)).eq_iff, map_sum,
    TopCat.of_singularCohomologyPow]
  simp only [TopCat.of_singularCup, TopCat.of_singularCohomologyPow,
    TopCat.singularCohomologyAlgHom_of]

omit [CompactSpace B] in
/-- For `E` of rank `N + 1`, the sum `∑_{k ≤ N + 1} π^* dₖ a^{N + 1 - k}` splits off its term
`π^* d₀ a^{N + 1}`, leaving the sum `∑_{i ≤ N} π^* d_{i + 1} a^{N - i}` of the projective
relation. -/
private theorem sum_range_eq_add_sum_fin {N : ℕ}
    (d : ∀ k, (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) k) :
    ∑ k ∈ Finset.range (N + 1 + 1), TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
        (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
          (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) k (d k)) *
          DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N + 1 - k) =
      ∑ i : Fin (N + 1), TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
          (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
            (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) (i + 1) (d (i + 1))) *
            DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N - i) +
        TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
            (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
              (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) 0 (d 0)) *
          DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N + 1) := by
  rw [Finset.sum_range_succ', Nat.sub_zero, Finset.sum_range]
  simp only [Nat.add_sub_add_right]

/-- **The projective relation of `E` vanishes.** In the mod `2` cohomology ring of `P(E)`,
`∑_{i ≤ n} π^* wᵢ(E) aⁿ⁻ⁱ = 0`: over `𝔽₂` this is the projective relation
`aⁿ = ∑_{i = 1}^{n} π^* wᵢ(E) aⁿ⁻ⁱ`. -/
theorem stiefelWhitneyRelation_projHom_modTwoLineClass :
    stiefelWhitneyRelation F E V (projHom ℝ F E V) (modTwoLineClass F E V) = 0 := by
  rcases Nat.eq_zero_or_pos (finrank ℝ F) with hF | hF
  · exact (subsingleton_singularCohomology_of_finrank_eq_zero hF).elim _ _
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero hF.ne'
  rw [stiefelWhitneyRelation_def, hN, sum_range_eq_add_sum_fin, stiefelWhitneyClass_zero,
    ← TopCat.one_singularCohomology, map_one, one_mul,
    (of_modTwoLineClass_pow_eq_sum_iff (E := E) (V := V) hN _).2 fun _ ↦ rfl,
    TopCat.singularCohomology_add_self_eq_zero_of_two_eq_zero _ (by decide)]

/-- **The projective relation of `E` is the only one.** If classes `dₖ ∈ Hᵏ(B; 𝔽₂)` with `d₀ = 1`
satisfy `∑_{k ≤ n} π^* dₖ aⁿ⁻ᵏ = 0` in the mod `2` cohomology ring of `P(E)`, for `E` of rank `n`,
then `dₖ = wₖ(E)` for `1 ≤ k ≤ n`. -/
theorem eq_stiefelWhitneyClass_of_sum_eq_zero
    (d : ∀ k, (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) k)
    (h0 : DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) 0 (d 0) = 1)
    (h : ∑ k ∈ Finset.range (finrank ℝ F + 1), TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
      (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
        (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) k (d k)) *
        DirectSum.of _ 1 (modTwoLineClass F E V) ^ (finrank ℝ F - k) = 0)
    {k : ℕ} (hk₀ : k ≠ 0) (hk : k ≤ finrank ℝ F) :
    d k = stiefelWhitneyClass F E V k := by
  obtain ⟨N, hN⟩ : ∃ N, finrank ℝ F = N + 1 := ⟨finrank ℝ F - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine (of_modTwoLineClass_pow_eq_sum_iff (E := E) (V := V) hN fun i ↦ d (i + 1)).1 ?_
    ⟨j, by omega⟩
  rw [hN, sum_range_eq_add_sum_fin, h0, map_one, one_mul] at h
  rw [eq_neg_of_add_eq_zero_right h, neg_eq_iff_add_eq_zero.2
    (TopCat.singularCohomology_add_self_eq_zero_of_two_eq_zero _ (by decide) _)]

end RingRelation

/-- **The first Stiefel–Whitney class of a line bundle.** For a real line bundle `E` over a compact
base, the projection `π : P(E) → B` pulls `w₁(E)` back to the line class `a` of `P(E)`, the mod `2`
Euler class of its tautological line bundle, whose fibres are the fibres of `E`. -/
theorem singularCohomologyMap_projHom_stiefelWhitneyClass_one (h : finrank ℝ F = 1) :
    TopCat.singularCohomologyMap (projHom ℝ F E V) 1 (stiefelWhitneyClass F E V 1) =
      modTwoLineClass F E V := by
  have := singularCohomologyPow_modTwoLineClass_eq_sum (E := E) (V := V) (N := 0) h
  rw [Fin.sum_univ_one, TopCat.singularCohomologyPow_one] at this
  rw [this]
  exact ((TopCat.of _).singularCup_singularCohomologyZeroOne_right _ _).symm.trans
    (congrArg _ (TopCat.singularCohomologyPow_zero _).symm)

/-- **A line bundle with a nowhere-vanishing section has `w₁ = 0`.** For a real line bundle `E`
over a compact base with a continuous section `s` without zeros, such as the trivial line bundle,
the line class of `P(E)` vanishes
(`TauCeti.ProjectiveBundle.modTwoLineClass_eq_zero_of_forall_ne_zero`), and the projection
`P(E) → B` is injective on cohomology. -/
theorem stiefelWhitneyClass_one_eq_zero_of_forall_ne_zero (h : finrank ℝ F = 1) {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) (hs₀ : ∀ b, s b ≠ 0) :
    stiefelWhitneyClass F E V 1 = 0 := by
  refine injective_singularCohomologyMap_projHom (V := V) (N := 0) h (modTwoLineClass F E V)
    span_singularCohomologyMap_fiberι_modTwoLineClass_eq_top 1 ?_
  rw [singularCohomologyMap_projHom_stiefelWhitneyClass_one h, map_zero,
    modTwoLineClass_eq_zero_of_forall_ne_zero h hs hs₀]

/-! ### Naturality -/

section Naturality

variable {B' : Type} [TopologicalSpace B'] [CompactSpace B'] {F' : Type}
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : B' → Type} [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  [VectorBundle ℝ F' E'] [ContinuousFiberNorm F' E'] [FiniteDimensional ℝ F']
  [Fact (finrank ℝ V = finrank ℝ F')]

/-- **Naturality of the Stiefel–Whitney classes.** Let `g : B' → B` be a continuous map of compact
spaces and `Φ b : E' b ≃ₗᵢ E (g b)` linear isometric equivalences of the fibres, continuous as a
map of total spaces. Then `g^* wᵢ(E) = wᵢ(E')` for every `i`.

The map of projectivizations induced by `Φ` lies over `g` and pulls the line class of `P(E)` back to
that of `P(E')` (`TauCeti.ProjectiveBundle.singularCohomologyMap_map_modTwoLineClass`), so it
carries the projective relation of `E` to a relation of the same form for `E'` with coefficients
`g^* wᵢ(E)`; these coefficients are the Stiefel–Whitney classes of `E'`
(`TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum_iff`). -/
theorem singularCohomologyMap_stiefelWhitneyClass {g : C(B', B)} {Φ : ∀ b, E' b ≃ₗᵢ[ℝ] E (g b)}
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F (g x.proj) (Φ x.proj x.snd))
    (i : ℕ) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) i (stiefelWhitneyClass F E V i) =
      stiefelWhitneyClass F' E' V i := by
  have hFF : finrank ℝ F' = finrank ℝ F :=
    (Fact.out : finrank ℝ V = finrank ℝ F').symm.trans Fact.out
  rcases i with _ | i
  · rw [stiefelWhitneyClass_zero, stiefelWhitneyClass_zero,
      TauCeti.singularCohomologyMap_singularCohomologyZeroOne]
  by_cases hi : i + 1 ≤ finrank ℝ F
  swap
  · rw [stiefelWhitneyClass_eq_zero_of_finrank_lt (by omega),
      stiefelWhitneyClass_eq_zero_of_finrank_lt (by omega), map_zero]
  obtain ⟨N, hN⟩ : ∃ N, finrank ℝ F = N + 1 := ⟨finrank ℝ F - 1, by omega⟩
  let m : TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F' E' V)) ⟶
      TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V)) :=
    TopCat.ofHom ⟨ProjectiveBundle.map F F' V g Φ, ProjectiveBundle.continuous_map g Φ hΦ⟩
  -- The map of projectivizations lies over `g`.
  have hm : m ≫ projHom ℝ F E V = projHom ℝ F' E' V ≫ TopCat.ofHom g := rfl
  refine (singularCohomologyPow_modTwoLineClass_eq_sum_iff (E := E') (V := V) (hFF.trans hN)
    (fun j ↦ TopCat.singularCohomologyMap (TopCat.ofHom g) (j + 1)
      (stiefelWhitneyClass F E V (j + 1)))).1 ?_ ⟨i, by omega⟩
  -- Pull the projective relation of `E` back along the map of projectivizations.
  have h := congrArg (TopCat.singularCohomologyMap m (N + 1))
    (singularCohomologyPow_modTwoLineClass_eq_sum (E := E) (V := V) hN)
  rw [TopCat.singularCohomologyMap_singularCohomologyPow,
    ProjectiveBundle.singularCohomologyMap_map_modTwoLineClass hΦ, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TopCat.singularCup_naturality, TopCat.singularCohomologyMap_singularCohomologyPow,
    ProjectiveBundle.singularCohomologyMap_map_modTwoLineClass hΦ, ← ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp, hm, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply]

/-- **Isomorphic bundles have the same Stiefel–Whitney classes.** For linear isometric equivalences
`Φ b : E' b ≃ₗᵢ E b` of the fibres of two bundles over the same compact base, continuous as a map of
total spaces, `wᵢ(E') = wᵢ(E)` for every `i`. -/
theorem stiefelWhitneyClass_eq_of_linearIsometryEquiv {E' : B → Type}
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    [ContinuousFiberNorm F' E'] {Φ : ∀ b, E' b ≃ₗᵢ[ℝ] E b}
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F x.proj (Φ x.proj x.snd))
    (i : ℕ) : stiefelWhitneyClass F' E' V i = stiefelWhitneyClass F E V i := by
  rw [← singularCohomologyMap_stiefelWhitneyClass (g := ContinuousMap.id B) hΦ i]
  exact congrArg (· (stiefelWhitneyClass F E V i)) (TopCat.singularCohomologyMap_id _ i)

omit [Fact (finrank ℝ V = finrank ℝ F')] in
/-- **Stiefel–Whitney classes of a pullback.** For a continuous map `g : B' → B` of compact spaces,
`wᵢ(g^* E) = g^* wᵢ(E)` for every `i`: the fibres of `g^* E` are those of `E`, and the canonical
map `g^* E → E` is continuous on total spaces. -/
@[simp]
theorem stiefelWhitneyClass_pullback (g : C(B', B)) (i : ℕ) :
    stiefelWhitneyClass F ((g : B' → B) *ᵖ E) V i =
      TopCat.singularCohomologyMap (TopCat.ofHom g) i (stiefelWhitneyClass F E V i) :=
  (singularCohomologyMap_stiefelWhitneyClass (E' := (g : B' → B) *ᵖ E)
    (Φ := fun b ↦ LinearIsometryEquiv.refl ℝ (E (g b)))
    (Pullback.continuous_lift F E g) i).symm

end Naturality

/-- **The Stiefel–Whitney classes of a trivial bundle vanish in positive degrees.** The trivial
bundle `B × F` over a compact space is the pullback of the bundle `F` over a point along the
constant map, so its classes are pulled back from the cohomology of a point, which vanishes in
positive degrees. -/
theorem stiefelWhitneyClass_trivial_eq_zero (B : Type) [TopologicalSpace B] [CompactSpace B]
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fact (finrank ℝ V = finrank ℝ F)] {i : ℕ} (hi : i ≠ 0) :
    stiefelWhitneyClass F (Trivial B F) V i = 0 := by
  have hΦ : Continuous fun x : TotalSpace F (Trivial B F) ↦
      TotalSpace.mk' F (E := Trivial Unit F) (ContinuousMap.const B () x.proj)
        (LinearIsometryEquiv.refl ℝ F x.snd) :=
    (Trivial.isInducing_toProd Unit F).continuous_iff.2
      (continuous_const.prodMk (continuous_snd.comp (Trivial.isInducing_toProd B F).continuous))
  rw [← singularCohomologyMap_stiefelWhitneyClass (E := Trivial Unit F) (E' := Trivial B F)
    (g := ContinuousMap.const B ()) (Φ := fun _ ↦ LinearIsometryEquiv.refl ℝ F) hΦ i]
  have : Unique (TopCat.of Unit) := inferInstanceAs (Unique Unit)
  have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_point
    (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
    (TopCat.of Unit) hi)
  rw [Subsingleton.elim (stiefelWhitneyClass F (Trivial Unit F) V i) 0, map_zero]

/-- **A bundle with a continuous orthonormal frame has vanishing Stiefel–Whitney classes in
positive degrees.** If linear isometric equivalences `Φ b : E b ≃ₗᵢ F'` onto a fixed inner product
space `F'` vary continuously on the total space, then `wᵢ(E) = 0` for `i ≠ 0`: the bundle is
isometric to the trivial bundle `B × F'`, whose classes vanish in positive degrees. -/
theorem stiefelWhitneyClass_eq_zero_of_linearIsometryEquiv {F' : Type} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] (Φ : ∀ b, E b ≃ₗᵢ[ℝ] F')
    (hΦ : Continuous fun v : TotalSpace F E ↦ Φ v.proj v.snd) {i : ℕ} (hi : i ≠ 0) :
    stiefelWhitneyClass F E V i = 0 := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b⟩⟩
  · exact (ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty
      (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
      (TopCat.of B) i)).elim _ _
  -- The fibres of `E` have the dimension of both `F` and `F'`.
  have : Fact (finrank ℝ V = finrank ℝ F') :=
    ⟨(Fact.out : finrank ℝ V = finrank ℝ F).trans
      (((trivializationAt F E b).continuousLinearEquivAt ℝ b
        (mem_baseSet_trivializationAt F E b)).toLinearEquiv.finrank_eq.symm.trans
        (Φ b).toLinearEquiv.finrank_eq)⟩
  have hΦ' : Continuous fun v : TotalSpace F E ↦
      TotalSpace.mk' F' (E := Trivial B F') v.proj (Φ v.proj v.snd) :=
    (Trivial.isInducing_toProd B F').continuous_iff.2 ((FiberBundle.continuous_proj F E).prodMk hΦ)
  rw [stiefelWhitneyClass_eq_of_linearIsometryEquiv (E := Trivial B F') (Φ := Φ) hΦ' i,
    stiefelWhitneyClass_trivial_eq_zero B F' hi]

end TauCeti
