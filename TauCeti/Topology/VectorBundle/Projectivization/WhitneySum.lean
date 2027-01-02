/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.DirectSum
public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative

/-!
# The Whitney sum formula for Stiefel–Whitney classes

Let `E₁` and `E₂` be real vector bundles with fibre inner products over a space `B`, of
ranks `n₁` and `n₂`, and `E₁ ⊕ E₂` their orthogonal direct sum `TauCeti.HermitianSum ℝ E₁ E₂`. The
**Whitney sum formula** says that for every `k`

`wₖ(E₁ ⊕ E₂) = ∑_{i = 0}^{k} wᵢ(E₁) ⌣ wₖ₋ᵢ(E₂)`

in `Hᵏ(B; 𝔽₂)` (`TauCeti.stiefelWhitneyClass_hermitianSum`); in terms of the total classes
`w = 1 + w₁ + w₂ + ⋯`, it reads `w(E₁ ⊕ E₂) = w(E₁) w(E₂)`.

The proof is Hatcher's. Let `π : P(E₁ ⊕ E₂) → B` be the projection and `a` the line class of
`P(E₁ ⊕ E₂)`. In the mod `2` cohomology ring of `P(E₁ ⊕ E₂)`, which is commutative, consider

`ω₁ = ∑_{i ≤ n₁} π^* wᵢ(E₁) a^{n₁ - i}` and `ω₂ = ∑_{j ≤ n₂} π^* wⱼ(E₂) a^{n₂ - j}`.

The inclusion `P(E₁) → P(E₁ ⊕ E₂)` pulls `a` back to the line class of `P(E₁)` and lies over the
identity of `B`, so it pulls `ω₁` back to the projective relation of `E₁`, which is `0`
(over `𝔽₂`, `a^{n₁} = ∑_{i ≥ 1} π^* wᵢ(E₁) a^{n₁ - i}` says exactly that this sum vanishes). Hence
`ω₁` vanishes on the open set of lines with a nonzero first component, which deforms onto `P(E₁)`
(`TauCeti.ProjectiveBundle.singularCohomologyMap_lineFstNeZero_eq_zero`); likewise `ω₂` vanishes
on the lines with a nonzero second component. These two open sets cover `P(E₁ ⊕ E₂)`, so
`ω₁ ω₂ = 0` (`TopCat.singularCohomology_mul_eq_zero_of_union_eq_univ`). Expanding the product,

`0 = ω₁ ω₂ = ∑_{k ≤ n₁ + n₂} π^* (∑_{i + j = k} wᵢ(E₁) wⱼ(E₂)) a^{n₁ + n₂ - k}`,

a monic relation of degree `n₁ + n₂` for `a`, and the projective relation of `E₁ ⊕ E₂` is the
only one (`TauCeti.eq_stiefelWhitneyClass_of_sum_eq_zero`).

## Main results

* `TauCeti.stiefelWhitneyClass_hermitianSum`: the Whitney sum formula
  `wₖ(E₁ ⊕ E₂) = ∑_{i = 0}^{k} wᵢ(E₁) ⌣ wₖ₋ᵢ(E₂)`.
* `TauCeti.stiefelWhitneyClass_hermitianSum_of_finrank_eq`: the top class of a Whitney sum,
  `w_{n₁ + n₂}(E₁ ⊕ E₂) = w_{n₁}(E₁) ⌣ w_{n₂}(E₂)`.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1, the proof of Theorem 3.1 (its Whitney sum formula for Stiefel–Whitney classes).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §4, Axiom 3 (the Whitney product theorem).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module DirectSum
open scoped LinearAlgebra.Projectivization

namespace TauCeti

open ProjectiveBundle

variable {B : Type} [TopologicalSpace B]

/-! ### The Whitney sum formula -/

section WhitneySum

variable {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {E₁ : B → Type} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℝ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [ContinuousFiberNorm F₁ E₁]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {E₂ : B → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  [ContinuousFiberNorm F₂ E₂]
  {V₁ : Type} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [FiniteDimensional ℝ V₁] [Fact (finrank ℝ V₁ = finrank ℝ F₁)]
  {V₂ : Type} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
  [FiniteDimensional ℝ V₂] [Fact (finrank ℝ V₂ = finrank ℝ F₂)]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ (F₁ × F₂))]

/-- **The relations of the summands have zero product.** In the mod `2` cohomology ring of
`P(E₁ ⊕ E₂)`, with line class `a` and projection `π`, the product of
`∑_{i ≤ n₁} π^* wᵢ(E₁) a^{n₁ - i}` and `∑_{j ≤ n₂} π^* wⱼ(E₂) a^{n₂ - j}` vanishes: the first
vanishes on the lines with a nonzero first component and the second on the lines with a nonzero
second component, which cover `P(E₁ ⊕ E₂)`. -/
private theorem relation_mul_relation_eq_zero :
    stiefelWhitneyRelation F₁ E₁ V₁ (projHom ℝ (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V)
        (modTwoLineClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) *
      stiefelWhitneyRelation F₂ E₂ V₂ (projHom ℝ (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V)
        (modTwoLineClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) = 0 := by
  refine TopCat.singularCohomology_mul_eq_zero_of_union_eq_univ isOpen_lineFstNeZero
    isOpen_lineSndNeZero lineFstNeZero_union_lineSndNeZero
    (fun n ↦ singularCohomologyMap_lineFstNeZero_eq_zero (V₁ := V₁) ?_)
    (fun n ↦ singularCohomologyMap_lineSndNeZero_eq_zero (V₂ := V₂) ?_)
  · -- The inclusion `P(E₁) → P(E₁ ⊕ E₂)` lies over `B` and pulls the line class back to the line
    -- class, so it pulls the relation of `E₁` back to the relation of `E₁` in `P(E₁)`.
    rw [← TopCat.singularCohomologyAlgHom_apply, singularCohomologyAlgHom_stiefelWhitneyRelation,
      singularCohomologyMap_inl_modTwoLineClass]
    exact congrArg (· n)
      (stiefelWhitneyRelation_projHom_modTwoLineClass (F := F₁) (E := E₁) (V := V₁))
  · rw [← TopCat.singularCohomologyAlgHom_apply, singularCohomologyAlgHom_stiefelWhitneyRelation,
      singularCohomologyMap_inr_modTwoLineClass]
    exact congrArg (· n)
      (stiefelWhitneyRelation_projHom_modTwoLineClass (F := F₂) (E := E₂) (V := V₂))

/-- **Expanding the product of the relations.** In the mod `2` cohomology ring of `P(E₁ ⊕ E₂)`,
which is commutative, the product of the relations of `E₁` and `E₂` is
`∑_{k ≤ n₁ + n₂} π^* (∑_{i ≤ k} wᵢ(E₁) w_{k - i}(E₂)) a^{n₁ + n₂ - k}`. -/
private theorem relation_mul_relation :
    stiefelWhitneyRelation F₁ E₁ V₁ (projHom ℝ (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V)
        (modTwoLineClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) *
      stiefelWhitneyRelation F₂ E₂ V₂ (projHom ℝ (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V)
        (modTwoLineClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) =
      ∑ k ∈ Finset.range (finrank ℝ (F₁ × F₂) + 1),
        TopCat.singularCohomologyAlgHom (projHom ℝ (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V)
          (∑ i ∈ Finset.range (k + 1),
            DirectSum.of (ModTwoCohomology (TopCat.of B)) i (stiefelWhitneyClass F₁ E₁ V₁ i) *
              DirectSum.of (ModTwoCohomology (TopCat.of B)) (k - i)
                (stiefelWhitneyClass F₂ E₂ V₂ (k - i))) *
          DirectSum.of _ 1 (modTwoLineClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) ^
            (finrank ℝ (F₁ × F₂) - k) := by
  let := TopCat.singularCohomologyCommRingOfTwoEqZero (k := ZMod 2)
    (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V)))
    (by decide)
  rw [stiefelWhitneyRelation_def, stiefelWhitneyRelation_def, Module.finrank_prod]
  simp only [map_sum, map_mul]
  exact sum_range_mul_pow_sub_mul_sum_range_mul_pow_sub _
    (fun i hi ↦ by rw [stiefelWhitneyClass_eq_zero_of_finrank_lt hi, map_zero, map_zero])
    (fun j hj ↦ by rw [stiefelWhitneyClass_eq_zero_of_finrank_lt hj, map_zero, map_zero])

/-- **The Whitney sum formula for Stiefel–Whitney classes.** For real vector bundles `E₁` and `E₂`
with fibre inner products over a space `B`, the Stiefel–Whitney classes of their orthogonal
direct sum are

`wₖ(E₁ ⊕ E₂) = ∑_{i = 0}^{k} wᵢ(E₁) ⌣ wₖ₋ᵢ(E₂)`

in `Hᵏ(B; 𝔽₂)`, for every `k`; that is, `w(E₁ ⊕ E₂) = w(E₁) w(E₂)` for the total classes
`w = 1 + w₁ + w₂ + ⋯`. -/
theorem stiefelWhitneyClass_hermitianSum (k : ℕ) :
    stiefelWhitneyClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V k =
      ∑ i : Fin (k + 1), (TopCat.of B).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom i (k - i) k
        (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))
        (stiefelWhitneyClass F₁ E₁ V₁ i) (stiefelWhitneyClass F₂ E₂ V₂ (k - i)) := by
  -- `d j` is the right side of the formula in degree `j`; in the cohomology ring of `B` it is
  -- `∑_{i ≤ j} wᵢ(E₁) w_{j - i}(E₂)`.
  let d : ∀ j, ModTwoCohomology (TopCat.of B) j := fun j ↦
    ∑ i : Fin (j + 1), (TopCat.of B).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom i (j - i) j
      (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))
      (stiefelWhitneyClass F₁ E₁ V₁ i) (stiefelWhitneyClass F₂ E₂ V₂ (j - i))
  suffices h : stiefelWhitneyClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V k = d k from h
  have hof : ∀ j, DirectSum.of (ModTwoCohomology (TopCat.of B)) j (d j) =
      ∑ i ∈ Finset.range (j + 1),
        DirectSum.of (ModTwoCohomology (TopCat.of B)) i (stiefelWhitneyClass F₁ E₁ V₁ i) *
          DirectSum.of (ModTwoCohomology (TopCat.of B)) (j - i)
            (stiefelWhitneyClass F₂ E₂ V₂ (j - i)) := fun j ↦ by
    simp only [d, map_sum, TopCat.of_singularCup]
    rw [Finset.sum_range]
  -- In degree `0` both sides are `1`.
  have h0 : ∑ i ∈ Finset.range (0 + 1),
      DirectSum.of (ModTwoCohomology (TopCat.of B)) i (stiefelWhitneyClass F₁ E₁ V₁ i) *
        DirectSum.of (ModTwoCohomology (TopCat.of B)) (0 - i)
          (stiefelWhitneyClass F₂ E₂ V₂ (0 - i)) = 1 := by
    rw [zero_add, Finset.sum_range_one, Nat.sub_self, stiefelWhitneyClass_zero,
      stiefelWhitneyClass_zero, ← TopCat.one_singularCohomology, one_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · apply DirectSum.of_injective (β := ModTwoCohomology (TopCat.of B)) 0
    rw [hof, h0, stiefelWhitneyClass_zero, TopCat.one_singularCohomology]
  by_cases hk : k ≤ finrank ℝ (F₁ × F₂)
  · -- In degrees `1 ≤ k ≤ n₁ + n₂` the classes on the right satisfy the projective relation of
    -- `E₁ ⊕ E₂`, which characterizes its Stiefel–Whitney classes.
    refine (eq_stiefelWhitneyClass_of_sum_eq_zero d (by rw [hof, h0]) ?_ hk₀.ne' hk).symm
    simp only [hof]
    rw [← relation_mul_relation]
    exact relation_mul_relation_eq_zero
  · -- Above the rank `n₁ + n₂` both sides vanish: each term has `i > n₁` or `k - i > n₂`.
    rw [Module.finrank_prod, not_le] at hk
    rw [stiefelWhitneyClass_eq_zero_of_finrank_lt (by rw [Module.finrank_prod]; omega)]
    apply DirectSum.of_injective (β := ModTwoCohomology (TopCat.of B)) k
    rw [hof, map_zero]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rcases le_or_gt i (finrank ℝ F₁) with hi | hi
    · rw [stiefelWhitneyClass_eq_zero_of_finrank_lt (F := F₂) (by omega), map_zero, mul_zero]
    · rw [stiefelWhitneyClass_eq_zero_of_finrank_lt hi, map_zero, zero_mul]

/-- **The top Stiefel–Whitney class of a Whitney sum.** If `E₁` and `E₂` have ranks `p` and `q`,
then `w_{p + q}(E₁ ⊕ E₂) = w_p(E₁) ⌣ w_q(E₂)`: in the Whitney sum formula every other term has a
factor `wᵢ(E₁)` with `i > p` or `wⱼ(E₂)` with `j > q`, which vanishes. -/
theorem stiefelWhitneyClass_hermitianSum_of_finrank_eq {p q n : ℕ} (hp : finrank ℝ F₁ = p)
    (hq : finrank ℝ F₂ = q) (h : p + q = n) :
    stiefelWhitneyClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V n =
      (TopCat.of B).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom p q n h
        (stiefelWhitneyClass F₁ E₁ V₁ p) (stiefelWhitneyClass F₂ E₂ V₂ q) := by
  obtain rfl : q = n - p := by omega
  rw [stiefelWhitneyClass_hermitianSum (V₁ := V₁) (V₂ := V₂),
    Fintype.sum_eq_single ⟨p, by omega⟩]
  intro i hi
  have hi : (i : ℕ) ≠ p := Fin.val_ne_of_ne hi
  rcases Nat.lt_or_gt_of_ne hi with hi | hi
  · rw [stiefelWhitneyClass_eq_zero_of_finrank_lt (F := F₂) (by omega), map_zero]
  · rw [stiefelWhitneyClass_eq_zero_of_finrank_lt (F := F₁) (by omega), LinearMap.map_zero₂]

end WhitneySum

end TauCeti
