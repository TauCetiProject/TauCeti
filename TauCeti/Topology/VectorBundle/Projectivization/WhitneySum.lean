/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.DirectSum
public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney

/-!
# The Whitney sum formula for Stiefel–Whitney classes

Let `E₁` and `E₂` be real vector bundles with fibre inner products over a compact base `B`, of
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
`ω₁ ⌣ ω₂ = 0` (`TopCat.singularCup_eq_zero_of_union_eq_univ`). Expanding the product,

`0 = ω₁ ω₂ = ∑_{k ≤ n₁ + n₂} π^* (∑_{i + j = k} wᵢ(E₁) wⱼ(E₂)) a^{n₁ + n₂ - k}`,

a monic relation of degree `n₁ + n₂` for `a`, and the projective relation of `E₁ ⊕ E₂` is the
only one (`TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum_iff`).

## Main results

* `TauCeti.stiefelWhitneyClass_hermitianSum`: the Whitney sum formula
  `wₖ(E₁ ⊕ E₂) = ∑_{i = 0}^{k} wᵢ(E₁) ⌣ wₖ₋ᵢ(E₂)`.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1, the proof of the Whitney sum formula for Stiefel–Whitney classes (Theorem 3.2).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §4, Axiom 3 (the Whitney product theorem).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module DirectSum
open scoped LinearAlgebra.Projectivization

namespace TauCeti

open ProjectiveBundle

/-- The product of `∑_{i ≤ m₁} fᵢ A^{m₁ - i}` and `∑_{j ≤ m₂} gⱼ A^{m₂ - j}`, for coefficients
vanishing above `m₁` and `m₂`, is `∑_{k ≤ m₁ + m₂} (∑_{i ≤ k} fᵢ g_{k - i}) A^{m₁ + m₂ - k}`: the
product of two polynomials, written with their coefficients in reverse order. -/
private theorem sum_mul_pow_sub_mul_sum_mul_pow_sub {R : Type*} [CommSemiring R] (A : R)
    {m₁ m₂ : ℕ} {f g : ℕ → R} (hf : ∀ i, m₁ < i → f i = 0) (hg : ∀ j, m₂ < j → g j = 0) :
    (∑ i ∈ Finset.range (m₁ + 1), f i * A ^ (m₁ - i)) *
        (∑ j ∈ Finset.range (m₂ + 1), g j * A ^ (m₂ - j)) =
      ∑ k ∈ Finset.range (m₁ + m₂ + 1),
        (∑ i ∈ Finset.range (k + 1), f i * g (k - i)) * A ^ (m₁ + m₂ - k) := by
  -- Write the right side as a sum over the pairs `(i, k - i)`, then over the pairs `(i, j)` with
  -- `i + j ≤ m₁ + m₂`; both sides then agree on the pairs with `i ≤ m₁` and `j ≤ m₂`, and the
  -- other terms vanish.
  have h : ∀ k ∈ Finset.range (m₁ + m₂ + 1),
      (∑ i ∈ Finset.range (k + 1), f i * g (k - i)) * A ^ (m₁ + m₂ - k) =
        ∑ i ∈ Finset.range (k + 1), f i * g (k - i) * A ^ (m₁ + m₂ - (i + (k - i))) :=
    fun k _ ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 hi))]
  rw [Finset.sum_congr rfl h,
    Finset.sum_range_diag_flip (m₁ + m₂ + 1) fun i j ↦ f i * g j * A ^ (m₁ + m₂ - (i + j)),
    Finset.sum_mul_sum]
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans
    (Finset.sum_subset (fun i hi ↦ by simp at hi ⊢; omega) fun i _ hi ↦ ?_)
  · rw [Finset.mem_range] at hi
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      (Finset.sum_subset (fun j hj ↦ by simp at hj ⊢; omega) fun j _ hj ↦ ?_)
    · rw [Finset.mem_range] at hj
      rw [mul_mul_mul_comm, ← pow_add]
      congr 2
      omega
    · rw [Finset.mem_range, not_lt] at hj
      rw [hg j (by omega), mul_zero, zero_mul]
  · rw [Finset.mem_range, not_lt] at hi
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hf i (by omega), zero_mul, zero_mul]

/-- The mod `2` cohomology `Hⁿ(X; 𝔽₂)`, as a type. -/
private abbrev ModTwoCohomology (X : TopCat.{0}) (n : ℕ) : Type :=
  X.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n

/-- The mod `2` cohomology ring `H*(X; 𝔽₂) = ⨁ n, Hⁿ(X; 𝔽₂)`. -/
private abbrev ModTwoRing (X : TopCat.{0}) : Type :=
  ⨁ n, ModTwoCohomology X n

/-- The mod `2` cohomology ring is commutative. -/
private abbrev ModTwoRing.commRing (X : TopCat.{0}) : CommRing (ModTwoRing X) :=
  { (inferInstance : Ring (ModTwoRing X)) with
    mul_comm := X.singularCohomology_mul_comm_of_two_eq_zero (by decide) }

/-- A product of classes vanishing on the two sets of an open cover vanishes. -/
private theorem ModTwoRing.mul_eq_zero {X : TopCat.{0}} {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {x y : ModTwoRing X}
    (hx : ∀ n, TopCat.singularCohomologyMap (TopCat.ofHom ⟨((↑) : U → X), continuous_subtypeVal⟩)
      n (x n) = 0)
    (hy : ∀ n, TopCat.singularCohomologyMap (TopCat.ofHom ⟨((↑) : V → X), continuous_subtypeVal⟩)
      n (y n) = 0) :
    x * y = 0 := by
  classical
  rw [← DirectSum.sum_support_of x, ← DirectSum.sum_support_of y, Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  rw [TopCat.of_mul_of_singularCohomology,
    TopCat.singularCup_eq_zero_of_union_eq_univ _ _ _ hU hV hUV _ (hx p) (hy q), map_zero]

variable {B : Type} [TopologicalSpace B]

section Relation

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)]

variable (F E V) in
/-- The projective relation of `E`, of rank `n`, transported along `g : Y → B` and evaluated at
`α ∈ H¹(Y; 𝔽₂)`: the class `∑_{i ≤ n} g^* wᵢ(E) αⁿ⁻ⁱ` of the cohomology ring of `Y`. -/
private def relation [CompactSpace B] {Y : TopCat.{0}} (g : Y ⟶ TopCat.of B)
    (α : Y.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 1) : ModTwoRing Y :=
  ∑ i ∈ Finset.range (finrank ℝ F + 1),
    TopCat.singularCohomologyAlgHom g (DirectSum.of _ i (stiefelWhitneyClass F E V i)) *
      DirectSum.of _ 1 α ^ (finrank ℝ F - i)

/-- The relation is natural: pulled back along `f : Z → Y`, it is the relation transported along
`f ≫ g` and evaluated at `f^* α`. -/
private theorem singularCohomologyAlgHom_relation [CompactSpace B] {Y Z : TopCat.{0}}
    (f : Z ⟶ Y) (g : Y ⟶ TopCat.of B)
    (α : Y.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 1) :
    TopCat.singularCohomologyAlgHom f (relation F E V g α) =
      relation F E V (f ≫ g) (TopCat.singularCohomologyMap f 1 α) := by
  simp only [relation, map_sum, map_mul, map_pow, TopCat.singularCohomologyAlgHom_of,
    TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]

/-- A real projectivization of a bundle of rank zero is empty, so its mod `2` cohomology ring is
trivial. -/
private theorem subsingleton_modTwoRing_of_finrank_eq_zero (hF : finrank ℝ F = 0) :
    Subsingleton (ModTwoRing (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V)))) := by
  have : Subsingleton V := Module.finrank_zero_iff.1 ((Fact.out : finrank ℝ V = _).trans hF)
  have : IsEmpty (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))) :=
    ⟨fun y ↦ ((trivializationAt (ℙ ℝ V) (ProjectiveBundle ℝ F E V)
      y.proj).preimageSingletonHomeomorph (FiberBundle.mem_baseSet_trivializationAt' y.proj)
        ⟨y, rfl⟩).rep_ne_zero (Subsingleton.elim _ _)⟩
  refine ⟨fun x y ↦ DirectSum.ext fun n ↦ ?_⟩
  have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty
    (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
    (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))) n)
  exact Subsingleton.elim _ _

/-- The projective relation of `E` as a class of the cohomology ring of `P(E)`: for `E` of rank
`N + 1`, the class `a^{N + 1}` is the sum `∑_{i ≤ N} π^* w_{i + 1}(E) a^{N - i}`. -/
private theorem of_pow_modTwoLineClass_eq_sum [CompactSpace B] {N : ℕ} (hN : finrank ℝ F = N + 1)
    (c : ∀ i : Fin (N + 1), (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) (i + 1)) :
    DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N + 1) =
        ∑ i : Fin (N + 1), TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
          (DirectSum.of (ModTwoCohomology (TopCat.of B)) (i + 1) (c i)) *
            DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N - i) ↔
      ∀ i : Fin (N + 1), c i = stiefelWhitneyClass F E V (i + 1) := by
  rw [← singularCohomologyPow_modTwoLineClass_eq_sum_iff hN c,
    ← (DirectSum.of_injective (β := fun n ↦ ((TopCat.of (TotalSpace (ℙ ℝ V)
      (ProjectiveBundle ℝ F E V))).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) (N + 1)).eq_iff, map_sum,
    TopCat.of_singularCohomologyPow]
  simp only [TopCat.of_singularCup, TopCat.of_singularCohomologyPow,
    TopCat.singularCohomologyAlgHom_of]

/-- Over `𝔽₂` every class is killed by `2`. -/
private theorem ModTwoRing.add_self {X : TopCat.{0}} (x : ModTwoRing X) : x + x = 0 := by
  rw [← two_smul (ZMod 2), (by decide : (2 : ZMod 2) = 0), zero_smul]

/-- Over `𝔽₂` every class is its own negative. -/
private theorem ModTwoRing.neg_eq {X : TopCat.{0}} (x : ModTwoRing X) : -x = x :=
  neg_eq_iff_add_eq_zero.2 (ModTwoRing.add_self x)

/-- For `E` of rank `N + 1`, the sum `∑_{k ≤ N + 1} π^* dₖ a^{N + 1 - k}` splits off its term
`π^* d₀ a^{N + 1}`, leaving the sum `∑_{i ≤ N} π^* d_{i + 1} a^{N - i}` of the projective
relation. -/
private theorem sum_range_eq_add_sum_fin {N : ℕ}
    (d : ∀ k, (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) k) :
    ∑ k ∈ Finset.range (N + 1 + 1), TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
        (DirectSum.of (ModTwoCohomology (TopCat.of B)) k (d k)) *
          DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N + 1 - k) =
      ∑ i : Fin (N + 1), TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
          (DirectSum.of (ModTwoCohomology (TopCat.of B)) (i + 1) (d (i + 1))) *
            DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N - i) +
        TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
            (DirectSum.of (ModTwoCohomology (TopCat.of B)) 0 (d 0)) *
          DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N + 1) := by
  rw [Finset.sum_range_succ', Nat.sub_zero, Finset.sum_range]
  simp only [Nat.add_sub_add_right]

variable [CompactSpace B]

/-- **The projective relation of `E` vanishes.** In the mod `2` cohomology ring of `P(E)`,
`∑_{i ≤ n} π^* wᵢ(E) aⁿ⁻ⁱ = 0`: over `𝔽₂` this is the projective relation
`aⁿ = ∑_{i = 1}^{n} π^* wᵢ(E) aⁿ⁻ⁱ`. -/
private theorem relation_projHom_modTwoLineClass :
    relation F E V (projHom ℝ F E V) (modTwoLineClass F E V) = 0 := by
  rcases Nat.eq_zero_or_pos (finrank ℝ F) with hF | hF
  · exact (subsingleton_modTwoRing_of_finrank_eq_zero hF).elim _ _
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero hF.ne'
  rw [relation, hN, sum_range_eq_add_sum_fin, stiefelWhitneyClass_zero,
    ← TopCat.one_singularCohomology, map_one, one_mul,
    (of_pow_modTwoLineClass_eq_sum (E := E) (V := V) hN _).2 fun _ ↦ rfl, ModTwoRing.add_self]

/-- **The projective relation of `E` is the only one.** If classes `dₖ ∈ Hᵏ(B; 𝔽₂)` with `d₀ = 1`
satisfy `∑_{k ≤ n} π^* dₖ aⁿ⁻ᵏ = 0` in the mod `2` cohomology ring of `P(E)`, for `E` of rank `n`,
then `dₖ = wₖ(E)` for `1 ≤ k ≤ n`. -/
private theorem eq_stiefelWhitneyClass_of_sum_eq_zero
    (d : ∀ k, (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) k)
    (h0 : DirectSum.of (ModTwoCohomology (TopCat.of B)) 0 (d 0) = 1)
    (h : ∑ k ∈ Finset.range (finrank ℝ F + 1), TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
      (DirectSum.of (ModTwoCohomology (TopCat.of B)) k (d k)) *
        DirectSum.of _ 1 (modTwoLineClass F E V) ^ (finrank ℝ F - k) = 0)
    {k : ℕ} (hk₀ : k ≠ 0) (hk : k ≤ finrank ℝ F) :
    d k = stiefelWhitneyClass F E V k := by
  obtain ⟨N, hN⟩ : ∃ N, finrank ℝ F = N + 1 := ⟨finrank ℝ F - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine (of_pow_modTwoLineClass_eq_sum (E := E) (V := V) hN fun i ↦ d (i + 1)).1 ?_ ⟨j, by omega⟩
  rw [hN, sum_range_eq_add_sum_fin, h0, map_one, one_mul] at h
  rw [eq_neg_of_add_eq_zero_right h, ModTwoRing.neg_eq]

end Relation

/-! ### The Whitney sum formula -/

section WhitneySum

variable [CompactSpace B]
  {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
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
    relation F₁ E₁ V₁ (projHom ℝ (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V)
        (modTwoLineClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) *
      relation F₂ E₂ V₂ (projHom ℝ (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V)
        (modTwoLineClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) = 0 := by
  refine ModTwoRing.mul_eq_zero isOpen_lineFstNeZero isOpen_lineSndNeZero
    lineFstNeZero_union_lineSndNeZero
    (fun n ↦ singularCohomologyMap_lineFstNeZero_eq_zero (V₁ := V₁) ?_)
    (fun n ↦ singularCohomologyMap_lineSndNeZero_eq_zero (V₂ := V₂) ?_)
  · -- The inclusion `P(E₁) → P(E₁ ⊕ E₂)` lies over `B` and pulls the line class back to the line
    -- class, so it pulls the relation of `E₁` back to the relation of `E₁` in `P(E₁)`.
    rw [← TopCat.singularCohomologyAlgHom_apply, singularCohomologyAlgHom_relation,
      singularCohomologyMap_inl_modTwoLineClass]
    exact congrArg (· n) (relation_projHom_modTwoLineClass (F := F₁) (E := E₁) (V := V₁))
  · rw [← TopCat.singularCohomologyAlgHom_apply, singularCohomologyAlgHom_relation,
      singularCohomologyMap_inr_modTwoLineClass]
    exact congrArg (· n) (relation_projHom_modTwoLineClass (F := F₂) (E := E₂) (V := V₂))

/-- **Expanding the product of the relations.** In the mod `2` cohomology ring of `P(E₁ ⊕ E₂)`,
which is commutative, the product of the relations of `E₁` and `E₂` is
`∑_{k ≤ n₁ + n₂} π^* (∑_{i ≤ k} wᵢ(E₁) w_{k - i}(E₂)) a^{n₁ + n₂ - k}`. -/
private theorem relation_mul_relation :
    relation F₁ E₁ V₁ (projHom ℝ (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V)
        (modTwoLineClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) *
      relation F₂ E₂ V₂ (projHom ℝ (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V)
        (modTwoLineClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) =
      ∑ k ∈ Finset.range (finrank ℝ (F₁ × F₂) + 1),
        TopCat.singularCohomologyAlgHom (projHom ℝ (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V)
          (∑ i ∈ Finset.range (k + 1),
            DirectSum.of (ModTwoCohomology (TopCat.of B)) i (stiefelWhitneyClass F₁ E₁ V₁ i) *
              DirectSum.of (ModTwoCohomology (TopCat.of B)) (k - i)
                (stiefelWhitneyClass F₂ E₂ V₂ (k - i))) *
          DirectSum.of _ 1 (modTwoLineClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) ^
            (finrank ℝ (F₁ × F₂) - k) := by
  let := ModTwoRing.commRing (TopCat.of (TotalSpace (ℙ ℝ V)
    (ProjectiveBundle ℝ (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V)))
  rw [relation, relation, Module.finrank_prod]
  simp only [map_sum, map_mul]
  exact sum_mul_pow_sub_mul_sum_mul_pow_sub _
    (fun i hi ↦ by rw [stiefelWhitneyClass_eq_zero_of_finrank_lt hi, map_zero, map_zero])
    (fun j hj ↦ by rw [stiefelWhitneyClass_eq_zero_of_finrank_lt hj, map_zero, map_zero])

/-- **The Whitney sum formula for Stiefel–Whitney classes.** For real vector bundles `E₁` and `E₂`
with fibre inner products over a compact base `B`, the Stiefel–Whitney classes of their orthogonal
direct sum are

`wₖ(E₁ ⊕ E₂) = ∑_{i = 0}^{k} wᵢ(E₁) ⌣ wₖ₋ᵢ(E₂)`

in `Hᵏ(B; 𝔽₂)`, for every `k`; that is, `w(E₁ ⊕ E₂) = w(E₁) w(E₂)` for the total classes
`w = 1 + w₁ + w₂ + ⋯`. -/
theorem stiefelWhitneyClass_hermitianSum (k : ℕ) :
    stiefelWhitneyClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V k =
      ∑ i : Fin (k + 1), (TopCat.of B).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom i (k - i) k
        (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))
        (stiefelWhitneyClass F₁ E₁ V₁ i) (stiefelWhitneyClass F₂ E₂ V₂ (k - i)) := by
  -- In the cohomology ring of `B`, the right side is `∑_{i ≤ k} wᵢ(E₁) w_{k - i}(E₂)`.
  have hof : ∀ k, DirectSum.of (ModTwoCohomology (TopCat.of B)) k
      (∑ i : Fin (k + 1), (TopCat.of B).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom i (k - i) k
        (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))
        (stiefelWhitneyClass F₁ E₁ V₁ i) (stiefelWhitneyClass F₂ E₂ V₂ (k - i))) =
      ∑ i ∈ Finset.range (k + 1),
        DirectSum.of (ModTwoCohomology (TopCat.of B)) i (stiefelWhitneyClass F₁ E₁ V₁ i) *
          DirectSum.of (ModTwoCohomology (TopCat.of B)) (k - i)
            (stiefelWhitneyClass F₂ E₂ V₂ (k - i)) := fun k ↦ by
    rw [map_sum]
    simp only [TopCat.of_singularCup]
    exact Fin.sum_univ_eq_sum_range (fun i ↦
      DirectSum.of (ModTwoCohomology (TopCat.of B)) i (stiefelWhitneyClass F₁ E₁ V₁ i) *
        DirectSum.of (ModTwoCohomology (TopCat.of B)) (k - i)
          (stiefelWhitneyClass F₂ E₂ V₂ (k - i))) (k + 1)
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
    refine (eq_stiefelWhitneyClass_of_sum_eq_zero (fun k ↦ ∑ i : Fin (k + 1),
      (TopCat.of B).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom i (k - i) k
        (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))
        (stiefelWhitneyClass F₁ E₁ V₁ i) (stiefelWhitneyClass F₂ E₂ V₂ (k - i)))
      (by rw [hof, h0]) ?_ hk₀.ne' hk).symm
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

end WhitneySum

end TauCeti
