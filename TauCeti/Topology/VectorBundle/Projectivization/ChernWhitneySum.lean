/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.ChernClass
public import TauCeti.Topology.VectorBundle.Projectivization.DirectSum
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative

/-!
# The Whitney sum formula for Chern classes

Let `E₁` and `E₂` be complex vector bundles with fibre inner products over a compact base `B`, of
ranks `n₁` and `n₂`, and `E₁ ⊕ E₂` their orthogonal direct sum `TauCeti.HermitianSum ℂ E₁ E₂`. The
**Whitney sum formula** says that

`c(E₁ ⊕ E₂) = c(E₁) c(E₂)`

for the total Chern classes in the even integral cohomology ring of `B`
(`TauCeti.totalChernClass_hermitianSum`), that is
`cₖ(E₁ ⊕ E₂) = ∑_{i = 0}^{k} cᵢ(E₁) ⌣ cₖ₋ᵢ(E₂)` for every `k`
(`TauCeti.of_chernClass_hermitianSum`).

The proof is Hatcher's. Let `π : P(E₁ ⊕ E₂) → B` be the projection and `a` the line class of
`P(E₁ ⊕ E₂)`. In the even integral cohomology ring of `P(E₁ ⊕ E₂)`, which is commutative, consider
the relations of the summands

`ω₁ = ∑_{i ≤ n₁} (-1)ⁱ π^* cᵢ(E₁) a^{n₁ - i}` and `ω₂ = ∑_{j ≤ n₂} (-1)ʲ π^* cⱼ(E₂) a^{n₂ - j}`.

The inclusion `P(E₁) → P(E₁ ⊕ E₂)` pulls `a` back to the line class of `P(E₁)` and lies over the
identity of `B`, so it pulls `ω₁` back to the projective relation of `E₁`, which vanishes. Hence
`ω₁` vanishes on the open set of lines with a nonzero first component, which deforms onto `P(E₁)`
(`TauCeti.ProjectiveBundle.singularCohomologyMap_lineFstNeZero_eq_zero`); likewise `ω₂` vanishes
on the lines with a nonzero second component. These two open sets cover `P(E₁ ⊕ E₂)`, so
`ω₁ ω₂ = 0`. Expanding the product gives a monic relation of degree `n₁ + n₂` for `a`, and the
projective relation of `E₁ ⊕ E₂` is the only one (`TauCeti.eq_chernClass_of_sum_eq_zero`).

## Main results

* `TauCeti.totalChernClass_hermitianSum`: `c(E₁ ⊕ E₂) = c(E₁) c(E₂)`.
* `TauCeti.of_chernClass_hermitianSum`: `cₖ(E₁ ⊕ E₂) = ∑_{i = 0}^{k} cᵢ(E₁) cₖ₋ᵢ(E₂)`.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (the Whitney sum formula, proved from the projective relation).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module DirectSum
open scoped LinearAlgebra.Projectivization

namespace TauCeti

open ProjectiveBundle

-- Cohomology with unit coefficients `ℤ` is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear` of a category of modules, which the cohomology rings use.
attribute [local instance 1100] ModuleCat.instLinear

/-- The even integral cohomology `i ↦ H²ⁱ(X; ℤ)`, graded by `i`. -/
local macro "evenH(" X:term ")" : term => `(fun i : ℕ ↦
  (TopCat.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) $X (2 * i) : Type))

/-- Classes of the even cohomology ring whose components vanish on two open sets covering the space
have zero product. -/
private theorem mul_eq_zero_of_union_eq_univ {X : TopCat.{0}} {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {x y : ⨁ i, evenH(X) i}
    (hx : ∀ i, TopCat.singularCohomologyMap (TopCat.ofHom ⟨((↑) : U → X), continuous_subtypeVal⟩)
      (2 * i) (x i) = 0)
    (hy : ∀ i, TopCat.singularCohomologyMap (TopCat.ofHom ⟨((↑) : V → X), continuous_subtypeVal⟩)
      (2 * i) (y i) = 0) :
    x * y = 0 := by
  classical
  rw [← DirectSum.sum_support_of x, ← DirectSum.sum_support_of y, Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  rw [TopCat.of_mul_of_evenSingularCohomology,
    TopCat.singularCup_eq_zero_of_union_eq_univ _ _ _ hU hV hUV _ (hx p) (hy q), map_zero]

/-- The component in degree `2 i` of a pullback of even cohomology rings is the pullback of the
component. -/
private theorem evenSingularCohomologyAlgHom_apply {X Y : TopCat.{0}} (f : X ⟶ Y)
    (y : ⨁ i, evenH(Y) i) (i : ℕ) :
    TopCat.evenSingularCohomologyAlgHom f y i = TopCat.singularCohomologyMap f (2 * i) (y i) := by
  classical
  induction y using DirectSum.induction_on with
  | zero => simp
  | of j y =>
    rw [TopCat.evenSingularCohomologyAlgHom_of]
    by_cases h : i = j
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {E₁ : B → Type} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  [ContinuousFiberNorm F₁ E₁]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₂ : B → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℂ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]
  [ContinuousFiberNorm F₂ E₂]
  {V₁ : Type} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
  [FiniteDimensional ℂ V₁] [Fact (finrank ℂ V₁ = finrank ℂ F₁)]
  {V₂ : Type} [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂]
  [FiniteDimensional ℂ V₂] [Fact (finrank ℂ V₂ = finrank ℂ F₂)]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ (F₁ × F₂))]

omit [CompactSpace B] in
/-- **The line class restricted to `P(E₁)`.** The inclusion `P(E₁) → P(E₁ ⊕ E₂)` pulls the line
class of `P(E₁ ⊕ E₂)` back to the line class of `P(E₁)`. -/
theorem ProjectiveBundle.singularCohomologyMap_inl_complexLineClass :
    TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨inl (𝕜 := ℂ) (F₁ := F₁) (E₁ := E₁) (V₁ := V₁) F₂ E₂ V, continuous_inl⟩) 2
      (complexLineClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) V) = complexLineClass F₁ E₁ V₁ :=
  singularCohomologyMap_mapOfInjective_complexLineClass
    (φ := fun b ↦ (HermitianSum.inl ℂ E₂ b).toLinearMap)
    (hφ := fun b ↦ (HermitianSum.inl ℂ E₂ b).injective)
    (HermitianSum.continuous_totalSpaceMk_inl F₂)

omit [CompactSpace B] in
/-- **The line class restricted to `P(E₂)`.** The inclusion `P(E₂) → P(E₁ ⊕ E₂)` pulls the line
class of `P(E₁ ⊕ E₂)` back to the line class of `P(E₂)`. -/
theorem ProjectiveBundle.singularCohomologyMap_inr_complexLineClass :
    TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨inr (𝕜 := ℂ) (F₂ := F₂) (E₂ := E₂) (V₂ := V₂) F₁ E₁ V, continuous_inr⟩) 2
      (complexLineClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) V) = complexLineClass F₂ E₂ V₂ :=
  singularCohomologyMap_mapOfInjective_complexLineClass
    (φ := fun b ↦ (HermitianSum.inr ℂ E₁ b).toLinearMap)
    (hφ := fun b ↦ (HermitianSum.inr ℂ E₁ b).injective)
    (HermitianSum.continuous_totalSpaceMk_inr F₁)

/-- **The relations of the summands have zero product** in the even integral cohomology ring of
`P(E₁ ⊕ E₂)`: that of `E₁` vanishes on the lines with a nonzero first component and that of `E₂` on
the lines with a nonzero second component, which cover `P(E₁ ⊕ E₂)`. -/
private theorem chernRelation_mul_chernRelation_eq_zero :
    chernRelation F₁ E₁ V₁ (projHom ℂ (F₁ × F₂) (HermitianSum ℂ E₁ E₂) V)
        (complexLineClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) V) *
      chernRelation F₂ E₂ V₂ (projHom ℂ (F₁ × F₂) (HermitianSum ℂ E₁ E₂) V)
        (complexLineClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) V) = 0 := by
  refine mul_eq_zero_of_union_eq_univ isOpen_lineFstNeZero isOpen_lineSndNeZero
    lineFstNeZero_union_lineSndNeZero
    (fun n ↦ singularCohomologyMap_lineFstNeZero_eq_zero (V₁ := V₁) ?_)
    (fun n ↦ singularCohomologyMap_lineSndNeZero_eq_zero (V₂ := V₂) ?_)
  · -- The inclusion `P(E₁) → P(E₁ ⊕ E₂)` lies over `B` and pulls the line class back to the line
    -- class, so it pulls the relation of `E₁` back to the relation of `E₁` in `P(E₁)`.
    rw [← evenSingularCohomologyAlgHom_apply, evenSingularCohomologyAlgHom_chernRelation,
      singularCohomologyMap_inl_complexLineClass]
    exact congrArg (· n) (chernRelation_projHom_complexLineClass (F := F₁) (E := E₁) (V := V₁))
  · rw [← evenSingularCohomologyAlgHom_apply, evenSingularCohomologyAlgHom_chernRelation,
      singularCohomologyMap_inr_complexLineClass]
    exact congrArg (· n) (chernRelation_projHom_complexLineClass (F := F₂) (E := E₂) (V := V₂))

/-- **Expanding the product of the relations** of `E₁` and `E₂`, evaluated at `α ∈ H²(Y; ℤ)` and
transported along `g : Y → B`:
`∑_{k ≤ n₁ + n₂} (-1)ᵏ g^* (∑_{i ≤ k} cᵢ(E₁) c_{k - i}(E₂)) α^{n₁ + n₂ - k}`. -/
private theorem chernRelation_mul_chernRelation {Y : TopCat.{0}} (g : Y ⟶ TopCat.of B)
    (α : Y.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    chernRelation F₁ E₁ V₁ g α * chernRelation F₂ E₂ V₂ g α =
      ∑ k ∈ Finset.range (finrank ℂ F₁ + finrank ℂ F₂ + 1),
        (-1) ^ k * TopCat.evenSingularCohomologyAlgHom g
          (∑ i ∈ Finset.range (k + 1), of evenH(TopCat.of B) i (chernClass F₁ E₁ V₁ i) *
            of evenH(TopCat.of B) (k - i) (chernClass F₂ E₂ V₂ (k - i))) *
          of evenH(Y) 1 α ^ (finrank ℂ F₁ + finrank ℂ F₂ - k) := by
  rw [chernRelation_def, chernRelation_def, sum_range_mul_pow_sub_mul_sum_range_mul_pow_sub _
    (fun i hi ↦ by rw [chernClass_eq_zero_of_finrank_lt hi, map_zero, map_zero, mul_zero])
    (fun j hj ↦ by rw [chernClass_eq_zero_of_finrank_lt hj, map_zero, map_zero, mul_zero])]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hk : (-1 : ⨁ i, evenH(Y) i) ^ k = (-1) ^ i * (-1) ^ (k - i) := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.1 hi)]
  rw [map_mul, hk]
  ring

/-- **The Whitney sum formula for Chern classes**, in each degree: for complex vector bundles `E₁`
and `E₂` with fibre inner products over a compact base `B`, the Chern classes of their orthogonal
direct sum are `cₖ(E₁ ⊕ E₂) = ∑_{i = 0}^{k} cᵢ(E₁) cₖ₋ᵢ(E₂)`, for every `k`, in the even integral
cohomology ring of `B`. -/
theorem of_chernClass_hermitianSum (k : ℕ) :
    of evenH(TopCat.of B) k (chernClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) V k) =
      ∑ i ∈ Finset.range (k + 1), of evenH(TopCat.of B) i (chernClass F₁ E₁ V₁ i) *
        of evenH(TopCat.of B) (k - i) (chernClass F₂ E₂ V₂ (k - i)) := by
  -- `d j` is the class of degree `2 j` whose image in the ring is the right side.
  have hd : ∀ j, ∃ d : evenH(TopCat.of B) j, of evenH(TopCat.of B) j d =
      ∑ i ∈ Finset.range (j + 1), of evenH(TopCat.of B) i (chernClass F₁ E₁ V₁ i) *
        of evenH(TopCat.of B) (j - i) (chernClass F₂ E₂ V₂ (j - i)) := fun j ↦ by
    refine AddSubgroup.sum_mem (of evenH(TopCat.of B) j).range fun i hi ↦ ?_
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
    rw [Nat.add_sub_cancel_left, DirectSum.of_mul_of]
    exact ⟨_, rfl⟩
  choose d hd using hd
  by_cases hk : k ≤ finrank ℂ (F₁ × F₂)
  · -- In degrees `k ≤ n₁ + n₂` the classes `d j` satisfy the projective relation of `E₁ ⊕ E₂`.
    rw [← hd, ← eq_chernClass_of_sum_eq_zero (V := V) d ?_ ?_ hk]
    · apply DirectSum.of_injective (β := evenH(TopCat.of B)) 0
      rw [hd, zero_add, Finset.sum_range_one, Nat.sub_self, chernClass_zero, chernClass_zero]
      have h1 := (TopCat.of B).one_evenSingularCohomology (k := ℤ)
      exact (congrArg₂ (· * ·) h1.symm h1.symm).trans ((one_mul _).trans h1)
    · simp only [hd]
      rw [Module.finrank_prod, ← chernRelation_mul_chernRelation]
      exact chernRelation_mul_chernRelation_eq_zero
  · -- Above the rank `n₁ + n₂` both sides vanish: each term has `i > n₁` or `k - i > n₂`.
    rw [chernClass_eq_zero_of_finrank_lt (not_le.1 hk), map_zero]
    rw [Module.finrank_prod, not_le] at hk
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rcases le_or_gt i (finrank ℂ F₁) with hi | hi
    · rw [chernClass_eq_zero_of_finrank_lt (F := F₂) (by omega), map_zero, mul_zero]
    · rw [chernClass_eq_zero_of_finrank_lt hi, map_zero, zero_mul]

/-- **The Whitney sum formula for Chern classes.** For complex vector bundles `E₁` and `E₂` with
fibre inner products over a compact base `B`, the total Chern class of their orthogonal direct sum
is `c(E₁ ⊕ E₂) = c(E₁) c(E₂)` in the even integral cohomology ring of `B`. -/
theorem totalChernClass_hermitianSum :
    totalChernClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) V =
      totalChernClass F₁ E₁ V₁ * totalChernClass F₂ E₂ V₂ := by
  have h := sum_range_mul_pow_sub_mul_sum_range_mul_pow_sub (1 : ⨁ i, evenH(TopCat.of B) i)
    (m₁ := finrank ℂ F₁) (m₂ := finrank ℂ F₂)
    (f := fun i ↦ of evenH(TopCat.of B) i (chernClass F₁ E₁ V₁ i))
    (g := fun i ↦ of evenH(TopCat.of B) i (chernClass F₂ E₂ V₂ i))
    (fun i hi ↦ by rw [chernClass_eq_zero_of_finrank_lt hi, map_zero])
    (fun j hj ↦ by rw [chernClass_eq_zero_of_finrank_lt hj, map_zero])
  simp only [one_pow, mul_one] at h
  rw [totalChernClass_def, totalChernClass_def, totalChernClass_def, h, Module.finrank_prod]
  exact Finset.sum_congr rfl fun k _ ↦ of_chernClass_hermitianSum k

end TauCeti
