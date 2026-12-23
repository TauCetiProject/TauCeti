/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Isomorphism
public import TauCeti.Topology.VectorBundle.Projectivization.WhitneySum
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Topology.VectorBundle.Projectivization.ModelChange

/-!
# The total Stiefel–Whitney class

The total Stiefel–Whitney class of a real vector bundle `E` of rank `n` with fibre inner products
over a compact base `B` is the element `w(E) = 1 + w₁(E) + ⋯ + wₙ(E)` of the mod `2` cohomology ring
of `B` (`TauCeti.totalStiefelWhitneyClass`). Its component of degree `i` is `wᵢ(E)` for every `i`
(`TauCeti.totalStiefelWhitneyClass_apply`). It does not depend on the auxiliary model space of its
definition (`TauCeti.totalStiefelWhitneyClass_modelSpace_eq`), it is natural
(`TauCeti.totalStiefelWhitneyClass_pullback`) and invariant under isomorphisms
(`TauCeti.totalStiefelWhitneyClass_eq_of_continuousLinearEquiv`), and the Whitney sum formula reads
`w(E₁ ⊕ E₂) = w(E₁) w(E₂)` (`TauCeti.totalStiefelWhitneyClass_hermitianSum`).

## Main definitions

* `TauCeti.totalStiefelWhitneyClass F E V`: the total Stiefel–Whitney class.

## Main results

* `TauCeti.totalStiefelWhitneyClass_apply`: the components of the total class.
* `TauCeti.totalStiefelWhitneyClass_modelSpace_eq`: the total class does not depend on the model
  space.
* `TauCeti.totalStiefelWhitneyClass_pullback`: `w(g^* E) = g^* w(E)`.
* `TauCeti.totalStiefelWhitneyClass_hermitianSum`: `w(E₁ ⊕ E₂) = w(E₁) w(E₂)`.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module DirectSum

namespace TauCeti

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)]

variable (F E V) in
/-- The **total Stiefel–Whitney class** `w(E) = 1 + w₁(E) + ⋯ + wₙ(E)` of a real vector bundle `E`
of rank `n`, in the mod `2` cohomology ring of the base. Like the classes `wᵢ(E)`, it is formed with
an auxiliary inner product space `V` of dimension `n`, whose projective space is the model fibre of
the projectivization of `E`; it does not depend on `V`
(`totalStiefelWhitneyClass_modelSpace_eq`). -/
def totalStiefelWhitneyClass : ⨁ n, ModTwoCohomology (TopCat.of B) n :=
  ∑ i ∈ Finset.range (finrank ℝ F + 1), DirectSum.of _ i (stiefelWhitneyClass F E V i)

/-- The total Stiefel–Whitney class is the sum of the Stiefel–Whitney classes up to the rank. -/
theorem totalStiefelWhitneyClass_def : totalStiefelWhitneyClass F E V =
    ∑ i ∈ Finset.range (finrank ℝ F + 1), DirectSum.of _ i (stiefelWhitneyClass F E V i) :=
  (rfl)

/-- The component of degree `i` of the total Stiefel–Whitney class is the `i`-th Stiefel–Whitney
class. -/
@[simp]
theorem totalStiefelWhitneyClass_apply (i : ℕ) :
    totalStiefelWhitneyClass F E V i = stiefelWhitneyClass F E V i := by
  rw [totalStiefelWhitneyClass, DirectSum.sum_apply]
  rcases le_or_gt i (finrank ℝ F) with hi | hi
  · rw [Finset.sum_eq_single i (fun k _ hk ↦ DirectSum.of_eq_of_ne _ _ _ hk.symm)
      (fun h ↦ (h (Finset.mem_range.2 (by omega))).elim)]
    exact DirectSum.of_eq_same _ _
  · rw [stiefelWhitneyClass_eq_zero_of_finrank_lt hi]
    exact Finset.sum_eq_zero fun k hk ↦
      DirectSum.of_eq_of_ne _ _ _ (by have := Finset.mem_range.1 hk; omega)

/-- **The total Stiefel–Whitney class does not depend on the model space.** The classes formed with
two auxiliary inner product spaces `V` and `V'` of the rank of `E` are equal. -/
theorem totalStiefelWhitneyClass_modelSpace_eq {V' : Type} [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] [CompleteSpace V'] [FiniteDimensional ℝ V']
    [Fact (finrank ℝ V' = finrank ℝ F)] :
    totalStiefelWhitneyClass F E V = totalStiefelWhitneyClass F E V' := by
  refine DFinsupp.ext fun i ↦ ?_
  rw [totalStiefelWhitneyClass_apply, totalStiefelWhitneyClass_apply]
  exact stiefelWhitneyClass_modelSpace_eq i

/-- The total Stiefel–Whitney class of a bundle of rank `0` is `1`. -/
theorem totalStiefelWhitneyClass_eq_one_of_finrank_eq_zero (h : finrank ℝ F = 0) :
    totalStiefelWhitneyClass F E V = 1 := by
  rw [totalStiefelWhitneyClass, h, zero_add, Finset.sum_range_one, stiefelWhitneyClass_zero,
    TopCat.one_singularCohomology]

/-- The total Stiefel–Whitney class of a line bundle is `1 + w₁`. -/
theorem totalStiefelWhitneyClass_eq_one_add_of_finrank_eq_one (h : finrank ℝ F = 1) :
    totalStiefelWhitneyClass F E V = 1 + DirectSum.of _ 1 (stiefelWhitneyClass F E V 1) := by
  rw [totalStiefelWhitneyClass, h, Finset.sum_range_succ, Finset.sum_range_one,
    stiefelWhitneyClass_zero, TopCat.one_singularCohomology]

/-- **Naturality of the total Stiefel–Whitney class**: `w(g^* E) = g^* w(E)`. -/
@[simp]
theorem totalStiefelWhitneyClass_pullback {B' : Type} [TopologicalSpace B'] [CompactSpace B']
    (g : C(B', B)) :
    totalStiefelWhitneyClass F ((g : B' → B) *ᵖ E) V =
      TopCat.singularCohomologyAlgHom (TopCat.ofHom g) (totalStiefelWhitneyClass F E V) := by
  refine DFinsupp.ext fun i ↦ ?_
  rw [totalStiefelWhitneyClass_apply, TopCat.singularCohomologyAlgHom_apply,
    totalStiefelWhitneyClass_apply, stiefelWhitneyClass_pullback]

/-- Isomorphic bundles over a compact base have the same total Stiefel–Whitney class. -/
theorem totalStiefelWhitneyClass_eq_of_continuousLinearEquiv {F' : Type} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [Fact (finrank ℝ V = finrank ℝ F')]
    {E' : B → Type} [∀ b, NormedAddCommGroup (E' b)] [∀ b, InnerProductSpace ℝ (E' b)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    [ContinuousFiberNorm F' E'] {Φ : ∀ b, E' b ≃L[ℝ] E b}
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (Φ v.proj v.snd)) :
    totalStiefelWhitneyClass F' E' V = totalStiefelWhitneyClass F E V := by
  refine DFinsupp.ext fun i ↦ ?_
  rw [totalStiefelWhitneyClass_apply, totalStiefelWhitneyClass_apply,
    stiefelWhitneyClass_eq_of_continuousLinearEquiv hΦ]

/-- **The Whitney sum formula for the total Stiefel–Whitney class**:
`w(E₁ ⊕ E₂) = w(E₁) w(E₂)` in the mod `2` cohomology ring of the base. -/
theorem totalStiefelWhitneyClass_hermitianSum
    {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {E₂ : B → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
    [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
    [ContinuousFiberNorm F₂ E₂]
    {V₂ : Type} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
    [FiniteDimensional ℝ V₂] [Fact (finrank ℝ V₂ = finrank ℝ F₂)]
    {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
    [FiniteDimensional ℝ V'] [Fact (finrank ℝ V' = finrank ℝ (F × F₂))] :
    totalStiefelWhitneyClass (F × F₂) (HermitianSum ℝ E E₂) V' =
      totalStiefelWhitneyClass F E V * totalStiefelWhitneyClass F₂ E₂ V₂ := by
  let := (TopCat.of B).singularCohomologyCommRingOfTwoEqZero (k := ZMod 2) (by decide)
  have h := sum_range_mul_pow_sub_mul_sum_range_mul_pow_sub
    (1 : ⨁ n, ModTwoCohomology (TopCat.of B) n) (m₁ := finrank ℝ F) (m₂ := finrank ℝ F₂)
    (f := fun i ↦ DirectSum.of (ModTwoCohomology (TopCat.of B)) i (stiefelWhitneyClass F E V i))
    (g := fun j ↦ DirectSum.of (ModTwoCohomology (TopCat.of B)) j (stiefelWhitneyClass F₂ E₂ V₂ j))
    (fun i hi ↦ by rw [stiefelWhitneyClass_eq_zero_of_finrank_lt hi, map_zero])
    (fun j hj ↦ by rw [stiefelWhitneyClass_eq_zero_of_finrank_lt hj, map_zero])
  simp only [one_pow, mul_one] at h
  rw [totalStiefelWhitneyClass_def, totalStiefelWhitneyClass_def, totalStiefelWhitneyClass_def]
  refine Eq.trans ?_ h.symm
  rw [Module.finrank_prod]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stiefelWhitneyClass_hermitianSum (V₁ := V) (V₂ := V₂), map_sum, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ TopCat.of_singularCup (X := TopCat.of B) (k := ZMod 2) _ _ _

end TauCeti
