/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange.Cup
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Even
public import TauCeti.Topology.VectorBundle.Projectivization.Chern.Basic
public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney.Total
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Topology.VectorBundle.Projectivization.Realification.LineClass

/-!
# Stiefel–Whitney classes of complex vector bundles

Let `E → B` be a complex vector bundle of rank `n` over a compact Hausdorff space, and `E_ℝ` the
underlying real vector bundle, of rank `2n`. The Stiefel–Whitney classes of `E_ℝ` are the reductions
mod `2` of the Chern classes of `E`:

`w₂ᵢ(E_ℝ) = cᵢ(E) mod 2` and `w₂ᵢ₊₁(E_ℝ) = 0`,

or `w(E_ℝ) = c(E) mod 2` for the total classes.

The Chern classes satisfy the relation `∑ᵢ (-1)ⁱ π^* cᵢ(E) aⁿ⁻ⁱ = 0` in the cohomology of the
complex projectivization of `E`, where `a` is its line class. Reduce it mod `2` and pull it back
along the complex span `q : P(E_ℝ) → P(E)`. Since `q^*(a mod 2) = x²` for the line class `x` of
`P(E_ℝ)`
(`TauCeti.ProjectiveBundle.singularCohomologyMap_spanComplex_complexLineClass`), the result is
`∑ᵢ π^* (cᵢ(E) mod 2) x²ⁿ⁻²ⁱ = 0`. The Stiefel–Whitney classes are the only coefficients of such a
relation.

The real structures of `E` are separate instances, compatible with the complex ones on the fibres,
and the real inner products of the fibres need not be the real parts of the complex ones.

## Main results

* `TauCeti.totalStiefelWhitneyClass_eq_singularCohomologyRingCoefficientHom_totalChernClass`:
  `w(E_ℝ) = c(E) mod 2`.
* `TauCeti.stiefelWhitneyClass_two_mul`: `w₂ᵢ(E_ℝ) = cᵢ(E) mod 2`.
* `TauCeti.stiefelWhitneyClass_two_mul_add_one_eq_zero`: `w₂ᵢ₊₁(E_ℝ) = 0`.
* `TauCeti.stiefelWhitneyClass_two_eq_of_finrank_eq_one`: `w₂(L_ℝ) = c₁(L) mod 2` for a complex line
  bundle `L`, with the first Chern class defined as an Euler class.
* `TauCeti.stiefelWhitneyClass_two_ne_zero_of_tautologicalBundle`: `w₂ ≠ 0` for the tautological
  complex line bundle of a projectivization, such as that of the complex projective line.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (Stiefel–Whitney and Chern classes from the projective relations).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module
open scoped LinearAlgebra.Projectivization DirectSum

namespace TauCeti

open ProjectiveBundle

-- Cohomology with unit coefficients `ℤ` is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear` of a category of modules, which the cohomology rings use.
attribute [local instance 1100] ModuleCat.instLinear

/-- In the mod `2` cohomology ring `(-1)ᵏ = 1`. -/
private theorem neg_one_pow_eq_one_modTwo (X : TopCat.{0}) (k : ℕ) :
    ((-1) ^ k : ⨁ n, ((X.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type))) = 1 := by
  have h : ((-1 : ZMod 2) ^ k) = 1 := by rw [show (-1 : ZMod 2) = 1 by decide, one_pow]
  have h' := congrArg (algebraMap (ZMod 2) (⨁ n, ((X.singularCohomology
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)))) h
  rwa [map_pow, map_neg, map_one] at h'

/-- The real dimension of a complex normed space is twice its complex dimension. The real normed
structure is not assumed to be compatible with the complex one: it is so automatically, since a
continuous additive map between real normed spaces is linear. -/
private theorem finrank_real_eq_two_mul (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] : finrank ℝ F = 2 * finrank ℂ F := by
  have : IsScalarTower ℝ ℂ F := ⟨fun c z v ↦ map_real_smul
    (AddMonoidHom.flip (smulAddHom ℂ F) v) (continuous_id.smul continuous_const) c z⟩
  rw [← finrank_mul_finrank ℝ ℂ F, Complex.finrank_real_complex]

section Realification

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℂ F] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [FiniteDimensional ℝ W] [Fact (finrank ℝ W = finrank ℝ F)]

variable (V W) in
/-- **The real projective relation of a complex vector bundle**, the reduction mod `2` of the
complex one. -/
private theorem sum_chernClass_mul_modTwoLineClass_pow_eq_zero :
    ∑ i ∈ Finset.range (finrank ℂ F + 1), TopCat.singularCohomologyAlgHom (projHom ℝ F E W)
        (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
          (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) (2 * i)
          ((TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) (2 * i)
            (chernClass F E V i))) *
        DirectSum.of _ 1 (modTwoLineClass F E W) ^ (2 * finrank ℂ F - 2 * i) = 0 := by
  let q := TopCat.ofHom ⟨spanComplex (F := F) (E := E) (W := W) V, continuous_spanComplex⟩
  have hq : q ≫ projHom ℂ F E V = projHom ℝ F E W := TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl)
  have h := chernRelation_projHom_complexLineClass (F := F) (E := E) (V := V)
  rw [chernRelation_def] at h
  have h' := congrArg (fun x ↦ TopCat.singularCohomologyAlgHom q
    ((TopCat.of _).singularCohomologyRingCoefficientHom (Int.castRingHom (ZMod 2))
      ((TopCat.of _).evenSingularCohomologyInclusion x))) h
  simp only [map_zero, map_sum, map_mul, map_pow, map_neg, map_one,
    neg_one_pow_eq_one_modTwo, one_mul] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  · rw [← TopCat.singularCohomologyAlgHom_evenSingularCohomologyInclusion,
      TopCat.singularCohomologyRingCoefficientHom_singularCohomologyAlgHom,
      TopCat.evenSingularCohomologyInclusion_of,
      TopCat.singularCohomologyRingCoefficientHom_of, ← hq, TopCat.singularCohomologyAlgHom_comp]
    rfl
  · rw [← Nat.mul_sub, pow_mul]
    refine congrArg (· ^ (finrank ℂ F - i)) ?_
    refine (TopCat.of_singularCohomologyPow (modTwoLineClass F E W) 2 (mul_one 2)).symm.trans ?_
    rw [TopCat.evenSingularCohomologyInclusion_of]
    refine Eq.trans ?_ (congrArg (TopCat.singularCohomologyAlgHom q)
      (TopCat.singularCohomologyRingCoefficientHom_of _ (Int.castRingHom (ZMod 2))
        (complexLineClass F E V))).symm
    refine Eq.trans ?_ (TopCat.singularCohomologyAlgHom_of q _).symm
    exact congrArg _ (singularCohomologyMap_spanComplex_complexLineClass V W).symm

/-- **The total Stiefel–Whitney class of a complex vector bundle is the reduction mod `2` of its
total Chern class**: `w(E_ℝ) = c(E) mod 2` in the mod `2` cohomology ring of a compact Hausdorff
base. -/
theorem totalStiefelWhitneyClass_eq_singularCohomologyRingCoefficientHom_totalChernClass :
    totalStiefelWhitneyClass F E W =
      (TopCat.of B).singularCohomologyRingCoefficientHom (Int.castRingHom (ZMod 2))
        ((TopCat.of B).evenSingularCohomologyInclusion (totalChernClass F E V)) := by
  set d := (TopCat.of B).singularCohomologyRingCoefficientHom (Int.castRingHom (ZMod 2))
    ((TopCat.of B).evenSingularCohomologyInclusion (totalChernClass F E V)) with hd
  have hodd (i : ℕ) : d (2 * i + 1) = 0 := by
    rw [hd, TopCat.singularCohomologyRingCoefficientHom_apply,
      TopCat.evenSingularCohomologyInclusion_apply_of_odd _ _ (odd_two_mul_add_one i), map_zero]
  have heven (i : ℕ) : d (2 * i) = (TopCat.of B).singularCohomologyRingCoefficientMap
      (Int.castRingHom (ZMod 2)) (2 * i) (chernClass F E V i) := by
    rw [hd, TopCat.singularCohomologyRingCoefficientHom_apply,
      TopCat.evenSingularCohomologyInclusion_apply_two_mul, totalChernClass_apply]
  have hrank : finrank ℝ F = 2 * finrank ℂ F := finrank_real_eq_two_mul F
  have h0 : d 0 = (TopCat.of B).singularCohomologyZeroOne :=
    (heven 0).trans ((congrArg _ chernClass_zero).trans
      (TopCat.singularCohomologyRingCoefficientMap_singularCohomologyZeroOne _ _))
  refine DFinsupp.ext fun k ↦ ?_
  rw [totalStiefelWhitneyClass_apply]
  rcases eq_or_ne k 0 with rfl | hk₀
  · rw [stiefelWhitneyClass_zero, h0]
  rcases le_or_gt k (finrank ℝ F) with hk | hk
  · refine (eq_stiefelWhitneyClass_of_sum_eq_zero d ?_ ?_ hk₀ hk).symm
    · rw [h0, TopCat.one_singularCohomology]
    · rw [hrank, Finset.sum_range_two_mul_add_one, Finset.sum_eq_zero
        (s := Finset.range (finrank ℂ F))
        fun i _ ↦ by rw [hodd, map_zero, map_zero, zero_mul], add_zero]
      simp only [heven]
      exact sum_chernClass_mul_modTwoLineClass_pow_eq_zero V W
  · rw [stiefelWhitneyClass_eq_zero_of_finrank_lt hk]
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [heven, chernClass_eq_zero_of_finrank_lt (by omega), map_zero]
    · rw [hodd]

/-- **The even Stiefel–Whitney classes of a complex vector bundle** are the reductions mod `2` of
its Chern classes: `w₂ᵢ(E_ℝ) = cᵢ(E) mod 2`, over a compact Hausdorff base. -/
theorem stiefelWhitneyClass_two_mul (i : ℕ) :
    stiefelWhitneyClass F E W (2 * i) =
      (TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) (2 * i)
        (chernClass F E V i) := by
  rw [← totalStiefelWhitneyClass_apply,
    totalStiefelWhitneyClass_eq_singularCohomologyRingCoefficientHom_totalChernClass (V := V),
    TopCat.singularCohomologyRingCoefficientHom_apply,
    TopCat.evenSingularCohomologyInclusion_apply_two_mul, totalChernClass_apply]

omit [CompleteSpace V] [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)] in
/-- **The odd Stiefel–Whitney classes of a complex vector bundle vanish**: `w₂ᵢ₊₁(E_ℝ) = 0`, over a
compact Hausdorff base. -/
theorem stiefelWhitneyClass_two_mul_add_one_eq_zero (i : ℕ) :
    stiefelWhitneyClass F E W (2 * i + 1) = 0 := by
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℂ F))) = finrank ℂ F) := ⟨by simp⟩
  rw [← totalStiefelWhitneyClass_apply,
    totalStiefelWhitneyClass_eq_singularCohomologyRingCoefficientHom_totalChernClass
      (V := EuclideanSpace ℂ (Fin (finrank ℂ F))),
    TopCat.singularCohomologyRingCoefficientHom_apply,
    TopCat.evenSingularCohomologyInclusion_apply_of_odd _ _ (odd_two_mul_add_one i), map_zero]

/-- For a complex line bundle `L` over a compact Hausdorff base, `w₂(L_ℝ) = c₁(L) mod 2`, with
`c₁(L)` the first Chern class of a complex line bundle. -/
theorem stiefelWhitneyClass_two_eq_of_finrank_eq_one (h : finrank ℂ F = 1) :
    stiefelWhitneyClass F E W 2 =
      (TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
        ((TopCat.of B).uliftIntegralCohomologyEquiv 2 (firstChernClass F E)) := by
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℂ F))) = finrank ℂ F) := ⟨by simp⟩
  rw [← chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass
    (V := EuclideanSpace ℂ (Fin (finrank ℂ F))) h]
  exact stiefelWhitneyClass_two_mul 1

end Realification

section Tautological

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℂ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
  {L : TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V) → Type} [∀ y, NormedAddCommGroup (L y)]
  [∀ y, InnerProductSpace ℂ (L y)] [∀ y, InnerProductSpace ℝ (L y)]
  [∀ y, IsScalarTower ℝ ℂ (L y)] [TopologicalSpace (TotalSpace G L)] [FiberBundle G L]
  [VectorBundle ℂ G L] [VectorBundle ℝ G L] [ContinuousFiberNorm G L] [FiniteDimensional ℂ G]
  [FiniteDimensional ℝ G]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [FiniteDimensional ℝ W] [Fact (finrank ℝ W = finrank ℝ G)]

/-- **The tautological complex line bundle of a projectivization has `w₂ ≠ 0`** as a real plane
bundle. Here `E` is a complex vector bundle of rank at least two over a nonempty compact Hausdorff
base, and `L` is any complex line bundle over `P(E)` isomorphic to the tautological one, with any
real inner products on its fibres. Over a point and in rank two this is the statement
`w₂(𝒪(-1)_ℝ) ≠ 0` on the complex projective line. -/
theorem stiefelWhitneyClass_two_ne_zero_of_tautologicalBundle [Nonempty B] (h : 1 < finrank ℂ F)
    (hG : finrank ℂ G = 1) {ψ : ∀ y, L y ≃L[ℂ] TautologicalBundle ℂ F E V y}
    (hψ : Continuous fun v : TotalSpace G L ↦
      TotalSpace.mk' (Fin 1 → ℂ) v.proj (ψ v.proj v.snd)) :
    stiefelWhitneyClass G L W 2 ≠ 0 := by
  have hL : complexLineClass F E V = (TopCat.of _).uliftIntegralCohomologyEquiv 2
      (firstChernClass G L) :=
    (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ 2) _).symm.trans
      (singularCohomologyMap_complexLineClass_of_fiberwise (g := .id _) hψ)
  rw [stiefelWhitneyClass_two_eq_of_finrank_eq_one hG, ← hL]
  exact singularCohomologyRingCoefficientMap_complexLineClass_ne_zero h

end Tautological

end TauCeti
