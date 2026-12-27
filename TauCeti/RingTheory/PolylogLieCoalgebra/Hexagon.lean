/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolylogLieCoalgebra.Cobracket.WeightFour
public import TauCeti.RingTheory.PolylogLieCoalgebra.SixPoint
public import TauCeti.RingTheory.PolylogLieCoalgebra.WeightFour

/-!
# The hexagon three-cell and the heptagon relation

The weight-four cluster polylogarithm of a hexagon is an alternating cyclic sum.
We compute the sum of the seven hexagonal facets of a heptagon in the **raw** symbol
module, where neither inversion of single symbols nor exchange of double arguments
can be replaced by a minus sign.

Write `τ` for the linear map inverting single arguments and exchanging double arguments.
The facet sum is `τ Q₄ − Q₄ = −2 Q₄ + (τ + 1) Q₄`. In particular the correction to
`−2 Q₄` consists precisely of the inversion pairs and symmetric double pairs, with
the coefficients of the heptagon relation. The raw cobracket kills each such pair
by inversion and symmetry in weight three. Thus the boundary calculation on the
seven facets suffices to test the heptagon relation for descent of the cobracket.

## References

* A. B. Goncharov and D. Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ_F(4)*, §1.2 (32), (35)–(36), §4.3 Definition 4.2 (101)–(102)
  and §5.2 Proposition 5.5.
-/

public section

noncomputable section

open Function TensorProduct
open scoped LinearAlgebra.Projectivization

namespace TauCeti.RawPolylogSymbols

section Reversal

variable {G : Type*} [Monoid G]

/-- Reversal on raw weight-four symbols: invert a single argument and swap double
arguments. The sum of a symbol and its reversal is a correction in the facet identity. -/
def weightFourReversal : RawPolylogSymbols G →ₗ[ℚ] RawPolylogSymbols G :=
  lift (fun x ↦ single x⁻¹) (fun x y ↦ double y x)

@[simp]
theorem weightFourReversal_single (x : Gˣ) : weightFourReversal (single x) = single x⁻¹ :=
  lift_single _ _ _

@[simp]
theorem weightFourReversal_double (x y : Gˣ) : weightFourReversal (double x y) = double y x :=
  lift_double _ _ _ _

@[simp]
theorem weightFourReversal_weightFourReversal (s : RawPolylogSymbols G) :
    weightFourReversal (weightFourReversal s) = s := by
  have h : weightFourReversal ∘ₗ weightFourReversal =
      (LinearMap.id : RawPolylogSymbols G →ₗ[ℚ] RawPolylogSymbols G) := by
    ext <;> simp
  exact LinearMap.congr_fun h s

variable {K : Type*} [GroupWithZero K]

@[simp]
theorem weightFourReversal_single₀ (x : K) : weightFourReversal (single₀ x) = single₀ x⁻¹ := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [single₀_of_ne_zero hx, weightFourReversal_single, single₀_of_ne_zero (inv_ne_zero hx)]
  congr 1
  ext
  simp

@[simp]
theorem weightFourReversal_double₀ (x y : K) :
    weightFourReversal (double₀ x y) = double₀ y x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  obtain rfl | hy := eq_or_ne y 0
  · simp
  rw [double₀_of_ne_zero hx hy, double₀_of_ne_zero hy hx, weightFourReversal_double]

end Reversal

variable {F : Type*} [Field F]

/-- The tensor component of the raw cobracket is antisymmetric on double symbols,
also when an argument is one. -/
theorem weightFourCobracketThreeOne_double_swap (x y : Fˣ) :
    weightFourCobracketThreeOne (double y x) = -weightFourCobracketThreeOne (double x y) := by
  simp only [weightFourCobracketThreeOne_double, PolylogWeightThree.double_comm y x,
    ← inv_div x y, PolylogWeightThree.single_inv, ofMul_inv,
    ← neg_sub (unitVector (1 - (x : F))) (unitVector (1 - (y : F))), tmul_neg]
  abel

/-- Reversal negates the raw cobracket. Equivalently the cobracket vanishes on every
inversion pair of single symbols and every symmetric pair of double symbols. -/
@[simp high]
theorem weightFourCobracket_weightFourReversal (s : RawPolylogSymbols F) :
    weightFourCobracket (weightFourReversal s) = -weightFourCobracket s := by
  have h : weightFourCobracket ∘ₗ weightFourReversal =
      -(weightFourCobracket (F := F)) := by
    refine hom_ext (fun x ↦ ?_) (fun x y ↦ ?_)
    · simp [tmul_neg]
    · simp only [LinearMap.comp_apply, LinearMap.neg_apply, weightFourReversal_double,
        weightFourCobracket_apply, weightFourCobracketThreeOne_double_swap x y,
        weightFourCobracketTwoTwo_double_swap x y, Prod.neg_mk]
  exact LinearMap.congr_fun h s

/-- One summand of the alternating hexagon formula, before rotation and sign. -/
def hexagonCyclicTerm (x : Fin 6 → ℙ F (Fin 2 → F)) : RawPolylogSymbols F :=
  double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
      (Projectivization.crossRatio (x 5) (x 3) (x 4) (x 0)) -
    single₀ (Projectivization.crossRatio (x 3) (x 0) (x 2) (x 4)) -
    single₀ (sixPointRatio x)

theorem hexagonCyclicTerm_def (x : Fin 6 → ℙ F (Fin 2 → F)) :
    hexagonCyclicTerm x =
      double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
          (Projectivization.crossRatio (x 5) (x 3) (x 4) (x 0)) -
        single₀ (Projectivization.crossRatio (x 3) (x 0) (x 2) (x 4)) -
        single₀ (sixPointRatio x) :=
  (rfl)

/-- The hexagon three-cell value in raw symbols. Its class in `L₄` is obtained by
applying `PolylogPresentation.mk` in weight four. -/
def hexagon (x : Fin 6 → ℙ F (Fin 2 → F)) : RawPolylogSymbols F :=
  ∑ k : Fin 6, (-1 : ℚ) ^ k.val • hexagonCyclicTerm (fun i ↦ x (i + k))

theorem hexagon_def (x : Fin 6 → ℙ F (Fin 2 → F)) :
    hexagon x = ∑ k : Fin 6, (-1 : ℚ) ^ k.val • hexagonCyclicTerm (fun i ↦ x (i + k)) :=
  (rfl)

/-- Field embeddings preserve the cyclic summand of the hexagon formula. -/
theorem map_hexagonCyclicTerm {K : Type*} [Field K] (f : F →+* K)
    (x : Fin 6 → ℙ F (Fin 2 → F)) :
    map (f : F →* K) (hexagonCyclicTerm x) = hexagonCyclicTerm (f.mapProjective ∘ x) := by
  simp [hexagonCyclicTerm_def, map_single₀ (f := (f : F →* K)) (map_zero f),
    map_double₀ (f := (f : F →* K)) (map_zero f)]

/-- The raw hexagon value commutes with extension of the ground field. -/
theorem map_hexagon {K : Type*} [Field K] (f : F →+* K) (x : Fin 6 → ℙ F (Fin 2 → F)) :
    map (f : F →* K) (hexagon x) = hexagon (f.mapProjective ∘ x) := by
  simp only [hexagon_def, map_sum, map_smul, map_hexagonCyclicTerm, comp_def]

private theorem hexagon_expand (x : Fin 6 → ℙ F (Fin 2 → F)) :
    hexagon x = hexagonCyclicTerm x - hexagonCyclicTerm (fun i ↦ x (i + 1)) +
      hexagonCyclicTerm (fun i ↦ x (i + 2)) - hexagonCyclicTerm (fun i ↦ x (i + 3)) +
      hexagonCyclicTerm (fun i ↦ x (i + 4)) - hexagonCyclicTerm (fun i ↦ x (i + 5)) := by
  norm_num [hexagon, Fin.sum_univ_succ]
  abel

/-- Rotating a hexagon by one vertex reverses its sign. -/
theorem hexagon_rotate (x : Fin 6 → ℙ F (Fin 2 → F)) :
    hexagon (fun i ↦ x (i + 1)) = -hexagon x := by
  simp only [hexagon_expand, add_assoc, Fin.reduceAdd, add_zero]
  abel

/-- Rotating a hexagon by two vertices preserves its value. -/
theorem hexagon_rotate_two (x : Fin 6 → ℙ F (Fin 2 → F)) :
    hexagon (fun i ↦ x (i + 2)) = hexagon x := by
  simpa only [add_assoc, Fin.reduceAdd, hexagon_rotate, neg_neg] using
    hexagon_rotate (fun i ↦ x (i + 1))

/-! ### The seven facets -/

-- For the two remaining vertices i,j on the far side of the diagonal 03, the
-- rotations starting at 0 and 3 contribute opposite orders of the two arguments.
private def diagonalPair (x : Fin 7 → ℙ F (Fin 2 → F)) (i j : Fin 7) :
    RawPolylogSymbols F :=
  let d := double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
    (Projectivization.crossRatio (x j) (x 3) (x i) (x 0))
  d - weightFourReversal d

private def quad (x : Fin 7 → ℙ F (Fin 2 → F)) (a b c d : Fin 7) : RawPolylogSymbols F :=
  single₀ (Projectivization.crossRatio (x c) (x a) (x b) (x d))

private def rotate (x : Fin 7 → ℙ F (Fin 2 → F)) (k : Fin 7) := fun i ↦ x (i + k)

-- The six-point terms of a hexagon alternate between just two arguments.
private theorem sixPointRatio_shift {x : Fin 6 → ℙ F (Fin 2 → F)} (hx : Injective x)
    (k : Fin 6) :
    sixPointRatio (fun i ↦ x (i + (1 + k))) = (sixPointRatio fun i ↦ x (i + k))⁻¹ := by
  rw [← sixPointRatio_rotate (x := fun i ↦ x (i + k)) (hx.comp (Equiv.addRight k).injective)]
  simp only [add_assoc]

-- Evaluate the inclusion of the first six vertices before matching cross-ratios.
private theorem castSucc_six : (Fin.castSucc : Fin 6 → Fin 7) = ![0, 1, 2, 3, 4, 5] := by decide

-- Of the six single cross-ratio terms, four form consecutive differences.
-- The remaining two are s₃₅₀₁ = s₀₁₃₅ and s₂₄₅₀ = 1/s₄₅₀₂.
private theorem hexagon_facet {x : Fin 7 → ℙ F (Fin 2 → F)} (hx : Injective x) :
    hexagon (x ∘ Fin.castSucc) =
      diagonalPair x 4 5 - diagonalPair (rotate x 1) 4 6 + diagonalPair (rotate x 2) 5 6 -
      quad x 0 2 3 4 + quad (rotate x 1) 0 2 3 4 -
      quad x 4 0 1 2 + quad (rotate x 1) 4 0 1 2 +
      quad x 0 1 3 5 - weightFourReversal (quad (rotate x 4) 0 1 3 5) +
      (3 : ℚ) • (single₀ (sixPointRatio (x ∘ Fin.castSucc))⁻¹ -
        single₀ (sixPointRatio (x ∘ Fin.castSucc))) := by
  classical
  have h := sixPointRatio_shift (hx.comp (Fin.castSucc_injective 6))
  have h₁ := h 0
  have h₂ := h 1
  have h₃ := h 2
  have h₄ := h 3
  have h₅ := h 4
  simp only [Fin.reduceAdd, add_zero] at h₁ h₂ h₃ h₄ h₅
  have h₃₅ : quad x 3 5 0 1 = quad x 0 1 3 5 := by
    simp only [quad, Projectivization.crossRatio_def, OnePoint.crossRatioSphere_swap_within_pairs]
  have h₂₄ : quad x 2 4 5 0 = weightFourReversal (quad x 4 5 0 2) := by
    simp only [quad, weightFourReversal_single₀, Projectivization.crossRatio_def]
    rw [OnePoint.crossRatioSphere_swap_pairs, OnePoint.crossRatioSphere_swap_first_second]
  simp only [quad] at h₃₅ h₂₄
  simp only [weightFourReversal_single₀] at h₂₄
  rw [hexagon_expand]
  simp only [hexagonCyclicTerm_def, h₅, h₄, h₃, h₂, h₁, inv_inv]
  simp only [diagonalPair, quad, rotate, weightFourReversal_double₀, weightFourReversal_single₀,
    comp_def, Fin.reduceAdd, castSucc_six, Matrix.cons_val, h₃₅, h₂₄]
  module

private theorem reversal_sub_cyclicTerm (x : Fin 7 → ℙ F (Fin 2 → F)) :
    weightFourReversal (weightFourCyclicTerm x) - weightFourCyclicTerm x =
      diagonalPair x 4 5 - diagonalPair x 4 6 + diagonalPair x 5 6 +
      quad x 0 1 3 5 - weightFourReversal (quad x 0 1 3 5) +
      (3 : ℚ) • (single₀ (sixPointRatio (x ∘ Fin.castSucc))⁻¹ -
        single₀ (sixPointRatio (x ∘ Fin.castSucc))) := by
  simp only [weightFourCyclicTerm_def, diagonalPair, quad, sixPointRatio_def, comp_apply,
    castSucc_six, Matrix.cons_val,
    map_add, map_neg, map_sub, map_smul, weightFourReversal_double₀, weightFourReversal_single₀,
    smul_sub]
  abel

/-- The sum of the seven hexagonal facets in the raw symbol module is the reversal
of the heptagon relation minus the relation itself. Thus the correction to `−2 Q₄`
is the sum of each term of `Q₄` with its reversal, with the same coefficient. -/
theorem sum_hexagon_eq {x : Fin 7 → ℙ F (Fin 2 → F)} (hx : Injective x) :
    ∑ k : Fin 7, hexagon (fun i ↦ x (i.castSucc + k)) =
      weightFourReversal (weightFourGenericRelation x) - weightFourGenericRelation x := by
  have shift (f : (Fin 7 → ℙ F (Fin 2 → F)) → RawPolylogSymbols F) (a : Fin 7) :
      ∑ k : Fin 7, f (rotate (rotate x k) a) = ∑ k : Fin 7, f (rotate x k) := by
    unfold rotate
    simp only [add_assoc]
    exact Equiv.sum_comp (Equiv.addLeft a) (fun k ↦ f (rotate x k))
  have h (k : Fin 7) : Injective (rotate x k) := hx.comp (Equiv.addRight k).injective
  rw [weightFourGenericRelation_def, map_sum, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl (fun k _ ↦ hexagon_facet (h k))) ?_
  simp only [reversal_sub_cyclicTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [shift (fun y ↦ diagonalPair y 4 6) 1, shift (fun y ↦ diagonalPair y 5 6) 2,
    shift (fun y ↦ quad y 0 2 3 4) 1, shift (fun y ↦ quad y 4 0 1 2) 1,
    shift (fun y ↦ weightFourReversal (quad y 0 1 3 5)) 4]
  simp only [sub_add_cancel]
  unfold rotate
  rfl

/-- On the seven hexagonal facets the raw cobracket gives exactly `−2 δQ₄`. -/
theorem weightFourCobracket_sum_hexagon {x : Fin 7 → ℙ F (Fin 2 → F)} (hx : Injective x) :
    weightFourCobracket (∑ k : Fin 7, hexagon (fun i ↦ x (i.castSucc + k))) =
      (-2 : ℚ) • weightFourCobracket (weightFourGenericRelation x) := by
  rw [sum_hexagon_eq hx, map_sub, weightFourCobracket_weightFourReversal]
  module

/-- Vanishing of the raw cobracket on the facet sum is equivalent to its vanishing on
the heptagon relation. -/
theorem weightFourCobracket_sum_hexagon_eq_zero_iff {x : Fin 7 → ℙ F (Fin 2 → F)}
    (hx : Injective x) :
    weightFourCobracket (∑ k : Fin 7, hexagon (fun i ↦ x (i.castSucc + k))) = 0 ↔
      weightFourCobracket (weightFourGenericRelation x) = 0 := by
  rw [weightFourCobracket_sum_hexagon hx, smul_eq_zero]
  norm_num

end TauCeti.RawPolylogSymbols

namespace TauCeti.PolylogWeightFour

universe u

open RawPolylogSymbols

variable {F : Type u} [Field F]

/-- The cluster polylogarithm of the oriented hexagon in the weight-four presentation. -/
def hexagon (x : Fin 6 → ℙ F (Fin 2 → F)) : PolylogWeightFour F :=
  PolylogPresentation.mk .four weightFourGeneratingRelations F (RawPolylogSymbols.hexagon x)

theorem hexagon_def (x : Fin 6 → ℙ F (Fin 2 → F)) :
    hexagon x =
      PolylogPresentation.mk .four weightFourGeneratingRelations F (RawPolylogSymbols.hexagon x) :=
  (rfl)

/-- A one-step rotation negates the class of the hexagon. -/
theorem hexagon_rotate (x : Fin 6 → ℙ F (Fin 2 → F)) :
    hexagon (fun i ↦ x (i + 1)) = -hexagon x := by
  rw [hexagon_def, RawPolylogSymbols.hexagon_rotate, map_neg, hexagon_def]

/-- Two steps of rotation preserve the class of the hexagon. -/
theorem hexagon_rotate_two (x : Fin 6 → ℙ F (Fin 2 → F)) :
    hexagon (fun i ↦ x (i + 2)) = hexagon x := by
  rw [hexagon_def, RawPolylogSymbols.hexagon_rotate_two, hexagon_def]

/-- Extension of the ground field preserves the cluster polylogarithm of the hexagon. -/
theorem map_hexagon {K : Type u} [Field K] (f : F →+* K) (x : Fin 6 → ℙ F (Fin 2 → F)) :
    PolylogPresentation.map
        map_mem_specializedRelations_of_mem_weightFourGeneratingRelations f (hexagon x) =
      hexagon (f.mapProjective ∘ x) := by
  rw [hexagon_def, PolylogPresentation.map_mk, RawPolylogSymbols.map_hexagon, hexagon_def]

/-- In the quotient the seven facets sum to the class of the reversed heptagon relation.
No relation on reversed raw symbols is assumed. -/
theorem sum_hexagon_eq {x : Fin 7 → ℙ F (Fin 2 → F)} (hx : Injective x) :
    ∑ k : Fin 7, hexagon (fun i ↦ x (i.castSucc + k)) =
      PolylogPresentation.mk .four weightFourGeneratingRelations F
        (weightFourReversal (weightFourGenericRelation x)) := by
  simp only [hexagon_def, ← map_sum, RawPolylogSymbols.sum_hexagon_eq hx, map_sub,
    mk_weightFourGenericRelation hx, sub_zero]

end TauCeti.PolylogWeightFour
