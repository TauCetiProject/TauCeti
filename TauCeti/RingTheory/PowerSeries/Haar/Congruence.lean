/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Additive Haar probability and finite coefficient cylinders over a finite ring. -/

@[expose] public section

namespace PowerSeries.Cylinder

open MeasureTheory Set TopologicalSpace Function
open scoped PowerSeries.WithPiTopology BigOperators ENNReal

variable (k : Type*) [Ring k] [TopologicalSpace k] [DiscreteTopology k]

/-- Vectors of finite strings of coefficients. -/
abbrev TruncatedInput (d n : ℕ) := Fin d → Fin n → k

/-- Vectors of formal series over the coefficient ring. -/
abbrev SeriesInput (d : ℕ) := Fin d → PowerSeries k

/-- The Borel σ-algebra for the coefficientwise topology. -/
noncomputable scoped instance seriesInputMeasurableSpace (d : ℕ) :
    MeasurableSpace (SeriesInput k d) := borel _

scoped instance seriesInputBorelSpace (d : ℕ) : BorelSpace (SeriesInput k d) := ⟨rfl⟩

local instance powerSeriesCompactSpace [Finite k] : CompactSpace (PowerSeries k) := by
  change CompactSpace ((Unit →₀ ℕ) → k)
  infer_instance

variable [Fintype k]

/-- The entire compact additive group of input tuples. -/
def seriesInputCompact (d : ℕ) : PositiveCompacts (SeriesInput k d) where
  carrier := univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- The normalized additive Haar measure on the compact coefficient domain. -/
noncomputable def seriesInputHaar (d : ℕ) : Measure (SeriesInput k d) :=
  Measure.addHaarMeasure (seriesInputCompact k d)

theorem seriesInputHaar_univ (d : ℕ) : seriesInputHaar k d univ = 1 :=
  Measure.addHaarMeasure_self

scoped instance seriesInputHaar_isProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (seriesInputHaar k d) := ⟨seriesInputHaar_univ k d⟩

/-- Retain the first n coefficients of each series. -/
noncomputable def inputDigits {d : ℕ} (n : ℕ) (z : SeriesInput k d) : TruncatedInput k d n :=
  fun i j => PowerSeries.coeff j.val (z i)

omit [Fintype k] [DiscreteTopology k] in
theorem inputDigits_continuous (d n : ℕ) : Continuous (inputDigits k (d := d) n) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (PowerSeries.WithPiTopology.continuous_coeff k j.val).comp (continuous_apply i)

omit [Fintype k] [TopologicalSpace k] [DiscreteTopology k] in
theorem inputDigits_surjective (d n : ℕ) : Function.Surjective (inputDigits k (d := d) n) := by
  intro x
  refine ⟨fun i => PowerSeries.mk fun j => if h : j < n then x i ⟨j, h⟩ else 0, ?_⟩
  funext i j
  simp [inputDigits, j.isLt]

theorem seriesInputHaar_fiber (d n : ℕ) (x : TruncatedInput k d n) :
    seriesInputHaar k d (inputDigits k n ⁻¹' {x}) =
      ((Fintype.card k : ℝ≥0∞) ^ (d*n))⁻¹ := by
  classical
  let μ := seriesInputHaar k d
  let f := inputDigits k (d := d) n
  let B (y : TruncatedInput k d n) := f ⁻¹' {y}
  let : Measure.IsAddLeftInvariant μ :=
    by unfold μ seriesInputHaar; infer_instance
  have hB (y : TruncatedInput k d n) : MeasurableSet (B y) :=
    (isClosed_singleton.preimage (inputDigits_continuous k d n)).measurableSet
  have he (y : TruncatedInput k d n) : μ (B y) = μ (B x) := by
    obtain ⟨z,hz⟩ := inputDigits_surjective k d n (x-y)
    have hpre : (fun w : SeriesInput k d => z+w) ⁻¹' B x = B y := by
      ext w
      change f (z+w)=x ↔ f w=y
      have hadd : f (z+w)=f z+f w := by
        funext i j
        exact map_add (PowerSeries.coeff j.val) (z i) (w i)
      rw [hadd,show f z=x-y from hz]
      constructor <;> intro h
      · exact add_left_cancel (h.trans (sub_add_cancel x y).symm)
      · rw [h,sub_add_cancel]
    rw [←hpre,measure_preimage_add]
  have hd : Pairwise (Disjoint on B) := by
    intro i j hij
    exact (disjoint_singleton.mpr hij).preimage f
  have huniv : (⋃ y, B y) = univ := by
    ext z
    simp [B]
  have hsum := measure_iUnion (μ := μ) hd hB
  rw [huniv,show μ univ=1 from seriesInputHaar_univ k d,tsum_fintype] at hsum
  have hc : Fintype.card (TruncatedInput k d n) = Fintype.card k ^ (d * n) := by
    simp only [TruncatedInput, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, Nat.mul_comm]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, Nat.cast_pow] at hsum
  change μ (B x) = _
  calc
    μ (B x) = ((Fintype.card k : ℝ≥0∞)^(d*n))⁻¹ *
        (((Fintype.card k : ℝ≥0∞)^(d*n))*μ (B x)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (by finiteness), one_mul]
    _ = _ := by rw [←hsum,mul_one]

/-- Haar probability of any union of cylinders at a fixed precision. -/
theorem seriesInputHaar_digits (d n : ℕ) (A : Set (TruncatedInput k d n)) :
    seriesInputHaar k d (inputDigits k n ⁻¹' A) =
      (Nat.card A : ℝ≥0∞) * ((Fintype.card k : ℝ≥0∞) ^ (d*n))⁻¹ := by
  classical
  let f := inputDigits k (d := d) n
  let B (y : A) := f ⁻¹' {y.val}
  have he : f ⁻¹' A = ⋃ y, B y := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨⟨f z,hz⟩,rfl⟩
    · intro hz
      obtain ⟨y,hy⟩ := mem_iUnion.mp hz
      have E : f z=y.val := hy
      change f z ∈ A
      rw [E]
      exact y.property
  have hd : Pairwise (Disjoint on B) := by
    intro a b h
    exact (disjoint_singleton.mpr (fun e => h (Subtype.ext e))).preimage f
  have hm (y : A) : MeasurableSet (B y) :=
    (isClosed_singleton.preimage (inputDigits_continuous k d n)).measurableSet
  let : Fintype A := Fintype.ofFinite A
  change seriesInputHaar k d (f ⁻¹' A) = _
  rw [he,measure_iUnion hd hm,tsum_fintype]
  simp only [B,f,seriesInputHaar_fiber,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.card_eq_fintype_card]

end PowerSeries.Cylinder
