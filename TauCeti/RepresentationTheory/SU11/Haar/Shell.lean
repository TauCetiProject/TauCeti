/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.RepresentationTheory.SU11.Borel
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A two-sided Haar measure on `SU(1,1)` from ambient Lebesgue measure

An element of `SU(1,1)` is determined by its first column `(a, conj b)`, and a column
`z : Fin 2 → ℂ` fills the matrix `!![z 0, conj (z 1); z 1, conj (z 0)]` of determinant
`SU11.ambientDeterminant z = ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2`. Dividing a column of positive determinant by
the square root of its determinant gives an element of `SU(1,1)` (`SU11.ambientProject`). Left
multiplication by `g ∈ SU(1,1)` acts on columns by a complex-linear map of determinant one, which
preserves Lebesgue measure and the determinant and commutes with the normalization, so the image
of Lebesgue measure on the open shell `0 < ambientDeterminant z < 1` is a left Haar measure. The
map `(z₀, z₁) ↦ (conj z₀, -z₁)` induces inversion, so this measure is also inversion invariant,
hence right invariant.

## Main definitions and results

* `TauCeti.SU11.ambientDeterminant`, `TauCeti.SU11.ambientShell`,
  `TauCeti.SU11.ambientProject`: the determinant of a column, the open shell
  `0 < ambientDeterminant z < 1`, and the normalization of a column to an element of `SU(1,1)`.
* `TauCeti.SU11.ambientDeterminant_smul`, `TauCeti.SU11.ambientProject_smul`: the determinant is
  homogeneous of degree two, and the normalization is invariant under positive real scalars.
* `TauCeti.SU11.continuousOn_ambientProject`, `TauCeti.SU11.measurable_ambientProject`: the
  normalization is continuous on the columns of positive determinant, and measurable.
* `TauCeti.SU11.ambientShellMeasure`: the image of Lebesgue measure on the shell.
* `TauCeti.SU11.isHaarMeasure_ambientShellMeasure`: it is a left Haar measure.
* `TauCeti.SU11.isInvInvariant_ambientShellMeasure`,
  `TauCeti.SU11.isMulRightInvariant_ambientShellMeasure`: it is inversion invariant and right
  invariant. These three facts are instances.

The construction is adapted from B. Braams, `lean-SFVK`, `SFVK/SU11/HaarShell.lean`
<https://github.com/bjbraams/lean-SFVK>.
-/

public section

noncomputable section

open Complex Matrix MeasureTheory Set
open scoped ComplexConjugate

namespace TauCeti.SU11

/-- The determinant `‖z 0‖ ^ 2 - ‖z 1‖ ^ 2` of the matrix `!![z 0, conj (z 1); z 1, conj (z 0)]`
with first column `z`. -/
def ambientDeterminant (z : Fin 2 → ℂ) : ℝ := ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2

/-- The determinant of a column is the difference of the squared norms of its entries. -/
theorem ambientDeterminant_def (z : Fin 2 → ℂ) :
    ambientDeterminant z = ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 := (rfl)

/-- The determinant of a column depends continuously on the column. -/
@[fun_prop]
theorem continuous_ambientDeterminant : Continuous ambientDeterminant := by
  simp only [funext ambientDeterminant_def]
  fun_prop

/-- The determinant of a column is homogeneous of degree two under real scalars. -/
@[simp]
theorem ambientDeterminant_smul (r : ℝ) (z : Fin 2 → ℂ) :
    ambientDeterminant (r • z) = r ^ 2 * ambientDeterminant z := by
  simp only [ambientDeterminant_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

/-- The open shell `0 < ambientDeterminant z < 1` of columns. -/
def ambientShell : Set (Fin 2 → ℂ) := ambientDeterminant ⁻¹' Ioo 0 1

/-- A column lies in the shell when its determinant lies strictly between `0` and `1`. -/
@[simp]
theorem mem_ambientShell {z : Fin 2 → ℂ} :
    z ∈ ambientShell ↔ 0 < ambientDeterminant z ∧ ambientDeterminant z < 1 := Iff.rfl

/-- The shell is open. -/
theorem isOpen_ambientShell : IsOpen ambientShell :=
  isOpen_Ioo.preimage continuous_ambientDeterminant

/-- Normalizing a column of positive determinant gives a top row of an element of `SU(1,1)`. -/
private theorem ambientDeterminant_normalize (z : Fin 2 → ℂ) (h : 0 < ambientDeterminant z) :
    ‖z 0 / (Real.sqrt (ambientDeterminant z) : ℂ)‖ ^ 2 -
      ‖conj (z 1) / (Real.sqrt (ambientDeterminant z) : ℂ)‖ ^ 2 = 1 := by
  rw [norm_div, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, div_pow, ← sub_div, Real.sq_sqrt h.le,
    ← ambientDeterminant_def, div_self h.ne']

/-- The normalization of a column: the element of `SU(1,1)` with first column
`z / √(ambientDeterminant z)` when `ambientDeterminant z > 0`, and `1` otherwise. -/
def ambientProject (z : Fin 2 → ℂ) : SU11 :=
  if h : 0 < ambientDeterminant z then
    ofPair (z 0 / (Real.sqrt (ambientDeterminant z) : ℂ))
      (conj (z 1) / (Real.sqrt (ambientDeterminant z) : ℂ))
      (ambientDeterminant_normalize z h)
  else 1

private theorem ambientProject_of_pos (z : Fin 2 → ℂ) (h : 0 < ambientDeterminant z) :
    ambientProject z =
      ofPair (z 0 / (Real.sqrt (ambientDeterminant z) : ℂ))
        (conj (z 1) / (Real.sqrt (ambientDeterminant z) : ℂ))
        (ambientDeterminant_normalize z h) := by
  simp only [ambientProject, h, ↓reduceDIte]

/-- The upper-left entry of the normalization of a column of positive determinant. -/
@[simp]
theorem entryA_ambientProject (z : Fin 2 → ℂ) (h : 0 < ambientDeterminant z) :
    (ambientProject z).entryA = z 0 / (Real.sqrt (ambientDeterminant z) : ℂ) := by
  rw [ambientProject_of_pos z h, entryA_ofPair]

/-- Outside the region of positive determinant the normalization is `1`. -/
@[simp]
theorem ambientProject_of_nonpos (z : Fin 2 → ℂ) (h : ambientDeterminant z ≤ 0) :
    ambientProject z = 1 := by
  simp only [ambientProject, h.not_gt, ↓reduceDIte]

/-- The upper-right entry of the normalization of a column. For `ambientDeterminant z ≤ 0` both
sides are `0`, the right side because `Real.sqrt` vanishes there. -/
@[simp]
theorem entryB_ambientProject (z : Fin 2 → ℂ) :
    (ambientProject z).entryB = conj (z 1) / (Real.sqrt (ambientDeterminant z) : ℂ) := by
  by_cases h : 0 < ambientDeterminant z
  · rw [ambientProject_of_pos z h, entryB_ofPair]
  · rw [ambientProject_of_nonpos z (not_lt.mp h), entryB_one,
      Real.sqrt_eq_zero'.mpr (not_lt.mp h), Complex.ofReal_zero, div_zero]

/-- The normalization of a column does not change when the column is multiplied by a positive real
number. -/
theorem ambientProject_smul {r : ℝ} (hr : 0 < r) (z : Fin 2 → ℂ) :
    ambientProject (r • z) = ambientProject z := by
  have hrz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsqrt : Real.sqrt (ambientDeterminant (r • z)) = r * Real.sqrt (ambientDeterminant z) := by
    rw [ambientDeterminant_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rcases lt_or_ge 0 (ambientDeterminant z) with h | h
  · have h' : 0 < ambientDeterminant (r • z) := by
      rw [ambientDeterminant_smul]
      positivity
    ext
    · rw [entryA_ambientProject _ h', entryA_ambientProject z h, hsqrt, Pi.smul_apply,
        Complex.real_smul, Complex.ofReal_mul, mul_div_mul_left _ _ hrz]
    · rw [entryB_ambientProject, entryB_ambientProject, hsqrt, Pi.smul_apply, Complex.real_smul,
        map_mul, Complex.conj_ofReal, Complex.ofReal_mul, mul_div_mul_left _ _ hrz]
  · rw [ambientProject_of_nonpos z h, ambientProject_of_nonpos _ ?_]
    rw [ambientDeterminant_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) h

/-- **The shell measure.** The image of Lebesgue measure on `ambientShell` under the
normalization `ambientProject`. -/
def ambientShellMeasure : Measure SU11 := (volume.restrict ambientShell).map ambientProject

/-- The shell measure is the image of Lebesgue measure on the shell. -/
theorem ambientShellMeasure_def :
    ambientShellMeasure = (volume.restrict ambientShell).map ambientProject := (rfl)

/-- The matrix `!![z 0, conj (z 1); z 1, conj (z 0)]` with first column `z`. -/
private def columnMatrix (z : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z 0, conj (z 1); z 1, conj (z 0)]

private theorem continuous_columnMatrix : Continuous columnMatrix := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [columnMatrix] <;> fun_prop

private theorem det_columnMatrix (z : Fin 2 → ℂ) :
    (columnMatrix z).det = (ambientDeterminant z : ℂ) := by
  rw [columnMatrix, Matrix.det_fin_two_of, Complex.mul_conj, mul_comm (conj (z 1)),
    Complex.mul_conj, ambientDeterminant_def, Complex.ofReal_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow, Complex.ofReal_pow]

/-- The normalized matrix is the column matrix divided by the square root of its determinant. -/
private theorem coe_ambientProject (z : Fin 2 → ℂ) (h : 0 < ambientDeterminant z) :
    ((ambientProject z).val : Matrix (Fin 2) (Fin 2) ℂ) =
      ((Real.sqrt (ambientDeterminant z) : ℂ)⁻¹) • columnMatrix z := by
  rw [coe_eq_matrix, entryA_ambientProject z h, entryB_ambientProject z]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [columnMatrix, div_eq_mul_inv, mul_comm, Complex.conj_ofReal]

/-- The normalization of columns is continuous on the open set of columns of positive
determinant. -/
@[fun_prop]
theorem continuousOn_ambientProject :
    ContinuousOn ambientProject {z | 0 < ambientDeterminant z} := by
  refine (Topology.IsEmbedding.subtypeVal.continuousOn_iff).mpr ?_
  refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.continuousOn_iff).mpr ?_
  have hinv : ContinuousOn (fun z : Fin 2 → ℂ ↦ (Real.sqrt (ambientDeterminant z) : ℂ)⁻¹)
      {z | 0 < ambientDeterminant z} :=
    (by fun_prop : Continuous fun z ↦ (Real.sqrt (ambientDeterminant z) : ℂ)).continuousOn.inv₀
      fun z hz ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hz).ne'
  exact (hinv.smul continuous_columnMatrix.continuousOn).congr fun z hz ↦ coe_ambientProject z hz

/-- The normalization of columns is measurable. -/
@[fun_prop]
theorem measurable_ambientProject : Measurable ambientProject := by
  have hs : MeasurableSet {z | 0 < ambientDeterminant z} :=
    measurableSet_lt measurable_const continuous_ambientDeterminant.measurable
  refine measurable_of_restrict_of_restrict_compl hs
    (continuousOn_iff_continuous_domRestrict.mp continuousOn_ambientProject).measurable ?_
  have heq : ({z | 0 < ambientDeterminant z}ᶜ : Set (Fin 2 → ℂ)).domRestrict ambientProject =
      fun _ ↦ (1 : SU11) :=
    funext fun z ↦ ambientProject_of_nonpos z (not_lt.mp z.property)
  rw [heq]
  exact measurable_const

/-- Left multiplication by an element of `SU(1,1)` on columns. -/
private def ambientLeftMul (g : SU11) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  Matrix.mulVecLin (g.val : Matrix (Fin 2) (Fin 2) ℂ)

private theorem columnMatrix_ambientLeftMul (g : SU11) (z : Fin 2 → ℂ) :
    columnMatrix (ambientLeftMul g z) = (g.val : Matrix (Fin 2) (Fin 2) ℂ) * columnMatrix z := by
  simp only [ambientLeftMul, Matrix.mulVecLin_apply, coe_eq_matrix g]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [columnMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem ambientDeterminant_ambientLeftMul (g : SU11) (z : Fin 2 → ℂ) :
    ambientDeterminant (ambientLeftMul g z) = ambientDeterminant z := by
  apply Complex.ofReal_injective
  rw [← det_columnMatrix, ← det_columnMatrix, columnMatrix_ambientLeftMul, Matrix.det_mul,
    Matrix.SpecialLinearGroup.det_coe, one_mul]

/-- Left multiplication on columns preserves Lebesgue measure, as the matrix has determinant
one. -/
private theorem measurePreserving_ambientLeftMul (g : SU11) :
    MeasurePreserving (ambientLeftMul g) volume volume := by
  refine ⟨(ambientLeftMul g).continuous_of_finiteDimensional.measurable, ?_⟩
  simpa only [g.val.det_coe, norm_one, one_pow, ENNReal.ofReal_one, inv_one, one_smul,
    ambientLeftMul, Matrix.coe_mulVecLin] using
    TauCeti.map_mulVec_addHaar_eq_smul (μ := volume) g.val.det_ne_zero

private theorem preimage_ambientShell_ambientLeftMul (g : SU11) :
    ambientLeftMul g ⁻¹' ambientShell = ambientShell := by
  ext z
  simp only [mem_preimage, mem_ambientShell, ambientDeterminant_ambientLeftMul]

/-- On columns of positive determinant the normalization intertwines left multiplication. -/
private theorem ambientProject_ambientLeftMul (g : SU11) {z : Fin 2 → ℂ}
    (h : 0 < ambientDeterminant z) :
    ambientProject (ambientLeftMul g z) = g * ambientProject z := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    coe_ambientProject _ ((ambientDeterminant_ambientLeftMul g z).symm ▸ h),
    ambientDeterminant_ambientLeftMul, columnMatrix_ambientLeftMul, coe_ambientProject z h,
    Matrix.mul_smul]

/-- The first column `(a, conj b)` of an element of `SU(1,1)`. -/
private def groupColumn (g : SU11) : Fin 2 → ℂ := ![g.entryA, conj g.entryB]

private theorem continuous_groupColumn : Continuous groupColumn := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> simp only [groupColumn] <;> fun_prop

private theorem ambientDeterminant_groupColumn (g : SU11) :
    ambientDeterminant (groupColumn g) = 1 := by
  simp only [ambientDeterminant_def, groupColumn, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.norm_conj, norm_entryA_sq_sub_norm_entryB_sq]


/-- A column of positive determinant is the multiple `√(ambientDeterminant z)` of the first
column of its normalization. -/
private theorem smul_groupColumn_ambientProject (z : Fin 2 → ℂ) (h : 0 < ambientDeterminant z) :
    Real.sqrt (ambientDeterminant z) • groupColumn (ambientProject z) = z := by
  have hr : ((Real.sqrt (ambientDeterminant z) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos h).ne'
  funext i
  fin_cases i
  · simp only [Pi.smul_apply, Complex.real_smul, groupColumn, entryA_ambientProject z h]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    field_simp
  · simp only [Pi.smul_apply, Complex.real_smul, groupColumn, entryB_ambientProject z]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_div₀,
      Complex.conj_conj, Complex.conj_ofReal]
    field_simp

/-- A positive multiple of the first column of `g` normalizes to `g`. -/
private theorem ambientProject_smul_groupColumn (g : SU11) {r : ℝ} (hr : 0 < r) :
    ambientProject (r • groupColumn g) = g := by
  have hd := ambientDeterminant_groupColumn g
  rw [ambientProject_smul hr]
  ext
  · rw [entryA_ambientProject _ (hd ▸ one_pos), hd]
    simp [groupColumn]
  · rw [entryB_ambientProject, hd]
    simp [groupColumn]

/-- Half the first column of an element lies in the shell. -/
private theorem inv_two_smul_groupColumn_mem_ambientShell (g : SU11) :
    (2⁻¹ : ℝ) • groupColumn g ∈ ambientShell := by
  rw [mem_ambientShell, ambientDeterminant_smul, ambientDeterminant_groupColumn, mul_one]
  norm_num

/-- If a map `e` of columns preserves Lebesgue measure and the shell, and the normalization turns
it into a measurable `φ` on the shell, then `φ` preserves the shell measure. -/
private theorem map_ambientShellMeasure_of_measurePreserving {e : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (he : MeasurePreserving e volume volume) (hs : e ⁻¹' ambientShell = ambientShell)
    {φ : SU11 → SU11} (hφ : Measurable φ)
    (hcomm : ∀ z ∈ ambientShell, ambientProject (e z) = φ (ambientProject z)) :
    ambientShellMeasure.map φ = ambientShellMeasure := by
  have hshell := he.restrict_preimage isOpen_ambientShell.measurableSet
  rw [hs] at hshell
  have hproj : MeasurePreserving ambientProject (volume.restrict ambientShell)
      ambientShellMeasure := ⟨measurable_ambientProject, ambientShellMeasure_def.symm⟩
  have h := (hproj.comp hshell).congr (hφ.comp measurable_ambientProject) <| by
    filter_upwards [ae_restrict_mem isOpen_ambientShell.measurableSet] with z hz
    exact hcomm z hz
  have hmap := (h.map_of_comp hφ measurable_ambientProject).map_eq
  rwa [← ambientShellMeasure_def] at hmap

/-- The shell over a compact set `K` lies in the compact set of multiples `r • groupColumn g`
with `r ∈ [0, 1]` and `g ∈ K`. -/
private theorem ambientShellMeasure_lt_top_of_isCompact {K : Set SU11} (hK : IsCompact K) :
    ambientShellMeasure K < ⊤ := by
  let scaled : ℝ × SU11 → (Fin 2 → ℂ) := fun p ↦ p.1 • groupColumn p.2
  have hcompact : IsCompact (scaled '' (Icc 0 1 ×ˢ K)) :=
    (isCompact_Icc.prod hK).image (continuous_fst.smul (continuous_groupColumn.comp continuous_snd))
  rw [ambientShellMeasure_def,
    Measure.map_apply measurable_ambientProject hK.isClosed.measurableSet,
    Measure.restrict_apply (measurable_ambientProject hK.isClosed.measurableSet)]
  refine (measure_mono ?_).trans_lt hcompact.measure_lt_top
  rintro z ⟨hz, hzs⟩
  obtain ⟨hpos, hlt⟩ := mem_ambientShell.mp hzs
  exact ⟨(Real.sqrt (ambientDeterminant z), ambientProject z),
    ⟨⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hlt.le⟩, hz⟩,
    smul_groupColumn_ambientProject z hpos⟩

/-- A nonempty open set contains the normalization of an open set of shell columns. -/
private theorem ambientShellMeasure_ne_zero_of_isOpen {U : Set SU11} (hU : IsOpen U)
    (hne : U.Nonempty) : ambientShellMeasure U ≠ 0 := by
  obtain ⟨g, hg⟩ := hne
  have hz := inv_two_smul_groupColumn_mem_ambientShell g
  have hcont : ContinuousOn ambientProject ambientShell :=
    continuousOn_ambientProject.mono fun _ hz ↦ (mem_ambientShell.mp hz).1
  rw [ambientShellMeasure_def, Measure.map_apply measurable_ambientProject hU.measurableSet,
    Measure.restrict_apply (measurable_ambientProject hU.measurableSet), inter_comm]
  refine (hcont.isOpen_inter_preimage isOpen_ambientShell hU).measure_ne_zero
    (volume : Measure (Fin 2 → ℂ)) ⟨_, hz, ?_⟩
  rwa [mem_preimage, ambientProject_smul_groupColumn g (by norm_num)]

/-- **The shell measure is a left Haar measure** on `SU(1,1)`. -/
instance isHaarMeasure_ambientShellMeasure : ambientShellMeasure.IsHaarMeasure where
  lt_top_of_isCompact _ hK := ambientShellMeasure_lt_top_of_isCompact hK
  map_mul_left_eq_self g := map_ambientShellMeasure_of_measurePreserving
    (measurePreserving_ambientLeftMul g) (preimage_ambientShell_ambientLeftMul g)
    (measurable_const_mul g) fun _ hz ↦ ambientProject_ambientLeftMul g (mem_ambientShell.mp hz).1
  open_pos _ := ambientShellMeasure_ne_zero_of_isOpen

/-- The map of columns inducing inversion: it conjugates the first entry and negates the
second. -/
private def ambientInversion (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then conj (z i) else -z i

private theorem measurePreserving_ambientInversion :
    MeasurePreserving ambientInversion volume volume := by
  refine volume_preserving_pi (f := fun (i : Fin 2) (w : ℂ) ↦ if i = 0 then conj w else -w)
    fun i ↦ ?_
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    exact Complex.conjLIE.measurePreserving
  · simpa only [hi, ite_false] using Measure.measurePreserving_neg (volume : Measure ℂ)

private theorem ambientDeterminant_ambientInversion (z : Fin 2 → ℂ) :
    ambientDeterminant (ambientInversion z) = ambientDeterminant z := by
  simp [ambientDeterminant_def, ambientInversion]

private theorem preimage_ambientShell_ambientInversion :
    ambientInversion ⁻¹' ambientShell = ambientShell := by
  ext z
  simp only [mem_preimage, mem_ambientShell, ambientDeterminant_ambientInversion]

private theorem ambientProject_ambientInversion (z : Fin 2 → ℂ) :
    ambientProject (ambientInversion z) = (ambientProject z)⁻¹ := by
  by_cases h : 0 < ambientDeterminant z
  · ext
    · rw [entryA_inv, entryA_ambientProject _ (ambientDeterminant_ambientInversion z ▸ h),
        entryA_ambientProject z h, ambientDeterminant_ambientInversion]
      simp [ambientInversion, Complex.conj_ofReal]
    · rw [entryB_inv, entryB_ambientProject, entryB_ambientProject,
        ambientDeterminant_ambientInversion]
      simp [ambientInversion, neg_div]
  · rw [ambientProject_of_nonpos z (not_lt.mp h), ambientProject_of_nonpos _
      ((ambientDeterminant_ambientInversion z).trans_le (not_lt.mp h)), inv_one]

/-- **The shell measure is inversion invariant.** -/
instance isInvInvariant_ambientShellMeasure : ambientShellMeasure.IsInvInvariant where
  inv_eq_self := map_ambientShellMeasure_of_measurePreserving measurePreserving_ambientInversion
    preimage_ambientShell_ambientInversion measurable_inv
    fun z _ ↦ ambientProject_ambientInversion z

/-- **The shell measure is right invariant**, by left invariance and inversion invariance. -/
instance isMulRightInvariant_ambientShellMeasure : ambientShellMeasure.IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_isInvInvariant ambientShellMeasure

end TauCeti.SU11
