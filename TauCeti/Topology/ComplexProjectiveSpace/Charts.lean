/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TauCeti.Analysis.Normed.Module.Normalize

/-!
# Homogeneous-coordinate charts on complex projective space

On the open set where the homogeneous coordinate `k` is nonzero, the ratios `X_j / X_k`
give a homeomorphism with complex affine space. These charts are constructed directly on the
circle quotient of the unit sphere. The inverse inserts a coordinate equal to one and normalizes
the resulting vector to unit length. The other coordinates may vanish.

The chart sources cover projective space, including in dimension zero. Their overlap functions
are the usual homogeneous ratios; these formulas provide the complex atlas and the comparison
with homogeneous-coordinate charts of toric projective space. On the projective line,
`[z : 1] = [1 : w]` exactly when `z w = 1`
(`TauCeti.ComplexProjectiveSpace.affineParam_one_eq_affineParam_zero_iff`).

## References

* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §§3.1 and 3.4.
-/

public section

open Metric Set Topology

namespace TauCeti.ComplexProjectiveSpace

noncomputable section

variable {n : ℕ}

/-- The homogeneous ratio `X_j / X_k`. Outside the chart `X_k ≠ 0` it is zero, following
the convention for division in `ℂ`. -/
def ratio (k j : Fin (n + 1)) : ComplexProjectiveSpace n → ℂ :=
  ComplexProjectiveSpace.lift n (fun v ↦ v.val j / v.val k) fun c _ ↦
    mul_div_mul_left _ _ (ne_zero_of_mem_unit_sphere c)

/-- Homogeneous ratios can be computed on any unit-vector representative. -/
@[simp]
theorem ratio_mk (k j : Fin (n + 1))
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ratio k j (mk n v) = v.val j / v.val k :=
  ComplexProjectiveSpace.lift_mk n _ _ v

/-- The standard affine open where the `k`th homogeneous coordinate is nonzero. -/
def affineOpen (k : Fin (n + 1)) : Set (ComplexProjectiveSpace n) :=
  {p | ratio k k p ≠ 0}

/-- A standard affine open is characterized by the nonvanishing of its normalizing ratio. -/
@[simp]
theorem mem_affineOpen_iff (k : Fin (n + 1)) (p : ComplexProjectiveSpace n) :
    p ∈ affineOpen k ↔ ratio k k p ≠ 0 := Iff.rfl

/-- The class of a unit vector lies in the `k`th affine open exactly when its `k`th coordinate is
nonzero. -/
theorem mk_mem_affineOpen_iff (k : Fin (n + 1))
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    mk n v ∈ affineOpen k ↔ v.val k ≠ 0 := by
  simp

/-- The normalizing homogeneous ratio is one on its affine chart domain. -/
@[simp]
theorem ratio_self_eq_one (k : Fin (n + 1)) {p : ComplexProjectiveSpace n}
    (hp : p ∈ affineOpen k) : ratio k k p = 1 := by
  obtain ⟨v, rfl⟩ := mk_surjective n p
  have hk : v.val k ≠ 0 := by simpa using hp
  simpa only [ratio_mk] using div_self hk

/-- The homogeneous-coordinate chart domains are open for the sphere-quotient topology. -/
theorem isOpen_affineOpen (k : Fin (n + 1)) : IsOpen (affineOpen k) := by
  apply (isOpenQuotientMap_mk n).isQuotientMap.isOpen_preimage.mp
  convert (isOpen_ne_fun
    ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℂ) k).comp continuous_subtypeVal)
    (continuous_const (y := (0 : ℂ)))) using 1
  ext v
  simp

/-- Every projective point has a nonzero homogeneous coordinate. -/
theorem exists_mem_affineOpen (p : ComplexProjectiveSpace n) :
    ∃ k, p ∈ affineOpen k := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h v =>
    by_contra! h
    have hv : v.val = 0 := by
      ext k
      simpa using h k
    simpa [hv] using v.property

/-- Homogeneous ratios are continuous on any chart where their denominator is nonzero. -/
theorem continuousOn_ratio (k j : Fin (n + 1)) : ContinuousOn (ratio k j) (affineOpen k) := by
  intro p hp
  obtain ⟨v, rfl⟩ := mk_surjective n p
  have hk : v.val k ≠ 0 := by simpa using hp
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_lift
  exact ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℂ) j).comp
    continuous_subtypeVal).continuousAt.div
    (((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℂ) k).comp
      continuous_subtypeVal).continuousAt) hk

/-- The homogeneous coordinate vector `(z₀, …, 1, …, z_{n-1})` of the point with affine
coordinates `z` in the chart `X_k ≠ 0`, with the entry `1` in position `k`. -/
def affineVector (k : Fin (n + 1)) (z : Fin n → ℂ) :
    EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z)

/-- The homogeneous coordinate vector of an affine point has the entry `1` in position `k`. -/
@[simp]
theorem affineVector_apply_self (k : Fin (n + 1)) (z : Fin n → ℂ) : affineVector k z k = 1 := by
  simp [affineVector]

/-- The homogeneous coordinate vector of an affine point has its affine coordinates away from
position `k`. -/
@[simp]
theorem affineVector_apply_succAbove (k : Fin (n + 1)) (z : Fin n → ℂ) (j : Fin n) :
    affineVector k z (k.succAbove j) = z j := by
  simp [affineVector]

/-- The homogeneous coordinate vector of the centre of the chart `X_k ≠ 0` is the basis vector
`e_k`. -/
@[simp]
theorem affineVector_zero (k : Fin (n + 1)) :
    affineVector k (0 : Fin n → ℂ) = EuclideanSpace.single k 1 := by
  ext i
  induction i using Fin.succAboveCases k <;> simp [Fin.succAbove_ne]

/-- The homogeneous coordinate vector of an affine point is nonzero. -/
theorem affineVector_ne_zero (k : Fin (n + 1)) (z : Fin n → ℂ) :
    affineVector k z ≠ 0 := by
  intro h
  simpa [h] using affineVector_apply_self k z

/-- The homogeneous coordinate vector depends continuously on the affine coordinates. -/
@[fun_prop]
theorem continuous_affineVector (k : Fin (n + 1)) : Continuous (affineVector (n := n) k) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℂ)).comp
    (continuous_const.finInsertNth k continuous_id)

/-- The squared norm of the homogeneous coordinate vector of the point with affine coordinates `z`
is `1 + ∑ |z_j|²`. -/
theorem norm_affineVector_sq (k : Fin (n + 1)) (z : Fin n → ℂ) :
    ‖affineVector k z‖ ^ 2 = 1 + ∑ j, ‖z j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k]
  simp

/-- Inserting a zero coordinate in position `k`, as a continuous linear map into
`EuclideanSpace ℂ (Fin (n + 1))`. It is the derivative of `affineVector k`. -/
def insertZeroL (k : Fin (n + 1)) : (Fin n → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) k 0 v)
      map_add' := fun v w ↦ by
        ext i
        induction i using Fin.succAboveCases k <;> simp
      map_smul' := fun c v ↦ by
        ext i
        induction i using Fin.succAboveCases k <;> simp }

/-- The value of `insertZeroL k` at `v` is `v` with a zero inserted in position `k`. -/
theorem insertZeroL_apply (k : Fin (n + 1)) (v : Fin n → ℂ) :
    insertZeroL k v = WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) k 0 v) :=
  (rfl)

/-- Inserting a zero coordinate in position `k` gives the entry `0` in position `k`. -/
@[simp]
theorem insertZeroL_apply_self (k : Fin (n + 1)) (v : Fin n → ℂ) : insertZeroL k v k = 0 := by
  simp [insertZeroL_apply]

/-- Inserting a zero coordinate in position `k` keeps the coordinates of `v` away from
position `k`. -/
@[simp]
theorem insertZeroL_apply_succAbove (k : Fin (n + 1)) (v : Fin n → ℂ) (j : Fin n) :
    insertZeroL k v (k.succAbove j) = v j := by
  simp [insertZeroL_apply]

/-- The unit representative `w / ‖w‖` of the point with affine coordinates `z` in the chart
`X_k ≠ 0`, for its homogeneous coordinate vector `w = affineVector k z`. -/
def affineUnitVector (k : Fin (n + 1)) :
    C((Fin n → ℂ), sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
  normalizeToSphere (affineVector k) (continuous_affineVector k) (affineVector_ne_zero k)

/-- The unit representative of an affine point is its homogeneous coordinate vector divided by
its norm. -/
theorem coe_affineUnitVector_apply (k : Fin (n + 1)) (z : Fin n → ℂ) :
    (affineUnitVector k z : EuclideanSpace ℂ (Fin (n + 1))) =
      ‖affineVector k z‖⁻¹ • affineVector k z := by
  rw [affineUnitVector, coe_normalizeToSphere_apply, NormedSpace.normalize]

/-- The unit representative of the centre of the chart `X_k ≠ 0` is the basis vector `e_k`. -/
@[simp]
theorem coe_affineUnitVector_zero (k : Fin (n + 1)) :
    (affineUnitVector k (0 : Fin n → ℂ) : EuclideanSpace ℂ (Fin (n + 1))) =
      EuclideanSpace.single k 1 := by
  simp [coe_affineUnitVector_apply]

/-- The coordinates of the unit representative `w / ‖w‖` of an affine point. -/
theorem affineUnitVector_apply (k : Fin (n + 1)) (z : Fin n → ℂ) (i : Fin (n + 1)) :
    (affineUnitVector k z : EuclideanSpace ℂ (Fin (n + 1))) i =
      (‖affineVector k z‖⁻¹ : ℝ) * affineVector k z i := by
  rw [coe_affineUnitVector_apply]
  simp [Complex.real_smul]

/-- The coordinate `k` of the unit representative of an affine point of the chart `X_k ≠ 0` is
the positive real number `1 / ‖w‖`. -/
@[simp]
theorem affineUnitVector_apply_self (k : Fin (n + 1)) (z : Fin n → ℂ) :
    (affineUnitVector k z : EuclideanSpace ℂ (Fin (n + 1))) k = (‖affineVector k z‖⁻¹ : ℝ) := by
  rw [affineUnitVector_apply, affineVector_apply_self, mul_one]

/-- The projective point whose `k`th coordinate is one and whose remaining coordinates are `z`.
The representative is normalized only to meet the unit-sphere carrier. -/
def affineParam (k : Fin (n + 1)) (z : Fin n → ℂ) : ComplexProjectiveSpace n :=
  mk n (affineUnitVector k z)

/-- The standard affine parametrization is the class of the unit representative. -/
theorem affineParam_def (k : Fin (n + 1)) (z : Fin n → ℂ) :
    affineParam k z = mk n (affineUnitVector k z) :=
  (rfl)

/-- The homogeneous ratios of a standard affine parametrization are ratios of its inserted
coordinates. -/
@[simp]
theorem ratio_affineParam (k l j : Fin (n + 1)) (z : Fin n → ℂ) :
    ratio l j (affineParam k z) =
      Fin.insertNth (α := fun _ ↦ ℂ) k 1 z j /
        Fin.insertNth (α := fun _ ↦ ℂ) k 1 z l := by
  have hn := norm_ne_zero_iff.2 (affineVector_ne_zero k z)
  simp only [affineParam, ratio_mk, affineUnitVector, coe_normalizeToSphere_apply,
    NormedSpace.normalize, PiLp.smul_apply, affineVector, Complex.real_smul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hn))

/-- Standard affine parametrizations are continuous, including on all coordinate hyperplanes. -/
@[fun_prop]
theorem continuous_affineParam (k : Fin (n + 1)) : Continuous (affineParam k) := by
  exact (continuous_mk n).comp (affineUnitVector k).continuous

/-- Homogeneous ratios recover a point on their affine domain. -/
@[simp]
theorem affineParam_ratio (k : Fin (n + 1)) {p : ComplexProjectiveSpace n}
    (hp : p ∈ affineOpen k) :
    affineParam k (fun j ↦ ratio k (k.succAbove j) p) = p := by
  obtain ⟨v, rfl⟩ := mk_surjective n p
  have hk : v.val k ≠ 0 := by simpa using hp
  simp only [ratio_mk]
  let z := fun j ↦ v.val (k.succAbove j) / v.val k
  let w := affineUnitVector k z
  have hw (j) : w.val j = (‖affineVector k z‖⁻¹ : ℝ) • (v.val j / v.val k) := by
    induction j using k.succAboveCases with
    | x => simp [w, affineUnitVector, NormedSpace.normalize, affineVector, hk]
    | p j => simp [w, affineUnitVector, NormedSpace.normalize, affineVector, z]
  let c : ℂ := (‖affineVector k z‖⁻¹ : ℝ) / v.val k
  have hsmul : c • v.val = w.val := by
    ext j
    rw [hw]
    simp [c, div_mul_eq_mul_div, mul_div_assoc]
  have hc : ‖c‖ = 1 := by
    have h := congrArg norm hsmul
    simpa only [norm_smul, mem_sphere_zero_iff_norm.1 v.property,
      mem_sphere_zero_iff_norm.1 w.property, mul_one] using h
  exact (mk_eq_mk_iff n w v).2 ⟨⟨c, mem_sphere_zero_iff_norm.2 hc⟩, Subtype.ext hsmul⟩

/-- The standard homogeneous-ratio chart on the sphere-quotient projective space. -/
def affineChart (k : Fin (n + 1)) :
    OpenPartialHomeomorph (ComplexProjectiveSpace n) (Fin n → ℂ) where
  toFun p j := ratio k (k.succAbove j) p
  invFun := affineParam k
  source := affineOpen k
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := by simp
  left_inv' _ hp := affineParam_ratio k hp
  right_inv' z _ := by ext j; simp
  open_source := isOpen_affineOpen k
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_pi.2 fun j ↦ continuousOn_ratio k (k.succAbove j)
  continuousOn_invFun := (continuous_affineParam k).continuousOn

/-- The source of the standard chart is its homogeneous-coordinate nonvanishing locus. -/
@[simp]
theorem affineChart_source (k : Fin (n + 1)) : (affineChart k).source = affineOpen k := (rfl)

/-- The standard chart takes values in the whole complex affine space. -/
@[simp]
theorem affineChart_target (k : Fin (n + 1)) : (affineChart k).target = univ := (rfl)

/-- The standard affine chart reads homogeneous ratios. -/
@[simp]
theorem affineChart_apply (k : Fin (n + 1)) (p : ComplexProjectiveSpace n) (j : Fin n) :
    affineChart k p j = ratio k (k.succAbove j) p := (rfl)

/-- The inverse standard chart inserts the normalizing coordinate one. -/
@[simp]
theorem affineChart_symm_apply (k : Fin (n + 1)) (z : Fin n → ℂ) :
    (affineChart k).symm z = affineParam k z := (rfl)

/-- On its domain, the standard chart together with the normalizing coordinate one gives all
homogeneous ratios. -/
theorem insertNth_affineChart (k : Fin (n + 1)) {p : ComplexProjectiveSpace n}
    (hp : p ∈ affineOpen k) (j : Fin (n + 1)) :
    Fin.insertNth (α := fun _ ↦ ℂ) k 1 (affineChart k p) j = ratio k j p := by
  induction j using k.succAboveCases with
  | x => simp [ratio_self_eq_one k hp]
  | p j => simp

/-- On a chart overlap the only restriction is nonvanishing of the new denominator. -/
@[simp↓]
theorem affineParam_mem_affineOpen_iff (k l : Fin (n + 1)) (z : Fin n → ℂ) :
    affineParam k z ∈ affineOpen l ↔ Fin.insertNth (α := fun _ ↦ ℂ) k 1 z l ≠ 0 := by
  simp [mem_affineOpen_iff]

/-- The point `affineParam k 0`, whose only nonzero homogeneous coordinate is the coordinate `k`,
lies in the affine open `X_l ≠ 0` exactly when `l = k`. -/
@[simp↓ high]
theorem affineParam_zero_mem_affineOpen_iff (k l : Fin (n + 1)) :
    affineParam k 0 ∈ affineOpen l ↔ l = k := by
  rw [affineParam_mem_affineOpen_iff]
  rcases eq_or_ne l k with rfl | h
  · simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
    simp

/-- For `z ≠ 0`, the point `[1 : z : 0 : ⋯ : 0]` lies in the affine open `X₁ ≠ 0`. -/
theorem affineParam_zero_single_mem_affineOpen_one {z : ℂ} (hz : z ≠ 0) :
    affineParam 0 (Pi.single 0 z : Fin (n + 1) → ℂ) ∈ affineOpen 1 := by
  rw [affineParam_mem_affineOpen_iff]
  simpa using hz

/-- For `z ≠ 0`, the point `[1 : z : 0 : ⋯ : 0]` is `[z⁻¹ : 1 : 0 : ⋯ : 0]`. -/
theorem affineParam_zero_single_eq {z : ℂ} (hz : z ≠ 0) :
    affineParam 0 (Pi.single 0 z : Fin (n + 1) → ℂ) = affineParam 1 (Pi.single 0 z⁻¹) := by
  rw [← affineParam_ratio 1 (affineParam_zero_single_mem_affineOpen_one hz)]
  congr 1
  ext j
  rw [ratio_affineParam]
  induction j using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.succAbove, Fin.lt_def]

/-- The points `[z : 1]` and `[1 : w]` of the projective line agree exactly when `w` is the inverse
of `z`. -/
@[simp]
theorem affineParam_one_eq_affineParam_zero_iff {z w : ℂ} :
    affineParam (n := 1) 1 (fun _ ↦ z) = affineParam 0 (fun _ ↦ w) ↔ z * w = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h₀ := congrArg (ratio 1 0) h
    have h₁ := congrArg (ratio 1 1) h
    have hw : w ≠ 0 := by rintro rfl; simp at h₁
    -- By definition `(1 : Fin 2).succAbove 0` is `0`.
    have hz : Fin.insertNth (α := fun _ ↦ ℂ) (1 : Fin 2) 1 (fun _ ↦ z) 0 = z :=
      Fin.insertNth_apply_succAbove (1 : Fin 2) _ _ 0
    have h₀ : z = w⁻¹ := by simpa [hz] using h₀
    rw [h₀, inv_mul_cancel₀ hw]
  · have hw : w ≠ 0 := right_ne_zero_of_mul_eq_one h
    have hs (c : ℂ) : (fun _ : Fin 1 ↦ c) = Pi.single 0 c := by ext j; simp [Subsingleton.elim j 0]
    rw [hs, hs, affineParam_zero_single_eq hw, eq_inv_of_mul_eq_one_left h]

/-- The transition between standard affine charts is the usual homogeneous-ratio formula. -/
@[simp↓]
theorem affineChart_transition (k l : Fin (n + 1)) (z : Fin n → ℂ) (j : Fin n) :
    affineChart l ((affineChart k).symm z) j =
      Fin.insertNth (α := fun _ ↦ ℂ) k 1 z (l.succAbove j) /
        Fin.insertNth (α := fun _ ↦ ℂ) k 1 z l := by
  simp only [affineChart_symm_apply, affineChart_apply, ratio_affineParam]

end

end TauCeti.ComplexProjectiveSpace
