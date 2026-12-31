/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Action
public import TauCeti.Analysis.Normed.Module.Normalize
public import TauCeti.Topology.Algebra.GroupAction.Orbit.Trivialization
public import TauCeti.Topology.ComplexProjectiveSpace.Charts
public import TauCeti.Topology.Homotopy.HurewiczFibration.LocallyTrivial
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
import all TauCeti.Topology.ComplexProjectiveSpace.Basic

/-!
# The Hopf fibration `S¹ → S²ⁿ⁺¹ → CPⁿ`

Complex projective space `CPⁿ` is the quotient of the unit sphere `S²ⁿ⁺¹` of `ℂⁿ⁺¹` by the unit
complex numbers (`TauCeti.ComplexProjectiveSpace`), and the quotient map
`TauCeti.ComplexProjectiveSpace.mk` is the **Hopf fibration**. This file shows that it is a locally
trivial bundle with fibre the unit circle `S¹ ⊆ ℂ`, and hence a Serre fibration. Since `CPⁿ` is
compact Hausdorff, hence normal and paracompact, it is moreover a Hurewicz fibration: it lifts
homotopies from every space, not only from discs.

The charts live over the standard affine opens `{X_k ≠ 0}`. Over such an open, the direction
`v_k / |v_k|` of the `k`th coordinate is a continuous map to the unit circle that is equivariant
for the circle action, so it trivializes the orbit projection (`TauCeti.orbitTrivialization`),
giving the chart `v ↦ ([v], v_k / |v_k|)` (`TauCeti.ComplexProjectiveSpace.hopfTrivialization`).

The chart fibre `sphere (0 : ℂ) 1` is definitionally `Circle`: the carrier of
`Submonoid.unitSphere ℂ`, which defines `Circle`, is that metric sphere. The same subtype and
underlying complex coordinate are used for the inverse chart input and the transition value.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.hopfTrivialization`: the chart of the Hopf fibration over
  `{X_k ≠ 0}`, with fibre the unit circle.
* `TauCeti.ComplexProjectiveSpace.hopfSection` and `TauCeti.ComplexProjectiveSpace.hopfTransition`:
  the normalized affine representatives and the right multipliers relating them on overlaps.
* `TauCeti.ComplexProjectiveSpace.hopfFiberHomeomorph`: the fibre of the Hopf fibration over `[v]`
  is homeomorphic to the unit circle, through `u ↦ u • v`.
* `TauCeti.ComplexProjectiveSpace.hopfFiberCircleHomeomorph`: the same fibre parametrized by
  `ℝ / ℤ`, through `t ↦ e^{2πit} v`.

## Main results

* `hopfTransition_self`, `hopfTransition_mul_hopfTransition`, and `hopfTransition_inv`:
  the identity, cocycle, and inverse laws on affine overlaps.
* `TauCeti.ComplexProjectiveSpace.exists_trivialization_mk`: the Hopf fibration is locally trivial
  with fibre the unit circle.
* `TauCeti.ComplexProjectiveSpace.mk_mem_serreFibrations`: the Hopf fibration is a Serre
  fibration.
* `TauCeti.ComplexProjectiveSpace.isHurewiczFibration_mk`: the Hopf fibration is a Hurewicz
  fibration.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  §4.2, Example 4.44 (the bundle `S¹ → S²ⁿ⁺¹ → CPⁿ` and its charts `v ↦ ([v], v_k / |v_k|)`) and
  Example 4.45 (the case `n = 1`).
-/

public section

noncomputable section

universe w

open Metric Set Topology
open scoped ComplexConjugate

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

variable (k : Fin (n + 1))

/-- The direction `v_k / |v_k|` of the `k`th coordinate is equivariant for the unit complex
numbers on the unit vectors with `v_k ≠ 0`. -/
private theorem sphereDirection_smul_apply (c : sphere (0 : ℂ) 1)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (hv : mk n v ∈ affineOpen k) :
    sphereDirection 1 ((c • v).val k) = c * sphereDirection 1 (v.val k) := by
  have hv' : v.val k ≠ 0 := (mk_mem_affineOpen_iff k v).1 hv
  have h : (c • v).val k = ‖v.val k‖ • ((c * sphereDirection 1 (v.val k) : sphere (0 : ℂ) 1) : ℂ)
      := by
    simp [← mul_smul_comm]
  rw [h, sphereDirection_smul_of_pos _ (norm_pos_iff.2 hv')]

/-- The direction `v_k / |v_k|` of the `k`th coordinate is continuous on the unit vectors with
`v_k ≠ 0`. -/
private theorem continuousOn_sphereDirection_apply :
    ContinuousOn (fun v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ sphereDirection 1
        (v.val k))
      (mk n ⁻¹' affineOpen k) := fun v hv ↦
  ((continuousAt_sphereDirection _ ((mk_mem_affineOpen_iff k v).1 hv)).comp
    (f := fun v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ v.val k)
    ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℂ) k).comp
      continuous_subtypeVal).continuousAt).continuousWithinAt

/-- The **chart of the Hopf fibration** over the affine open `{X_k ≠ 0}` of `CPⁿ`, with fibre the
unit circle. It is the orbit trivialization (`TauCeti.orbitTrivialization`) determined by the
equivariant map `v ↦ v_k / |v_k|`, so it sends a unit vector `v` with `v_k ≠ 0` to
`([v], v_k / |v_k|)`. -/
def hopfTrivialization : Bundle.Trivialization (sphere (0 : ℂ) 1) (mk n) :=
  orbitTrivialization (affineOpen k) (isOpen_affineOpen k)
    (fun v ↦ sphereDirection 1 (v.val k)) (continuousOn_sphereDirection_apply k)
    (sphereDirection_smul_apply k)

variable {k}

@[simp]
theorem hopfTrivialization_baseSet : (hopfTrivialization (n := n) k).baseSet = affineOpen k :=
  orbitTrivialization_baseSet

/-- The fibre coordinate of the chart over `{X_k ≠ 0}` is the direction `v_k / |v_k|` of the
`k`th coordinate. -/
@[simp]
theorem hopfTrivialization_apply (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    hopfTrivialization k v = (mk n v, sphereDirection 1 (v.val k)) :=
  orbitTrivialization_apply v

/-- The fibre coordinate of a Hopf chart intertwines circle multiplication on its source
with multiplication in the fibre. -/
theorem hopfTrivialization_snd_smul (c : sphere (0 : ℂ) 1)
    {v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1} (hv : mk n v ∈ affineOpen k) :
    (hopfTrivialization k (c • v)).2 = c * (hopfTrivialization k v).2 :=
  congrArg Prod.snd (orbitTrivialization_apply_smul (hu := continuousOn_sphereDirection_apply k)
    (hu_smul := sphereDirection_smul_apply k) c hv)

/-- The inverse of the chart over `{X_k ≠ 0}` sends `([v], u)` to `(u * (v_k / |v_k|)⁻¹) • v`. -/
@[simp]
theorem hopfTrivialization_symm_apply_mk {v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hv : mk n v ∈ affineOpen k) (u : sphere (0 : ℂ) 1) :
    (hopfTrivialization k).toOpenPartialHomeomorph.symm (mk n v, u) =
      (u * (sphereDirection 1 (v.val k))⁻¹) • v :=
  orbitTrivialization_symm_apply_mk hv u

/-- The Hopf section over the `k`th affine open. Its `k`th coordinate is positive real. -/
def hopfSection (k : Fin (n + 1)) (b : ComplexProjectiveSpace n) :
    sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  affineUnitVector k (affineChart k b)

/-- The Hopf section is the normalized affine representative. -/
theorem hopfSection_apply (k : Fin (n + 1)) (b : ComplexProjectiveSpace n) :
    hopfSection k b = affineUnitVector k (affineChart k b) := (rfl)

/-- The Hopf section is a right inverse of the projection over its affine open. -/
@[simp]
theorem mk_hopfSection {k : Fin (n + 1)} {b : ComplexProjectiveSpace n} (hb : b ∈ affineOpen k) :
    mk n (hopfSection k b) = b := by
  rw [hopfSection_apply, ← affineParam_def, ← affineChart_symm_apply]
  exact (affineChart k).left_inv (by rwa [affineChart_source])

/-- The normalized affine representative has fibre coordinate `1` in its Hopf chart. -/
@[simp↓] -- Read the section before the general chart formula expands its coordinates.
theorem hopfTrivialization_hopfSection {k : Fin (n + 1)} {b : ComplexProjectiveSpace n}
    (hb : b ∈ affineOpen k) : hopfTrivialization k (hopfSection k b) = (b, 1) := by
  rw [hopfTrivialization_apply, mk_hopfSection hb, hopfSection_apply, affineUnitVector_apply_self]
  congr 1
  have hpos := inv_pos.mpr (norm_pos_iff.2 (affineVector_ne_zero k (affineChart k b)))
  simpa [Complex.real_smul] using
    sphereDirection_smul_of_pos (1 : sphere (0 : ℂ) 1) hpos 1

/-- A Hopf section over an affine overlap lands in the source of the other Hopf chart. -/
theorem hopfSection_mem_source {i j : Fin (n + 1)} {b : ComplexProjectiveSpace n}
    (hi : b ∈ affineOpen i) (hj : b ∈ affineOpen j) :
    hopfSection j b ∈ (hopfTrivialization i).source := by
  apply (hopfTrivialization i).mem_source.2
  simpa only [hopfTrivialization_baseSet, mk_hopfSection hj] using hi

/-- The inverse Hopf chart multiplies the normalized affine representative by the fibre
coordinate. -/
@[simp]
theorem hopfTrivialization_symm_apply {k : Fin (n + 1)} {b : ComplexProjectiveSpace n}
    (hb : b ∈ affineOpen k) (u : Circle) :
    (hopfTrivialization k).toOpenPartialHomeomorph.symm (b, u) = u • hopfSection k b := by
  -- The carrier of `Submonoid.unitSphere ℂ` is the metric unit sphere.
  let u' : sphere (0 : ℂ) 1 := u
  have h := hopfTrivialization_symm_apply_mk (v := hopfSection k b)
    ((mk_hopfSection hb).symm ▸ hb) u'
  have hphase := congrArg Prod.snd (hopfTrivialization_hopfSection hb)
  simp only [hopfTrivialization_apply] at hphase
  rw [mk_hopfSection hb, hphase, inv_one, mul_one] at h
  refine h.trans (Subtype.ext ?_)
  rw [Sphere.coe_sphere_smul, Circle.coe_smul_sphere]

/-- The Hopf transition `gᵢⱼ` is the coordinate of the `j`th section in the `i`th Hopf chart,
viewed in the definitionally equal type `Circle`. -/
def hopfTransition (i j : Fin (n + 1)) (b : ComplexProjectiveSpace n) : Circle :=
  (hopfTrivialization i (hopfSection j b)).2

/-- Read the Hopf transition as the second coordinate of the normalized representative. -/
theorem hopfTransition_apply (i j : Fin (n + 1)) (b : ComplexProjectiveSpace n) :
    hopfTransition i j b = (hopfTrivialization i (hopfSection j b)).2 := (rfl)

/-- In the Hopf charts the coordinate change from `i` to `j` takes `1` to `gⱼᵢ`. -/
theorem hopfTrivialization_coordChange_one {i j : Fin (n + 1)} {b : ComplexProjectiveSpace n}
    (hi : b ∈ affineOpen i) :
    (hopfTrivialization i).coordChange (hopfTrivialization j) b 1 = hopfTransition j i b := by
  simpa only [mk_hopfSection hi, hopfTrivialization_hopfSection hi, hopfTransition_apply] using
    (hopfTrivialization i).coordChange_apply_snd (hopfTrivialization j)
      ((hopfTrivialization i).mem_source.1 (hopfSection_mem_source hi hi))

/-- The Hopf transition gives the right multiplier taking the `i`th section to the `j`th. -/
theorem hopfTransition_smul_hopfSection {i j : Fin (n + 1)} {b : ComplexProjectiveSpace n}
    (hi : b ∈ affineOpen i) (hj : b ∈ affineOpen j) :
    hopfTransition i j b • hopfSection i b = hopfSection j b := by
  rw [← hopfTrivialization_symm_apply hi]
  simpa only [mk_hopfSection hj, hopfTransition_apply] using
    (hopfTrivialization i).symm_apply_mk_proj (hopfSection_mem_source hi hj)

/-- The Hopf transition from an affine chart to itself is the identity. -/
@[simp]
theorem hopfTransition_self {i : Fin (n + 1)} {b : ComplexProjectiveSpace n}
    (hi : b ∈ affineOpen i) : hopfTransition i i b = 1 := by
  rw [hopfTransition_apply]
  exact congrArg Prod.snd (hopfTrivialization_hopfSection hi)

/-- The Hopf transitions multiply on a triple affine overlap. -/
theorem hopfTransition_mul_hopfTransition {i j k : Fin (n + 1)} {b : ComplexProjectiveSpace n}
    (hi : b ∈ affineOpen i) (hj : b ∈ affineOpen j) (hk : b ∈ affineOpen k) :
    hopfTransition i j b * hopfTransition j k b = hopfTransition i k b := by
  apply IsCancelSMul.right_cancel _ _ (hopfSection i b)
  rw [mul_comm, mul_smul, hopfTransition_smul_hopfSection hi hj,
    hopfTransition_smul_hopfSection hj hk, hopfTransition_smul_hopfSection hi hk]

/-- Reversing the chart order inverts the Hopf transition on an affine overlap. -/
theorem hopfTransition_inv {i j : Fin (n + 1)} {b : ComplexProjectiveSpace n}
    (hi : b ∈ affineOpen i) (hj : b ∈ affineOpen j) :
    hopfTransition j i b = (hopfTransition i j b)⁻¹ :=
  eq_inv_of_mul_eq_one_right ((hopfTransition_mul_hopfTransition hi hj hi).trans
    (hopfTransition_self hi))

/-- On an affine overlap the transition `gᵢⱼ` is the direction of the homogeneous ratio
`Xᵢ / Xⱼ`. -/
theorem coe_hopfTransition_eq_normalize_ratio {i j : Fin (n + 1)} {b : ComplexProjectiveSpace n}
    (hi : b ∈ affineOpen i) (hj : b ∈ affineOpen j) :
    (hopfTransition i j b : ℂ) = NormedSpace.normalize (ratio j i b) := by
  let a := ‖affineVector j (affineChart j b)‖⁻¹
  have hw : (hopfSection j b).val i ≠ 0 :=
    (mk_mem_affineOpen_iff i _).1 (by rwa [mk_hopfSection hj])
  have ha : 0 < a :=
    inv_pos.mpr (norm_pos_iff.2 (affineVector_ne_zero _ _))
  have hratio : ratio j i b = (hopfSection j b).val i / (a : ℂ) :=
    calc
      ratio j i b = ratio j i (mk n (hopfSection j b)) := by rw [mk_hopfSection hj]
      _ = _ := by rw [ratio_mk, hopfSection_apply, affineUnitVector_apply_self]
  have hcoord : (hopfSection j b).val i = a • ratio j i b := by
    rw [Complex.real_smul, hratio, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ha.ne')]
  rw [hopfTransition_apply, hopfTrivialization_apply, coe_sphereDirection_of_ne_zero _ hw, hcoord]
  exact NormedSpace.normalize_smul_of_pos ha _

/-- On `CP¹`, the transition from the section over `X₀ ≠ 0` to the section over `X₁ ≠ 0`
at `[1:z]` is the unit complex number `conj z / ‖z‖`. -/
theorem coe_hopfTransition_zero_one_affineParam (z : ℂ) (hz : z ≠ 0) :
    (hopfTransition 0 1 (affineParam 0 (fun _ : Fin 1 ↦ z)) : ℂ) = conj z / ‖z‖ := by
  have h₀ : affineParam 0 (fun _ : Fin 1 ↦ z) ∈ affineOpen 0 := by
    simp [affineParam_mem_affineOpen_iff]
  have h₁ : affineParam 0 (fun _ : Fin 1 ↦ z) ∈ affineOpen 1 := by
    simpa [affineParam_mem_affineOpen_iff, Fin.insertNth_zero'] using hz
  have hratio : ratio 0 1 (affineParam 0 (fun _ : Fin 1 ↦ z)) = z := by
    simp [ratio_affineParam, Fin.insertNth_zero']
  rw [hopfTransition_inv h₁ h₀, Circle.coe_inv_eq_conj,
    coe_hopfTransition_eq_normalize_ratio h₁ h₀, hratio, NormedSpace.normalize_eq_div_norm]
  -- The real algebra map on `ℂ` is the complex coercion of a real number.
  change conj (z / (‖z‖ : ℂ)) = _
  rw [map_div₀, Complex.conj_ofReal]

variable (n) in
/-- **The Hopf fibration is locally trivial**: every point of `CPⁿ` lies in the base of a chart of
`S²ⁿ⁺¹ → CPⁿ` with fibre the unit circle. -/
theorem exists_trivialization_mk (p : ComplexProjectiveSpace n) :
    ∃ e : Bundle.Trivialization (sphere (0 : ℂ) 1) (mk n), p ∈ e.baseSet :=
  let ⟨k, hk⟩ := exists_mem_affineOpen p
  ⟨hopfTrivialization k, by rwa [hopfTrivialization_baseSet]⟩

variable (n) in
/-- The Hopf fibration `S²ⁿ⁺¹ → CPⁿ` as a morphism of `TopCat`. -/
abbrev hopfHom :
    _root_.TopCat.of (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) ⟶
      _root_.TopCat.of (ComplexProjectiveSpace n) :=
  _root_.TopCat.ofHom ⟨mk n, continuous_mk n⟩

variable (n) in
/-- **The Hopf fibration `S²ⁿ⁺¹ → CPⁿ` is a Serre fibration**, being locally trivial with fibre the
unit circle. -/
theorem mk_mem_serreFibrations : TopCat.serreFibrations (hopfHom n) :=
  TopCat.mem_serreFibrations_of_exists_trivialization (exists_trivialization_mk n)

variable (n) in
/-- **The Hopf fibration `S²ⁿ⁺¹ → CPⁿ` is a Hurewicz fibration**, for test spaces in every
universe: it is locally trivial with fibre the unit circle, and `CPⁿ` is compact Hausdorff, hence
normal and paracompact. -/
theorem isHurewiczFibration_mk : IsHurewiczFibration.{w} (mk n) :=
  isHurewiczFibration_of_exists_trivialization (exists_trivialization_mk n)

/-! ### The fibre -/

variable (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)

/-- The orbit map `u ↦ u • v` of the unit circle on a unit vector `v` lands in the fibre of the Hopf
fibration over `[v]`. -/
private def orbitFiber (u : sphere (0 : ℂ) 1) : mk n ⁻¹' {mk n v} :=
  ⟨u • v, by simp⟩

/-- The **fibre of the Hopf fibration** over `[v]` is homeomorphic to the unit circle, through the
orbit map `u ↦ u • v`. -/
def hopfFiberHomeomorph : sphere (0 : ℂ) 1 ≃ₜ mk n ⁻¹' {mk n v} :=
  have hc : Continuous (orbitFiber v) :=
    (continuous_id.smul continuous_const).subtype_mk _
  have hb : Function.Bijective (orbitFiber v) := by
    refine ⟨fun u u' h ↦ ?_, fun w ↦ ?_⟩
    · have h' := congrArg (fun w : mk n ⁻¹' {mk n v} ↦ (w.val : EuclideanSpace ℂ (Fin (n + 1)))) h
      simp only [orbitFiber, Sphere.coe_sphere_smul] at h'
      exact Subtype.ext (smul_left_injective ℂ (ne_zero_of_mem_unit_sphere v) h')
    · obtain ⟨c, hc⟩ := (mk_eq_mk_iff n w v).1 w.property
      exact ⟨c, Subtype.ext hc⟩
  hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)

@[simp]
theorem coe_hopfFiberHomeomorph_apply (u : sphere (0 : ℂ) 1) :
    (hopfFiberHomeomorph v u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) = u • v :=
  (rfl)

/-- The unit `1` of the circle corresponds to `v` itself in the fibre over `[v]`. -/
@[simp]
theorem hopfFiberHomeomorph_one : hopfFiberHomeomorph v 1 = ⟨v, rfl⟩ :=
  Subtype.ext (one_smul _ v)

/-- The parametrization `t ↦ e^{2πit} v` of the fibre of the Hopf fibration over `[v]` by the
circle `ℝ / ℤ`. -/
def hopfFiberCircleHomeomorph : AddCircle (1 : ℝ) ≃ₜ mk n ⁻¹' {mk n v} :=
  (AddCircle.homeomorphUnitSphere one_ne_zero).trans (hopfFiberHomeomorph v)

@[simp]
theorem coe_hopfFiberCircleHomeomorph_apply (t : AddCircle (1 : ℝ)) :
    (hopfFiberCircleHomeomorph v t : EuclideanSpace ℂ (Fin (n + 1))) =
      (AddCircle.toCircle t : ℂ) • (v : EuclideanSpace ℂ (Fin (n + 1))) := by
  simp [hopfFiberCircleHomeomorph]

end TauCeti.ComplexProjectiveSpace
