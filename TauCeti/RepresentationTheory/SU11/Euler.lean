/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.RepresentationTheory.SU11.Basic
import Mathlib.Analysis.SpecialFunctions.Arsinh
import TauCeti.Analysis.Complex.Circle.HalfAngle

/-!
# Euler angles of `SU(1,1)`

Every element of `SU(1,1)` has the form `rotation α * boost t * rotation γ` with
`0 ≤ α < 2π`, `t ≥ 0`, and `-2π ≤ γ < 2π`. The coordinates in these ranges are unique
when the off-diagonal entry is nonzero, which is equivalent to `t > 0`.
`SU11.continuous_euler` gives the measurability needed to push forward the Euler Haar
density from the positive-boost domain to the group. `SU11.bijOn_euler` gives each element
with nonzero upper-right entry exactly one parameter triple in that domain.
`SU11.cosh_of_boost_mul_euler` reads the boost parameter of a product `b_{t₁} k_φ b_{t₂}` off
its upper-left entry: `cosh t = cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ`. Transposition
exchanges the outer angles, `g(α, t, γ)ᵀ = g(γ, t, α)` (`SU11.transpose_euler`). The rotations form
the diagonal subgroup `SU11.diagonalSubgroup` of the elements with vanishing off-diagonal entry; it
is compact (`SU11.isCompact_diagonalSubgroup`), and more generally the off-diagonal entry is bounded
only on relatively compact sets (`SU11.isCompact_setOf_norm_entryB_le`).

The order of the factors and the half-angle convention follow Vilenkin and Klimyk,
*Representation of Lie Groups and Special Functions*, Vol. 1, §6.1.1, (10)–(12). The formula
for the boost parameter of a product is their §6.6.1, p. 326.

`SU11.cosh_of_boost_mul_euler` is adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), file `SFVK/SU11/MatrixElements.lean`
(`cosh_of_boost_mul_euler`).
-/

public section

open Real Set

namespace TauCeti.SU11

/-- The diagonal rotation with entries `exp (i α/2)` and `exp (-i α/2)`. -/
noncomputable def rotation (α : ℝ) : SU11 :=
  ofPair (Circle.exp (α / 2)) 0 (by simp only [Circle.norm_coe, norm_zero, one_pow, zero_pow
    (by decide : 2 ≠ 0), sub_zero])

@[simp]
theorem entryA_rotation (α : ℝ) : (rotation α).entryA = (Circle.exp (α / 2) : ℂ) := by
  simp [rotation]

@[simp]
theorem entryB_rotation (α : ℝ) : (rotation α).entryB = 0 := by simp [rotation]

@[simp]
theorem rotation_zero : rotation 0 = 1 := by ext <;> simp

/-- The rotation parameters add under multiplication. -/
theorem rotation_add (α γ : ℝ) : rotation (α + γ) = rotation α * rotation γ := by
  ext <;> simp only [entryA_rotation, entryB_rotation, entryA_mul, entryB_mul,
    mul_zero, zero_mul, add_zero, add_div, Circle.exp_add, Circle.coe_mul]

/-- The inverse of a rotation is the rotation by the opposite angle. -/
@[simp]
theorem rotation_inv (α : ℝ) : (rotation α)⁻¹ = rotation (-α) :=
  inv_eq_of_mul_eq_one_right (by rw [← rotation_add, add_neg_cancel, rotation_zero])

/-- Rotation depends continuously on its angle. -/
@[fun_prop]
theorem continuous_rotation : Continuous rotation := by
  rw [continuous_iff_entryA_entryB]
  constructor
  · simp only [entryA_rotation]
    exact continuous_subtypeVal.comp (Circle.exp.continuous.comp (continuous_id.div_const 2))
  · simp only [entryB_rotation]
    exact continuous_const

/-- A full turn in the angle parameter is represented by the matrix `-1`. -/
theorem coe_rotation_two_pi :
    ((rotation (2 * π)).val : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [coe_eq_matrix]
  conv_rhs => rw [Matrix.eta_fin_two (-1 : Matrix (Fin 2) (Fin 2) ℂ)]
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- Two full turns in the angle parameter give the identity. -/
@[simp]
theorem rotation_four_pi : rotation (4 * π) = 1 := by
  have h : 4 * π / 2 = 2 * π := by ring
  ext <;> simp only [entryA_rotation, h, Circle.exp_two_pi, Circle.coe_one, entryA_one,
    entryB_rotation, entryB_one]

/-- The real symmetric boost with diagonal `cosh (t/2)` and off-diagonal `sinh (t/2)`. -/
noncomputable def boost (t : ℝ) : SU11 :=
  ofPair (cosh (t / 2)) (sinh (t / 2)) (by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using cosh_sq_sub_sinh_sq (t / 2))

@[simp]
theorem entryA_boost (t : ℝ) : (boost t).entryA = (cosh (t / 2) : ℂ) := by simp [boost]

@[simp]
theorem entryB_boost (t : ℝ) : (boost t).entryB = (sinh (t / 2) : ℂ) := by simp [boost]

@[simp]
theorem boost_zero : boost 0 = 1 := by ext <;> simp

/-- The boost parameters add under multiplication. -/
theorem boost_add (s t : ℝ) : boost (s + t) = boost s * boost t := by
  ext
  · simp only [entryA_mul, entryA_boost, entryB_boost, add_div, Real.cosh_add, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]
  · simp only [entryB_mul, entryA_boost, entryB_boost, add_div, Real.sinh_add, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal, add_comm]

/-- A real boost depends continuously on its parameter. -/
@[fun_prop]
theorem continuous_boost : Continuous boost := by
  rw [continuous_iff_entryA_entryB]
  constructor
  · simp only [entryA_boost]
    fun_prop
  · simp only [entryB_boost]
    fun_prop

/-- The Euler product with outer rotation parameters `α`, `γ` and boost parameter `t`. -/
noncomputable def euler (α t γ : ℝ) : SU11 := rotation α * boost t * rotation γ

/-- The Euler product in terms of the rotation and boost. -/
theorem euler_def (α t γ : ℝ) : euler α t γ = rotation α * boost t * rotation γ := (rfl)

/-- The Euler map from triples of real parameters is continuous. -/
@[fun_prop]
theorem continuous_euler : Continuous (fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2) := by
  simp only [euler_def]
  fun_prop

/-- The upper-left entry in Euler coordinates has phase `(α + γ)/2`. -/
@[simp]
theorem entryA_euler (α t γ : ℝ) :
    (euler α t γ).entryA = (cosh (t / 2) : ℂ) * (Circle.exp ((α + γ) / 2) : ℂ) := by
  simp only [euler_def, entryA_mul, entryA_rotation, entryB_rotation, star_zero, mul_zero,
    zero_mul, add_zero, entryA_boost, add_div, Circle.exp_add, Circle.coe_mul]
  ring

/-- The upper-right entry is the unit complex factor at angle `(α - γ)/2`
scaled by the signed amplitude `sinh (t / 2)`. -/
theorem entryB_euler (α t γ : ℝ) :
    (euler α t γ).entryB = (sinh (t / 2) : ℂ) * (Circle.exp ((α - γ) / 2) : ℂ) := by
  have hconj : star (Circle.exp (γ / 2) : ℂ) = (↑((Circle.exp (γ / 2))⁻¹) : ℂ) :=
    (Circle.coe_inv_eq_conj _).symm
  simp only [euler_def, entryB_mul, entryB_rotation, mul_zero, zero_mul, zero_add, add_zero,
    entryA_rotation, entryB_boost]
  rw [hconj, sub_div, Circle.exp_sub, Circle.coe_div, Circle.coe_inv, div_eq_mul_inv]
  ring

/-- The absolute size of the upper-right entry is determined by the boost parameter. -/
@[simp]
theorem norm_entryB_euler (α t γ : ℝ) : ‖(euler α t γ).entryB‖ = |sinh (t / 2)| := by
  simp only [entryB_euler, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]

/-- The off-diagonal entry vanishes exactly at boost parameter zero. -/
@[simp]
theorem entryB_euler_eq_zero_iff (α t γ : ℝ) : (euler α t γ).entryB = 0 ↔ t = 0 := by
  rw [← norm_eq_zero, norm_entryB_euler, abs_eq_zero, sinh_eq_zero, div_eq_zero_iff]
  norm_num

/-- The Euler parameters with positive boost and one fundamental range for the phases. -/
noncomputable def eulerDomain : Set (ℝ × ℝ × ℝ) :=
  Ico 0 (2 * π) ×ˢ Ioi 0 ×ˢ Ico (-(2 * π)) (2 * π)

@[simp]
theorem mem_eulerDomain {α t γ : ℝ} :
    (α, t, γ) ∈ eulerDomain ↔ α ∈ Ico 0 (2 * π) ∧ 0 < t ∧ γ ∈ Ico (-(2 * π)) (2 * π) :=
  Iff.rfl

/-- `eulerDomain` is the product of the intervals of the three Euler coordinates. -/
theorem eulerDomain_eq_prod :
    eulerDomain = Ico 0 (2 * π) ×ˢ Ioi 0 ×ˢ Ico (-(2 * π)) (2 * π) := by
  ext ⟨α, t, γ⟩
  simp only [mem_eulerDomain, mem_prod, mem_Ioi]

/-- Every element has Euler angles in the stated ranges, including the case `t = 0`. -/
theorem exists_euler_eq (g : SU11) :
    ∃ α t γ : ℝ, α ∈ Ico 0 (2 * π) ∧ 0 ≤ t ∧ γ ∈ Ico (-(2 * π)) (2 * π) ∧
      euler α t γ = g := by
  let t := 2 * arsinh ‖g.entryB‖
  have hsinh : sinh (t / 2) = ‖g.entryB‖ := by
    simp [t, mul_comm (2 : ℝ)]
  have hcosh : cosh (t / 2) = ‖g.entryA‖ := by
    have h := g.norm_entryA_sq_sub_norm_entryB_sq
    have hsq := cosh_sq_sub_sinh_sq (t / 2)
    rw [hsinh] at hsq
    exact (sq_eq_sq₀ (cosh_pos _).le (norm_nonneg _)).mp (by linarith)
  -- The phases of the two entries are the half-sum and half-difference phases.
  obtain ⟨α, hα, γ, hγ, hpA, hpB⟩ := Circle.exists_exp_add_half_and_sub_half
    (Circle.exp (Complex.arg g.entryA)) (Circle.exp (Complex.arg g.entryB))
  refine ⟨α, t, γ, hα, mul_nonneg (by norm_num) (arsinh_nonneg_iff.mpr (norm_nonneg _)), hγ, ?_⟩
  · ext
    · rw [entryA_euler, hcosh, hpA, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    · rw [entryB_euler, hsinh, hpB, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- **The boost parameter of a product.** If `b_{t₁} g(φ, t₂, 0) = g(α, t, γ)`, then
`cosh t = cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ`. Both sides are `2 |a|² - 1` for the
upper-left entry `a` of the product; this is the hyperbolic law of cosines for the triangle
with sides `t₁`, `t₂` and angle `π - φ` between them. -/
theorem cosh_of_boost_mul_euler (t₁ t₂ φ α t γ : ℝ)
    (h : boost t₁ * euler φ t₂ 0 = euler α t γ) :
    cosh t = cosh t₁ * cosh t₂ + sinh t₁ * sinh t₂ * cos φ := by
  have hA := congrArg (fun g : SU11 ↦ Complex.normSq g.entryA) h
  simp only [entryA_mul, entryA_boost, entryB_boost, entryA_euler, entryB_euler, Circle.coe_exp,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.star_def, Complex.conj_re, Complex.conj_im, add_zero,
    zero_mul, sub_zero, mul_neg, neg_zero] at hA
  rw [show t = 2 * (t / 2) by ring, show t₁ = 2 * (t₁ / 2) by ring,
    show t₂ = 2 * (t₂ / 2) by ring, show φ = 2 * (φ / 2) by ring, cosh_two_mul, cosh_two_mul,
    cosh_two_mul, sinh_two_mul, sinh_two_mul, cos_two_mul]
  -- `hA` is `|a|² = cosh² (t/2)` with `a` expanded in the half-angles; what remains is algebra
  -- with `cosh² - sinh² = 1` and `sin² + cos² = 1`.
  linear_combination (-2 * cosh (t / 2) ^ 2) * sin_sq_add_cos_sq ((α + γ) / 2) - 2 * hA -
    cosh_sq_sub_sinh_sq (t / 2) +
    (2 * (cosh (t₁ / 2) ^ 2 * cosh (t₂ / 2) ^ 2 + sinh (t₁ / 2) ^ 2 * sinh (t₂ / 2) ^ 2) -
      4 * cosh (t₁ / 2) * cosh (t₂ / 2) * sinh (t₁ / 2) * sinh (t₂ / 2)) *
      sin_sq_add_cos_sq (φ / 2) +
    (cosh (t₂ / 2) ^ 2 - sinh (t₂ / 2) ^ 2) * cosh_sq_sub_sinh_sq (t₁ / 2) +
    cosh_sq_sub_sinh_sq (t₂ / 2)

private theorem injOn_euler : InjOn (fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2) eulerDomain := by
  rintro ⟨α, t, γ⟩ hmem ⟨α', t', γ'⟩ hmem' h
  obtain ⟨hα, ht, hγ⟩ := mem_eulerDomain.mp hmem
  obtain ⟨hα', ht', hγ'⟩ := mem_eulerDomain.mp hmem'
  have hs : sinh (t / 2) = sinh (t' / 2) := by
    simpa only [norm_entryB_euler, abs_of_pos (sinh_pos_iff.mpr (half_pos ht)),
      abs_of_pos (sinh_pos_iff.mpr (half_pos ht'))]
      using congrArg (fun g : SU11 ↦ ‖g.entryB‖) h
  have ht_eq : t = t' := by linarith [sinh_injective hs]
  subst t'
  -- The boost is positive here, so both moduli can be cancelled to compare phases.
  have hpA : Circle.exp ((α + γ) / 2) = Circle.exp ((α' + γ') / 2) :=
    Circle.coe_injective <| mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (cosh_pos (t / 2)).ne')
      (by simpa only [entryA_euler] using congrArg entryA h)
  have hpB : Circle.exp ((α - γ) / 2) = Circle.exp ((α' - γ') / 2) :=
    Circle.coe_injective <| mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (sinh_pos_iff.mpr (half_pos ht)).ne')
      (by simpa only [entryB_euler] using congrArg entryB h)
  have hangles := Circle.injOn_exp_add_half_sub_half (x₁ := (α, γ)) (mem_prod.mpr ⟨hα, hγ⟩)
    (x₂ := (α', γ')) (mem_prod.mpr ⟨hα', hγ'⟩) (Prod.ext hpA hpB)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hangles
  rfl

/-- The Euler parametrization bijects its positive-boost domain with the matrices whose
upper-right entry is nonzero. -/
theorem bijOn_euler :
    BijOn (fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2) eulerDomain
      {g : SU11 | g.entryB ≠ 0} := by
  refine ⟨?_, injOn_euler, ?_⟩
  · rintro ⟨α, t, γ⟩ hmem
    exact fun h ↦ (mem_eulerDomain.mp hmem).2.1.ne' ((entryB_euler_eq_zero_iff α t γ).mp h)
  · intro g hg
    obtain ⟨α, t, γ, hα, ht, hγ, rfl⟩ := exists_euler_eq g
    have ht' : 0 < t := lt_of_le_of_ne ht fun h ↦ hg ((entryB_euler_eq_zero_iff α t γ).mpr h.symm)
    exact ⟨(α, t, γ), mem_eulerDomain.mpr ⟨hα, ht', hγ⟩, rfl⟩

/-- Transposition exchanges the outer Euler angles: `g(α, t, γ)ᵀ = g(γ, t, α)`. -/
theorem transpose_euler (α t γ : ℝ) : (euler α t γ).transpose = euler γ t α := by
  ext
  · simp [add_comm]
  · have hconj : star (Circle.exp ((α - γ) / 2) : ℂ) = (Circle.exp ((γ - α) / 2) : ℂ) := by
      rw [← neg_sub, neg_div, Circle.exp_neg, Circle.coe_inv_eq_conj, Complex.star_def,
        Complex.conj_conj]
    rw [entryB_transpose, entryB_euler, entryB_euler, star_mul', hconj, Complex.star_def,
      Complex.conj_ofReal]

/-! ### The diagonal subgroup -/

/-- The diagonal subgroup `K = {k_α}` of `SU(1,1)`: the elements whose off-diagonal entry
vanishes. These are exactly the rotations (`SU11.mem_diagonalSubgroup_iff_exists_rotation`). -/
def diagonalSubgroup : Subgroup SU11 where
  carrier := {g | g.entryB = 0}
  mul_mem' {g h} hg hh := by simp_all [entryB_mul]
  one_mem' := entryB_one
  inv_mem' {g} hg := by simp_all

@[simp]
theorem mem_diagonalSubgroup_iff {g : SU11} : g ∈ diagonalSubgroup ↔ g.entryB = 0 :=
  Iff.rfl

theorem rotation_mem_diagonalSubgroup (α : ℝ) : rotation α ∈ diagonalSubgroup :=
  entryB_rotation α

/-- The off-diagonal entry is a proper function on `SU(1,1)`: the elements whose off-diagonal entry
has norm at most `R` form a compact set, a closed subset of the image of a box of Euler angles. -/
theorem isCompact_setOf_norm_entryB_le (R : ℝ) : IsCompact {g : SU11 | ‖g.entryB‖ ≤ R} := by
  refine .of_isClosed_subset (((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * arsinh R)).prod
      (isCompact_Icc (a := -(2 * π)) (b := 2 * π)))).image continuous_euler)
    (isClosed_le (by fun_prop) continuous_const) fun g hg ↦ ?_
  obtain ⟨α, t, γ, hα, ht, hγ, rfl⟩ := exists_euler_eq g
  rw [mem_ofPred_eq, norm_entryB_euler, abs_of_nonneg (sinh_nonneg_iff.2 (by positivity)),
    ← arsinh_le_arsinh, arsinh_sinh] at hg
  exact ⟨(α, t, γ), ⟨Ico_subset_Icc_self hα, ⟨ht, by linarith⟩, Ico_subset_Icc_self hγ⟩, rfl⟩

/-- The diagonal subgroup of `SU(1,1)` is compact. -/
theorem isCompact_diagonalSubgroup : IsCompact (diagonalSubgroup : Set SU11) := by
  convert isCompact_setOf_norm_entryB_le 0 using 1
  ext g
  simp

/-- The diagonal subgroup consists of the rotations. -/
theorem mem_diagonalSubgroup_iff_exists_rotation {g : SU11} :
    g ∈ diagonalSubgroup ↔ ∃ α, rotation α = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨α, hα⟩ ↦ hα ▸ rotation_mem_diagonalSubgroup α⟩
  obtain ⟨α, t, γ, -, -, -, rfl⟩ := exists_euler_eq g
  rw [mem_diagonalSubgroup_iff, entryB_euler_eq_zero_iff] at hg
  exact ⟨α + γ, by rw [euler_def, hg, boost_zero, mul_one, rotation_add]⟩

end TauCeti.SU11
