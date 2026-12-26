/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.Analysis.Asymptotics.RapidDecay
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Heights on a topological group

A *height* on a topological group `G` is a continuous function `H : G → ℝ` with `1 ≤ H` which is
submultiplicative up to a constant, `H (x * y) ≤ C * (H x * H y)`, and polynomially bounded under
inversion, `H x⁻¹ ≤ C * H x ^ N`. Heights measure growth and decay of functions on `G`: a
function has moderate growth if it is bounded by a power of `H`, and it is rapidly decreasing if its
product with every power of `H` is bounded.

The main source of heights is `TauCeti.GroupHeight.ofMonoidHom`: a continuous homomorphism
`ρ : G → R` into the multiplicative monoid of a seminormed ring gives the height
`1 + ‖ρ x‖ + ‖ρ x⁻¹‖`. For a matrix representation this is the *dual-augmented* matrix height: the
summand `‖ρ x⁻¹‖` accounts for the entries of the dual representation, and makes the height
symmetric under inversion.

Growth conditions that allow every exponent see a height only up to polynomial equivalence:
`H'` is *polynomially dominated* by `H` if `H' ≤ C * H ^ N` for some `C` and `N`, that is, if `H'`
has moderate growth relative to `H` (`TauCeti.HasModerateGrowth H H'`). On a compact group all
heights are equivalent (`TauCeti.GroupHeight.hasModerateGrowth_of_compactSpace`).

## Main definitions

* `TauCeti.GroupHeight G`: heights on a topological group `G`.
* `TauCeti.GroupHeight.ofMonoidHom`: the height of a continuous homomorphism into a seminormed
  ring.
* `TauCeti.GroupHeight.rapidlyDecreasing`: the space of functions which decrease faster than every
  power of a height.

## Main results

* `TauCeti.GroupHeight.hasModerateGrowth_comp_mul_right`,
  `TauCeti.GroupHeight.hasModerateGrowth_comp_mul_left`,
  `TauCeti.GroupHeight.hasModerateGrowth_comp_inv`: a height is polynomially dominated by its
  translates and by its composition with inversion.
* `TauCeti.GroupHeight.rapidlyDecreasing_le_of_hasModerateGrowth`: the rapidly decreasing functions
  depend on the height only up to polynomial equivalence. They are preserved by translations and
  inversion (`TauCeti.GroupHeight.comp_mul_right_mem_rapidlyDecreasing`,
  `TauCeti.GroupHeight.comp_mul_left_mem_rapidlyDecreasing`,
  `TauCeti.GroupHeight.comp_inv_mem_rapidlyDecreasing`).
-/

public section

open Filter Topology

namespace TauCeti

/-- A **height** on a topological group: a continuous function `H ≥ 1` which is submultiplicative
up to a constant and polynomially bounded under inversion. -/
structure GroupHeight (G : Type*) [TopologicalSpace G] [Group G] where
  /-- The underlying function. Use the coercion instead. -/
  protected toFun : G → ℝ
  protected continuous' : Continuous toFun
  protected one_le' : ∀ x, 1 ≤ toFun x
  protected exists_mul_le' : ∃ C : ℝ, ∀ x y, toFun (x * y) ≤ C * (toFun x * toFun y)
  protected exists_inv_le' : ∃ (C : ℝ) (N : ℕ), ∀ x, toFun x⁻¹ ≤ C * toFun x ^ N

namespace GroupHeight

variable {G : Type*} [TopologicalSpace G] [Group G]

instance instFunLike : FunLike (GroupHeight G) G ℝ where
  coe H := H.toFun
  coe_injective H H' h := by cases H; cases H'; congr

@[simp]
theorem coe_mk (f : G → ℝ) (h₁ h₂ h₃ h₄) : ⇑(⟨f, h₁, h₂, h₃, h₄⟩ : GroupHeight G) = f :=
  (rfl)

@[ext]
theorem ext {H H' : GroupHeight G} (h : ∀ x, H x = H' x) : H = H' :=
  DFunLike.ext _ _ h

variable (H : GroupHeight G)

@[fun_prop]
protected theorem continuous : Continuous H :=
  H.continuous'

theorem one_le (x : G) : 1 ≤ H x :=
  H.one_le' x

theorem pos (x : G) : 0 < H x :=
  zero_lt_one.trans_le (H.one_le x)

theorem nonneg (x : G) : 0 ≤ H x :=
  (H.pos x).le

/-- A height is submultiplicative up to a positive constant. -/
theorem exists_mul_le : ∃ C : ℝ, 0 < C ∧ ∀ x y, H (x * y) ≤ C * (H x * H y) := by
  obtain ⟨C, hC⟩ := H.exists_mul_le'
  exact ⟨max C 1, by positivity, fun x y ↦ (hC x y).trans <|
    mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (H.nonneg x) (H.nonneg y))⟩

/-- A height is polynomially bounded under inversion, with a positive constant. -/
theorem exists_inv_le : ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ x, H x⁻¹ ≤ C * H x ^ N := by
  obtain ⟨C, N, hC⟩ := H.exists_inv_le'
  exact ⟨max C 1, N, by positivity, fun x ↦ (hC x).trans <|
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (H.nonneg x) N)⟩

/-! ### Examples -/

/-- The constant height `1`. -/
instance instOne : One (GroupHeight G) where
  one := ⟨1, continuous_const, fun _ ↦ le_rfl, ⟨1, fun _ _ ↦ by simp⟩, ⟨1, 0, fun _ ↦ by simp⟩⟩

@[simp]
theorem one_apply (x : G) : (1 : GroupHeight G) x = 1 :=
  (rfl)

instance instInhabited : Inhabited (GroupHeight G) :=
  ⟨1⟩

/-- **The height of a continuous homomorphism** `ρ : G → R` into the multiplicative monoid of a
seminormed ring, `x ↦ 1 + ‖ρ x‖ + ‖ρ x⁻¹‖`. For a matrix representation of `G` this is its
dual-augmented matrix height. -/
def ofMonoidHom [ContinuousInv G] {R : Type*} [SeminormedRing R] (ρ : G →* R)
    (hρ : Continuous ρ) : GroupHeight G where
  toFun x := 1 + ‖ρ x‖ + ‖ρ x⁻¹‖
  continuous' := (continuous_const.add hρ.norm).add (hρ.comp continuous_inv).norm
  one_le' x := by linarith [norm_nonneg (ρ x), norm_nonneg (ρ x⁻¹)]
  exists_mul_le' := by
    refine ⟨1, fun x y ↦ ?_⟩
    have h₁ : ‖ρ (x * y)‖ ≤ ‖ρ x‖ * ‖ρ y‖ := by simpa using norm_mul_le (ρ x) (ρ y)
    have h₂ : ‖ρ (x * y)⁻¹‖ ≤ ‖ρ x⁻¹‖ * ‖ρ y⁻¹‖ := by
      simpa [mul_comm] using norm_mul_le (ρ y⁻¹) (ρ x⁻¹)
    nlinarith [norm_nonneg (ρ x), norm_nonneg (ρ y), norm_nonneg (ρ x⁻¹), norm_nonneg (ρ y⁻¹),
      mul_nonneg (norm_nonneg (ρ x)) (norm_nonneg (ρ y⁻¹)),
      mul_nonneg (norm_nonneg (ρ x⁻¹)) (norm_nonneg (ρ y))]
  exists_inv_le' := ⟨1, 1, fun x ↦ by rw [inv_inv, one_mul, pow_one, add_right_comm]⟩

@[simp]
theorem ofMonoidHom_apply [ContinuousInv G] {R : Type*} [SeminormedRing R] (ρ : G →* R)
    (hρ : Continuous ρ) (x : G) : ofMonoidHom ρ hρ x = 1 + ‖ρ x‖ + ‖ρ x⁻¹‖ :=
  (rfl)

/-! ### Polynomial domination -/

/-- A height is polynomially dominated by its right translates. -/
theorem hasModerateGrowth_comp_mul_right (y : G) : HasModerateGrowth (fun x ↦ H (x * y)) H := by
  obtain ⟨C, -, hC⟩ := H.exists_mul_le
  refine (HasModerateGrowth.iff_nat fun x ↦ H.one_le (x * y)).2 ⟨C * H y⁻¹, 1, fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (H.nonneg x)]
  simpa [mul_assoc, mul_comm (H y⁻¹)] using hC (x * y) y⁻¹

/-- A height is polynomially dominated by its left translates. -/
theorem hasModerateGrowth_comp_mul_left (y : G) : HasModerateGrowth (fun x ↦ H (y * x)) H := by
  obtain ⟨C, -, hC⟩ := H.exists_mul_le
  refine (HasModerateGrowth.iff_nat fun x ↦ H.one_le (y * x)).2 ⟨C * H y⁻¹, 1, fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (H.nonneg x)]
  simpa [mul_assoc] using hC y⁻¹ (y * x)

/-- A height is polynomially dominated by its composition with inversion. -/
theorem hasModerateGrowth_comp_inv : HasModerateGrowth (fun x ↦ H x⁻¹) H := by
  obtain ⟨C, N, -, hC⟩ := H.exists_inv_le
  refine (HasModerateGrowth.iff_nat fun x ↦ H.one_le x⁻¹).2 ⟨C, N, fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (H.nonneg x)]
  simpa using hC x⁻¹

/-- On a compact group every height is polynomially dominated by every other: heights on a compact
group are bounded. -/
theorem hasModerateGrowth_of_compactSpace [CompactSpace G] (H H' : GroupHeight G) :
    HasModerateGrowth ⇑H ⇑H' := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn H'.continuous.continuousOn
  exact .of_bounded fun x ↦ hC x (Set.mem_univ x)

/-! ### Rapidly decreasing functions -/

section RapidlyDecreasing

/-- The triangle inequality for a norm weighted by a power of a height. -/
theorem pow_mul_norm_add_le {F : Type*} [SeminormedAddGroup F] (r : ℕ) (x : G) (a b : F) :
    H x ^ r * ‖a + b‖ ≤ H x ^ r * ‖a‖ + H x ^ r * ‖b‖ := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le a b) (pow_nonneg (H.nonneg x) r)

variable (𝕜 F : Type*) [NormedField 𝕜] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The functions `f : G → F` which are **rapidly decreasing** relative to the height `H`: the
function `H x ^ r * ‖f x‖` is bounded for every `r` (`TauCeti.HasRapidDecay`). -/
def rapidlyDecreasing : Submodule 𝕜 (G → F) where
  carrier := {f | HasRapidDecay H f}
  add_mem' hf hf' := hf.add hf' H.nonneg
  zero_mem' := hasRapidDecay_zero
  smul_mem' c _ hf := hf.const_smul H.nonneg c

variable {𝕜 F H}

@[simp]
theorem mem_rapidlyDecreasing {f : G → F} :
    f ∈ H.rapidlyDecreasing 𝕜 F ↔ HasRapidDecay H f :=
  Iff.rfl

/-- Right translates of rapidly decreasing functions are rapidly decreasing. -/
theorem comp_mul_right_mem_rapidlyDecreasing {f : G → F} (hf : f ∈ H.rapidlyDecreasing 𝕜 F)
    (y : G) : (fun x ↦ f (x * y)) ∈ H.rapidlyDecreasing 𝕜 F :=
  HasRapidDecay.comp hf H.nonneg (H.hasModerateGrowth_comp_mul_right y)

/-- Left translates of rapidly decreasing functions are rapidly decreasing. -/
theorem comp_mul_left_mem_rapidlyDecreasing {f : G → F} (hf : f ∈ H.rapidlyDecreasing 𝕜 F)
    (y : G) : (fun x ↦ f (y * x)) ∈ H.rapidlyDecreasing 𝕜 F :=
  HasRapidDecay.comp hf H.nonneg (H.hasModerateGrowth_comp_mul_left y)

/-- Inversion preserves the rapidly decreasing functions. -/
theorem comp_inv_mem_rapidlyDecreasing {f : G → F} (hf : f ∈ H.rapidlyDecreasing 𝕜 F) :
    (fun x ↦ f x⁻¹) ∈ H.rapidlyDecreasing 𝕜 F :=
  HasRapidDecay.comp hf H.nonneg H.hasModerateGrowth_comp_inv

/-- **A larger height has fewer rapidly decreasing functions**: if `H'` is polynomially dominated by
`H`, the functions rapidly decreasing relative to `H` are so relative to `H'`. -/
theorem rapidlyDecreasing_le_of_hasModerateGrowth {H' : GroupHeight G}
    (h : HasModerateGrowth ⇑H ⇑H') : H.rapidlyDecreasing 𝕜 F ≤ H'.rapidlyDecreasing 𝕜 F :=
  fun _ hf ↦ HasRapidDecay.comp (φ := id) hf H.nonneg h

end RapidlyDecreasing

end GroupHeight

end TauCeti
