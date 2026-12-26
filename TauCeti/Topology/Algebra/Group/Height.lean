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
`H` is *polynomially dominated* by `H'` if `H ≤ C * H' ^ N` for some `C` and `N`
(`TauCeti.GroupHeight.PolyLE`). On a compact group all heights are equivalent
(`TauCeti.GroupHeight.PolyLE.of_compactSpace`).

## Main definitions

* `TauCeti.GroupHeight G`: heights on a topological group `G`.
* `TauCeti.GroupHeight.ofMonoidHom`: the height of a continuous homomorphism into a seminormed
  ring.
* `TauCeti.GroupHeight.rapidlyDecreasing`: the space of functions which decrease faster than every
  power of a height.
* `TauCeti.GroupHeight.PolyLE`: polynomial domination of heights.

## Main results

* `TauCeti.GroupHeight.tendsto_zero_of_mem_rapidlyDecreasing`: a rapidly decreasing function tends
  to zero along every filter along which the height tends to infinity.
* `TauCeti.GroupHeight.const_mem_rapidlyDecreasing_iff`: if the height is unbounded, the only
  rapidly decreasing constant function is zero.
* `TauCeti.GroupHeight.PolyLE.rapidlyDecreasing_le`: the rapidly decreasing functions depend on the
  height only up to polynomial equivalence. They are preserved by translations and inversion
  (`TauCeti.GroupHeight.comp_mul_right_mem_rapidlyDecreasing`,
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

variable (H H' H'' : GroupHeight G)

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

/-- The rapidly decreasing functions are those of rapid decay in the sense of
`TauCeti.HasRapidDecay`. -/
theorem mem_rapidlyDecreasing_iff_hasRapidDecay {f : G → F} :
    f ∈ H.rapidlyDecreasing 𝕜 F ↔ HasRapidDecay H f :=
  Iff.rfl

theorem mem_rapidlyDecreasing {f : G → F} :
    f ∈ H.rapidlyDecreasing 𝕜 F ↔ ∀ r : ℕ, ∃ C : ℝ, ∀ x, H x ^ r * ‖f x‖ ≤ C :=
  hasRapidDecay_iff

/-- A rapidly decreasing function tends to zero along every filter along which the height tends to
infinity, for instance at infinity if the height is proper. -/
theorem tendsto_zero_of_mem_rapidlyDecreasing {f : G → F} (hf : f ∈ H.rapidlyDecreasing 𝕜 F)
    {l : Filter G} (hl : Tendsto H l atTop) : Tendsto f l (𝓝 0) :=
  (mem_rapidlyDecreasing_iff_hasRapidDecay.1 hf).tendsto_zero hl

/-- **Constants are not rapidly decreasing** relative to an unbounded height, except zero. -/
theorem const_mem_rapidlyDecreasing_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hH : ¬ BddAbove (Set.range H)) {c : F} :
    (fun _ ↦ c) ∈ H.rapidlyDecreasing 𝕜 F ↔ c = 0 :=
  mem_rapidlyDecreasing_iff_hasRapidDecay.trans (hasRapidDecay_const_iff hH)

/-- Continuous functions with compact support are rapidly decreasing. -/
theorem mem_rapidlyDecreasing_of_hasCompactSupport {f : G → F} (hf : Continuous f)
    (hc : HasCompactSupport f) : f ∈ H.rapidlyDecreasing 𝕜 F :=
  HasRapidDecay.of_hasCompactSupport H.nonneg (fun _ hK ↦ (hK.image H.continuous).bddAbove) hf hc

/-- Right translates of rapidly decreasing functions are rapidly decreasing. -/
theorem comp_mul_right_mem_rapidlyDecreasing {f : G → F} (hf : f ∈ H.rapidlyDecreasing 𝕜 F)
    (y : G) : (fun x ↦ f (x * y)) ∈ H.rapidlyDecreasing 𝕜 F := by
  obtain ⟨C, -, hC⟩ := H.exists_mul_le
  exact HasRapidDecay.comp_of_le (C := C * H y⁻¹) (N := 1) hf H.nonneg H.nonneg fun x ↦ by
    simpa [mul_assoc, mul_comm (H y⁻¹)] using hC (x * y) y⁻¹

/-- Left translates of rapidly decreasing functions are rapidly decreasing. -/
theorem comp_mul_left_mem_rapidlyDecreasing {f : G → F} (hf : f ∈ H.rapidlyDecreasing 𝕜 F)
    (y : G) : (fun x ↦ f (y * x)) ∈ H.rapidlyDecreasing 𝕜 F := by
  obtain ⟨C, -, hC⟩ := H.exists_mul_le
  exact HasRapidDecay.comp_of_le (C := C * H y⁻¹) (N := 1) hf H.nonneg H.nonneg fun x ↦ by
    simpa [mul_assoc] using hC y⁻¹ (y * x)

/-- Inversion preserves the rapidly decreasing functions. -/
theorem comp_inv_mem_rapidlyDecreasing {f : G → F} (hf : f ∈ H.rapidlyDecreasing 𝕜 F) :
    (fun x ↦ f x⁻¹) ∈ H.rapidlyDecreasing 𝕜 F := by
  obtain ⟨C, N, -, hC⟩ := H.exists_inv_le
  exact HasRapidDecay.comp_of_le hf H.nonneg H.nonneg fun x ↦ by simpa using hC x⁻¹

end RapidlyDecreasing

/-! ### Polynomial domination -/

/-- The height `H` is **polynomially dominated** by `H'` if `H ≤ C * H' ^ N` for some constant `C`
and exponent `N`. Two heights are polynomially equivalent if each dominates the other. -/
def PolyLE (H H' : GroupHeight G) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ x, H x ≤ C * H' x ^ N

variable {H H' H''}

theorem polyLE_iff : PolyLE H H' ↔ ∃ (C : ℝ) (N : ℕ), ∀ x, H x ≤ C * H' x ^ N :=
  Iff.rfl

/-- The constant of a polynomial domination can be taken positive. -/
theorem PolyLE.exists_pos (h : PolyLE H H') :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ x, H x ≤ C * H' x ^ N := by
  obtain ⟨C, N, hC⟩ := h
  exact ⟨max C 1, N, by positivity, fun x ↦ (hC x).trans <|
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (H'.nonneg x) N)⟩

variable (H) in
@[refl]
theorem PolyLE.refl : PolyLE H H :=
  ⟨1, 1, fun x ↦ by simp⟩

theorem PolyLE.trans (h : PolyLE H H') (h' : PolyLE H' H'') : PolyLE H H'' := by
  obtain ⟨C, N, hC0, hC⟩ := h.exists_pos
  obtain ⟨D, M, hD⟩ := h'
  refine ⟨C * D ^ N, M * N, fun x ↦ (hC x).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (H'.nonneg x) (hD x) N) hC0.le

/-- **A larger height has fewer rapidly decreasing functions**: if `H'` is polynomially dominated by
`H`, the functions rapidly decreasing relative to `H` are so relative to `H'`. -/
theorem PolyLE.rapidlyDecreasing_le (h : PolyLE H' H) (𝕜 F : Type*) [NormedField 𝕜]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] :
    H.rapidlyDecreasing 𝕜 F ≤ H'.rapidlyDecreasing 𝕜 F := fun _ hf ↦ by
  obtain ⟨C, N, hC⟩ := h
  exact HasRapidDecay.comp_of_le (φ := id) hf H.nonneg H'.nonneg hC

/-- On a compact group every height is polynomially dominated by every other: heights on a compact
group are bounded. -/
theorem PolyLE.of_compactSpace [CompactSpace G] (H H' : GroupHeight G) : PolyLE H H' := by
  obtain ⟨C, hC⟩ := (isCompact_range H.continuous).bddAbove
  exact ⟨C, 0, fun x ↦ by simpa using hC (Set.mem_range_self x)⟩

end GroupHeight

end TauCeti
