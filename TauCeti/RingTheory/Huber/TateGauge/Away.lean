/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.RingTheory.Huber.TateGauge.Normed

import TauCeti.Algebra.Group.Basic
import TauCeti.Algebra.GroupWithZero.Basic

/-!
# Tate gauges on the away localisation `A₀[1/π]`

Let `A₀` be a commutative ring, `π ∈ A₀` a nonzerodivisor such that `A₀` is `π`-adically
separated, and `A` a localisation of `A₀` away from `π`. Any radius `α ∈ (0, 1)` produces a norm
datum `TauCeti.Huber.awayTateNormDatum` (for any topology on `A` with separately continuous
addition and zero-neighbourhood basis `πⁿ A₀`), with ring of definition `(algebraMap A₀ A).range`
and pseudo-uniformiser `π`, and hence an ultrametric `NormedCommRing` structure
`TauCeti.Huber.awayNormedCommRing` on `A` whose underlying `CommRing`, `UniformSpace`, and
`TopologicalSpace` structures are definitionally `‹CommRing A›`,
`TauCeti.Huber.awayUniformSpace π A`, and `TauCeti.Huber.awayTopology π A`.

When `A₀` is additionally `π`-adically precomplete, `awayNormedCommRing` is complete; when `A` is
nontrivial, it is a normalised normed Tate ring in which `π` is a multiplicative pseudo-uniformiser
of norm `α`. None of these structures are registered as global instances.

More generally, a *gauge* on `A = A₀[1/π]` relative to `A₀`, with constant `θ`, is a function
`f : A → ℝ` which multiplication by `π` scales by `θ` and which cuts out `A₀` up to the boundary:

```text
{f < 1} ⊆ image of A₀ ⊆ {f ≤ 1}.
```

This is the predicate `TauCeti.Huber.IsAwayGauge`, for an arbitrary commutative ring `A₀` and
`π ∈ A₀`. If `(A, A⁺)` is a perfectoid Tate pair of characteristic `p` with pseudouniformiser `ϖ`,
the spectral norm of `A` for `ϖ` and the radius `θ` is such a gauge relative to `A⁺`.

## Main definitions

* `TauCeti.Huber.awayTateNormDatum`: the `TateNormDatum A` attached to `(algebraMap A₀ A).range`,
  `π`, and `α ∈ (0, 1)` for any topology on `A` with separately continuous addition and
  zero-neighbourhood basis `πⁿ A₀`.
* `TauCeti.Huber.awayNormedCommRing`: the ultrametric `NormedCommRing A` induced by the
  `π`-adic Tate gauge of radius `α ∈ (0, 1)`.
* `TauCeti.Huber.awayNormedPseudoUniformizer`: `π` as a multiplicative pseudo-uniformiser for
  `awayNormedCommRing`.
* `TauCeti.Huber.IsAwayGauge`: the predicate that `f` is a gauge relative to `A₀` with constant `θ`.

## Main results

* `TauCeti.Huber.completeSpace_awayNormedCommRing`,
  `TauCeti.Huber.isUltrametricDist_awayNormedCommRing`,
  `TauCeti.Huber.normOneClass_awayNormedCommRing`,
  `TauCeti.Huber.awayNormedPseudoUniformizer_unit`,
  `TauCeti.Huber.isTate_awayNormedCommRing`: Banach–Tate properties of `awayNormedCommRing`.
* `TauCeti.Huber.norm_le_one_iff_awayNormedCommRing`: the closed unit ball is the image of `A₀`.
* `TauCeti.Huber.norm_pseudoUniformizer_zpow_mul_awayNormedCommRing`,
  `TauCeti.Huber.norm_pseudoUniformizer_mul_awayNormedCommRing`,
  `TauCeti.Huber.norm_pseudoUniformizer_awayNormedCommRing`: scaling and norm of `π`.
* `TauCeti.Huber.IsAwayGauge.exists_sq_mul_eq_pow_mul`: if `f a ≤ θ ^ n` for `a ∈ A₀` and a gauge
  `f`, then `π ^ n` divides `π ^ 2 a` in `A₀`, for a reduced ring `A₀`.
-/

public section

open Filter Topology
open scoped nonZeroDivisors

namespace TauCeti.Huber

noncomputable section

section AwayDatum

variable {A₀ : Type*} [CommRing A₀] {π : A₀} {A : Type*} [CommRing A] [Algebra A₀ A]
  [IsLocalization.Away π A] [TopologicalSpace A]
  (hb : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd π A n : Set A))

section Datum

variable [SeparatelyContinuousAdd A]

/-- The `TateNormDatum` on `A₀[1/π]` given by the ring of definition `(algebraMap A₀ A).range`,
the pseudo-uniformiser `π`, and a chosen radius `α ∈ (0, 1)`, for any topology on `A` with
separately continuous addition and zero-neighbourhood basis `πⁿ A₀`. -/
def awayTateNormDatum {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : TateNormDatum A where
  ringOfDefinition := (algebraMap A₀ A).range
  isOpen_ringOfDefinition := isOpen_range_algebraMap_of_hasBasis hb
  isBounded_ringOfDefinition := isBounded_range_algebraMap_of_hasBasis hb
  pseudoUniformizer := (IsLocalization.Away.algebraMap_isUnit π).unit
  isTopologicallyNilpotent_pseudoUniformizer :=
    (isPseudoUniformizer_algebraMap_of_hasBasis hb).isTopologicallyNilpotent
  pseudoUniformizer_mem := ⟨π, rfl⟩
  radius := α
  radius_pos := hα₀
  radius_lt_one := hα₁

@[simp] theorem awayTateNormDatum_ringOfDefinition {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (awayTateNormDatum hb hα₀ hα₁).ringOfDefinition = (algebraMap A₀ A).range := (rfl)

@[simp] theorem awayTateNormDatum_pseudoUniformizer {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (awayTateNormDatum hb hα₀ hα₁).pseudoUniformizer =
      (IsLocalization.Away.algebraMap_isUnit π).unit := (rfl)

theorem coe_awayTateNormDatum_pseudoUniformizer {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ((awayTateNormDatum hb hα₀ hα₁).pseudoUniformizer : A) = algebraMap A₀ A π := (rfl)

@[simp] theorem awayTateNormDatum_radius {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (awayTateNormDatum hb hα₀ hα₁).radius = α := (rfl)

end Datum

variable [IsTopologicalRing A]

/-- The closed unit ball of the `π`-adic Tate gauge on `A₀[1/π]` is the image of `A₀`. -/
theorem tateNorm_le_one_iff_awayTateNormDatum {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {x : A} :
    tateNorm (awayTateNormDatum hb hα₀ hα₁) x ≤ 1 ↔ x ∈ (algebraMap A₀ A).range := by
  simpa using tateNorm_le_zpow_iff (awayTateNormDatum hb hα₀ hα₁) (x := x) (n := 0)

/-- When `A₀` is `π`-adically separated, `π` is a nonzerodivisor, and `A` is nontrivial, the
element `π` has norm `α` in the `π`-adic Tate gauge of radius `α`. -/
theorem tateNorm_pseudoUniformizer_awayTateNormDatum (hπ : π ∈ A₀⁰)
    [IsHausdorff (Ideal.span {π}) A₀] [Nontrivial A] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    tateNorm (awayTateNormDatum hb hα₀ hα₁) (algebraMap A₀ A π) = α := by
  have : T2Space A := t2Space_of_hasBasis hb hπ
  simpa [coe_awayTateNormDatum_pseudoUniformizer] using
    tateNorm_pseudoUniformizer_mul (awayTateNormDatum hb hα₀ hα₁) 1

end AwayDatum

section AwayNormedCommRing

variable {A₀ : Type*} [CommRing A₀] (π : A₀) (A : Type*) [CommRing A] [Algebra A₀ A]
  [IsLocalization.Away π A] (hπ : π ∈ A₀⁰) [IsHausdorff (Ideal.span {π}) A₀]

/-- The ultrametric `NormedCommRing` structure on `A₀[1/π]` induced by the `π`-adic Tate gauge of
radius `α ∈ (0, 1)`.

Its underlying `CommRing`, `UniformSpace`, and `TopologicalSpace` structures are definitionally
`‹CommRing A›`, `awayUniformSpace π A`, and `awayTopology π A`, independent of `α`. It is not
registered as a global instance. -/
abbrev awayNormedCommRing {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : NormedCommRing A :=
  letI : UniformSpace A := awayUniformSpace π A
  haveI : IsTopologicalRing A := isTopologicalRing_awayTopology (π := π)
  haveI : IsUniformAddGroup A := isUniformAddGroup_awayUniformSpace (π := π) (A := A)
  haveI : T2Space A :=
    t2Space_of_hasBasis (hasBasis_nhds_zero_awayTopology (π := π) (A := A)) hπ
  tateNormedCommRing
    (awayTateNormDatum (hasBasis_nhds_zero_awayTopology (π := π) (A := A)) hα₀ hα₁)

variable {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)

theorem commRing_awayNormedCommRing :
    (awayNormedCommRing π A hπ hα₀ hα₁).toCommRing = (inferInstance : CommRing A) := (rfl)

theorem uniformSpace_awayNormedCommRing :
    (awayNormedCommRing π A hπ hα₀ hα₁).toUniformSpace = awayUniformSpace π A := (rfl)

theorem topologicalSpace_awayNormedCommRing :
    (awayNormedCommRing π A hπ hα₀ hα₁).toUniformSpace.toTopologicalSpace =
      awayTopology π A := (rfl)

/-- The sets `πⁿ A₀` form a neighbourhood basis of zero for `awayNormedCommRing`. -/
theorem hasBasis_nhds_zero_awayNormedCommRing :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd π A n : Set A) :=
  hasBasis_nhds_zero_awayTopology (π := π) (A := A)

/-- The norm of `awayNormedCommRing` agrees with the `π`-adic Tate gauge `tateNorm`. -/
theorem norm_awayNormedCommRing (x : A) :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    ‖x‖ = tateNorm
      (awayTateNormDatum (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁) x := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  exact norm_tateNormedCommRing
    (awayTateNormDatum (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁) x

/-- `A₀[1/π]` is complete for the `π`-adic Tate gauge of any radius `α ∈ (0, 1)` when `A₀` is
`π`-adically precomplete. -/
theorem completeSpace_awayNormedCommRing [IsPrecomplete (Ideal.span {π}) A₀] :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    CompleteSpace A := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  exact completeSpace_of_hasBasis (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hπ

/-- The `π`-adic Tate gauge on `A₀[1/π]` is ultrametric. -/
theorem isUltrametricDist_awayNormedCommRing :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    IsUltrametricDist A := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  exact isUltrametricDist_tateNormedCommRing
    (awayTateNormDatum (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁)

/-- `‖1‖ = 1` for the `π`-adic Tate gauge on a nontrivial localisation `A₀[1/π]`. -/
theorem normOneClass_awayNormedCommRing [Nontrivial A] :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    NormOneClass A := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  exact normOneClass_tateNormedCommRing
    (awayTateNormDatum (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁)

/-- The chosen pseudo-uniformiser `π` as a multiplicative pseudo-uniformiser for the `π`-adic
Tate gauge on `A₀[1/π]`. -/
noncomputable def awayNormedPseudoUniformizer [Nontrivial A] :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    NormedRing.PseudoUniformizer A := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  exact tateNormedPseudoUniformizer
    (awayTateNormDatum (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁)

/-- The multiplicative pseudo-uniformiser `awayNormedPseudoUniformizer` has underlying unit
given by the image of `π`. -/
@[simp]
theorem awayNormedPseudoUniformizer_unit [Nontrivial A] :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    (awayNormedPseudoUniformizer π A hπ hα₀ hα₁).unit =
      (IsLocalization.Away.algebraMap_isUnit π).unit := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  rw [awayNormedPseudoUniformizer, tateNormedPseudoUniformizer_unit]
  exact awayTateNormDatum_pseudoUniformizer
    (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁

/-- A nontrivial localisation `A₀[1/π]` with the `π`-adic Tate gauge is a normed Tate ring. -/
theorem isTate_awayNormedCommRing [Nontrivial A] :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    NormedRing.IsTate A := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  exact ⟨⟨awayNormedPseudoUniformizer π A hπ hα₀ hα₁⟩⟩

/-- The closed unit ball of `awayNormedCommRing` is the image of `A₀`. -/
theorem norm_le_one_iff_awayNormedCommRing {x : A} :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    ‖x‖ ≤ 1 ↔ x ∈ (algebraMap A₀ A).range := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  rw [norm_awayNormedCommRing]
  exact tateNorm_le_one_iff_awayTateNormDatum
    (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁

/-- Multiplication by `π ^ k` (`k ∈ ℤ`) scales the norm of `awayNormedCommRing` by `α ^ k`, i.e.,
`‖π ^ k * x‖ = α ^ k * ‖x‖`. -/
theorem norm_pseudoUniformizer_zpow_mul_awayNormedCommRing (k : ℤ) (x : A) :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    ‖(((IsLocalization.Away.algebraMap_isUnit π).unit ^ k : Aˣ) : A) * x‖ = α ^ k * ‖x‖ := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  rw [norm_awayNormedCommRing, norm_awayNormedCommRing]
  simpa only [awayTateNormDatum_pseudoUniformizer, awayTateNormDatum_radius] using
    tateNorm_zpow_mul
      (awayTateNormDatum (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁) k x

/-- Multiplication by `π` scales the norm of `awayNormedCommRing` by `α`. -/
theorem norm_pseudoUniformizer_mul_awayNormedCommRing (x : A) :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    ‖algebraMap A₀ A π * x‖ = α * ‖x‖ := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  rw [norm_awayNormedCommRing, norm_awayNormedCommRing]
  simpa only [coe_awayTateNormDatum_pseudoUniformizer, awayTateNormDatum_radius] using
    tateNorm_pseudoUniformizer_mul
      (awayTateNormDatum (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁) x

/-- On a nontrivial localisation `A₀[1/π]`, the pseudo-uniformiser `π` has norm `α` in
`awayNormedCommRing`. -/
theorem norm_pseudoUniformizer_awayNormedCommRing [Nontrivial A] :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    ‖algebraMap A₀ A π‖ = α := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  rw [norm_awayNormedCommRing]
  exact tateNorm_pseudoUniformizer_awayTateNormDatum
    (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hπ hα₀ hα₁

end AwayNormedCommRing

end

/-! ### Gauges relative to `A₀` -/

section IsAwayGauge

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- A **gauge** on `A = R[1/ϖ]` relative to `R`, with constant `θ`: multiplication by `ϖ` scales `f`
by `θ`, and the image of `R` lies between `{f < 1}` and `{f ≤ 1}`. -/
structure IsAwayGauge (f : A → ℝ) (θ : ℝ) (ϖ : R) : Prop where
  /-- Multiplication by `ϖ` scales the gauge by `θ`. -/
  map_algebraMap_mul : ∀ x, f (algebraMap R A ϖ * x) = θ * f x
  /-- The gauge is at most `1` on the image of `R`. -/
  map_algebraMap_le_one : ∀ a, f (algebraMap R A a) ≤ 1
  /-- The image of `R` contains the open unit ball of the gauge. -/
  mem_range_of_lt_one : ∀ x, f x < 1 → x ∈ (algebraMap R A).range

namespace IsAwayGauge

variable {f : A → ℝ} {θ : ℝ} {ϖ : R}

/-- Multiplication by `ϖ ^ n` scales the gauge by `θ ^ n`. -/
theorem map_algebraMap_pow_mul (h : IsAwayGauge f θ ϖ) (n : ℕ) (x : A) :
    f (algebraMap R A ϖ ^ n * x) = θ ^ n * f x :=
  apply_pow_mul_eq_pow_mul h.map_algebraMap_mul n x

/-- The gauge of `ϖ ^ n` is at most `θ ^ n`. -/
theorem map_algebraMap_pow_le (h : IsAwayGauge f θ ϖ) (hθ : 0 ≤ θ) (n : ℕ) :
    f (algebraMap R A ϖ ^ n) ≤ θ ^ n := by
  rw [← mul_one (algebraMap R A ϖ ^ n), h.map_algebraMap_pow_mul]
  exact mul_le_of_le_one_right (pow_nonneg hθ n) (by simpa using h.map_algebraMap_le_one 1)

/-- The gauge of `ϖ` is less than `1`. -/
theorem map_algebraMap_lt_one (h : IsAwayGauge f θ ϖ) (hθ : θ ∈ Set.Ico 0 1) :
    f (algebraMap R A ϖ) < 1 := by
  simpa using (h.map_algebraMap_pow_le hθ.1 1).trans_lt (by simpa using hθ.2)

/-- **Small elements are almost divisible**: if `R` is reduced and `f a ≤ θ ^ n` for `a ∈ R`, then
`ϖ ^ n` divides `ϖ ^ 2 a` in `R`. One factor `ϖ` moves `ϖ ^ (-n) a` into the open unit ball, and
the other kills the `ϖ`-power torsion of `R`. -/
theorem exists_sq_mul_eq_pow_mul [IsReduced R] [IsLocalization.Away ϖ A]
    (h : IsAwayGauge f θ ϖ) (hθ : θ ∈ Set.Ioo 0 1) {a : R} {n : ℕ}
    (ha : f (algebraMap R A a) ≤ θ ^ n) : ∃ b, ϖ ^ 2 * a = ϖ ^ n * b := by
  have hu : IsUnit (algebraMap R A ϖ) := IsLocalization.Away.algebraMap_isUnit ϖ
  obtain ⟨y, hy⟩ := (hu.pow n).dvd (a := algebraMap R A a)
  rw [hy, h.map_algebraMap_pow_mul, mul_le_iff_le_one_right (pow_pos hθ.1 n)] at ha
  obtain ⟨b, hb⟩ := h.mem_range_of_lt_one (algebraMap R A ϖ * y) <| by
    rw [h.map_algebraMap_mul]
    exact (mul_le_of_le_one_right hθ.1.le ha).trans_lt hθ.2
  have hab : algebraMap R A (ϖ * a) = algebraMap R A (ϖ ^ n * b) := by
    rw [map_mul, map_mul, hy, map_pow, hb]
    ring
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers ϖ) A).1 hab
  have hz : (ϖ * a - ϖ ^ n * b) * ϖ = 0 := mul_eq_zero_of_mul_pow_eq_zero (k := k) <| by
    rw [mul_comm, mul_sub, sub_eq_zero]
    exact hk
  exact ⟨ϖ * b, by linear_combination hz⟩

end IsAwayGauge

end IsAwayGauge

end TauCeti.Huber
