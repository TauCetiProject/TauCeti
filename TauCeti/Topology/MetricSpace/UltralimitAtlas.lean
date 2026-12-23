/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Topology.MetricSpace.TendstoDistZero

/-!
# Limits of metric spaces with uniform charts along an ultrafilter

Let `M i` be metric spaces and `𝒰` an ultrafilter on the index type. Two families of points
`x i, z i ∈ M i` are *asymptotic* along `𝒰` if `dist (x i) (z i)` tends to zero; this is the
relation `TauCeti.TendstoDistZero`, imported from `TauCeti.Topology.MetricSpace.TendstoDistZero`.
The construction identifies admissible families of points under this asymptotic equivalence.

A *bi-Lipschitz chart on a ball* of radius `ρ` and constant `C` in a metric space is a map `σ` from
a normed group which is bi-Lipschitz with constant `C` on the ball `B_ρ(0)`. The image of
`B_ρ(0)` under `σ` contains the ball of radius `δ` about `σ y` whenever `‖y‖ + C δ ≤ ρ`.
An `UltralimitAtlas` is a set of admissible families of points, each of which is, for
`𝒰`-almost every index, the centre of a bi-Lipschitz chart with radius and constant independent
of the index. The admissible families include the families of chart points with a common
parameter in the chart ball.

When the parameter space `V` is proper, the classes of admissible families form a Hausdorff
charted space modelled on `V`. The parametrization `limitParam x` sends `y` to the class of the
family `i ↦ σ i y`, and the chart about `x` is its inverse on the ball. Compactness of closed
parameter balls supplies the ultrafilter limits used to compare charts on their overlaps.

## Main definitions

* `TauCeti.IsBiLipschitzChartOnBall`: bi-Lipschitz charts of a metric space.
* `TauCeti.UltralimitAtlas`: admissible families of points with uniform bi-Lipschitz charts.
* `TauCeti.UltralimitAtlas.ofParam`: the atlas given by charts defined on the whole normed group.
* `TauCeti.UltralimitAtlas.Limit`: the classes of admissible families, with a Hausdorff charted
  space structure when the parameter space is proper.
* `TauCeti.UltralimitAtlas.limitParam`: the parametrization of the limit about an admissible family.

## Main statements

* `TauCeti.UltralimitAtlas.exists_proj_eq_limitParam`: a family eventually within a small distance
  of a point of a chart lies in that chart.
* `TauCeti.UltralimitAtlas.instT2Space`: the limit is Hausdorff for a proper parameter space.
* `TauCeti.UltralimitAtlas.isManifold_of_contDiffOn`: for a proper parameter space, the limit
  is a `C^n` manifold when the changes of parameters are `C^n`.
-/

public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V]

/-- A map `σ` from a normed group to a metric space is a bi-Lipschitz chart of radius `ρ` and
constant `C` if it is bi-Lipschitz with constant `C` on `B_ρ(0)` and the image of `B_ρ(0)` under
`σ` contains the ball of radius `δ` about `σ y` whenever `‖y‖ + C δ ≤ ρ`. -/
structure IsBiLipschitzChartOnBall {M : Type*} [PseudoMetricSpace M] (σ : V → M)
    (ρ C : ℝ) : Prop where
  /-- The parameters are controlled by the distance of the image points. -/
  norm_sub_le : ∀ ⦃y⦄, y ∈ ball (0 : V) ρ → ∀ ⦃y'⦄, y' ∈ ball (0 : V) ρ →
    ‖y - y'‖ ≤ C * dist (σ y) (σ y')
  /-- The parametrization is Lipschitz on the ball. -/
  dist_le : ∀ ⦃y⦄, y ∈ ball (0 : V) ρ → ∀ ⦃y'⦄, y' ∈ ball (0 : V) ρ →
    dist (σ y) (σ y') ≤ C * ‖y - y'‖
  /-- The image contains a ball of definite size about each of its points. -/
  ball_subset : ∀ ⦃y : V⦄ ⦃δ : ℝ⦄, ‖y‖ + C * δ ≤ ρ → ball (σ y) δ ⊆ σ '' ball 0 ρ

/-- A set of admissible families of points in a family of metric spaces, each of which is, for
almost every index of an ultrafilter, the centre of a bi-Lipschitz chart whose radius and
constant do not depend on the index. The admissible families must include the families of chart
points with a common parameter in the chart ball. The charts are only given on their parameter
balls; see `UltralimitAtlas.ofParam` to construct an atlas from charts defined on the whole normed
group. -/
structure UltralimitAtlas {ι : Type*} (𝒰 : Ultrafilter ι) (M : ι → Type*)
    [∀ i, PseudoMetricSpace (M i)] (V : Type*) [NormedAddCommGroup V] where
  /-- The admissible families of points. -/
  carrier : Set (∀ i, M i)
  /-- The common radius of the charts about an admissible family. -/
  radius : carrier → ℝ
  /-- The radius is positive. -/
  radius_pos : ∀ x, 0 < radius x
  /-- The common bi-Lipschitz constant of the charts about an admissible family. -/
  const : carrier → ℝ
  /-- The bi-Lipschitz constant is positive. -/
  const_pos : ∀ x, 0 < const x
  /-- The charts about an admissible family. -/
  paramWithin : (x : carrier) → ∀ i, ball (0 : V) (radius x) → M i
  /-- The charts are eventually centred at the family. -/
  eventually_centered : ∀ x : carrier, ∀ᶠ i in 𝒰,
    paramWithin x i ⟨0, mem_ball_self (radius_pos x)⟩ = x.val i
  /-- The parameters are eventually controlled by the distance of the image points. -/
  eventually_norm_sub_le_paramWithin : ∀ x : carrier, ∀ᶠ i in 𝒰, ∀ y y' : ball (0 : V) (radius x),
    ‖(y : V) - y'‖ ≤ const x * dist (paramWithin x i y) (paramWithin x i y')
  /-- The charts are eventually Lipschitz with the common constant. -/
  eventually_dist_paramWithin_le : ∀ x : carrier, ∀ᶠ i in 𝒰, ∀ y y' : ball (0 : V) (radius x),
    dist (paramWithin x i y) (paramWithin x i y') ≤ const x * ‖(y : V) - y'‖
  /-- The images of the charts eventually contain a ball of definite size about each of their
  points. -/
  eventually_ball_subset_range : ∀ x : carrier, ∀ᶠ i in 𝒰, ∀ (y : ball (0 : V) (radius x)) (δ : ℝ),
    ‖(y : V)‖ + const x * δ ≤ radius x → ball (paramWithin x i y) δ ⊆ range (paramWithin x i)
  /-- The points of the charts with a common parameter form an admissible family. -/
  paramWithin_mem : ∀ (x : carrier) (y : ball (0 : V) (radius x)),
    (fun i ↦ paramWithin x i y) ∈ carrier

namespace UltralimitAtlas

/-- The chart maps, extended by their centre outside their parameter ball. Only values in the
ball are stored in the atlas. -/
def param {ι : Type*} {𝒰 : Ultrafilter ι} {M : ι → Type*} [∀ i, PseudoMetricSpace (M i)]
    (A : UltralimitAtlas 𝒰 M V) (x : A.carrier) (i : ι) : V → M i :=
  extend Subtype.val (A.paramWithin x i) (fun _ ↦ x.val i)

variable {ι : Type*} {𝒰 : Ultrafilter ι} {M : ι → Type*} [∀ i, PseudoMetricSpace (M i)]
  (A : UltralimitAtlas 𝒰 M V)

/-- The extension agrees with the stored chart on the parameter ball. -/
@[simp]
theorem param_apply (x : A.carrier) (i : ι) (y : ball (0 : V) (A.radius x)) :
    A.param x i y = A.paramWithin x i y :=
  Subtype.val_injective.extend_apply _ _ y

/-- The extension is the family centre outside the parameter ball. -/
@[simp]
theorem param_of_notMem (x : A.carrier) (i : ι) {y : V}
    (hy : y ∉ ball (0 : V) (A.radius x)) : A.param x i y = x.val i := by
  apply extend_apply'
  rintro ⟨z, hz⟩
  exact hy (hz ▸ z.property)

/-- The extended charts are eventually centred at their family. -/
theorem eventually_param_zero (x : A.carrier) : ∀ᶠ i in 𝒰, A.param x i 0 = x.val i :=
  (A.eventually_centered x).mono fun i hi ↦
    (A.param_apply x i ⟨0, mem_ball_self (A.radius_pos x)⟩).trans hi

/-- The extended charts are eventually bi-Lipschitz charts with the common radius and constant. -/
theorem eventually_isBiLipschitzChartOnBall (x : A.carrier) :
    ∀ᶠ i in 𝒰, IsBiLipschitzChartOnBall (A.param x i) (A.radius x) (A.const x) := by
  filter_upwards [A.eventually_norm_sub_le_paramWithin x, A.eventually_dist_paramWithin_le x,
    A.eventually_ball_subset_range x] with i h₁ h₂ h₃
  refine ⟨fun y hy y' hy' ↦ ?_, fun y hy y' hy' ↦ ?_, fun y δ hδ p hp ↦ ?_⟩
  · rw [A.param_apply x i ⟨y, hy⟩, A.param_apply x i ⟨y', hy'⟩]
    exact h₁ ⟨y, hy⟩ ⟨y', hy'⟩
  · rw [A.param_apply x i ⟨y, hy⟩, A.param_apply x i ⟨y', hy'⟩]
    exact h₂ ⟨y, hy⟩ ⟨y', hy'⟩
  · have hy : y ∈ ball (0 : V) (A.radius x) := by
      rw [mem_ball_zero_iff]
      linarith [mul_pos (A.const_pos x) (pos_of_mem_ball hp)]
    rw [A.param_apply x i ⟨y, hy⟩] at hp
    obtain ⟨z, rfl⟩ := h₃ ⟨y, hy⟩ δ hδ hp
    exact ⟨z, z.property, A.param_apply x i z⟩

/-- A common parameter in the chart ball gives an admissible family. -/
theorem param_mem (x : A.carrier) (y : V) (hy : y ∈ ball (0 : V) (A.radius x)) :
    (fun i ↦ A.param x i y) ∈ A.carrier := by
  simpa only [← A.param_apply x _ ⟨y, hy⟩] using A.paramWithin_mem x ⟨y, hy⟩

section ofParam

variable (carrier : Set (∀ i, M i)) (radius : carrier → ℝ) (radius_pos : ∀ x, 0 < radius x)
  (const : carrier → ℝ) (const_pos : ∀ x, 0 < const x) (σ : carrier → ∀ i, V → M i)
  (eventually_zero : ∀ x : carrier, ∀ᶠ i in 𝒰, σ x i 0 = x.val i)
  (eventually_chart : ∀ x : carrier, ∀ᶠ i in 𝒰,
    IsBiLipschitzChartOnBall (σ x i) (radius x) (const x))
  (mem : ∀ x : carrier, ∀ y ∈ ball (0 : V) (radius x), (fun i ↦ σ x i y) ∈ carrier)

/-- The atlas given by charts `σ x i` defined on the whole normed group, which are eventually
centred at the family `x` and bi-Lipschitz charts on the ball of radius `radius x`. Only their
values on this ball are used. -/
@[expose, simps]
def ofParam : UltralimitAtlas 𝒰 M V where
  carrier := carrier
  radius := radius
  radius_pos := radius_pos
  const := const
  const_pos := const_pos
  paramWithin x i y := σ x i y
  eventually_centered := eventually_zero
  eventually_norm_sub_le_paramWithin x :=
    (eventually_chart x).mono fun _ h y y' ↦ h.norm_sub_le y.property y'.property
  eventually_dist_paramWithin_le x :=
    (eventually_chart x).mono fun _ h y y' ↦ h.dist_le y.property y'.property
  eventually_ball_subset_range x := (eventually_chart x).mono fun i h y δ hδ ↦ by
    simpa only [image_eq_range] using h.ball_subset hδ
  paramWithin_mem x y := mem x y y.property

/-- The charts of `UltralimitAtlas.ofParam` agree with the given maps on the parameter ball. -/
theorem param_ofParam (x : carrier) (i : ι) {y : V} (hy : y ∈ ball (0 : V) (radius x)) :
    (ofParam carrier radius radius_pos const const_pos σ eventually_zero eventually_chart
      mem).param x i y = σ x i y :=
  param_apply (ofParam carrier radius radius_pos const const_pos σ eventually_zero eventually_chart
    mem) x i ⟨y, hy⟩

end ofParam

/-- Admissible families are identified when they are asymptotic along the ultrafilter. -/
def setoid : Setoid A.carrier where
  r x z := TendstoDistZero (𝒰 : Filter ι) x.val z.val
  iseqv := (TendstoDistZero.equivalence (𝒰 : Filter ι)).comap Subtype.val

/-- The limit of an atlas: the admissible families of points up to asymptotic equivalence. -/
def Limit : Type _ := Quotient A.setoid

/-- The class of an admissible family in the limit. -/
def proj (x : A.carrier) : A.Limit := Quotient.mk A.setoid x

variable {A}

@[simp]
theorem proj_eq_proj {x z : A.carrier} : A.proj x = A.proj z ↔ TendstoDistZero 𝒰 x.val z.val :=
  Quotient.eq (r := A.setoid)

variable (A)

/-- Every point of the limit has an admissible representative. -/
theorem proj_surjective : Surjective A.proj :=
  Quotient.mk_surjective

variable {A} in
/-- A representative of a point of the limit. -/
def Limit.out (q : A.Limit) : A.carrier := Quotient.out q

@[simp]
theorem proj_out (q : A.Limit) : A.proj q.out = q :=
  Quotient.out_eq q

variable {A} in
/-- To prove a predicate on the limit, it suffices to prove it on every projected family. -/
@[elab_as_elim]
theorem Limit.ind {motive : A.Limit → Prop} (h : ∀ x, motive (A.proj x))
    (q : A.Limit) : motive q := by
  obtain ⟨x, rfl⟩ := A.proj_surjective q
  exact h x

/-- A function of admissible families which is constant on asymptotic families descends to the
limit. -/
def lift {α : Sort*} (f : A.carrier → α) (h : ∀ x z, TendstoDistZero 𝒰 x.val z.val → f x = f z) :
    A.Limit → α :=
  Quotient.lift f h

@[simp]
theorem lift_proj {α : Sort*} (f : A.carrier → α)
    (h : ∀ x z, TendstoDistZero 𝒰 x.val z.val → f x = f z) (x : A.carrier) :
    A.lift f h (A.proj x) = f x :=
  Quotient.lift_mk (s := A.setoid) f h x

/-- The admissible family of the points with parameter `y` in the charts about `x`; outside the
ball of the chart it is `x` itself. -/
def point (x : A.carrier) (y : V) : A.carrier :=
  open Classical in
  if h : y ∈ ball (0 : V) (A.radius x) then ⟨fun i ↦ A.param x i y, A.param_mem x y h⟩ else x

/-- The parametrization of the limit about an admissible family. -/
def limitParam (x : A.carrier) (y : V) : A.Limit := A.proj (A.point x y)

variable {A}

@[simp]
theorem point_of_notMem (x : A.carrier) {y : V}
    (hy : y ∉ ball (0 : V) (A.radius x)) : A.point x y = x := by
  simp only [point, hy, ↓reduceDIte]

theorem limitParam_eq_proj (x : A.carrier) (y : V) :
    A.limitParam x y = A.proj (A.point x y) := (rfl)

@[simp]
theorem limitParam_of_notMem (x : A.carrier) {y : V}
    (hy : y ∉ ball (0 : V) (A.radius x)) : A.limitParam x y = A.proj x := by
  rw [limitParam_eq_proj, point_of_notMem x hy]

theorem point_apply {x : A.carrier} {y : V} (hy : y ∈ ball (0 : V) (A.radius x)) (i : ι) :
    (A.point x y).val i = A.param x i y := by
  simp only [point, hy, ↓reduceDIte]

@[simp]
theorem limitParam_zero (x : A.carrier) : A.limitParam x 0 = A.proj x := by
  rw [limitParam_eq_proj, proj_eq_proj]
  refine .of_eventually_eq ((A.eventually_param_zero x).mono fun i hi ↦ ?_)
  rw [point_apply (mem_ball_self (A.radius_pos x)), hi]

theorem proj_mem_image_limitParam (x : A.carrier) :
    A.proj x ∈ A.limitParam x '' ball 0 (A.radius x) :=
  ⟨0, mem_ball_self (A.radius_pos x), limitParam_zero x⟩

/-- Two points of a chart are at distance at most the constant times that of their parameters,
for almost every index. -/
theorem eventually_dist_point_le (x : A.carrier) {y y' : V} (hy : y ∈ ball (0 : V) (A.radius x))
    (hy' : y' ∈ ball (0 : V) (A.radius x)) :
    ∀ᶠ i in 𝒰, dist ((A.point x y).val i) ((A.point x y').val i) ≤ A.const x * ‖y - y'‖ := by
  filter_upwards [A.eventually_isBiLipschitzChartOnBall x] with i hi
  rw [point_apply hy, point_apply hy']
  exact hi.dist_le hy hy'

/-- The centre of a chart is at distance at most the constant times the norm of the parameter
from a point of the chart, for almost every index. -/
theorem eventually_dist_point_self_le (x : A.carrier) {y : V}
    (hy : y ∈ ball (0 : V) (A.radius x)) :
    ∀ᶠ i in 𝒰, dist ((A.point x y).val i) (x.val i) ≤ A.const x * ‖y‖ := by
  filter_upwards [A.eventually_isBiLipschitzChartOnBall x, A.eventually_param_zero x] with i hi h₀
  rw [point_apply hy, ← h₀]
  simpa only [sub_zero] using hi.dist_le hy (mem_ball_self (A.radius_pos x))

/-- The parameters of two points of a chart are controlled by the distances of the points, for
almost every index. -/
theorem eventually_norm_sub_le (x : A.carrier) {y y' : V} (hy : y ∈ ball (0 : V) (A.radius x))
    (hy' : y' ∈ ball (0 : V) (A.radius x)) :
    ∀ᶠ i in 𝒰, ‖y - y'‖ ≤ A.const x * dist ((A.point x y).val i) ((A.point x y').val i) := by
  filter_upwards [A.eventually_isBiLipschitzChartOnBall x] with i hi
  rw [point_apply hy, point_apply hy']
  exact hi.norm_sub_le hy hy'

theorem injOn_limitParam (x : A.carrier) : InjOn (A.limitParam x) (ball 0 (A.radius x)) := by
  intro y hy y' hy' h
  have h' : Tendsto (fun i ↦ A.const x * dist ((A.point x y).val i) ((A.point x y').val i)) 𝒰
      (𝓝 (A.const x * 0)) := (tendstoDistZero_def.1 (proj_eq_proj.1 h)).const_mul _
  rw [mul_zero] at h'
  exact sub_eq_zero.1 (norm_le_zero_iff.1
    (ge_of_tendsto h' (eventually_norm_sub_le x hy hy')))

/-- The chart of the limit about an admissible family, as a partial equivalence: its inverse is
the parametrization of the limit by the ball of the common radius. -/
def chart (A : UltralimitAtlas 𝒰 M V) (x : A.carrier) : PartialEquiv A.Limit V :=
  ((injOn_limitParam x).toPartialEquiv (A.limitParam x) (ball 0 (A.radius x))).symm

@[simp]
theorem chart_source (x : A.carrier) :
    (A.chart x).source = A.limitParam x '' ball 0 (A.radius x) := by rfl

@[simp]
theorem chart_target (x : A.carrier) : (A.chart x).target = ball 0 (A.radius x) := by rfl

@[simp]
theorem coe_chart_symm (x : A.carrier) : ((A.chart x).symm : V → A.Limit) = A.limitParam x := by rfl

theorem chart_limitParam (x : A.carrier) {y : V} (hy : y ∈ ball (0 : V) (A.radius x)) :
    A.chart x (A.limitParam x y) = y :=
  (A.chart x).right_inv hy

theorem limitParam_chart (x : A.carrier) {q : A.Limit}
    (hq : q ∈ A.limitParam x '' ball 0 (A.radius x)) : A.limitParam x (A.chart x q) = q :=
  (A.chart x).left_inv hq

theorem chart_mem_ball (x : A.carrier) {q : A.Limit}
    (hq : q ∈ A.limitParam x '' ball 0 (A.radius x)) : A.chart x q ∈ ball (0 : V) (A.radius x) :=
  (A.chart x).map_source hq

theorem chart_symm_trans_chart_source (x x' : A.carrier) :
    ((A.chart x).symm.trans (A.chart x')).source =
      ball 0 (A.radius x) ∩ A.limitParam x ⁻¹' (A.limitParam x' '' ball 0 (A.radius x')) := by rfl

variable [ProperSpace V]

omit [ProperSpace V] in
private theorem exists_eventually_param_eq (x : A.carrier) {y₀ : V} {δ δ' : ℝ}
    (hδ : ‖y₀‖ + A.const x * δ ≤ A.radius x) (hδ' : δ' ≤ δ) (z : A.carrier)
    (hz : ∀ᶠ i in 𝒰, dist (z.val i) (A.param x i y₀) < δ') :
    ∃ w : ι → V, ∀ᶠ i in 𝒰,
      w i ∈ closedBall y₀ (A.const x * δ') ∧ A.param x i (w i) = z.val i := by
  have hC := A.const_pos x
  have hδ'₀ : 0 < δ' := by
    obtain ⟨i, hi⟩ := hz.exists
    exact dist_nonneg.trans_lt hi
  have hy₀ : y₀ ∈ ball (0 : V) (A.radius x) := by
    rw [mem_ball_zero_iff]
    nlinarith [mul_pos hC (hδ'₀.trans_le hδ')]
  classical
  let w (i : ι) : V := if h : ∃ y ∈ ball (0 : V) (A.radius x), A.param x i y = z.val i
    then h.choose else y₀
  refine ⟨w, ?_⟩
  filter_upwards [A.eventually_isBiLipschitzChartOnBall x, hz] with i hi hzi
  have hex : ∃ y ∈ ball (0 : V) (A.radius x), A.param x i y = z.val i :=
    hi.ball_subset hδ (mem_ball.2 (hzi.trans_le hδ'))
  have hwi : w i = hex.choose := by simp only [w, hex, ↓reduceDIte]
  obtain ⟨hmem, heq⟩ := hex.choose_spec
  rw [← hwi] at hmem heq
  refine ⟨?_, heq⟩
  rw [mem_closedBall, dist_eq_norm]
  refine (hi.norm_sub_le hmem hy₀).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [heq]
  exact hzi.le

/-- **A family of points eventually close to a point of a chart lies in the chart.** If the
points of an admissible family `z` are, for almost every index, within `δ'` of the points with
parameter `y₀` of the charts about `x`, and `δ' < δ` with `‖y₀‖ + C δ` at most the radius, then
the class of `z` is the point of the limit chart with a parameter within `C δ'` of `y₀`. -/
theorem exists_proj_eq_limitParam (x : A.carrier) {y₀ : V} {δ δ' : ℝ}
    (hδ : ‖y₀‖ + A.const x * δ ≤ A.radius x) (hδ' : δ' < δ) (z : A.carrier)
    (hz : ∀ᶠ i in 𝒰, dist (z.val i) (A.param x i y₀) < δ') :
    ∃ y ∈ closedBall y₀ (A.const x * δ'), A.proj z = A.limitParam x y := by
  have hC := A.const_pos x
  have hsub : closedBall y₀ (A.const x * δ') ⊆ ball 0 (A.radius x) := by
    apply closedBall_subset_ball'
    rw [dist_zero_right]
    nlinarith [mul_lt_mul_of_pos_left hδ' hC]
  obtain ⟨w, hw⟩ := exists_eventually_param_eq x hδ hδ'.le z hz
  obtain ⟨y, hy, hlim⟩ := (isCompact_closedBall y₀ (A.const x * δ')).ultrafilter_le_nhds'
    (𝒰.map w) (hw.mono fun i hi ↦ hi.1)
  refine ⟨y, hy, ?_⟩
  rw [limitParam_eq_proj, proj_eq_proj, tendstoDistZero_def]
  have hlim' : Tendsto (fun i ↦ A.const x * ‖w i - y‖) 𝒰 (𝓝 0) := by
    have hwlim : Tendsto w 𝒰 (𝓝 y) := by rwa [Ultrafilter.coe_map] at hlim
    have h := (tendsto_iff_norm_sub_tendsto_zero.1 hwlim).const_mul (A.const x)
    rwa [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim'
  filter_upwards [A.eventually_isBiLipschitzChartOnBall x, hw] with i hi hwi
  rw [point_apply (hsub hy), ← hwi.2]
  exact hi.dist_le (hsub hwi.1) (hsub hy)

private theorem isOpen_chart_symm_trans_chart_source (x x' : A.carrier) :
    IsOpen (ball (0 : V) (A.radius x) ∩
      A.limitParam x ⁻¹' (A.limitParam x' '' ball 0 (A.radius x'))) := by
  rw [Metric.isOpen_iff]
  rintro y₀ ⟨hy₀, z₀, hz₀, hzy⟩
  have hC := A.const_pos x
  have hC' := A.const_pos x'
  let δ := (A.radius x' - ‖z₀‖) / A.const x'
  have hδ : 0 < δ := div_pos (sub_pos.2 (mem_ball_zero_iff.1 hz₀)) hC'
  have hδ' : ‖z₀‖ + A.const x' * δ ≤ A.radius x' := by
    simp only [δ]
    rw [mul_div_cancel₀ _ hC'.ne']
    linarith
  let η := min (A.radius x - ‖y₀‖) (δ / 2 / A.const x)
  have hη : 0 < η := lt_min (sub_pos.2 (mem_ball_zero_iff.1 hy₀)) (by positivity)
  refine ⟨η, hη, fun y hy ↦ ?_⟩
  have hyb : y ∈ ball (0 : V) (A.radius x) := by
    apply ball_subset_ball' (x := y₀) (ε₁ := η) ?_ hy
    rw [dist_zero_right]
    linarith [min_le_left (A.radius x - ‖y₀‖) (δ / 2 / A.const x)]
  have hCη : A.const x * ‖y - y₀‖ < δ / 2 :=
    (lt_div_iff₀' hC).1 ((mem_ball_iff_norm.1 hy).trans_le (min_le_right _ _))
  have hev : ∀ᶠ i in 𝒰, dist ((A.point x y).val i) (A.param x' i z₀) < 3 * δ / 4 := by
    filter_upwards [eventually_dist_point_le x hyb hy₀,
      tendstoDistZero_iff.1 (proj_eq_proj.1 hzy.symm) (δ / 4) (by positivity)] with i h₁ h₂
    rw [point_apply hz₀] at h₂
    exact (dist_triangle _ ((A.point x y₀).val i) _).trans_lt (by linarith)
  obtain ⟨z, hz, heq⟩ := exists_proj_eq_limitParam x' hδ' (by linarith) (A.point x y) hev
  refine ⟨hyb, z, ?_, heq.symm⟩
  apply closedBall_subset_ball' (x := z₀) ?_ hz
  rw [dist_zero_right]
  nlinarith [mul_pos hC' hδ]

omit [ProperSpace V] in
private theorem continuousOn_chart_symm_trans_chart (x x' : A.carrier) :
    ContinuousOn ((A.chart x).symm.trans (A.chart x'))
      (ball (0 : V) (A.radius x) ∩
        A.limitParam x ⁻¹' (A.limitParam x' '' ball 0 (A.radius x'))) := by
  have hC := A.const_pos x
  have hC' := A.const_pos x'
  refine (LipschitzOnWith.of_dist_le_mul (K := (A.const x' * A.const x).toNNReal)
    fun y₁ hy₁ y₂ hy₂ ↦ ?_).continuousOn
  rw [Real.coe_toNNReal _ (mul_pos hC' hC).le, dist_eq_norm, dist_eq_norm]
  simp only [PartialEquiv.trans_apply, coe_chart_symm]
  have hz₁ := chart_mem_ball x' hy₁.2
  have hz₂ := chart_mem_ball x' hy₂.2
  have h₁ : ∀ ε > 0, ∀ᶠ i in 𝒰, dist ((A.point x' (A.chart x' (A.limitParam x y₁))).val i)
      ((A.point x y₁).val i) < ε :=
    tendstoDistZero_iff.1 (proj_eq_proj.1 (limitParam_chart x' hy₁.2))
  have h₂ : ∀ ε > 0, ∀ᶠ i in 𝒰, dist ((A.point x y₂).val i)
      ((A.point x' (A.chart x' (A.limitParam x y₂))).val i) < ε :=
    tendstoDistZero_iff.1 (proj_eq_proj.1 (limitParam_chart x' hy₂.2).symm)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε' : 0 < ε / (2 * A.const x') := by positivity
  obtain ⟨i, hi, hi₁, hi₂, hi₃⟩ := ((eventually_norm_sub_le x' hz₁ hz₂).and
    ((h₁ _ hε').and ((h₂ _ hε').and (eventually_dist_point_le x hy₁.1 hy₂.1)))).exists
  have htri := (dist_triangle4 ((A.point x' (A.chart x' (A.limitParam x y₁))).val i)
    ((A.point x y₁).val i) ((A.point x y₂).val i)
    ((A.point x' (A.chart x' (A.limitParam x y₂))).val i))
  have hmul := mul_le_mul_of_nonneg_left htri hC'.le
  have hε₂ : A.const x' * (ε / (2 * A.const x') + A.const x * ‖y₁ - y₂‖ + ε / (2 * A.const x')) =
      A.const x' * A.const x * ‖y₁ - y₂‖ + ε := by
    field_simp
    ring
  rw [← hε₂]
  exact hi.trans (hmul.trans (mul_le_mul_of_nonneg_left (by linarith) hC'.le))

/-- The charts about all admissible families, with the change of parameters continuous. -/
def core (A : UltralimitAtlas 𝒰 M V) : ChartedSpaceCore V A.Limit where
  atlas := range A.chart
  chartAt q := A.chart q.out
  mem_chart_source q := by
    rw [chart_source]
    simpa only [proj_out] using proj_mem_image_limitParam q.out
  chart_mem_atlas q := mem_range_self _
  open_source := by
    rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
    rw [chart_symm_trans_chart_source]
    exact isOpen_chart_symm_trans_chart_source x x'
  continuousOn_toFun := by
    rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
    rw [chart_symm_trans_chart_source]
    exact continuousOn_chart_symm_trans_chart x x'

/-- The limit carries the topology generated by the charts `A.chart x` about the admissible
families, in which the sources of the charts are open. It is not defined as a quotient topology. -/
instance instTopologicalSpace (A : UltralimitAtlas 𝒰 M V) : TopologicalSpace A.Limit :=
  A.core.toTopologicalSpace

instance instChartedSpace (A : UltralimitAtlas 𝒰 M V) : ChartedSpace V A.Limit :=
  A.core.toChartedSpace

/-- The chart of the limit about an admissible family, as an open partial homeomorphism. -/
def openChart (A : UltralimitAtlas 𝒰 M V) (x : A.carrier) : OpenPartialHomeomorph A.Limit V :=
  A.core.openPartialHomeomorph (A.chart x) (mem_range_self x)

theorem openChart_mem_atlas (x : A.carrier) : A.openChart x ∈ atlas V A.Limit :=
  mem_iUnion₂.2 ⟨A.chart x, mem_range_self x, rfl⟩

theorem mem_atlas_iff {e : OpenPartialHomeomorph A.Limit V} :
    e ∈ atlas V A.Limit ↔ ∃ x, e = A.openChart x := by
  constructor
  · intro he
    obtain ⟨_, ⟨x, rfl⟩, he'⟩ := mem_iUnion₂.1 he
    exact ⟨x, he'⟩
  · rintro ⟨x, rfl⟩
    exact openChart_mem_atlas x

@[simp]
theorem coe_openChart (x : A.carrier) : (A.openChart x : A.Limit → V) = A.chart x := by rfl

@[simp]
theorem coe_openChart_symm (x : A.carrier) :
    ((A.openChart x).symm : V → A.Limit) = A.limitParam x := by rfl

@[simp]
theorem openChart_source (x : A.carrier) :
    (A.openChart x).source = A.limitParam x '' ball 0 (A.radius x) := by rfl

@[simp]
theorem openChart_target (x : A.carrier) : (A.openChart x).target = ball 0 (A.radius x) := by rfl

/-- The chart at a point of the limit is the chart about one of its representatives. -/
theorem exists_chartAt_eq (q : A.Limit) : ∃ x, A.proj x = q ∧ chartAt V q = A.openChart x :=
  ⟨q.out, A.proj_out q, rfl⟩

/-- The parametrization of the limit about an admissible family is continuous on its ball. -/
theorem continuousOn_limitParam (x : A.carrier) :
    ContinuousOn (A.limitParam x) (ball 0 (A.radius x)) :=
  (A.openChart x).continuousOn_symm

/-- The parametrization of the limit about an admissible family is open on its ball. -/
theorem isOpen_image_limitParam (x : A.carrier) {s : Set V} (hs : IsOpen s)
    (hsub : s ⊆ ball 0 (A.radius x)) : IsOpen (A.limitParam x '' s) :=
  (A.openChart x).isOpen_image_symm_of_subset_target hs hsub

/-- The chart about an admissible family is continuous on the image of its ball. -/
theorem continuousOn_chart (x : A.carrier) :
    ContinuousOn (A.chart x) (A.limitParam x '' ball 0 (A.radius x)) :=
  (A.openChart x).continuousOn

/-- A map from the limit is continuous if it is continuous in every parametrization. -/
theorem continuous_of_continuousOn_comp_limitParam {Y : Type*} [TopologicalSpace Y]
    {f : A.Limit → Y}
    (h : ∀ x : A.carrier, ContinuousOn (f ∘ A.limitParam x) (ball 0 (A.radius x))) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 (Limit.ind fun x ↦ ?_)
  have hsrc := proj_mem_image_limitParam x
  have hopen : IsOpen (A.limitParam x '' ball 0 (A.radius x)) := (A.openChart x).open_source
  refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds hsrc)
  refine ((h x).comp (continuousOn_chart x) fun q hq ↦ chart_mem_ball x hq).congr fun q hq ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, limitParam_chart x hq]

/-- The ultralimit with its chart topology is Hausdorff for a proper parameter space. -/
instance instT2Space (A : UltralimitAtlas 𝒰 M V) : T2Space A.Limit := by
  refine ⟨fun q q' hne ↦ ?_⟩
  obtain ⟨x, rfl⟩ := A.proj_surjective q
  obtain ⟨x', rfl⟩ := A.proj_surjective q'
  obtain ⟨ε, hε, hsep⟩ := exists_eventually_le_dist_of_not_tendstoDistZero
    (fun h ↦ hne (proj_eq_proj.2 h))
  have hC := A.const_pos x
  have hC' := A.const_pos x'
  let η := min (min (A.radius x) (A.radius x')) (min (ε / 3 / A.const x) (ε / 3 / A.const x'))
  have hη : 0 < η := lt_min (lt_min (A.radius_pos x) (A.radius_pos x'))
    (lt_min (by positivity) (by positivity))
  have hηx : ball (0 : V) η ⊆ ball 0 (A.radius x) :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hηx' : ball (0 : V) η ⊆ ball 0 (A.radius x') :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨A.limitParam x '' ball 0 η, A.limitParam x' '' ball 0 η,
    isOpen_image_limitParam x isOpen_ball hηx, isOpen_image_limitParam x' isOpen_ball hηx',
    ⟨0, mem_ball_self hη, limitParam_zero x⟩, ⟨0, mem_ball_self hη, limitParam_zero x'⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', heq⟩
  have hCy : A.const x * ‖y‖ < ε / 3 := (lt_div_iff₀' hC).1
    ((mem_ball_zero_iff.1 hy).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hCy' : A.const x' * ‖y'‖ < ε / 3 := (lt_div_iff₀' hC').1
    ((mem_ball_zero_iff.1 hy').trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨i, hi, hi₁, hi₂, hi₃⟩ := (hsep.and ((eventually_dist_point_self_le x (hηx hy)).and
    ((eventually_dist_point_self_le x' (hηx' hy')).and
      (tendstoDistZero_iff.1 (proj_eq_proj.1 heq.symm) (ε / 3) (by positivity))))).exists
  have htri := dist_triangle4 (x.val i) ((A.point x y).val i) ((A.point x' y').val i) (x'.val i)
  rw [dist_comm (x.val i) ((A.point x y).val i)] at htri
  linarith

/-- The limit of an atlas whose changes of parameters are `C^n` is a `C^n` manifold. The
change of parameters between the charts about `x` and `x'` sends the parameter `y` to the
parameter `z` when the corresponding points of the limit coincide. -/
theorem isManifold_of_contDiffOn {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 V]
    (n : ℕ∞ω)
    (h : ∀ x x' : A.carrier, ∃ τ : V → V,
      ContDiffOn 𝕜 n τ (ball 0 (A.radius x) ∩
        A.limitParam x ⁻¹' (A.limitParam x' '' ball 0 (A.radius x'))) ∧
      ∀ y ∈ ball (0 : V) (A.radius x), ∀ z ∈ ball (0 : V) (A.radius x'),
        A.limitParam x y = A.limitParam x' z → z = τ y) :
    IsManifold 𝓘(𝕜, V) n A.Limit := by
  refine _root_.isManifold_of_contDiffOn 𝓘(𝕜, V) n A.Limit fun e e' he he' ↦ ?_
  obtain ⟨x, rfl⟩ := mem_atlas_iff.1 he
  obtain ⟨x', rfl⟩ := mem_atlas_iff.1 he'
  obtain ⟨τ, hτ, hτeq⟩ := h x x'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  have hsrc : ((A.openChart x).symm ≫ₕ A.openChart x').source =
      ball 0 (A.radius x) ∩ A.limitParam x ⁻¹' (A.limitParam x' '' ball 0 (A.radius x')) := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      openChart_target, coe_openChart_symm, openChart_source]
  rw [hsrc]
  refine hτ.congr fun y hy ↦ ?_
  exact hτeq y hy.1 _ (chart_mem_ball x' hy.2) (limitParam_chart x' hy.2).symm

end UltralimitAtlas

end TauCeti
