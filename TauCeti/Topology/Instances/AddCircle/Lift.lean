/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.AddCircle
import TauCeti.Topology.Order.IntermediateValue

/-!
# Maps of the circle given by a lift

A map `φ : AddCircle p → AddCircle q` between additive circles is studied through a lift
`F : ℝ → ℝ` with `φ x = F x` for every real `x`. This file records the basic topological and
algebraic properties of such lifts.

A continuous lift makes `φ` continuous (`AddCircle.continuous_of_lift`, for commutative
additive groups with topologies). For real circles with `q ≠ 0`, a continuous lift `F`
with `F (x + p) = F x + d * q` and `d ≠ 0` is surjective
(`Continuous.surjective_of_forall_add_eq_add`) and makes `φ` a quotient map
(`AddCircle.isQuotientMap_of_lift`). For `d = ±1`,
if in addition `F` is injective, then `φ` is bijective (`AddCircle.bijective_of_lift_of_degree`,
and `AddCircle.bijective_of_lift` for degree one) and a homeomorphism
(`AddCircle.homeomorphOfLiftOfDegree`, and `AddCircle.homeomorphOfLift` for degree one), with its
inverse lifted by any right inverse of `F` (`AddCircle.homeomorphOfLiftOfDegree_symm_apply_coe`
and `AddCircle.homeomorphOfLift_symm_apply_coe`).

Conversely, every continuous map `AddCircle p → AddCircle q` has a continuous lift, by the lifting
property of the universal covering `ℝ → AddCircle q` (`AddCircle.exists_continuous_lift`), and two
continuous lifts on a preconnected space differ by an integer multiple of the period
(`AddCircle.exists_int_forall_eq_add_mul_of_lift`). Hence a continuous lift `F` has an integer
degree `d` with `F (x + p) = F x + d * q` (`AddCircle.exists_int_forall_add_period_eq_of_lift`),
unique when `q ≠ 0` (`AddCircle.eq_of_lift_add_period_eq`). For a homeomorphism `φ`, a continuous
lift `F` of `φ` has a two-sided inverse `G` lifting `φ.symm`
(`Homeomorph.exists_addCircle_lift_symm_leftInverse_rightInverse`). A continuous injective map of
`ℝ` is strictly monotone or strictly antitone, so every continuous lift of a self-homeomorphism of
`AddCircle T` is either strictly monotone with `F (x + T) = F x + T` or strictly antitone with
`F (x + T) = F x - T` (`AddCircle.strictMono_or_strictAnti_of_lift`). Derivatives of lifts are
treated in `TauCeti.Analysis.Calculus.Deriv.AddCircle`.

## Main declarations

* `AddCircle.lift_add_int_mul`: a map with `F (x + T) = F x + a` satisfies
  `F (x + k * T) = F x + k * a` for every integer `k`.
* `AddCircle.add_mul_sub_add_period`: for any weight `c`, the interpolation
  `x ↦ x + c * (F x - x)` between the identity and a degree-one lift `F` is again a lift.
* `AddCircle.periodic_sub_mul_of_lift`, `AddCircle.periodic_sub_of_lift`: the displacement
  `x ↦ F x - c * x` of a map with `F (x + T) = F x + c * T` is `T`-periodic.
* `AddCircle.continuous_of_lift`: a circle map with a continuous lift is continuous.
* `AddCircle.isQuotientMap_of_lift`: a continuous lift with a nonzero increment over the source
  period induces a quotient map, even when the lift is not injective.
* `AddCircle.exists_continuousMap_lift`: every continuous map from a simply connected, locally
  path connected space to the circle has a continuous lift.
* `AddCircle.exists_continuous_lift`: every continuous map `AddCircle p → AddCircle q` has a
  continuous lift.
* `AddCircle.exists_int_forall_eq_add_mul_of_lift`: two continuous lifts on a preconnected space
  of the same circle-valued map differ by an integer multiple of the period.
* `AddCircle.exists_int_forall_add_period_eq_of_lift`,
  `AddCircle.exists_continuous_lift_add_period_eq`, `AddCircle.eq_of_lift_add_period_eq`:
  existence and uniqueness of the integer degree of a continuous lift.
* `Homeomorph.exists_addCircle_lift_symm_leftInverse_rightInverse`: for a homeomorphism
  `φ : AddCircle p ≃ₜ AddCircle q`, any continuous lift `F` of `φ` has a continuous two-sided
  inverse `G` lifting `φ.symm`.
* `AddCircle.injective_of_lift_of_degree`: an injective lift of degree `±1` induces an injective
  map without a continuity assumption.
* `AddCircle.bijective_of_lift_of_degree`, `AddCircle.homeomorphOfLiftOfDegree`,
  `AddCircle.bijective_of_lift`, `AddCircle.homeomorphOfLift`: a map `AddCircle p → AddCircle q`
  (`q ≠ 0`) with a continuous injective lift of degree `±1` (in particular degree one) is bijective
  and a homeomorphism.
* `AddCircle.strictMono_or_strictAnti_of_lift`: a continuous lift of a homeomorphism of
  `AddCircle T` is strictly monotone of degree one or strictly antitone of degree `-1`.

## References

* A. Hatcher, *Algebraic Topology*, Proposition 1.33 (the lifting criterion).
* B. Farb, D. Margalit, *A Primer on Mapping Class Groups*, Section 2.1 (homeomorphisms of the
  circle and their lifts).
-/

public section

noncomputable section

open Set

namespace AddCircle

/-! ### Periodic and algebraic properties of lifts -/

section Periodic

variable {T : ℝ} {F : ℝ → ℝ}

/-- A map `F` that increases by `a` over each period, `F (x + T) = F x + a`, increases by `k * a`
over `k` periods: `F (x + k * T) = F x + k * a`. For a lift of degree `d`, `a = d * T`. -/
theorem lift_add_int_mul {a : ℝ} (hper : ∀ x, F (x + T) = F x + a) (x : ℝ) (k : ℤ) :
    F (x + k * T) = F x + k * a := by
  simpa only [zsmul_eq_mul, AddConstMap.coe_mk] using
    AddConstMapClass.map_add_zsmul (⟨F, hper⟩ : AddConstMap ℝ ℝ T a) x k

/-- Interpolating between the identity and a lift `F` with a weight `c` gives again a lift:
`x ↦ x + c * (F x - x)` shifts `x + T` to the image of `x` plus `T`. -/
theorem add_mul_sub_add_period (hper : ∀ x, F (x + T) = F x + T) (c x : ℝ) :
    x + T + c * (F (x + T) - (x + T)) = x + c * (F x - x) + T := by
  rw [hper]
  ring

/-- For a map `F` satisfying `F (x + T) = F x + c * T`, the displacement `x ↦ F x - c * x` from
the linear map of slope `c` is `T`-periodic. For `c = 1` this is
`AddCircle.periodic_sub_of_lift`. -/
theorem periodic_sub_mul_of_lift {c : ℝ} (hc : ∀ x, F (x + T) = F x + c * T) :
    Function.Periodic (fun x ↦ F x - c * x) T := fun x ↦ by
  simp only [hc]
  ring

/-- The displacement `x ↦ F x - x` of a lift `F` is periodic. -/
theorem periodic_sub_of_lift (hper : ∀ x, F (x + T) = F x + T) :
    Function.Periodic (fun x ↦ F x - x) T := by
  simpa only [one_mul] using periodic_sub_mul_of_lift (c := 1) (by simpa using hper)

end Periodic

/-! ### Existence, uniqueness, and degree of continuous lifts -/

/-- A circle map with a continuous lift is continuous. -/
theorem continuous_of_lift {𝕜 𝕜' : Type*} [AddCommGroup 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup 𝕜'] [TopologicalSpace 𝕜'] {p : 𝕜} {q : 𝕜'} {φ : AddCircle p → AddCircle q}
    {F : 𝕜 → 𝕜'} (hF : Continuous F) (hφ : ∀ x : 𝕜, φ x = F x) : Continuous φ := by
  have hcomp : φ ∘ (↑) = ((↑) : 𝕜' → AddCircle q) ∘ F := funext hφ
  rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff, hcomp]
  exact continuous_quotient_mk'.comp hF

/-- **Lifting maps to the circle.** Every continuous map `f` from a simply connected, locally path
connected space to the circle `AddCircle T` has a continuous lift `g` through the covering
`ℝ → AddCircle T`. -/
theorem exists_continuousMap_lift {T : ℝ} {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, AddCircle T)) :
    ∃ g : C(X, ℝ), ∀ x, (g x : AddCircle T) = f x := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (f x₀)
  obtain ⟨g, ⟨-, hg⟩, -⟩ := (isCoveringMap_coe T).existsUnique_continuousMap_lifts f x₀ y hy
  exact ⟨g, fun x ↦ congr_fun hg x⟩

/-- Two continuous lifts on a preconnected space of the same circle-valued map differ by an integer
multiple of the period: if `(F₁ x : AddCircle T) = F₂ x` for every `x`, then `F₁ x = F₂ x + k * T`
for some integer `k`. -/
theorem exists_int_forall_eq_add_mul_of_lift {T : ℝ} {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {F₁ F₂ : X → ℝ} (h₁ : Continuous F₁) (h₂ : Continuous F₂)
    (h : ∀ x, (F₁ x : AddCircle T) = F₂ x) : ∃ k : ℤ, ∀ x, F₁ x = F₂ x + k * T := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact ⟨0, isEmptyElim⟩
  · have h₀ : ((F₁ x₀ - F₂ x₀ : ℝ) : AddCircle T) = 0 := by simp [h]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff T).1 h₀
    refine ⟨k, fun x ↦ ?_⟩
    have hconst := (isCoveringMap_coe T).const_of_comp (g := fun x ↦ F₁ x - F₂ x) (by fun_prop)
      (fun a a' ↦ by simp [h]) x x₀
    rw [zsmul_eq_mul] at hk
    linarith

section Lifting

variable {p q : ℝ} {φ : AddCircle p → AddCircle q} {F : ℝ → ℝ}

/-- **Lifting circle maps.** Every continuous map `φ : AddCircle p → AddCircle q` has a continuous
lift: a continuous `F : ℝ → ℝ` with `φ x = F x` for every real `x`. This is the lifting property
of the universal covering `ℝ → AddCircle q`. -/
theorem exists_continuous_lift (hφ : Continuous φ) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ x : ℝ, φ x = F x := by
  obtain ⟨G, hG⟩ := exists_continuousMap_lift (T := q)
    ⟨fun x : ℝ ↦ φ x, hφ.comp continuous_quotient_mk'⟩
  exact ⟨G, G.continuous, fun x ↦ (hG x).symm⟩

/-- **The degree of a circle map.** A continuous lift `F` of a circle map
`φ : AddCircle p → AddCircle q` changes by an integer multiple of `q` over each period `p`:
`F (x + p) = F x + d * q` for some integer `d`. -/
theorem exists_int_forall_add_period_eq_of_lift (hF : Continuous F) (hφ : ∀ x : ℝ, φ x = F x) :
    ∃ d : ℤ, ∀ x, F (x + p) = F x + d * q :=
  exists_int_forall_eq_add_mul_of_lift (by fun_prop) hF fun x ↦ by
    rw [← hφ, ← hφ, AddCircle.coe_add_period]

/-- **Lifting circle maps, with their degree.** Every continuous map `φ : AddCircle p → AddCircle q`
has a continuous lift `F`, `φ x = F x`, together with its integer degree `d`:
`F (x + p) = F x + d * q`. -/
theorem exists_continuous_lift_add_period_eq (hφ : Continuous φ) :
    ∃ F : ℝ → ℝ, ∃ d : ℤ, Continuous F ∧ (∀ x : ℝ, φ x = F x) ∧
      ∀ x, F (x + p) = F x + d * q := by
  obtain ⟨F, hF, hf⟩ := exists_continuous_lift hφ
  obtain ⟨d, hd⟩ := exists_int_forall_add_period_eq_of_lift hF hf
  exact ⟨F, d, hF, hf, hd⟩

/-- **Uniqueness of the degree of a lift.** If two continuous lifts `F₁` and `F₂` of the same
circle map satisfy `F₁ (x + p) = F₁ x + d₁ * q` and `F₂ (x + p) = F₂ x + d₂ * q` at some point `x`
with `q ≠ 0`, then `d₁ = d₂`. -/
theorem eq_of_lift_add_period_eq (hq : q ≠ 0) {F₁ F₂ : ℝ → ℝ} {d₁ d₂ : ℤ} {x : ℝ}
    (h₁ : Continuous F₁) (h₂ : Continuous F₂) (h : ∀ y, (F₁ y : AddCircle q) = F₂ y)
    (hd₁ : F₁ (x + p) = F₁ x + d₁ * q) (hd₂ : F₂ (x + p) = F₂ x + d₂ * q) : d₁ = d₂ := by
  obtain ⟨k, hk⟩ := exists_int_forall_eq_add_mul_of_lift h₁ h₂ h
  rw [hk, hk, hd₂] at hd₁
  exact_mod_cast mul_right_cancel₀ hq (by linarith : (d₁ : ℝ) * q = d₂ * q)

/-- **Inverting the lift of a circle homeomorphism.** For a homeomorphism
`φ : AddCircle p ≃ₜ AddCircle q` and a continuous lift `F` of `φ`, there is a continuous lift `G`
of `φ.symm` which is a two-sided inverse of `F`. -/
theorem _root_.Homeomorph.exists_addCircle_lift_symm_leftInverse_rightInverse
    (φ : AddCircle p ≃ₜ AddCircle q) (hF : Continuous F) (hφ : ∀ x : ℝ, φ x = F x) :
    ∃ G : ℝ → ℝ, Continuous G ∧ (∀ y : ℝ, φ.symm y = G y) ∧
      Function.LeftInverse G F ∧ Function.RightInverse G F := by
  -- Normalize the inverse lift at `F 0`. Both composites then agree with the identity
  -- at one point, so uniqueness of lifts gives both inverse laws.
  obtain ⟨G, ⟨hG₀, hG⟩, -⟩ := (isCoveringMap_coe p).existsUnique_continuousMap_lifts
    ⟨fun y : ℝ ↦ φ.symm y, φ.symm.continuous.comp continuous_quotient_mk'⟩ (F 0) 0
    (show ((0 : ℝ) : AddCircle p) = φ.symm (F 0) by rw [← hφ, φ.symm_apply_apply])
  have hψ : ∀ y : ℝ, φ.symm y = G y := fun y ↦ (congr_fun hG y).symm
  refine ⟨G, G.continuous, hψ, ?_, ?_⟩
  · exact congr_fun ((isCoveringMap_coe p).eq_of_comp_eq (G.continuous.comp hF) continuous_id
      (by ext x; simp [← hψ, ← hφ]) 0 hG₀)
  · exact congr_fun ((isCoveringMap_coe q).eq_of_comp_eq (hF.comp G.continuous) continuous_id
      (by ext y; simp [← hφ, ← hψ]) (F 0) (congrArg F hG₀))

end Lifting

/-! ### Homeomorphisms of the circle and their lifts -/

section Homeomorph

variable {p q : ℝ} {φ : AddCircle p → AddCircle q} {F : ℝ → ℝ}

/-- A continuous lift with a nonzero increment over the source period induces a quotient map.
The increment can be any nonzero integer multiple of the target period. For a degree-one
lift it is the target period itself. Neither period needs to be positive. -/
theorem isQuotientMap_of_lift {a : ℝ} (ha : a ≠ 0) (hFc : Continuous F)
    (hper : ∀ x, F (x + p) = F x + a) (hφ : ∀ x : ℝ, φ x = F x) :
    Topology.IsQuotientMap φ := by
  have hp : p ≠ 0 := by
    rintro rfl
    exact ha (by simpa using (hper 0).symm)
  have : Fact (0 < |p|) := ⟨abs_pos.mpr hp⟩
  have : CompactSpace (AddCircle p) :=
    (homeomorphAddCircle |p| p (abs_pos.mpr hp).ne' hp).compactSpace
  refine .of_surjective_continuous ?_ (continuous_of_lift hFc hφ)
  intro y
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨x, rfl⟩ := hFc.surjective_of_forall_add_eq_add ha hper y
  exact ⟨x, hφ x⟩

/-- An injective lift satisfying the shift law for degree `±1` induces an injective map.
This uses only the shift law, even for discontinuous lifts or zero periods. -/
theorem injective_of_lift_of_degree {d : ℤ} (hd : d * d = 1)
    (hF : Function.Injective F) (hper : ∀ x, F (x + p) = F x + d * q)
    (hφ : ∀ x : ℝ, φ x = F x) : Function.Injective φ := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hxy : ((F x : ℝ) : AddCircle q) = (F y : ℝ) := by simpa only [hφ] using hxy
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hxy)
  have hdd : (d : ℝ) * d = 1 := by exact_mod_cast hd
  have hk' : F y = F (x + (k * d : ℤ) * p) := by
    rw [lift_add_int_mul hper]
    rw [zsmul_eq_mul] at hk
    push_cast
    linear_combination -hk - (k : ℝ) * q * hdd
  rw [hF hk', AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero, add_zero]

/-- The homeomorphism `AddCircle p ≃ₜ AddCircle q` (`q ≠ 0`) given by a continuous injective lift
`F` of degree `±1` (`d * d = 1`, `F (x + p) = F x + d * q`). -/
def homeomorphOfLiftOfDegree (φ : AddCircle p → AddCircle q) (hq : q ≠ 0) {d : ℤ} (hd : d * d = 1)
    (hF : Function.Injective F) (hFc : Continuous F) (hper : ∀ x, F (x + p) = F x + d * q)
    (hφ : ∀ x : ℝ, φ x = F x) : AddCircle p ≃ₜ AddCircle q :=
  IsHomeomorph.homeomorph φ <| isHomeomorph_iff_isQuotientMap_injective.2
    ⟨isQuotientMap_of_lift (mul_ne_zero (Int.cast_ne_zero.2 (left_ne_zero_of_mul_eq_one hd)) hq)
      hFc hper hφ, injective_of_lift_of_degree hd hF hper hφ⟩

/-- A circle map `φ : AddCircle p → AddCircle q` (`q ≠ 0`) with a continuous injective lift `F`
of degree `±1` (`d * d = 1`, `F (x + p) = F x + d * q`) is bijective. -/
theorem bijective_of_lift_of_degree (hq : q ≠ 0) {d : ℤ} (hd : d * d = 1)
    (hF : Function.Injective F) (hFc : Continuous F) (hper : ∀ x, F (x + p) = F x + d * q)
    (hφ : ∀ x : ℝ, φ x = F x) : Function.Bijective φ :=
  (homeomorphOfLiftOfDegree φ hq hd hF hFc hper hφ).bijective

/-- A circle map `φ : AddCircle p → AddCircle q` (`q ≠ 0`) with a continuous injective lift `F`
satisfying `F (x + p) = F x + q` is bijective. -/
theorem bijective_of_lift (hq : q ≠ 0) (hF : Function.Injective F) (hFc : Continuous F)
    (hper : ∀ x, F (x + p) = F x + q) (hφ : ∀ x : ℝ, φ x = F x) : Function.Bijective φ :=
  bijective_of_lift_of_degree hq (d := 1) rfl hF hFc (fun x ↦ by simpa using hper x) hφ

/-- A right inverse of the lift induces the inverse on the quotient. -/
private theorem equiv_symm_apply_coe_of_lift (e : AddCircle p ≃ AddCircle q)
    (he : ∀ x : ℝ, e x = F x) {G : ℝ → ℝ} (hG : Function.RightInverse G F) (y : ℝ) :
    e.symm y = G y :=
  e.symm_apply_eq.2 (by rw [he, hG y])

@[simp]
theorem coe_homeomorphOfLiftOfDegree (hq : q ≠ 0) {d : ℤ} (hd : d * d = 1)
    (hF : Function.Injective F) (hFc : Continuous F) (hper : ∀ x, F (x + p) = F x + d * q)
    (hφ : ∀ x : ℝ, φ x = F x) :
    ⇑(homeomorphOfLiftOfDegree φ hq hd hF hFc hper hφ) = φ :=
  (rfl)

/-- For a lift of degree `±1`, compute the inverse homeomorphism on a real representative
by applying a right inverse of the lift. -/
theorem homeomorphOfLiftOfDegree_symm_apply_coe (hq : q ≠ 0) {d : ℤ} (hd : d * d = 1)
    (hF : Function.Injective F) (hFc : Continuous F) (hper : ∀ x, F (x + p) = F x + d * q)
    (hφ : ∀ x : ℝ, φ x = F x) {G : ℝ → ℝ} (hG : Function.RightInverse G F) (y : ℝ) :
    (homeomorphOfLiftOfDegree φ hq hd hF hFc hper hφ).symm y = G y :=
  equiv_symm_apply_coe_of_lift (homeomorphOfLiftOfDegree φ hq hd hF hFc hper hφ).toEquiv hφ hG y

@[simp]
theorem homeomorphOfLiftOfDegree_symm_apply_apply (hq : q ≠ 0) {d : ℤ} (hd : d * d = 1)
    (hF : Function.Injective F) (hFc : Continuous F) (hper : ∀ x, F (x + p) = F x + d * q)
    (hφ : ∀ x : ℝ, φ x = F x) (x : AddCircle p) :
    (homeomorphOfLiftOfDegree φ hq hd hF hFc hper hφ).symm (φ x) = x :=
  (homeomorphOfLiftOfDegree φ hq hd hF hFc hper hφ).symm_apply_apply x

theorem apply_homeomorphOfLiftOfDegree_symm_apply (hq : q ≠ 0) {d : ℤ} (hd : d * d = 1)
    (hF : Function.Injective F) (hFc : Continuous F) (hper : ∀ x, F (x + p) = F x + d * q)
    (hφ : ∀ x : ℝ, φ x = F x) (x : AddCircle q) :
    φ ((homeomorphOfLiftOfDegree φ hq hd hF hFc hper hφ).symm x) = x :=
  (homeomorphOfLiftOfDegree φ hq hd hF hFc hper hφ).apply_symm_apply x

/-- Every left inverse of a circle map `φ` with a continuous injective lift of degree `±1` is the
inverse of `homeomorphOfLiftOfDegree`. -/
theorem eq_homeomorphOfLiftOfDegree_symm_of_leftInverse (hq : q ≠ 0) {d : ℤ} (hd : d * d = 1)
    (hF : Function.Injective F) (hFc : Continuous F) (hper : ∀ x, F (x + p) = F x + d * q)
    (hφ : ∀ x : ℝ, φ x = F x) {ψ : AddCircle q → AddCircle p}
    (hψφ : Function.LeftInverse ψ φ) :
    ψ = (homeomorphOfLiftOfDegree φ hq hd hF hFc hper hφ).symm :=
  hψφ.eq_rightInverse (apply_homeomorphOfLiftOfDegree_symm_apply hq hd hF hFc hper hφ)

/-- The composition form of `apply_homeomorphOfLiftOfDegree_symm_apply`, usable by `simp`: the
applied form cannot be a simp lemma, because its left-hand side has the variable `φ` as head
symbol. -/
@[simp]
theorem comp_homeomorphOfLiftOfDegree_symm (hq : q ≠ 0) {d : ℤ} (hd : d * d = 1)
    (hF : Function.Injective F) (hFc : Continuous F) (hper : ∀ x, F (x + p) = F x + d * q)
    (hφ : ∀ x : ℝ, φ x = F x) :
    φ ∘ (homeomorphOfLiftOfDegree φ hq hd hF hFc hper hφ).symm = id :=
  (homeomorphOfLiftOfDegree φ hq hd hF hFc hper hφ).self_comp_symm

/-- The homeomorphism `AddCircle p ≃ₜ AddCircle q` (`q ≠ 0`) given by a continuous injective lift
`F` with `F (x + p) = F x + q` (the degree-one specialization of
`AddCircle.homeomorphOfLiftOfDegree`). -/
def homeomorphOfLift (φ : AddCircle p → AddCircle q) (hq : q ≠ 0) (hF : Function.Injective F)
    (hFc : Continuous F) (hper : ∀ x, F (x + p) = F x + q) (hφ : ∀ x : ℝ, φ x = F x) :
    AddCircle p ≃ₜ AddCircle q :=
  homeomorphOfLiftOfDegree φ hq (d := 1) rfl hF hFc (fun x ↦ by simpa using hper x) hφ

@[simp]
theorem coe_homeomorphOfLift (hq : q ≠ 0) (hF : Function.Injective F) (hFc : Continuous F)
    (hper : ∀ x, F (x + p) = F x + q) (hφ : ∀ x : ℝ, φ x = F x) :
    ⇑(homeomorphOfLift φ hq hF hFc hper hφ) = φ :=
  (rfl)

/-- For a degree-one lift, compute the inverse homeomorphism on a real representative
by applying a right inverse of the lift. -/
theorem homeomorphOfLift_symm_apply_coe (hq : q ≠ 0) (hF : Function.Injective F)
    (hFc : Continuous F) (hper : ∀ x, F (x + p) = F x + q) (hφ : ∀ x : ℝ, φ x = F x)
    {G : ℝ → ℝ} (hG : Function.RightInverse G F) (y : ℝ) :
    (homeomorphOfLift φ hq hF hFc hper hφ).symm y = G y :=
  equiv_symm_apply_coe_of_lift (homeomorphOfLift φ hq hF hFc hper hφ).toEquiv hφ hG y

@[simp]
theorem homeomorphOfLift_symm_apply_apply (hq : q ≠ 0) (hF : Function.Injective F)
    (hFc : Continuous F) (hper : ∀ x, F (x + p) = F x + q) (hφ : ∀ x : ℝ, φ x = F x)
    (x : AddCircle p) :
    (homeomorphOfLift φ hq hF hFc hper hφ).symm (φ x) = x :=
  (homeomorphOfLift φ hq hF hFc hper hφ).symm_apply_apply x

theorem apply_homeomorphOfLift_symm_apply (hq : q ≠ 0) (hF : Function.Injective F)
    (hFc : Continuous F) (hper : ∀ x, F (x + p) = F x + q) (hφ : ∀ x : ℝ, φ x = F x)
    (x : AddCircle q) :
    φ ((homeomorphOfLift φ hq hF hFc hper hφ).symm x) = x :=
  (homeomorphOfLift φ hq hF hFc hper hφ).apply_symm_apply x

/-- Every left inverse of a circle map `φ` with a continuous injective degree-one lift is the
inverse of `homeomorphOfLift`. -/
theorem eq_homeomorphOfLift_symm_of_leftInverse (hq : q ≠ 0) (hF : Function.Injective F)
    (hFc : Continuous F) (hper : ∀ x, F (x + p) = F x + q) (hφ : ∀ x : ℝ, φ x = F x)
    {ψ : AddCircle q → AddCircle p} (hψφ : Function.LeftInverse ψ φ) :
    ψ = (homeomorphOfLift φ hq hF hFc hper hφ).symm :=
  hψφ.eq_rightInverse (apply_homeomorphOfLift_symm_apply hq hF hFc hper hφ)

/-- The composition form of `apply_homeomorphOfLift_symm_apply`, usable by `simp`: the applied
form cannot be a simp lemma, because its left-hand side has the variable `φ` as head symbol. -/
@[simp]
theorem comp_homeomorphOfLift_symm (hq : q ≠ 0) (hF : Function.Injective F) (hFc : Continuous F)
    (hper : ∀ x, F (x + p) = F x + q) (hφ : ∀ x : ℝ, φ x = F x) :
    φ ∘ (homeomorphOfLift φ hq hF hFc hper hφ).symm = id :=
  (homeomorphOfLift φ hq hF hFc hper hφ).self_comp_symm

/-- **Lifts of homeomorphisms of the circle.** A continuous lift `F` of a homeomorphism `φ` of
`AddCircle T` is either strictly monotone with `F (x + T) = F x + T` (the orientation-preserving
case) or strictly antitone with `F (x + T) = F x - T` (the orientation-reversing case). -/
theorem strictMono_or_strictAnti_of_lift {T : ℝ} {φ : AddCircle T ≃ₜ AddCircle T}
    (hF : Continuous F) (hφ : ∀ x : ℝ, φ x = F x) :
    (StrictMono F ∧ ∀ x, F (x + T) = F x + T) ∨ (StrictAnti F ∧ ∀ x, F (x + T) = F x - T) := by
  obtain ⟨d, hd⟩ := exists_int_forall_add_period_eq_of_lift hF hφ
  obtain ⟨G, hG, hψ, hGF, -⟩ :=
    φ.exists_addCircle_lift_symm_leftInverse_rightInverse hF hφ
  obtain ⟨e, he⟩ := exists_int_forall_add_period_eq_of_lift hG hψ
  rcases eq_or_ne T 0 with rfl | hT0
  · exact (hF.strictMono_of_inj hGF.injective).imp (⟨·, by simp⟩) (⟨·, by simp⟩)
  have hFT : F T = F 0 + d * T := by simpa using hd 0
  have hde : d * e = 1 := by
    have h₁ : G (F T) = T := hGF T
    rw [hFT, lift_add_int_mul he, hGF 0, zero_add] at h₁
    exact_mod_cast mul_right_cancel₀ hT0 (by push_cast; linarith : ((d * e : ℤ) : ℝ) * T = 1 * T)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hde with rfl | rfl <;>
    rcases hF.strictMono_of_inj hGF.injective with hm | ha
  · exact .inl ⟨hm, fun x ↦ by simpa using hd x⟩
  · exfalso
    norm_num at hFT
    rcases hT0.lt_or_gt with h | h <;> linarith [ha h]
  · exfalso
    norm_num at hFT
    rcases hT0.lt_or_gt with h | h <;> linarith [hm h]
  · exact .inr ⟨ha, fun x ↦ by simpa [sub_eq_add_neg] using hd x⟩

end Homeomorph

end AddCircle
