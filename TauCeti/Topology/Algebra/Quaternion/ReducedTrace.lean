/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.Topology.Algebra.Quaternion.ModuleTopology
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The reduced trace on quaternions of reduced norm one

Let `K` be a complete nondiscrete normed field in which `2 ≠ 0`, let `a ∈ Kˣ` and `b ∈ K`, and let
`U` be a nonempty open subset of the group of quaternions of reduced norm `1` in `ℍ[K,a,b]`. This
file proves that the reduced traces of the elements of `U` contain a nonempty open subset of `K`
that avoids `±2` (`QuaternionAlgebra.exists_isOpen_forall_exists_reducedTrace_eq`). The scalars
`±1` have trace `±2`, and at them the reduced trace is not a submersion on the group. The two steps
are that the elements of trace different from `±2` are dense in the group
(`QuaternionAlgebra.exists_mem_reducedTrace_sq_ne_four`) and that the reduced trace on the group is
open at each of them (`QuaternionAlgebra.image_reducedTrace_mem_nhds`). For the conjugacy of
elements of trace different from `±2` in a simple quaternion algebra see
`QuaternionAlgebra.isConj_of_reducedTrace_eq_of_normForm_eq_of_sq_ne` in
`TauCeti.Algebra.Quaternion.Matching.Basic`.

An element `p + q` with `p` a scalar and `q` a pure quaternion of nonzero norm `1 - p²` can be moved
to `p' + λ q` for `p'` near `p`, where `λ² = (1 - p'²) / (1 - p²)` has a solution near `1` by the
inverse function theorem. An element of trace `±2` is first moved away by multiplying it by a point
of the rational curve `((1 + aτ²) + 2τ i) / (1 - aτ²)` of quaternions of norm one.

The two steps are stated for the module topology on the quaternion algebra. The combined result is
stated for coordinate neighbourhoods, so that it needs no topology there.
-/

public section

open Filter Topology
open scoped Quaternion

namespace QuaternionAlgebra

variable {K : Type*} [NormedField K] [CompleteSpace K] [(𝓝[≠] (0 : K)).NeBot] {a b : K}

section ModuleTopology

variable [TopologicalSpace ℍ[K,a,b]] [IsModuleTopology K ℍ[K,a,b]]

omit [CompleteSpace K] in
/-- Arbitrarily close to a quaternion of reduced norm `1` there is one whose reduced trace is not
`±2`. -/
theorem exists_mem_reducedTrace_sq_ne_four (h2 : (2 : K) ≠ 0) (ha : a ≠ 0)
    {x : ℍ[K,a,b]} (hx : normForm a 0 b x = 1) {V : Set ℍ[K,a,b]} (hV : V ∈ 𝓝 x) :
    ∃ y ∈ V, normForm a 0 b y = 1 ∧ reducedTrace a 0 b y ^ 2 ≠ 4 := by
  by_cases h4 : reducedTrace a 0 b x ^ 2 = 4
  swap
  · exact ⟨x, mem_of_mem_nhds hV, hx, h4⟩
  have h22 : (4 : K) ≠ 0 := by simpa [show (4 : K) = 2 * 2 by norm_num] using h2
  have hre : x.re ^ 2 = 1 := by
    rw [reducedTrace_apply] at h4
    exact mul_left_cancel₀ h22 (by linear_combination h4)
  have hre0 : x.re ≠ 0 := by rintro h; simp [h] at hre
  have := isTopologicalRing a 0 b
  -- multiply `x` by a rational parametrization of the norm-one elements of `K(i)`
  let c : K → ℍ[K,a,b] := fun τ ↦
    ⟨(1 + a * τ ^ 2) * (1 - a * τ ^ 2)⁻¹, 2 * τ * (1 - a * τ ^ 2)⁻¹, 0, 0⟩
  have hc : ContinuousAt c 0 := by
    refine continuousAt_mk _ _ _ ?_ ?_ continuousAt_const continuousAt_const <;>
    exact .mul (by fun_prop) (.inv₀ (by fun_prop) (by simp))
  have hc0 : c 0 = 1 := by ext <;> simp [c]
  have hcV : ∀ᶠ τ in 𝓝 (0 : K), x * c τ ∈ V :=
    (continuousAt_const.mul hc).preimage_mem_nhds (by simpa [hc0] using hV)
  have hd : ∀ᶠ τ in 𝓝 (0 : K), 1 - a * τ ^ 2 ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp)
  have h₁ : ∀ᶠ τ in 𝓝 (0 : K), x.re + a * τ * x.imI ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simpa)
  have h₂ : ∀ᶠ τ in 𝓝[≠] (0 : K), τ * x.re + x.imI ≠ 0 := by
    by_cases hI : x.imI = 0
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      simpa [hI, hre0] using hτ
    · exact nhdsWithin_le_nhds (ContinuousAt.eventually_ne (by fun_prop) (by simpa))
  obtain ⟨τ, h₂, hτ, hcV, hd, h₁⟩ := (h₂.and (eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (hcV.and (hd.and h₁))))).exists
  refine ⟨_, hcV, ?_, fun h ↦ ?_⟩
  · rw [normForm_mul, hx, one_mul, normForm_apply_coordinates]
    simp only [c]
    field_simp
    ring
  · have key : a * 4 * 4 * (τ * (x.re + a * τ * x.imI) * (τ * x.re + x.imI)) = 0 := by
      have hr : (x * c τ).re * (1 - a * τ ^ 2) =
          x.re * (1 + a * τ ^ 2) + 2 * a * τ * x.imI := by
        simp only [c, re_mul]
        field_simp
        ring
      have h' : 4 * (x.re * (1 + a * τ ^ 2) + 2 * a * τ * x.imI) ^ 2 =
          4 * (1 - a * τ ^ 2) ^ 2 := by
        rw [reducedTrace_apply] at h
        rw [← hr]
        linear_combination (1 - a * τ ^ 2) ^ 2 * h
      linear_combination h' - 4 * (1 - a * τ ^ 2) ^ 2 * hre
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha h22) h22)
      (mul_ne_zero (mul_ne_zero hτ h₁) h₂) key

omit [(𝓝[≠] (0 : K)).NeBot] in
/-- Near a quaternion of reduced norm `1` whose reduced trace is not `±2`, the reduced trace takes
on the quaternions of reduced norm `1` every value close to the given one. -/
theorem image_reducedTrace_mem_nhds {x : ℍ[K,a,b]} (hx : normForm a 0 b x = 1)
    (h4 : reducedTrace a 0 b x ^ 2 ≠ 4) {V : Set ℍ[K,a,b]} (hV : V ∈ 𝓝 x) :
    reducedTrace a 0 b '' {z ∈ V | normForm a 0 b z = 1} ∈ 𝓝 (reducedTrace a 0 b x) := by
  have h2 : (2 : K) ≠ 0 := fun h ↦ h4 <| by
    rw [reducedTrace_apply]
    linear_combination (2 * x.re ^ 2 - 2) * h
  have hn : 1 - x.re ^ 2 ≠ 0 := fun h ↦ h4 <| by
    rw [reducedTrace_apply]
    linear_combination -4 * h
  have hsq : map (fun l : K ↦ l ^ 2) (𝓝 1) = 𝓝 1 := by
    rcases NormedField.discreteTopology_or_nontriviallyNormedField K with h | ⟨⟨h', rfl⟩⟩
    · simp
    · simpa using (hasStrictDerivAt_pow 2 (1 : K)).map_nhds_eq (by simpa using h2)
  -- scale the pure part of `x`
  let f : K × K → ℍ[K,a,b] := fun p ↦ ⟨p.1, p.2 * x.imI, p.2 * x.imJ, p.2 * x.imK⟩
  have hf : ContinuousAt f (x.re, 1) :=
    continuousAt_mk _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hf1 : f (x.re, 1) = x := by ext <;> simp [f]
  obtain ⟨P, hP, L, hL, hPL⟩ := mem_nhds_prod_iff.1 (hf.preimage_mem_nhds (by rwa [hf1]))
  rw [show reducedTrace a 0 b x = 2 * x.re by simp [reducedTrace_apply]]
  have hp : ∀ᶠ t in 𝓝 (2 * x.re), t / 2 ∈ P :=
    ContinuousAt.preimage_mem_nhds (by fun_prop) (by simpa [h2] using hP)
  have hl : ∀ᶠ t in 𝓝 (2 * x.re), (1 - (t / 2) ^ 2) / (1 - x.re ^ 2) ∈ (fun l : K ↦ l ^ 2) '' L :=
    ContinuousAt.preimage_mem_nhds (by fun_prop) (by
      simpa [h2, hn] using hsq ▸ image_mem_map hL)
  filter_upwards [hp, hl] with t ht ⟨l, hlL, hl⟩
  refine ⟨f (t / 2, l), ⟨hPL ⟨ht, hlL⟩, ?_⟩, ?_⟩
  · rw [eq_div_iff hn] at hl
    rw [normForm_apply_coordinates] at hx ⊢
    simp only [f]
    linear_combination hl + l ^ 2 * hx
  · rw [reducedTrace_apply]
    simp only [f]
    field_simp
    ring

end ModuleTopology

/-- **The reduced trace takes an open set of values near every quaternion of reduced norm one.** Let
`x ∈ ℍ[K,a,b]` have reduced norm `1`, and let `A k` be neighbourhoods of its coordinates. There is
a nonempty open set of `t ∈ K` with `t² ≠ 4` that are the reduced traces of quaternions of reduced
norm `1` with coordinates in the `A k`. -/
theorem exists_isOpen_forall_exists_reducedTrace_eq (h2 : (2 : K) ≠ 0) (ha : a ≠ 0)
    {x : ℍ[K,a,b]} (hx : normForm a 0 b x = 1) {A : Fin 4 → Set K}
    (hA : ∀ k, A k ∈ 𝓝 (equivTuple _ _ _ x k)) :
    ∃ O : Set K, IsOpen O ∧ O.Nonempty ∧ ∀ t ∈ O, t ^ 2 ≠ 4 ∧ ∃ z : ℍ[K,a,b],
      (∀ k, equivTuple _ _ _ z k ∈ A k) ∧ reducedTrace _ 0 _ z = t ∧ normForm _ 0 _ z = 1 := by
  let : TopologicalSpace ℍ[K,a,b] := moduleTopology K _
  have : IsModuleTopology K ℍ[K,a,b] := ⟨rfl⟩
  have hV : equivTuple a 0 b ⁻¹' (Set.univ.pi A) ∈ 𝓝 x :=
    (isHomeomorph_equivTuple a 0 b).continuous.continuousAt.preimage_mem_nhds
      (set_pi_mem_nhds Set.finite_univ fun k _ ↦ hA k)
  obtain ⟨y, hy, hy1, hy4⟩ := exists_mem_reducedTrace_sq_ne_four h2 ha hx
    (interior_mem_nhds.2 hV)
  have h := inter_mem (image_reducedTrace_mem_nhds hy1 hy4 (mem_interior_iff_mem_nhds.1 hy))
    ((continuous_pow 2).continuousAt.eventually_ne hy4)
  refine ⟨_, isOpen_interior, ⟨_, mem_interior_iff_mem_nhds.2 h⟩, fun t ht ↦ ?_⟩
  obtain ⟨⟨z, ⟨hz, hz1⟩, hzt⟩, ht4⟩ := interior_subset ht
  exact ⟨ht4, z, fun k ↦ hz k (Set.mem_univ k), hzt, hz1⟩

end QuaternionAlgebra
