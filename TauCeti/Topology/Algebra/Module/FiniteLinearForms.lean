/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Finite families of real linear forms

A finite family of linear forms on a real vector space `U` is a linear map `α : U →ₗ[ℝ] ι → ℝ` with
`ι` finite.

## Main results

* `LinearMap.exists_apply_eq_zero_and_apply_neg`: if along a filter some of the forms converge and
  others tend to `-∞`, then the former vanish and the latter are negative at some element of `U`.
-/

public section

open Filter Topology

namespace LinearMap

/-- If, along a family of elements of a real vector space `U`, the linear forms `α i` with `i ∈ s`
converge and those with `i ∈ t` tend to `-∞`, then the former vanish and the latter are negative at
some element of `U`. -/
theorem exists_apply_eq_zero_and_apply_neg {U ι σ : Type*} [Finite ι] [AddCommGroup U]
    [Module ℝ U] (α : U →ₗ[ℝ] ι → ℝ) {l : Filter σ} [l.NeBot] {a : σ → U} {s t : Set ι}
    (hs : ∀ i ∈ s, ∃ c, Tendsto (fun n ↦ α (a n) i) l (𝓝 c))
    (ht : ∀ i ∈ t, Tendsto (fun n ↦ α (a n) i) l atBot) :
    ∃ u, (∀ i ∈ s, α u i = 0) ∧ ∀ i ∈ t, α u i < 0 := by
  -- `β` collects the forms of index in `s`, and `g (β u)` has the same values under `β` as `u`.
  let β : U →ₗ[ℝ] s → ℝ := LinearMap.pi fun i ↦ LinearMap.proj i.val ∘ₗ α
  obtain ⟨g, hg⟩ : ∃ g : (s → ℝ) →ₗ[ℝ] U, ∀ u, β (g (β u)) = β u := by
    obtain ⟨r, hr⟩ := β.rangeRestrict.exists_rightInverse_of_surjective β.range_rangeRestrict
    obtain ⟨g, hg⟩ := r.exists_extend
    refine ⟨g, fun u ↦ ?_⟩
    have h : g (β u) = r (β.rangeRestrict u) := LinearMap.congr_fun hg (β.rangeRestrict u)
    rw [h]
    exact congrArg Subtype.val (LinearMap.congr_fun hr (β.rangeRestrict u))
  choose! c hc using hs
  have hlim : Tendsto (fun n ↦ β (a n)) l (𝓝 fun i ↦ c i) :=
    tendsto_pi_nhds.2 fun i ↦ hc i i.property
  -- Eventually, the element `a n - g (β (a n))` is as required.
  have hneg : ∀ᶠ n in l, ∀ i ∈ t, α (a n - g (β (a n))) i < 0 := by
    refine (eventually_all_finite t.toFinite).2 fun i hi ↦ ?_
    let ℓ : (s → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i ∘ₗ α ∘ₗ g
    have h : Tendsto (fun n ↦ ℓ (β (a n))) l (𝓝 _) :=
      (ℓ.continuous_of_finiteDimensional.tendsto _).comp hlim
    filter_upwards [((ht i hi).atBot_add h.neg).eventually_lt_atBot 0] with n hn
    rw [map_sub, Pi.sub_apply, sub_eq_add_neg]
    exact hn
  obtain ⟨n, hn⟩ := hneg.exists
  refine ⟨_, fun i hi ↦ ?_, hn⟩
  rw [map_sub, Pi.sub_apply, sub_eq_zero]
  exact (congr_fun (hg (a n)) ⟨i, hi⟩).symm

end LinearMap
