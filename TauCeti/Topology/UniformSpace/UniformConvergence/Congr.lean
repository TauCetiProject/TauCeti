/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Replacing a family of maps by one that eventually agrees with it

A family of maps `v i : T → X` into a space without a uniform structure, such as a manifold, is
often known to converge in two ways at once: pointwise in `X`, and uniformly after composition with
a map `f : X → Y` into a uniform space, such as an embedding into a normed space. Both kinds of
convergence pass to every family `w` with `w i = v i` for eventually all `i`
(`TendstoUniformly.comp_and_tendsto_congr`).
-/

public section

open Filter

/-- If the maps `f ∘ v i` converge uniformly to `g` and every `v i t` converges along a filter
`L t`, for instance to a point `γ t`, then the same holds for every family `w` which eventually
agrees with `v`. -/
theorem TendstoUniformly.comp_and_tendsto_congr {ι T X Y : Type*} [UniformSpace Y] {f : X → Y}
    {l : Filter ι} {v w : ι → T → X} {g : T → Y} {L : T → Filter X}
    (hu : TendstoUniformly (fun i t ↦ f (v i t)) g l) (hp : ∀ t, Tendsto (fun i ↦ v i t) l (L t))
    (h : ∀ᶠ i in l, ∀ t, w i t = v i t) :
    TendstoUniformly (fun i t ↦ f (w i t)) g l ∧ ∀ t, Tendsto (fun i ↦ w i t) l (L t) :=
  ⟨(tendstoUniformly_congr (h.mono fun _ hi ↦ funext fun t ↦ congrArg f (hi t))).2 hu,
    fun t ↦ (hp t).congr' (h.mono fun _ hi ↦ (hi t).symm)⟩
