/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Finite sums over sets glued at finitely many limits

Let `S t` be sets depending on a parameter `t`, read through maps `j t` into a Hausdorff space,
and suppose that as `t` tends along a filter, near each of finitely many distinct limit points
`x b` the set `S t` has exactly one point, and every point of `S t` eventually lies near one of
the `x b`. Then `S t` is eventually in bijection with the finite set of indices `b`, since
disjoint neighbourhoods separate the limits (`Set.Finite.t2_separation`). So a sum over `S t` of
values that are eventually `G b` at the point near `x b` is eventually the sum of `G` over the
indices, and a property that eventually holds at these points holds on all of `S t`. This is how a
gluing theorem, which describes a moduli space near each of its finitely many ends, turns into a
count of the points of the moduli space for large parameters.

## Main results

* `TauCeti.eventually_forall_mem_and_finsum_mem_eq_of_glue`: for all large `t`, a property of
  the glued points holds on all of `S t`, and the sum over `S t` is the sum over the finite set of
  limits.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- **Sums over sets glued at finitely many limits.** Let the points `v` of sets `S t` be read
through maps `j t` to a Hausdorff space, and let `R` be a finite set of indices `b` with distinct
points `x b`. Suppose that `j t (u t) → x b` for some `u`, and near `x b` the only point of `S t`
is `u t`, which has the property `P t`, and where `F t` has the value `G b`; and that for all large
`t` every point of `S t` is near some `x b`. Then for all large `t` every point of `S t` has the
property `P t`, and the sum of `F t` over `S t` is the sum of `G` over `R`. -/
theorem eventually_forall_mem_and_finsum_mem_eq_of_glue {α β γ Z A : Type*}
    [TopologicalSpace Z] [T2Space Z] [AddCommMonoid A] {l : Filter α} {R : Set β}
    (hR : R.Finite) {x : β → Z} (hx : InjOn x R) {S : α → Set γ} {j : α → γ → Z}
    {P : α → γ → Prop} {F : α → γ → A} {G : β → A}
    (hglue : ∀ b ∈ R, ∃ u : α → γ, Tendsto (fun t ↦ j t (u t)) l (𝓝 (x b)) ∧
      (∃ N ∈ 𝓝 (x b), ∀ᶠ t in l, {v | v ∈ S t ∧ j t v ∈ N} = {u t}) ∧
      ∀ᶠ t in l, P t (u t) ∧ F t (u t) = G b)
    (hcover : ∀ W : β → Set Z, (∀ b ∈ R, W b ∈ 𝓝 (x b)) →
      ∀ᶠ t in l, ∀ v ∈ S t, ∃ b ∈ R, j t v ∈ W b) :
    ∀ᶠ t in l, (∀ v ∈ S t, P t v) ∧ ∑ᶠ v ∈ S t, F t v = ∑ᶠ b ∈ R, G b := by
  rcases isEmpty_or_nonempty γ with hγ | hγ
  · -- Without points to glue there are no limits, and both sums are empty.
    refine .of_forall fun t ↦ ?_
    have hR₀ : R = ∅ := eq_empty_of_forall_notMem fun b hb ↦ hγ.elim ((hglue b hb).choose t)
    simp [hR₀, eq_empty_of_isEmpty (S t)]
  choose! u hu hN hF using hglue
  choose! N hN hsing using hN
  -- Separate the limit points by disjoint open sets.
  obtain ⟨O, hO, hOdisj⟩ := (hR.image x).t2_separation
  have hOx (b : β) : O (x b) ∈ 𝓝 (x b) := (hO _).2.mem_nhds (hO _).1
  filter_upwards [hR.eventually_all.2 hsing, hR.eventually_all.2 hF,
    hR.eventually_all.2 fun b hb ↦ (hu b hb).eventually_mem (hOx b), hcover N hN]
    with t hs hFt hOt hc
  have hmem (b : β) (hb : b ∈ R) : u b t ∈ S t := (eq_singleton_iff_unique_mem.1 (hs b hb)).1.1
  have hsurj (v : γ) (hv : v ∈ S t) : ∃ b ∈ R, u b t = v := by
    obtain ⟨b, hb, hbN⟩ := hc v hv
    exact ⟨b, hb, ((eq_singleton_iff_unique_mem.1 (hs b hb)).2 v ⟨hv, hbN⟩).symm⟩
  refine ⟨fun v hv ↦ ?_, (finsum_mem_eq_of_bijOn (fun b ↦ u b t)
    ⟨hmem, fun b hb b' hb' h ↦ ?_, hsurj⟩ fun b hb ↦ (hFt b hb).2.symm).symm⟩
  · obtain ⟨b, hb, rfl⟩ := hsurj v hv
    exact (hFt b hb).1
  · by_contra hne
    refine Set.disjoint_left.1 (hOdisj (mem_image_of_mem x hb) (mem_image_of_mem x hb')
      (hx.ne hb hb' hne)) (hOt b hb) ?_
    rw [show u b t = u b' t from h]
    exact hOt b' hb'

end TauCeti
