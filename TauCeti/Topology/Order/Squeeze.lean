/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Convergence from eventual bounds with a separate parameter

`Filter.Tendsto.squeeze_of_eventually_eventually_le` handles two-stage squeeze arguments:
the threshold for the function may depend on a separate parameter controlling the bounds.
The parameter filter must be nontrivial, and the target filters must admit convergence of
closed intervals (`TendstoIxxClass Icc`). In particular, this applies to a common neighborhood
filter in a preordered space with the order topology.

`Filter.exists_gt_frequently_le_of_not_tendsto` is the contrapositive of the one-sided squeeze in
a linear order: a function eventually bounded below by `a` that does not tend to `a` is
frequently at least some `c > a`.

`Filter.tendsto_nhds_one_of_forall_lt_eventually_le_pow` recognizes convergence to `1` of a function
with values in `[0, 1]` from eventual lower bounds `σ ≤ g ^ n` for every `σ < 1`, as for the
squared modulus of a function of modulus at most one.
-/

public section

open Filter Set
open scoped Topology

/-- Squeeze a function between eventual bounds depending on a separate parameter.
The bounds need only hold for eventually every parameter in a nontrivial filter. -/
theorem Filter.Tendsto.squeeze_of_eventually_eventually_le {α β γ : Type*} [Preorder γ]
    {f : Filter α} {g : Filter β} [g.NeBot] {l₁ l₂ : Filter γ}
    [TendstoIxxClass Icc l₁ l₂] {u : α → γ} {l h : β → γ}
    (hl : Tendsto l g l₁) (hh : Tendsto h g l₁)
    (H : ∀ᶠ ε in g, ∀ᶠ x in f, l ε ≤ u x ∧ u x ≤ h ε) : Tendsto u f l₂ := by
  intro s hs
  obtain ⟨ε, hsub, hbound⟩ := ((tendsto_smallSets_iff.1 (hl.Icc hh) s hs).and H).exists
  exact hbound.mono fun x hx ↦ hsub hx

/-- A function eventually bounded below by `a` that does not tend to `a` is frequently at least
some `c > a`. For instance, a nonnegative real sequence that does not tend to `0` is at least some
`c > 0` infinitely often. -/
theorem Filter.exists_gt_frequently_le_of_not_tendsto {ι α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {l : Filter ι} {g : ι → α} {a : α}
    (hg : ∀ᶠ i in l, a ≤ g i) (h : ¬Tendsto g l (𝓝 a)) : ∃ c > a, ∃ᶠ i in l, c ≤ g i := by
  by_contra H
  push Not at H
  exact h (tendsto_order.2 ⟨fun b hb ↦ hg.mono fun i hi ↦ hb.trans_le hi, H⟩)

/-- A function eventually with values in `[0, 1]` whose `n`-th power, for `n ≠ 0`, is eventually at
least `σ` for every `σ < 1`, tends to `1`. For instance, a function of modulus at most one whose
squared modulus eventually exceeds every `σ < 1` has modulus tending to one. -/
theorem Filter.tendsto_nhds_one_of_forall_lt_eventually_le_pow {ι M₀ : Type*} [MonoidWithZero M₀]
    [LinearOrder M₀] [PosMulMono M₀] [DenselyOrdered M₀] [TopologicalSpace M₀] [OrderTopology M₀]
    {l : Filter ι} {g : ι → M₀} {n : ℕ} (hn : n ≠ 0) (h₀ : ∀ᶠ i in l, 0 ≤ g i)
    (h₁ : ∀ᶠ i in l, g i ≤ 1) (h : ∀ σ < 1, ∀ᶠ i in l, σ ≤ g i ^ n) : Tendsto g l (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ h₁.mono fun i hi ↦ hi.trans_lt ha⟩
  obtain ⟨σ, haσ, hσ⟩ := exists_between ha
  filter_upwards [h₀, h₁, h σ hσ] with i hi₀ hi₁ hi
  exact haσ.trans_le (hi.trans (pow_le_of_le_one hi₀ hi₁ hn))
