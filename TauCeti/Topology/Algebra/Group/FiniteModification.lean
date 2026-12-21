/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
import TauCeti.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite modifications of limits of finite products and sums

In a commutative group with separately continuous multiplication, modifying a family on a finite
set `s` preserves convergence of products `∏ i ∈ t x, a i` along any filter `l` of finsets `t x`
that eventually contains every modified index of `s` and meets no other modified index, multiplying
the limit by `∏ i ∈ s, (b i / a i)` (`Finset.tendsto_prod_congr_finset_iff`). Additively, in an
additive commutative group with separately continuous addition,
`Finset.tendsto_sum_congr_finset_iff` transports convergence of sums `∑ i ∈ t x, a i` with the
additive correction `∑ i ∈ s, (b i - a i)`.
-/

public section

open Filter
open scoped Topology

namespace Finset

/-- Modifying a family on a finite set `s` preserves convergence of finite products along any
filter of finsets `t` that eventually agrees with `s` on the modified indices, multiplying the
limit by the finite product of pointwise ratios over `s`. Only separate continuity of
multiplication is assumed. -/
@[to_additive /-- Modifying a family on a finite set `s` preserves convergence of finite sums along
any filter of finsets `t` that eventually agrees with `s` on the modified indices, adding to the
limit the finite sum of pointwise differences over `s`. Only separate continuity of addition is
assumed. -/]
theorem tendsto_prod_congr_finset_iff {ι α G : Type*} [CommGroup G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {l : Filter α} {t : α → Finset ι} {a b : ι → G} {L : G}
    (s : Finset ι)
    (hs : ∀ᶠ x in l, ∀ i ∈ s, i ∉ t x → a i = b i)
    (ht : ∀ᶠ x in l, ∀ i ∈ t x, i ∉ s → a i = b i) :
    Tendsto (fun x ↦ ∏ i ∈ t x, b i) l (𝓝 (L * ∏ i ∈ s, (b i / a i))) ↔
      Tendsto (fun x ↦ ∏ i ∈ t x, a i) l (𝓝 L) := by
  have heq : (fun x ↦ ∏ i ∈ t x, b i) =ᶠ[l]
      (fun x ↦ (∏ i ∈ t x, a i) * ∏ i ∈ s, (b i / a i)) := by
    filter_upwards [hs, ht] with x hxs hxt
    rw [← prod_div_prod_eq_prod_div_of_eq_on_sdiff s hxs hxt, mul_div_cancel]
  exact (tendsto_congr' heq).trans (tendsto_mul_const_iff _)

end Finset
