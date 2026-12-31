/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Topology.Sequences.Basic

/-!
# Helly's selection theorem for monotone functions

Let `s` be a subset of a linear order `α`. A sequence of real functions `g n`, each monotone on
`s`, with a common bound `|g n x| ≤ C` on `s`, has a subsequence that converges at every point of
`s` (`TauCeti.exists_strictMono_forall_tendsto_of_monotoneOn`).

For `s ⊆ ℝ` the proof is the classical one (Leoni, Lemma 2.45 in the proof of Theorem 2.44).
There is a countable set `D ⊆ s` such that every point of `s` is a limit of points of `D` below it
and of points of `D` above it (Mathlib's `exists_countable_subset_mem_closure_inter_Ici` and its
dual); these include the points isolated on one side. A diagonal subsequence converges on `D`
(`Set.Countable.exists_strictMono_forall_tendsto`). Its `limsup` `H` is monotone on `s`, so it is
continuous within `s` off a countable set; at a point of continuity the subsequence is squeezed
between its values at nearby points of `D` below and above, and converges to `H`. A second
diagonal subsequence converges on the countable set of discontinuities.

A general linear order reduces to this case through the map `ψ x = ∑ 2⁻ⁿ g n x`, which is monotone
on `s` and identifies only points at which every `g n` takes the same value.

## Main results

* `TauCeti.exists_strictMono_forall_tendsto_of_monotoneOn`: Helly's selection theorem for
  uniformly bounded monotone functions.

## References

* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., Graduate Studies in Mathematics 181,
  American Mathematical Society, 2017, Theorem 2.44, p. 49.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- At a point `x` of `s` at which `H y = limsup_n g n y` is continuous within `s`, the monotone
functions `g n` converge to `H x`, provided they converge at the points of a set `D ⊆ s` that
approximates `x` from below and from above. -/
private theorem tendsto_limsup_of_continuousWithinAt {s D : Set ℝ} {g : ℕ → ℝ → ℝ}
    (hmono : ∀ n, MonotoneOn (g n) s) (hDs : D ⊆ s)
    (hD : ∀ d ∈ D, ∃ l, Tendsto (fun n ↦ g n d) atTop (𝓝 l)) {x : ℝ} (hx : x ∈ s)
    (hxl : x ∈ closure (D ∩ Iic x)) (hxu : x ∈ closure (D ∩ Ici x))
    (hc : ContinuousWithinAt (fun y ↦ limsup (fun n ↦ g n y) atTop) s x) :
    Tendsto (fun n ↦ g n x) atTop (𝓝 (limsup (fun n ↦ g n x) atTop)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- A point `d ≤ x` of `D` with `a < H d` bounds `g n x` from below.
    obtain ⟨u, hu, hxu', hut⟩ := mem_nhdsWithin.1 (hc (Ioi_mem_nhds ha))
    obtain ⟨d, hdu, hdD, hdx⟩ := mem_closure_iff.1 hxl u hu hxu'
    obtain ⟨l, hl⟩ := hD d hdD
    have hal : a < l := hl.limsup_eq ▸ hut ⟨hdu, hDs hdD⟩
    filter_upwards [hl.eventually (Ioi_mem_nhds hal)] with n hn
    exact hn.trans_le (hmono n (hDs hdD) hx hdx)
  · -- A point `d ≥ x` of `D` with `H d < b` bounds `g n x` from above.
    obtain ⟨u, hu, hxu', hut⟩ := mem_nhdsWithin.1 (hc (Iio_mem_nhds hb))
    obtain ⟨d, hdu, hdD, hdx⟩ := mem_closure_iff.1 hxu u hu hxu'
    obtain ⟨l, hl⟩ := hD d hdD
    have hlb : l < b := hl.limsup_eq ▸ hut ⟨hdu, hDs hdD⟩
    filter_upwards [hl.eventually (Iio_mem_nhds hlb)] with n hn
    exact (hmono n hx (hDs hdD) hdx).trans_lt hn

/-- Helly's selection theorem for monotone functions on a subset of `ℝ`; the general case
`TauCeti.exists_strictMono_forall_tendsto_of_monotoneOn` reduces to it. -/
private theorem exists_strictMono_forall_tendsto_of_monotoneOn_real {s : Set ℝ} {g : ℕ → ℝ → ℝ}
    {C : ℝ} (hmono : ∀ n, MonotoneOn (g n) s) (hC : ∀ n, ∀ x ∈ s, |g n x| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℝ → ℝ,
      ∀ x ∈ s, Tendsto (fun n ↦ g (φ n) x) atTop (𝓝 (h x)) := by
  obtain ⟨d₁, hd₁s, hd₁c, hd₁⟩ := exists_countable_subset_mem_closure_inter_Ici s
  obtain ⟨d₂, hd₂s, hd₂c, hd₂⟩ := exists_countable_subset_mem_closure_inter_Iic s
  have hK (n : ℕ) (x : ℝ) (hx : x ∈ s) : g n x ∈ Icc (-C) C := abs_le.1 (hC n x hx)
  have hDs : d₁ ∪ d₂ ⊆ s := union_subset hd₁s hd₂s
  -- A first diagonal subsequence converges on the countable set `d₁ ∪ d₂`.
  obtain ⟨φ₁, hφ₁, hD⟩ := (hd₁c.union hd₂c).exists_strictMono_forall_tendsto
    (fun _ _ ↦ isCompact_Icc) fun n x hx ↦ hK n x (hDs hx)
  set H : ℝ → ℝ := fun y ↦ limsup (fun n ↦ g (φ₁ n) y) atTop
  have hH : MonotoneOn H s := fun x hx y hy hxy ↦ limsup_le_limsup
    (Eventually.of_forall fun n ↦ hmono _ hx hy hxy)
    (isBoundedUnder_of ⟨-C, fun n ↦ (hK _ x hx).1⟩).isCoboundedUnder_le
    (isBoundedUnder_of ⟨C, fun n ↦ (hK _ y hy).2⟩)
  -- It converges to `H` wherever `H` is continuous within `s`.
  have hgood (x : ℝ) (hx : x ∈ s) (hc : ContinuousWithinAt H s x) :
      Tendsto (fun n ↦ g (φ₁ n) x) atTop (𝓝 (H x)) :=
    tendsto_limsup_of_continuousWithinAt (fun n ↦ hmono (φ₁ n)) hDs
      (fun d hd ↦ (hD d hd).imp fun _ h ↦ h.2) hx
      (closure_mono (inter_subset_inter_left _ subset_union_right) (hd₂ x hx))
      (closure_mono (inter_subset_inter_left _ subset_union_left) (hd₁ x hx)) hc
  -- A second diagonal subsequence converges on the countable set of discontinuities of `H`.
  obtain ⟨φ₂, hφ₂, hB⟩ := hH.countable_not_continuousWithinAt.exists_strictMono_forall_tendsto
    (fun _ _ ↦ isCompact_Icc) (g := fun n ↦ g (φ₁ n)) fun n x hx ↦ hK _ x hx.1
  choose! l _ hl using hB
  classical
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun x ↦ if ContinuousWithinAt H s x then H x else l x,
    fun x hx ↦ ?_⟩
  dsimp only
  split_ifs with hc
  · exact (hgood x hx hc).comp hφ₂.tendsto_atTop
  · exact hl x ⟨hx, hc⟩

/-- **Helly's selection theorem for monotone functions.** On a subset `s` of a linear order, a
sequence of real functions, each monotone on `s`, with a common bound `|g n x| ≤ C` on `s`, has a
subsequence that converges at every point of `s`. -/
theorem exists_strictMono_forall_tendsto_of_monotoneOn {α : Type*} [LinearOrder α] {s : Set α}
    {g : ℕ → α → ℝ} {C : ℝ} (hmono : ∀ n, MonotoneOn (g n) s) (hC : ∀ n, ∀ x ∈ s, |g n x| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : α → ℝ,
      ∀ x ∈ s, Tendsto (fun n ↦ g (φ n) x) atTop (𝓝 (h x)) := by
  -- The map `ψ x = ∑ 2⁻ⁿ g n x` is monotone on `s`, and identifies only points of `s` at which
  -- every `g n` takes the same value; this transports the problem to `ψ '' s ⊆ ℝ`.
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · exact ⟨id, strictMono_id, 0, fun x hx ↦ hx.elim⟩
  have : Nonempty α := ⟨x₀⟩
  have hsum (x : α) (hx : x ∈ s) : Summable fun n ↦ (2 : ℝ)⁻¹ ^ n * g n x :=
    Summable.of_norm_bounded (summable_geometric_two.mul_right C) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹ ^ n), one_div]
      exact mul_le_mul_of_nonneg_left (hC n x hx) (by positivity)
  set ψ : α → ℝ := fun x ↦ ∑' n, (2 : ℝ)⁻¹ ^ n * g n x
  have heq {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) (h : ψ y ≤ ψ x) (n : ℕ) :
      g n y = g n x := by
    have hd : HasSum (fun m ↦ (2 : ℝ)⁻¹ ^ m * (g m y - g m x)) (ψ y - ψ x) := by
      simpa only [mul_sub] using (hsum y hy).hasSum.sub (hsum x hx).hasSum
    have hle := (le_hasSum hd n fun m _ ↦ mul_nonneg (by positivity)
      (sub_nonneg.2 (hmono m hx hy hxy))).trans (sub_nonpos.2 h)
    exact le_antisymm (sub_nonpos.1 (nonpos_of_mul_nonpos_right hle (by positivity)))
      (hmono n hx hy hxy)
  have hψ (x : α) (hx : x ∈ s) (n : ℕ) : g n (Function.invFunOn ψ s (ψ x)) = g n x := by
    obtain ⟨hy, hyx⟩ := Function.invFunOn_pos (f := ψ) ⟨x, hx, rfl⟩
    rcases le_total x (Function.invFunOn ψ s (ψ x)) with h | h
    · exact heq hx hy h hyx.le n
    · exact (heq hy hx h hyx.ge n).symm
  have hmono' (n : ℕ) : MonotoneOn (fun u ↦ g n (Function.invFunOn ψ s u)) (ψ '' s) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    dsimp only
    rw [hψ x hx n, hψ y hy n]
    rcases le_total x y with h | h
    · exact hmono n hx hy h
    · exact (heq hy hx h hxy n).le
  obtain ⟨φ, hφ, h, hh⟩ := exists_strictMono_forall_tendsto_of_monotoneOn_real hmono'
    (C := C) (by rintro n _ ⟨x, hx, rfl⟩; simpa only [hψ x hx] using hC n x hx)
  exact ⟨φ, hφ, h ∘ ψ, fun x hx ↦ by
    simpa only [hψ x hx, Function.comp_apply] using hh (ψ x) ⟨x, hx, rfl⟩⟩

end TauCeti
