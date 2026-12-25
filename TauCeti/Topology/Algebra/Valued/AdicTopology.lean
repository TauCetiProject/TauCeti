/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.Topology.Algebra.Valued.Integer

/-!
# The norm topology of a valuation ring is adic

Let `K` be a nonarchimedean normed field with valuation ring `𝒪[K]`. The norm of `𝒪[K]` is bounded
by `1`, its nonzero ideals are open, and for every nonzero `π ∈ 𝒪[K]` with `‖π‖ < 1` the norm
topology of `𝒪[K]` is the `π`-adic topology. The valuation need not be discrete; when it is, a
uniformizer `π` gives the topology defined by the maximal ideal.

## Main results

* `Valued.integer.isOpen_ideal`: nonzero ideals of `𝒪[K]` are open.
* `Valued.integer.isAdic_span_singleton`: the topology of `𝒪[K]` is `π`-adic.
-/

public section

open Topology
open scoped NormedField

namespace Valued.integer

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The norm of the valuation ring of a nonarchimedean field is bounded. -/
instance instBoundedSpace : BoundedSpace 𝒪[K] :=
  ⟨isBounded_iff_forall_norm_le.2 ⟨1, fun x _ ↦ mem_iff_norm_le_one.1 x.property⟩⟩

/-- Every nonzero ideal of the valuation ring of a nonarchimedean field is open. -/
theorem isOpen_ideal {I : Ideal 𝒪[K]} (hI : I ≠ ⊥) : IsOpen (I : Set 𝒪[K]) := by
  obtain ⟨c, hc, hc₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine I.toAddSubgroup.isOpen_of_mem_nhds (g := 0) <|
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 (norm_pos_iff.2 hc₀)) fun x hx ↦ ?_
  exact I.mem_of_dvd (dvd_iff_norm_le.2 (mem_ball_zero_iff.1 hx).le) hc

/-- **The norm topology of the valuation ring of a nonarchimedean field is `π`-adic** for every
nonzero `π` of norm less than one. -/
theorem isAdic_span_singleton {π : 𝒪[K]} (hπ : π ≠ 0) (hlt : ‖π‖ < 1) :
    IsAdic (Ideal.span {π}) := by
  refine isAdic_iff.2 ⟨fun n ↦ isOpen_ideal ?_, fun s hs ↦ ?_⟩
  · simpa [Ideal.span_singleton_pow] using fun h ↦ absurd h hπ
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hlt
  refine ⟨n, fun x hx ↦ hs (mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ hn))⟩
  rw [Ideal.span_singleton_pow, SetLike.mem_coe, Ideal.mem_span_singleton, dvd_iff_norm_le] at hx
  simpa using hx

end Valued.integer
