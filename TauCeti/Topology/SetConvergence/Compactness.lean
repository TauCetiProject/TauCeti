/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.SetConvergence.Basic
public import Mathlib.Topology.Bases
import Mathlib.Topology.Sequences

/-!
# Compactness of Painlevé–Kuratowski convergence

In a second-countable space every sequence of sets has a subsequence that converges in the
Painlevé–Kuratowski sense, possibly to the empty set. This is the selection principle behind the
compactness of epi-convergence and of graphical convergence: from any sequence of functions or
of set-valued maps one extracts a subsequence whose epigraphs or graphs converge.

The proof records, for each `n`, which sets of a countable basis `C n` meets, as a point of the
compact, first-countable space `b → Bool` of indicator functions on the basis `b`; a convergent
subsequence of these points is a subsequence along which, for every basic open set, `C n`
eventually meets it or eventually misses it. Along it a point of the outer limit has every basic
neighbourhood met frequently, hence eventually, so it is in the inner limit.

## Main results

* `TauCeti.exists_strictMono_tendstoPK`: in a second-countable space every sequence of sets has a
  Painlevé–Kuratowski convergent subsequence.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren 317, Springer, 1998,
  Theorem 4.18 (p. 120).
-/

public section

open Filter Set Topology TopologicalSpace

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- **Compactness of Painlevé–Kuratowski convergence.** In a second-countable space every sequence
of sets has a subsequence that converges in the Painlevé–Kuratowski sense; the limit may be
empty. -/
theorem exists_strictMono_tendstoPK [SecondCountableTopology X] (C : ℕ → Set X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D, TendstoPK (C ∘ φ) D := by
  classical
  obtain ⟨b, hbc, -, hb⟩ := exists_countable_basis X
  have : Countable b := hbc.to_subtype
  -- The basic open sets that `C n` meets, as a point of the compact metrizable space `b → Bool`.
  obtain ⟨a, φ, hφ, ha⟩ :=
    CompactSpace.tendsto_subseq fun n (B : b) => decide (C n ∩ B).Nonempty
  refine ⟨φ, hφ, _, tendstoPK_innerLimit_iff.2 fun x hx => mem_innerLimit_iff.2 fun U hU => ?_⟩
  obtain ⟨B, hBb, hxB, hBU⟩ := hb.mem_nhds_iff.1 hU
  -- Along `φ`, `C (φ k)` eventually meets `B` or eventually misses it.
  have hB : ∀ᶠ k in atTop, decide (C (φ k) ∩ B).Nonempty = a ⟨B, hBb⟩ := by
    have := (continuous_apply (⟨B, hBb⟩ : b)).continuousAt.tendsto.comp ha
    rwa [nhds_discrete, tendsto_pure] at this
  have hfreq := mem_outerLimit_iff.1 hx B ((hb.isOpen hBb).mem_nhds hxB)
  obtain ⟨k, hk, hka⟩ := (hfreq.and_eventually hB).exists
  filter_upwards [hB] with n hn
  have : decide (C (φ n) ∩ B).Nonempty = true := hn.trans (hka.symm.trans (decide_eq_true hk))
  exact (of_decide_eq_true this).mono (inter_subset_inter_right _ hBU)

end TauCeti
