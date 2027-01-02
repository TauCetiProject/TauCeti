/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.GDelta.Basic
import TauCeti.Topology.Baire.Lindelof
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.SecondCountable
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Parameters with an exceptional map form a meagre set

Let `Λ` be a space of parameters, and let every parameter `h` have a set of exceptional maps
`S → M`, for instance the irregular solutions of an equation with the data `h`. Suppose that near an
exceptional pair `(h₀, u)` only a nowhere dense set of parameters has an exceptional map uniformly
close to `u`. This file shows that the parameters with an exceptional map form a meagre set, if the
differences of exceptional maps vanish at infinity
(`TauCeti.isMeagre_setOf_exists_of_forall_exists_isNowhereDense`). No compactness of the set of
exceptional maps is needed.

**Proof.** The space `C₀(S, W)` of functions vanishing at infinity is second countable, so the set
of pairs of a parameter and an exceptional map is a Lindelöf space, and countably many of the given
neighbourhoods cover it.
-/

public section

open Filter Function Metric Set
open scoped Topology ZeroAtInfty

namespace TauCeti

/-- **The covering argument for generic parameters.** Let `P h a` be a relation between the points
`h` of a second-countable space `Λ` and indices `a` of maps `r a : S → M`, from a locally compact,
second-countable Hausdorff space to a compact space embedded by `i` in a second-countable normed
space, such that the differences `i ∘ r b - i ∘ r a` for related indices vanish at infinity. If for
related `h₀` and `a` the points `h` near `h₀` which are related to an index of a map uniformly close
to `r a` are contained in a nowhere dense set, then the points related to some index form a meagre
set. -/
theorem isMeagre_setOf_exists_of_forall_exists_isNowhereDense {Λ S M W α : Type*}
    [TopologicalSpace Λ] [SecondCountableTopology Λ] [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup W] [SecondCountableTopology W] {i : M → W} (hi : Continuous i)
    (hinj : Injective i) {r : α → S → M} {P : Λ → α → Prop}
    (hP₀ : ∀ ⦃h a h' b⦄, P h a → P h' b → ∃ f : C₀(S, W), ∀ z, f z = i (r b z) - i (r a z))
    (hP : ∀ ⦃h₀ a⦄, P h₀ a → ∃ D : Set (M × M), IsOpen D ∧ (∀ y, (y, y) ∈ D) ∧
      ∃ N : Set Λ, IsNowhereDense N ∧ ∀ᶠ h in 𝓝 h₀, h ∉ N → ∀ b, P h b →
        ¬∀ z, (r a z, r b z) ∈ D) :
    IsMeagre {h | ∃ a, P h a} := by
  obtain he | ⟨h₁, c, hc⟩ := {h | ∃ a, P h a}.eq_empty_or_nonempty
  · exact he ▸ .empty
  let A : Set (Λ × C₀(S, W)) := {q | ∃ a, P q.1 a ∧ ∀ z, q.2 z = i (r a z) - i (r c z)}
  have hA : IsMeagre (Prod.fst '' (A ∩ A)) := by
    refine IsLindelof.isMeagre_image_inter_of_forall_exists_mem_nhds
      (HereditarilyLindelofSpace.isLindelof A) ?_
    rintro ⟨h₀, f₀⟩ ⟨a, ha, hf₀⟩
    obtain ⟨D, hDo, hDd, N, hN, hreg⟩ := hP ha
    obtain ⟨m, hm, hmD⟩ := exists_pos_forall_dist_lt_prodMk_mem hi hinj hDo hDd
    refine ⟨_, prod_mem_nhds hreg (ball_mem_nhds f₀ hm), hN.isMeagre.mono ?_⟩
    rintro _ ⟨⟨h, f⟩, ⟨⟨hh, hf⟩, b, hb, hfb⟩, rfl⟩
    by_contra hhN
    refine hh hhN b hb fun z ↦ hmD _ _ ?_
    have h := (BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := f₀.toBCF)
      z).trans_lt hf
    rw [ZeroAtInftyContinuousMap.toBCF_apply, ZeroAtInftyContinuousMap.toBCF_apply, hfb, hf₀,
      dist_sub_right, dist_comm] at h
    exact h
  refine hA.mono ?_
  rintro h ⟨b, hb⟩
  obtain ⟨f, hf⟩ := hP₀ hc hb
  exact ⟨(h, f), ⟨⟨b, hb, hf⟩, b, hb, hf⟩, rfl⟩

end TauCeti
