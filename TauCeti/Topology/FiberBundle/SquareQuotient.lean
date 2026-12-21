/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Bundle
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FinCases
import TauCeti.Topology.UnitInterval.Basic

/-!
# Sections descending along a quotient of the square

Let `u : I² → X` be a quotient map that identifies only points of the square whose coordinates
differ by integers, such as the torus glued from the square along opposite edges. A section `ψ` of
a bundle `E` over `X` along `u`, continuous on the square as a map to the total space and taking the
same values on opposite edges, is constant on the fibres of `u`, so it descends to a continuous
section of `E` over `X` (`TauCeti.exists_continuous_section_comp_eq_of_square_edges`). The total
space carries an arbitrary topology: no fibre bundle structure is assumed.

## Main results

* `TauCeti.exists_continuous_section_comp_eq_of_square_edges`: a section along the square that
  agrees on opposite edges descends to a continuous section over the torus glued from the square.
-/

public section

open Bundle
open scoped unitInterval

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)]

/-- **Sections along the square that agree on opposite edges descend to the torus.** Let `u` be a
quotient map from the square onto `X` that identifies only points whose coordinates differ by
integers, such as the torus glued from the square along opposite edges. A section `ψ` of `E`
along `u`, continuous on the square and taking the same values on opposite edges, is `s ∘ u` for a
continuous section `s` of `E` over `X`. -/
theorem exists_continuous_section_comp_eq_of_square_edges {u : C(Fin 2 → I, X)}
    (hu : Topology.IsQuotientMap u)
    (hfib : ∀ y y', u y = u y' → ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n) {ψ : ∀ y, E (u y)}
    (hψ : Continuous fun y ↦ TotalSpace.mk' F (u y) (ψ y))
    (hR : ∀ t,
      TotalSpace.mk' F (u ![1, t]) (ψ ![1, t]) = TotalSpace.mk' F (u ![0, t]) (ψ ![0, t]))
    (hT : ∀ s,
      TotalSpace.mk' F (u ![s, 1]) (ψ ![s, 1]) = TotalSpace.mk' F (u ![s, 0]) (ψ ![s, 0])) :
    ∃ s : Π x, E x, (Continuous fun x ↦ TotalSpace.mk' F x (s x)) ∧ ∀ y, s (u y) = ψ y := by
  -- The section, as a map of the square to the total space.
  set g : (Fin 2 → I) → TotalSpace F E := fun y ↦ TotalSpace.mk' F (u y) (ψ y)
  -- It is constant on the fibres of `u`, which glue only opposite edges.
  have hgR (s s' t : I) (hs : ∃ n : ℤ, (s' : ℝ) - s = n) : g ![s, t] = g ![s', t] := by
    obtain ⟨n, hn⟩ := hs
    rcases unitInterval.eq_or_of_sub_eq_intCast hn with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hR t).symm
    · exact hR t
  have hgT (s t t' : I) (ht : ∃ n : ℤ, (t' : ℝ) - t = n) : g ![s, t] = g ![s, t'] := by
    obtain ⟨n, hn⟩ := ht
    rcases unitInterval.eq_or_of_sub_eq_intCast hn with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hT s).symm
    · exact hT s
  have hgu (y y' : Fin 2 → I) (h : u y = u y') : g y = g y' := by
    have hy := hfib y y' h
    have hη (z : Fin 2 → I) : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    rw [hη y, hη y', hgR _ _ _ (hy 0), hgT _ _ _ (hy 1)]
  -- So it descends to a continuous section over `X`, read at a chosen preimage of each point.
  have hsurj := hu.surjective
  set s : Π x, E x := fun x ↦
    cast (congrArg E (Function.surjInv_eq hsurj x)) (ψ (Function.surjInv hsurj x))
  have hsg (x : X) : TotalSpace.mk' F x (s x) = g (Function.surjInv hsurj x) :=
    TotalSpace.mk_cast (Function.surjInv_eq hsurj x) _
  refine ⟨s, ?_, fun y ↦ ?_⟩
  · rw [funext hsg, hu.continuous_iff]
    exact hψ.congr fun y ↦ (hgu _ _ (Function.surjInv_eq hsurj (u y))).symm
  · exact TotalSpace.mk_inj.1 ((hsg (u y)).trans (hgu _ _ (Function.surjInv_eq hsurj (u y))))

end TauCeti
