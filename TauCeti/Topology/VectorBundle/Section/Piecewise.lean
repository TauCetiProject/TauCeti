/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Piecewise
import Mathlib.Data.Set.Finite.Lattice

/-!
# Gluing sections of a bundle along the frontier of a set

Two sections of a bundle `E → X`, one continuous on the closure of a set `U` and one continuous on
the closure of its complement, glue to a continuous section when they agree on the frontier of `U`
(`TauCeti.continuous_section_piecewise`). Consequently a continuous section can be modified
independently inside finitely many open sets with disjoint closures
(`TauCeti.exists_continuous_section_eq_of_pairwise_disjoint_closure`).

No algebraic structure on the fibres and no local triviality is used.

## Main results

* `TauCeti.continuous_section_piecewise`: gluing two sections along a frontier.
* `TauCeti.exists_continuous_section_eq_of_pairwise_disjoint_closure`: simultaneous modification of
  a section inside finitely many open sets with disjoint closures.
-/

public section

open Bundle Function Set

namespace TauCeti

variable {X F : Type*} [TopologicalSpace X] {E : X → Type*} [TopologicalSpace (TotalSpace F E)]

/-- **Gluing sections along a frontier.** If `V` is continuous on the closure of `U` and `W` on the
closure of the complement of `U`, and they agree on the frontier of `U`, then the section which is
`V` on `U` and `W` elsewhere is continuous. -/
theorem continuous_section_piecewise {V W : ∀ x, E x} {U : Set X} [∀ x, Decidable (x ∈ U)]
    (h : ∀ x ∈ frontier U, V x = W x)
    (hV : ContinuousOn (fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (closure U))
    (hW : ContinuousOn (fun x ↦ (⟨x, W x⟩ : TotalSpace F E)) (closure Uᶜ)) :
    Continuous fun x ↦ (⟨x, U.piecewise V W x⟩ : TotalSpace F E) := by
  have key : (fun x ↦ (⟨x, U.piecewise V W x⟩ : TotalSpace F E)) =
      U.piecewise (fun x ↦ ⟨x, V x⟩) fun x ↦ ⟨x, W x⟩ :=
    funext fun x ↦ U.apply_piecewise V W (fun x ↦ TotalSpace.mk x)
  rw [key]
  exact continuous_piecewise (fun x hx ↦ congrArg (TotalSpace.mk x) (h x hx)) hV hW

/-- **Modifying a section inside disjoint open sets.** Let `U i` be finitely many open sets with
pairwise disjoint closures, and let `W i` be continuous sections agreeing with a continuous section
`V` outside `U i`. Then some continuous section agrees with `W i` on each `U i`, and with `V`
outside all the `U i`. -/
theorem exists_continuous_section_eq_of_pairwise_disjoint_closure {ι : Type*} [Finite ι]
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on fun i ↦ closure (U i)))
    {V : ∀ x, E x} {W : ι → ∀ x, E x} (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E))
    (hW : ∀ i, Continuous fun x ↦ (⟨x, W i x⟩ : TotalSpace F E))
    (hWV : ∀ i, ∀ x ∉ U i, W i x = V x) :
    ∃ W' : ∀ x, E x, Continuous (fun x ↦ (⟨x, W' x⟩ : TotalSpace F E)) ∧
      (∀ i, ∀ x ∈ U i, W' x = W i x) ∧ ∀ x ∉ ⋃ i, U i, W' x = V x := by
  classical
  -- Glue in the sections `W i` one at a time.
  have key (s : Finset ι) : ∃ W' : ∀ x, E x, Continuous (fun x ↦ (⟨x, W' x⟩ : TotalSpace F E)) ∧
      (∀ i ∈ s, ∀ x ∈ U i, W' x = W i x) ∧ ∀ x, (∀ i ∈ s, x ∉ U i) → W' x = V x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨V, hV, by simp, fun _ _ ↦ rfl⟩
    | insert i s hi ih =>
      obtain ⟨W', hW', hWU, hWV'⟩ := ih
      have hdisj {j : ι} (hj : j ∈ s) {x : X} (hx : x ∈ closure (U i)) : x ∉ U j := fun hxj ↦
        disjoint_left.1 (hd (ne_of_mem_of_not_mem hj hi).symm) hx (subset_closure hxj)
      refine ⟨(U i).piecewise (W i) W', continuous_section_piecewise (fun x hx ↦ ?_)
        (hW i).continuousOn hW'.continuousOn, fun j hj x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [(hU i).frontier_eq] at hx
        rw [hWV i x hx.2, hWV' x fun j hj ↦ hdisj hj hx.1]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact piecewise_eq_of_mem _ _ _ hx
        · rw [piecewise_eq_of_notMem _ _ _ fun hxi ↦ hdisj hj (subset_closure hxi) hx,
            hWU j hj x hx]
      · rw [piecewise_eq_of_notMem _ _ _ (hx i (Finset.mem_insert_self i s)),
          hWV' x fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)]
  have := Fintype.ofFinite ι
  obtain ⟨W', hW', hWU, hWV'⟩ := key Finset.univ
  exact ⟨W', hW', fun i ↦ hWU i (Finset.mem_univ i), fun x hx ↦
    hWV' x fun i _ hxi ↦ hx (mem_iUnion_of_mem i hxi)⟩

end TauCeti
