/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Path.Basic

/-!
# Injective paths through finite chains

A nonempty finite chain of injective paths, whose ranges meet only at consecutive endpoints,
has an injective parametrization with exactly the union of the original ranges.
-/

public section

open Set Function

namespace Path

/-- A nonempty finite chain of injective paths meeting only at consecutive endpoints admits
an injective path with precisely the union of the constituent ranges. -/
theorem exists_injective_path_of_chain {X : Type*} [TopologicalSpace X] {n : ℕ}
    (c : Fin (n + 2) → X)
    (γ : ∀ i : Fin (n + 1), Path (c i.castSucc) (c i.succ))
    (hγ : ∀ i, Injective (γ i))
    (hmeet : ∀ i j, i < j → range (γ i) ∩ range (γ j) =
      if (i : ℕ) + 1 = (j : ℕ) then {c i.succ} else ∅) :
    ∃ δ : Path (c 0) (c (Fin.last (n + 1))),
      Injective δ ∧ range δ = ⋃ i, range (γ i) := by
  classical
  induction n with
  | zero =>
    refine ⟨γ 0, hγ 0, ?_⟩
    ext z
    exact ⟨fun hz => mem_iUnion.mpr ⟨0, hz⟩,
      fun hz => let ⟨i, hi⟩ := mem_iUnion.mp hz; (show i = 0 from Fin.ext (by omega)) ▸ hi⟩
  | succ n ih =>
    obtain ⟨δ, hδ, hr⟩ := ih (fun i => c i.castSucc) (fun i => γ i.castSucc)
      (fun i => hγ i.castSucc) (fun i j hij => hmeet i.castSucc j.castSucc hij)
    have hm : range δ ∩ range (γ (Fin.last (n + 1))) =
        {c (Fin.last (n + 1)).castSucc} := by
      apply Subset.antisymm
      · rintro z ⟨hz, hzlast⟩
        rw [hr] at hz
        obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        have h := hmeet i.castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last i)
        have hz' : z ∈ range (γ i.castSucc) ∩ range (γ (Fin.last (n + 1))) :=
          ⟨hi, hzlast⟩
        rw [h] at hz'
        split_ifs at hz' with heq
        · have hi' : i = Fin.last n := by
            apply Fin.ext
            change (i : ℕ) + 1 = n + 1 at heq
            simp only [Fin.val_last]
            omega
          subst i
          exact hz'
        · exact False.elim hz'
      · rintro z (rfl : z = _)
        exact ⟨⟨1, δ.target⟩, ⟨0, (γ (Fin.last (n + 1))).source⟩⟩
    change ∃ δ : Path (c (Fin.castSucc 0)) (c (Fin.last (n + 1 + 1))),
      Injective δ ∧ range δ = ⋃ i, range (γ i)
    refine ⟨δ.trans (γ (Fin.last (n + 1))), injective_trans hδ (hγ _) hm, ?_⟩
    rw [trans_range, hr]
    apply Subset.antisymm
    · rintro z (hz | hz)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨i.castSucc, hi⟩
      · exact mem_iUnion.mpr ⟨Fin.last (n + 1), hz⟩
    · rintro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      by_cases heq : i = Fin.last (n + 1)
      · exact Or.inr (heq ▸ hi)
      · have hlt : (i : ℕ) < n + 1 := by
          have hne : (i : ℕ) ≠ n + 1 := fun h => heq (Fin.ext h)
          omega
        exact Or.inl (mem_iUnion.mpr ⟨⟨i, hlt⟩, hi⟩)

end Path
