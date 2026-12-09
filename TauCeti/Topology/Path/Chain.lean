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
    exact ⟨γ 0, hγ 0, by simp⟩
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
        · have hi' : i = Fin.last n := Fin.ext (by simp only [Fin.val_last] at *; omega)
          subst i
          exact hz'
        · exact False.elim hz'
      · rintro z (rfl : z = _)
        exact ⟨⟨1, δ.target⟩, ⟨0, (γ (Fin.last (n + 1))).source⟩⟩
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
      · have hlt : (i : ℕ) < n + 1 := by have := i.isLt; simp only [Fin.ext_iff,
          Fin.val_last] at heq; omega
        exact Or.inl (mem_iUnion.mpr ⟨⟨i, hlt⟩, hi⟩)

end Path
