/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Basic

/-!
# Shattered mistake trees

`Set.IsShatteredTree` expresses that a class of Boolean classifiers realizes every answer path
through a tree to a given depth. Paths are represented as tuples and converted to lists by
`List.ofFn`. Shattering is preserved by enlarging the class (`Set.IsShatteredTree.mono`) and by
decreasing the depth by one (`Set.IsShatteredTree.of_succ`).
-/

public section

namespace Set

variable {X : Type*}

/-- A class `H` shatters the tree `t` to depth `d` if every Boolean path `y` is realized by some
`h ∈ H`: at step `i`, the node is indexed by the first `i` answers and `h` gives the next
answer `y i`. See Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014),
Definition 21.4. -/
def IsShatteredTree (H : Set (X → Bool)) (d : ℕ) (t : List Bool → X) : Prop :=
  ∀ y : Fin d → Bool, ∃ h ∈ H, ∀ i : Fin d, h (t ((List.ofFn y).take i)) = y i

variable {H K : Set (X → Bool)} {d : ℕ} {t : List Bool → X}

/-- Shattering is equivalent to realizing every Boolean path, evaluated at its successive
prefixes. This is not a simp lemma because it would expand shattering into nested quantifiers. -/
theorem IsShatteredTree.iff_forall :
    H.IsShatteredTree d t ↔
      ∀ y : Fin d → Bool, ∃ h ∈ H, ∀ i : Fin d, h (t ((List.ofFn y).take i)) = y i :=
  Iff.rfl

/-- At depth zero, shattering requires only that the class `H` have a member. -/
@[simp]
theorem IsShatteredTree_zero_iff : H.IsShatteredTree 0 t ↔ H.Nonempty := by
  rw [IsShatteredTree.iff_forall]
  constructor
  · intro ht
    obtain ⟨h, hh, _⟩ := ht Fin.elim0
    exact ⟨h, hh⟩
  · rintro ⟨h, hh⟩ _
    exact ⟨h, hh, fun i ↦ Fin.elim0 i⟩

/-- A tree shattered by `H` to depth `d` is also shattered by any superclass `K`. -/
theorem IsShatteredTree.mono (ht : H.IsShatteredTree d t) (hHK : H ⊆ K) :
    K.IsShatteredTree d t := by
  rw [IsShatteredTree.iff_forall] at ht ⊢
  intro y
  obtain ⟨h, hh, hy⟩ := ht y
  exact ⟨h, hHK hh, hy⟩

/-- If `H` shatters `t` to depth `d + 1`, then it shatters the same tree to depth `d`. -/
theorem IsShatteredTree.of_succ (ht : H.IsShatteredTree (d + 1) t) : H.IsShatteredTree d t := by
  rw [IsShatteredTree.iff_forall] at ht ⊢
  intro y
  let z : Fin (d + 1) → Bool := Fin.snoc y false
  have hz : (fun i : Fin d ↦ z i.castSucc) = y := by
    funext i
    simp only [z, Fin.snoc_castSucc]
  have hzList : List.ofFn z = (List.ofFn y).concat (z (Fin.last d)) := by
    rw [List.ofFn_succ', hz]
  obtain ⟨h, hh, hpath⟩ := ht z
  refine ⟨h, hh, fun i ↦ ?_⟩
  have hi : (i : ℕ) ≤ (List.ofFn y).length := by
    simpa only [List.length_ofFn] using i.isLt.le
  simpa only [hzList, List.concat_eq_append, Fin.val_castSucc, List.take_append_of_le_length hi,
    congrFun hz i] using hpath i.castSucc

end Set
