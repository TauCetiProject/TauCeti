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
decreasing the depth (`Set.IsShatteredTree.of_le`).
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

/-- If all nodes at level `i < d` carry `x i`, shattering the tree to depth `d` is equivalent
to realizing every labelling of `x`. The values of the tree from level `d` onwards are free. -/
theorem isShatteredTree_iff_of_constant_on_levels {x : Fin d → X}
    (ht : ∀ (i : Fin d) (l : List Bool), l.length = i → t l = x i) :
    H.IsShatteredTree d t ↔ ∀ y : Fin d → Bool, ∃ h ∈ H, ∀ i, h (x i) = y i := by
  have hnode (y : Fin d → Bool) (i : Fin d) : t ((List.ofFn y).take i) = x i :=
    ht i _ (by simp [List.length_take])
  simp only [IsShatteredTree.iff_forall, hnode]

/-- A shattered tree constant on each level below `d` exists exactly when there is an instance
for the root and a sequence of `d` instances on which `H` realizes every labelling.
The root condition matters only at depth zero. For the construction from a sequence, see
Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), Theorem 21.9. -/
theorem exists_isShatteredTree_constant_on_levels_iff :
    (∃ t, H.IsShatteredTree d t ∧
      ∀ l r : List Bool, l.length < d → l.length = r.length → t l = t r) ↔
    Nonempty X ∧ ∃ x : Fin d → X, ∀ y : Fin d → Bool, ∃ h ∈ H, ∀ i, h (x i) = y i := by
  constructor
  · rintro ⟨t, ht, heq⟩
    refine ⟨⟨t []⟩, fun i ↦ t (List.replicate i false), ?_⟩
    refine (isShatteredTree_iff_of_constant_on_levels ?_).1 ht
    intro i l hl
    exact heq _ _ (hl.trans_lt i.isLt) (by simp [hl])
  · rintro ⟨hne, x, hx⟩
    obtain ⟨f, hf⟩ := Fin.val_injective.surjective_comp_right x
    refine ⟨f ∘ List.length, (isShatteredTree_iff_of_constant_on_levels ?_).2 hx,
      fun _ _ _ h ↦ congrArg f h⟩
    intro i l hl
    simpa only [Function.comp_apply, hl] using congrFun hf i

/-- At depth zero, shattering requires only that the class `H` have a member. -/
@[simp]
theorem isShatteredTree_zero_iff : H.IsShatteredTree 0 t ↔ H.Nonempty := by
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

/-- If `H` shatters `t` to depth `d`, then it shatters the same tree to every depth `e ≤ d`. -/
theorem IsShatteredTree.of_le {e : ℕ} (ht : H.IsShatteredTree d t) (hed : e ≤ d) :
    H.IsShatteredTree e t := by
  have truncateSucc {n : ℕ} (hs : H.IsShatteredTree (n + 1) t) : H.IsShatteredTree n t := by
    rw [IsShatteredTree.iff_forall] at hs ⊢
    intro y
    let z : Fin (n + 1) → Bool := Fin.snoc y false
    have hz : (fun i : Fin n ↦ z i.castSucc) = y := by
      funext i
      simp only [z, Fin.snoc_castSucc]
    have hzList : List.ofFn z = (List.ofFn y).concat (z (Fin.last n)) := by
      rw [List.ofFn_succ', hz]
    obtain ⟨h, hh, hpath⟩ := hs z
    refine ⟨h, hh, fun i ↦ ?_⟩
    have hi : (i : ℕ) ≤ (List.ofFn y).length := by
      simpa only [List.length_ofFn] using i.isLt.le
    simpa only [hzList, List.concat_eq_append, Fin.val_castSucc, List.take_append_of_le_length hi,
      congrFun hz i] using hpath i.castSucc
  revert ht
  induction hed with
  | refl => exact id
  | step _ ih => exact fun hs ↦ ih (truncateSucc hs)

end Set
