/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Online.Littlestone

/-!
# Mistake trees with one instance per level

When every node at level `i` carries the same instance, the learner sees a fixed sequence
of instances regardless of the previous labels. Shattering such a tree amounts to realizing every
labelling of that sequence. This connects mistake trees with the shattering of finite sets
in the comparison of VC and Littlestone dimensions.

See Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), Theorem 21.9.
-/

public section

namespace Set

variable {X : Type*} {H : Set (X → Bool)} {d : ℕ}

/-- If all nodes at level `i < d` carry `x i`, shattering the tree to depth `d` is equivalent
to realizing every labelling of `x`. The values of the tree from level `d` onwards are free. -/
theorem isShatteredTree_iff_of_level_labels {t : List Bool → X} {x : Fin d → X}
    (ht : ∀ (i : Fin d) (l : List Bool), l.length = i → t l = x i) :
    H.IsShatteredTree d t ↔ ∀ y : Fin d → Bool, ∃ h ∈ H, ∀ i, h (x i) = y i := by
  have hnode (y : Fin d → Bool) (i : Fin d) : t ((List.ofFn y).take i) = x i :=
    ht i _ (by simp [List.length_take])
  simp only [IsShatteredTree.iff_forall, hnode]

/-- A shattered tree constant on each level below `d` exists exactly when there is an instance
for the root and a sequence of `d` instances on which `H` realizes every labelling.
The root condition matters only at depth zero. -/
theorem exists_isShatteredTree_constant_on_levels_iff :
    (∃ t, H.IsShatteredTree d t ∧
      ∀ l r : List Bool, l.length < d → l.length = r.length → t l = t r) ↔
    Nonempty X ∧ ∃ x : Fin d → X, ∀ y : Fin d → Bool, ∃ h ∈ H, ∀ i, h (x i) = y i := by
  constructor
  · rintro ⟨t, ht, heq⟩
    refine ⟨⟨t []⟩, fun i ↦ t (List.replicate i false), ?_⟩
    refine (isShatteredTree_iff_of_level_labels ?_).1 ht
    intro i l hl
    exact heq _ _ (hl.trans_lt i.isLt) (by simp [hl])
  · rintro ⟨hne, x, hx⟩
    obtain ⟨f, hf⟩ := Fin.val_injective.surjective_comp_right x
    refine ⟨f ∘ List.length, (isShatteredTree_iff_of_level_labels ?_).2 hx,
      fun _ _ _ h ↦ congrArg f h⟩
    intro i l hl
    simpa only [Function.comp_apply, hl] using congrFun hf i

end Set
