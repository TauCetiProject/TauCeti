/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.FinitePartialFunction

/-!
# Finite sequences as finite conditions

A finite sequence `l : List A` determines the finite partial function `ofList l` on `ℕ` that assigns
`l[i]` to each `i < l.length`: a condition whose domain is an initial segment of `ℕ`. Extending a
sequence strengthens its condition, and conversely, so `ofList` embeds finite sequences ordered by
reverse prefix into finite partial functions ordered by reverse extension. The embedding also
preserves incompatibility: the conditions of two sequences have a common strengthening exactly
when one sequence is a prefix of the other.

The image is dense, so `ofList` is a dense embedding in the sense of forcing: every condition `p`
is strengthened by the condition of a sequence,
obtained by filling the gaps of the domain of `p` below its largest coordinate with any value. A
condition whose domain has a gap is not the condition of a sequence, so for nonempty `A` the image
is not all conditions. For Cohen forcing, `A := Bool`, this compares finite binary sequences with
the finite conditions of `Fn(ℕ, 2)`.

## Main definitions

* `TauCeti.Forcing.FinitePartialFunction.ofList`: the condition of a finite sequence.

## Main results

* `TauCeti.Forcing.FinitePartialFunction.ofList_le_ofList_iff`: the condition of `l₂` strengthens
  that of `l₁` exactly when `l₁` is a prefix of `l₂`.
* `TauCeti.Forcing.FinitePartialFunction.agree_ofList_iff` and `exists_le_ofList_le_ofList_iff`:
  the conditions of two sequences agree, equivalently have a common strengthening, exactly when one
  sequence is a prefix of the other.
* `TauCeti.Forcing.FinitePartialFunction.ofList_injective` and `ofList_inj`: distinct sequences
  give distinct conditions.
* `TauCeti.Forcing.FinitePartialFunction.ofList_nil` and `ofList_append_singleton`: the empty
  sequence gives the empty condition, and appending a value inserts it at the next coordinate.
* `TauCeti.Forcing.FinitePartialFunction.exists_ofList_le`: every condition is strengthened by the
  condition of a sequence.
-/

public section

universe v

namespace TauCeti.Forcing.FinitePartialFunction

variable {A : Type v}

/-- The **condition of a finite sequence** `l`: it assigns `l[i]` to each coordinate
`i < l.length`, so its domain is an initial segment of `ℕ`. -/
def ofList (l : List A) : FinitePartialFunction (fun _ : ℕ => A) :=
  ⟨Finmap.keysLookupEquiv.symm ⟨(Finset.range l.length, fun i => l[i]?), fun i => by simp⟩⟩

/-- The condition of a sequence takes the values of the sequence. -/
@[simp, grind =]
theorem lookup_ofList (l : List A) (i : ℕ) : (ofList l).lookup i = l[i]? := by
  simp [ofList]

/-- The domain of the condition of a sequence is the initial segment below its length. -/
@[simp, grind =]
theorem keys_ofList (l : List A) : (ofList l).keys = Finset.range l.length := by
  simp [ofList]

/-- The empty sequence gives the empty condition. -/
@[simp]
theorem ofList_nil : ofList ([] : List A) = ∅ := by
  ext i
  simp

/-- Appending a value to a sequence inserts it at the coordinate just past the sequence. -/
theorem ofList_append_singleton (l : List A) (a : A) :
    ofList (l ++ [a]) = (ofList l).insert l.length a := by
  ext i
  rcases eq_or_ne i l.length with rfl | hi
  · simp
  · simp only [lookup_insert_of_ne hi, lookup_ofList, List.getElem?_append]
    split_ifs <;> grind

/-- **Order embedding.** The condition of `l₂` strengthens that of `l₁` exactly when `l₁` is a
prefix of `l₂`. -/
@[simp]
theorem ofList_le_ofList_iff {l₁ l₂ : List A} : ofList l₂ ≤ ofList l₁ ↔ l₁ <+: l₂ := by
  rw [le_def, List.prefix_iff_getElem?]
  simp only [lookup_ofList]
  refine ⟨fun h i hi => h (List.getElem?_eq_getElem hi), fun h i b hb => ?_⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  exact h i hi

/-- The conditions of two sequences agree exactly when one sequence is a prefix of the other. -/
theorem agree_ofList_iff {l₁ l₂ : List A} :
    (ofList l₁).Agree (ofList l₂) ↔ l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  classical
  simp only [agree_iff_lookup_eq, keys_ofList, Finset.mem_range, lookup_ofList]
  refine ⟨fun h => ?_, ?_⟩
  · rcases le_total l₁.length l₂.length with hl | hl
    · exact .inl (List.prefix_iff_getElem?.2 fun i hi => by
        rw [← h hi (hi.trans_le hl), List.getElem?_eq_getElem hi])
    · exact .inr (List.prefix_iff_getElem?.2 fun i hi => by
        rw [h (hi.trans_le hl) hi, List.getElem?_eq_getElem hi])
  · rintro (h | h) i hi₁ hi₂
    · rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂, h.getElem hi₁]
    · rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂, h.getElem hi₂]

/-- **Incompatibility is preserved.** The conditions of two sequences have a common strengthening
exactly when one sequence is a prefix of the other. -/
theorem exists_le_ofList_le_ofList_iff {l₁ l₂ : List A} :
    (∃ r, r ≤ ofList l₁ ∧ r ≤ ofList l₂) ↔ l₁ <+: l₂ ∨ l₂ <+: l₁ :=
  exists_le_le_iff_agree.trans agree_ofList_iff

/-- Distinct sequences give distinct conditions. -/
theorem ofList_injective : Function.Injective (ofList : List A → FinitePartialFunction _) :=
  fun _ _ h => List.ext_getElem? fun i => by rw [← lookup_ofList, h, lookup_ofList]

/-- Two sequences give the same condition exactly when they are equal. -/
@[simp]
theorem ofList_inj {l₁ l₂ : List A} : ofList l₁ = ofList l₂ ↔ l₁ = l₂ :=
  ofList_injective.eq_iff

/-- **Density.** Every condition is strengthened by the condition of some finite sequence. -/
theorem exists_ofList_le (p : FinitePartialFunction (fun _ : ℕ => A)) :
    ∃ l : List A, ofList l ≤ p := by
  -- when `A` is empty, the only condition is the empty one, strengthened by the empty sequence
  rcases isEmpty_or_nonempty A with hA | hA
  · exact ⟨[], le_def.2 fun _ b _ => isEmptyElim b⟩
  -- otherwise fill the gaps of the domain below its largest coordinate with some value
  inhabit A
  refine ⟨List.ofFn fun i : Fin (p.keys.sup (· + 1)) => (p.lookup i).getD default,
    le_def.2 fun i b hb => ?_⟩
  have hi : i < p.keys.sup (· + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
      (Finset.le_sup (f := (· + 1)) (mem_keys.2 (by simp [hb])))
  simp [hi, hb]

end TauCeti.Forcing.FinitePartialFunction
