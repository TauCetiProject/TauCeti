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

To speak of filters of sequences, the type `FiniteSequence A` wraps a finite sequence as a forcing
condition, ordered by reverse prefix, so that `ofList` becomes the order embedding
`FiniteSequence.toFinitePartialFunction`. Two sequences have a common strengthening exactly when
one is a prefix of the other.

## Main definitions

* `TauCeti.Forcing.FinitePartialFunction.ofList`: the condition of a finite sequence.
* `TauCeti.Forcing.FiniteSequence`: finite sequences as forcing conditions in their own right,
  ordered by reverse prefix; for `A := Bool` these are the conditions of Cohen forcing by finite
  binary sequences.
* `TauCeti.Forcing.FiniteSequence.toFinitePartialFunction`: `ofList` as an order embedding of
  finite sequences into finite partial functions on `ℕ`.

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
* `TauCeti.Forcing.FiniteSequence.exists_le_le_iff`: two finite sequences are compatible exactly
  when they are comparable.
* `TauCeti.Forcing.FiniteSequence.isCoinitial_range_toFinitePartialFunction`: the order embedding
  `toFinitePartialFunction` has dense range.
-/

public section

universe v

namespace TauCeti.Forcing

variable {A : Type v}

namespace FinitePartialFunction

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

end FinitePartialFunction

/-- A **finite sequence** of values in `A`, as a forcing condition. The forcing order is reverse
prefix: `s ≤ t` when `t` is a prefix of `s`, so longer sequences are stronger conditions. For
`A := Bool` these are the conditions of Cohen forcing by finite binary sequences. -/
structure FiniteSequence (A : Type v) where
  /-- The underlying finite sequence. -/
  toList : List A

namespace FiniteSequence

variable {s t : FiniteSequence A}

/-- A finite sequence condition is determined by its underlying sequence. -/
theorem toList_injective : Function.Injective (toList : FiniteSequence A → List A) :=
  fun ⟨_⟩ ⟨_⟩ h => congrArg mk h

/-- **Extensionality.** Finite sequence conditions with the same underlying sequence are equal. -/
@[ext]
theorem ext (h : s.toList = t.toList) : s = t :=
  toList_injective h

/-- The **forcing order**, reverse prefix: `s ≤ t` when `t` is a prefix of `s`. -/
instance instPartialOrder : PartialOrder (FiniteSequence A) where
  le s t := t.toList <+: s.toList
  le_refl s := List.prefix_refl s.toList
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := ext (h₂.eq_of_length (h₂.length_le.antisymm h₁.length_le))

/-- The forcing order on finite sequences is reverse prefix. -/
theorem le_def : s ≤ t ↔ t.toList <+: s.toList :=
  Iff.rfl

/-- The forcing order on wrapped sequences is reverse prefix. -/
@[simp]
theorem mk_le_mk {l₁ l₂ : List A} : (⟨l₂⟩ : FiniteSequence A) ≤ ⟨l₁⟩ ↔ l₁ <+: l₂ :=
  Iff.rfl

/-- **Compatibility is comparability.** Two finite sequences have a common strengthening exactly
when one is a prefix of the other. -/
theorem exists_le_le_iff : (∃ r, r ≤ s ∧ r ≤ t) ↔ s ≤ t ∨ t ≤ s :=
  ⟨fun ⟨_, hs, ht⟩ => List.prefix_or_prefix_of_prefix (le_def.1 ht) (le_def.1 hs),
    fun h => h.elim (fun h => ⟨s, le_rfl, h⟩) fun h => ⟨t, h, le_rfl⟩⟩

/-- The condition of a finite sequence, as an **order embedding** of finite sequences ordered by
reverse prefix into finite partial functions on `ℕ` ordered by reverse extension. -/
def toFinitePartialFunction : FiniteSequence A ↪o FinitePartialFunction (fun _ : ℕ => A) :=
  OrderEmbedding.ofMapLEIff (fun s => FinitePartialFunction.ofList s.toList) fun _ _ =>
    FinitePartialFunction.ofList_le_ofList_iff

/-- The embedding sends a finite sequence to its condition. -/
@[simp]
theorem toFinitePartialFunction_apply (s : FiniteSequence A) :
    toFinitePartialFunction s = FinitePartialFunction.ofList s.toList :=
  (rfl)

/-- **Dense embedding.** Every finite partial function on `ℕ` is strengthened by the condition of
a finite sequence. -/
theorem isCoinitial_range_toFinitePartialFunction :
    IsCoinitial (Set.range (toFinitePartialFunction : FiniteSequence A → _)) := fun p =>
  let ⟨l, hl⟩ := FinitePartialFunction.exists_ofList_le p
  ⟨_, ⟨⟨l⟩, rfl⟩, hl⟩

end FiniteSequence

end TauCeti.Forcing
