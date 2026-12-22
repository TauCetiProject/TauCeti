/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Seminormal

/-!
# Words of root operators on Kashiwara crystals

For a crystal `B` over a Cartan datum (`TauCeti.KashiwaraCrystal`) and a word `w = [i₁, …, iₙ]` in
the index set, this file defines the composites `e_{iₙ} ⋯ e_{i₁}` and `f_{iₙ} ⋯ f_{i₁}`, with value
`none` (Kashiwara's `0`) as soon as one step is `0`. A word acts first by its initial letter, as for
`TauCeti.NormalCrystal.fWord`.

A lowering word subtracts the sum of its simple roots from the weight. As the simple roots are
linearly independent, two lowering words that carry an element `x` to the same element have the
same length (`TauCeti.KashiwaraCrystal.length_eq_of_fWord_eq_some`): the elements reached from `x`
have a well-defined depth below `x`.

In a seminormal crystal the string function `εᵢ` is read off from lowering words: `εᵢ y` is the
largest `m` for which `y = fᵢᵐ z` for some `z`
(`TauCeti.KashiwaraCrystal.IsSeminormal.exists_fWord_replicate_eq_some`,
`TauCeti.KashiwaraCrystal.IsSeminormal.le_ε_of_fWord_replicate_eq_some`).

## Main definitions

* `TauCeti.KashiwaraCrystal.eWord`, `TauCeti.KashiwaraCrystal.fWord`: raising and lowering words.

## Main results

* `TauCeti.KashiwaraCrystal.fWord_eq_some_iff`: a lowering word and the reversed raising word are
  partial inverses.
* `TauCeti.KashiwaraCrystal.wt_of_fWord_eq_some`: the weight along a lowering word.
* `TauCeti.KashiwaraCrystal.length_eq_of_fWord_eq_some`: the depth below an element is
  well defined.
* `TauCeti.KashiwaraCrystal.StrictIso.fWord_apply`: strict isomorphisms commute with words.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.2.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {B B' : Type*} (c : KashiwaraCrystal D B)

/-- Apply the raising operators of a word from left to right, stopping when one is undefined. -/
def eWord (w : List ι) (x : B) : Option B :=
  w.foldlM (fun x i ↦ c.e i x) x

/-- Apply the lowering operators of a word from left to right, stopping when one is undefined. -/
def fWord (w : List ι) (x : B) : Option B :=
  w.foldlM (fun x i ↦ c.f i x) x

@[simp]
theorem eWord_nil (x : B) : c.eWord [] x = some x := (rfl)

@[simp]
theorem fWord_nil (x : B) : c.fWord [] x = some x := (rfl)

/-- A word acts first by its initial letter. -/
theorem eWord_cons (i : ι) (w : List ι) (x : B) :
    c.eWord (i :: w) x = (c.e i x).bind (c.eWord w) := (rfl)

/-- A word acts first by its initial letter. -/
theorem fWord_cons (i : ι) (w : List ι) (x : B) :
    c.fWord (i :: w) x = (c.f i x).bind (c.fWord w) := (rfl)

@[simp]
theorem eWord_singleton (i : ι) (x : B) : c.eWord [i] x = c.e i x := by
  simp [eWord_cons]

@[simp]
theorem fWord_singleton (i : ι) (x : B) : c.fWord [i] x = c.f i x := by
  simp [fWord_cons]

/-- Concatenating words composes their partial raising actions. -/
theorem eWord_append (v w : List ι) (x : B) :
    c.eWord (v ++ w) x = (c.eWord v x).bind (c.eWord w) := by
  induction v generalizing x with
  | nil => simp
  | cons i v ih => simp only [List.cons_append, eWord_cons, ih, Option.bind_assoc]

/-- Concatenating words composes their partial lowering actions. -/
theorem fWord_append (v w : List ι) (x : B) :
    c.fWord (v ++ w) x = (c.fWord v x).bind (c.fWord w) := by
  induction v generalizing x with
  | nil => simp
  | cons i v ih => simp only [List.cons_append, fWord_cons, ih, Option.bind_assoc]

/-- Raising along a constant word is iterated raising. -/
theorem eWord_replicate (n : ℕ) (i : ι) (x : B) :
    c.eWord (List.replicate n i) x = Option.iterate (c.e i) n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ, eWord_cons, Option.iterate_succ, ih]

/-- Lowering along a constant word is iterated lowering. -/
theorem fWord_replicate (n : ℕ) (i : ι) (x : B) :
    c.fWord (List.replicate n i) x = Option.iterate (c.f i) n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ, fWord_cons, Option.iterate_succ, ih]

variable {c}

/-- The partial inverse of a lowering word is the reversed raising word. -/
theorem fWord_eq_some_iff {w : List ι} {x y : B} :
    c.fWord w x = some y ↔ c.eWord w.reverse y = some x := by
  induction w generalizing x y with
  | nil => simp [eq_comm]
  | cons i w ih =>
    simp only [fWord_cons, List.reverse_cons, eWord_append, eWord_singleton,
      Option.bind_eq_some_iff, ih, c.f_eq_some_iff]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ ⟨z, hy, hz⟩, fun ⟨z, hy, hz⟩ ↦ ⟨z, hz, hy⟩⟩

/-- The partial inverse of a raising word is the reversed lowering word. -/
theorem eWord_eq_some_iff {w : List ι} {x y : B} :
    c.eWord w x = some y ↔ c.fWord w.reverse y = some x := by
  rw [fWord_eq_some_iff, List.reverse_reverse]

/-- A lowering word subtracts the sum of its simple roots from the weight. -/
theorem wt_of_fWord_eq_some {w : List ι} {x y : B} (h : c.fWord w x = some y) :
    c.wt y = c.wt x - (w.map D.root).sum := by
  induction w generalizing x with
  | nil =>
    obtain rfl := Option.some.inj h
    simp
  | cons i w ih =>
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp (c.fWord_cons i w x ▸ h)
    rw [ih h, c.wt_of_f_eq_some hz, List.map_cons, List.sum_cons, sub_sub]

/-- A raising word adds the sum of its simple roots to the weight. -/
theorem wt_of_eWord_eq_some {w : List ι} {x y : B} (h : c.eWord w x = some y) :
    c.wt y = c.wt x + (w.map D.root).sum := by
  have hwt := wt_of_fWord_eq_some (eWord_eq_some_iff.mp h)
  rw [List.map_reverse, List.sum_reverse] at hwt
  rw [hwt, sub_add_cancel]

/-- Words with the same sum of simple roots have the same length, as the simple roots are linearly
independent. -/
private theorem length_eq_of_sum_map_root_eq {v w : List ι}
    (h : (v.map D.root).sum = (w.map D.root).sum) : v.length = w.length := by
  have key (u : List ι) : (u.map D.root).sum =
      Finsupp.linearCombination ℤ D.root (u.map fun i ↦ Finsupp.single i (1 : ℤ)).sum := by
    simp [map_list_sum, Function.comp_def]
  have len (u : List ι) : (u.length : ℤ) = Finsupp.linearCombination ℤ (fun _ : ι ↦ (1 : ℤ))
      (u.map fun i ↦ Finsupp.single i (1 : ℤ)).sum := by
    simp [map_list_sum, Function.comp_def]
  rw [key, key] at h
  have := D.linearIndependent_root.finsuppLinearCombination_injective h
  exact_mod_cast (len v).trans (this ▸ (len w).symm)

/-- **The depth below an element is well defined**: two lowering words carrying `x` to the same
element have the same length. -/
theorem length_eq_of_fWord_eq_some {v w : List ι} {x y : B} (hv : c.fWord v x = some y)
    (hw : c.fWord w x = some y) : v.length = w.length := by
  refine length_eq_of_sum_map_root_eq (D := D) ?_
  have h := (wt_of_fWord_eq_some hv).symm.trans (wt_of_fWord_eq_some hw)
  exact sub_right_injective h

/-- A raising word defined on an element killed by all raising operators is empty. -/
theorem eWord_eq_some_iff_of_forall_e_eq_none {x y : B} (hx : ∀ i, c.e i x = none)
    (w : List ι) : c.eWord w x = some y ↔ w = [] ∧ x = y := by
  cases w with
  | nil => simp
  | cons i w => simp [eWord_cons, hx]

/-- An element from which every element is reached by lowering words is killed by the raising
operators. -/
theorem e_eq_none_of_forall_exists_fWord {x : B} (hx : ∀ y, ∃ w, c.fWord w x = some y) (i : ι) :
    c.e i x = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun y hy => ?_
  obtain ⟨w, hw⟩ := hx y
  have h : c.fWord (w ++ [i]) x = some x := by
    rw [fWord_append, hw, Option.bind_some, fWord_singleton, c.f_eq_some_iff, hy]
  simpa using length_eq_of_fWord_eq_some h (c.fWord_nil x)

/-! ### Words and the string function `εᵢ` of a seminormal crystal -/

namespace IsSeminormal

variable (hc : c.IsSeminormal)
include hc

/-- In a seminormal crystal `y = fᵢᵐ z` for some `z`, with `m = εᵢ y`. -/
theorem exists_fWord_replicate_eq_some (i : ι) (y : B) :
    ∃ (m : ℕ) (z : B), c.ε i y = m ∧ c.fWord (List.replicate m i) z = some y := by
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1
    (ne_bot_of_le_ne_bot WithBot.zero_ne_bot (hc.zero_le_ε i y))
  have h0 := hc.zero_le_ε i y
  rw [← ha] at h0
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (WithBot.coe_le_coe.1 h0)
  have hm : c.ε i y = (m : WithBot ℤ) := ha.symm
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((hc.isSome_iterate_e_iff i m y).2 hm.ge)
  refine ⟨m, z, hm, ?_⟩
  rw [fWord_eq_some_iff, List.reverse_replicate, eWord_replicate, hz]

/-- In a seminormal crystal, if `y = fᵢᵐ z` then `m ≤ εᵢ y`. -/
theorem le_ε_of_fWord_replicate_eq_some {i : ι} {m : ℕ} {y z : B}
    (h : c.fWord (List.replicate m i) z = some y) : (m : WithBot ℤ) ≤ c.ε i y := by
  rw [fWord_eq_some_iff, List.reverse_replicate, eWord_replicate] at h
  exact (hc.isSome_iterate_e_iff i m y).1 (by simp [h])

end IsSeminormal

/-! ### Morphisms and words -/

section Maps

variable {c' : KashiwaraCrystal D B'}

/-- A strict morphism commutes with raising words. -/
theorem Hom.IsStrict.map_eWord {ψ : Hom c c'} (hψ : ψ.IsStrict) (w : List ι) (x : B) :
    (c.eWord w x).bind ψ = (ψ x).bind (c'.eWord w) := by
  induction w generalizing x with
  | nil => simp
  | cons i w ih =>
    rw [eWord_cons, Option.bind_assoc]
    simp only [ih]
    rw [← Option.bind_assoc, hψ.map_e, Option.bind_assoc]
    rfl

/-- A strict morphism commutes with lowering words. -/
theorem Hom.IsStrict.map_fWord {ψ : Hom c c'} (hψ : ψ.IsStrict) (w : List ι) (x : B) :
    (c.fWord w x).bind ψ = (ψ x).bind (c'.fWord w) := by
  induction w generalizing x with
  | nil => simp
  | cons i w ih =>
    rw [fWord_cons, Option.bind_assoc]
    simp only [ih]
    rw [← Option.bind_assoc, hψ.map_f, Option.bind_assoc]
    rfl

/-- A strict isomorphism commutes with raising words. -/
@[simp]
theorem StrictIso.eWord_apply (ψ : StrictIso c c') (w : List ι) (x : B) :
    c'.eWord w (ψ x) = (c.eWord w x).map ψ := by
  have h := ψ.isStrict_toHom.map_eWord w x
  rw [toHom_apply, Option.bind_some] at h
  rw [← h]
  cases c.eWord w x <;> simp

/-- A strict isomorphism commutes with lowering words. -/
@[simp]
theorem StrictIso.fWord_apply (ψ : StrictIso c c') (w : List ι) (x : B) :
    c'.fWord w (ψ x) = (c.fWord w x).map ψ := by
  have h := ψ.isStrict_toHom.map_fWord w x
  rw [toHom_apply, Option.bind_some] at h
  rw [← h]
  cases c.fWord w x <;> simp

end Maps

end KashiwaraCrystal

end TauCeti
