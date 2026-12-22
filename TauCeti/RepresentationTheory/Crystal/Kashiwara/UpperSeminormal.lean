/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.Data.Option.Iterate.Length
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Basic

/-!
# Upper seminormal Kashiwara crystals

A crystal `B` over a Cartan datum (`TauCeti.KashiwaraCrystal`) is *upper seminormal* when
`εᵢ b = max {n ≥ 0 : eᵢⁿ b ≠ 0}`. No condition is put on `φᵢ`. Every seminormal crystal is upper
seminormal. The converse fails: the crystal `B(∞)` of the negative half of a quantized enveloping
algebra is upper seminormal, but none of its lowering operators ever vanishes, so that it is not
seminormal if there is at least one simple root.

An upper seminormal crystal is determined by its weights and its raising operators. Conversely,
operators `eᵢ` and `fᵢ` that are partial inverses, such that `eᵢ` adds `αᵢ` to the weight and every
`eᵢ`-string stops, define an upper seminormal crystal.

## Main definitions

* `TauCeti.KashiwaraCrystal.IsUpperSeminormal`: upper seminormal crystals.
* `TauCeti.KashiwaraCrystal.ofLocallyNilpotent`: the crystal with given weights and operators
  in which `εᵢ` is the length of the `eᵢ`-string.

## Main results

* `TauCeti.KashiwaraCrystal.isUpperSeminormal_iff`: the local characterization.
* `TauCeti.KashiwaraCrystal.IsUpperSeminormal.ext`: an upper seminormal crystal is determined by
  its weights and raising operators.
* `TauCeti.KashiwaraCrystal.isUpperSeminormal_ofLocallyNilpotent`,
  `TauCeti.KashiwaraCrystal.IsUpperSeminormal.eq_ofLocallyNilpotent`: the crystals
  `ofLocallyNilpotent` are upper seminormal, and every upper seminormal crystal is of this form.
* `TauCeti.KashiwaraCrystal.reflTransGen_f`: if only one element is sent to `0` by every raising
  operator, and the raising operators lower a function with values in the natural numbers, then
  every element is obtained from that one by lowering operators. In an upper seminormal crystal the
  condition on the element is that all `εᵢ = 0`
  (`TauCeti.KashiwaraCrystal.IsUpperSeminormal.reflTransGen_f`).

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.2 and §8.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y} {B : Type*}

/-- A crystal is **upper seminormal** if `εᵢ` is the length of the `eᵢ`-string:
`eᵢⁿ b ≠ 0 ↔ n ≤ εᵢ b` for all `n : ℕ`, that is, `εᵢ b = max {n : eᵢⁿ b ≠ 0}`. -/
structure IsUpperSeminormal (c : KashiwaraCrystal D B) : Prop where
  /-- `eᵢⁿ b ≠ 0` exactly when `n ≤ εᵢ b`. -/
  isSome_iterate_e_iff (i : ι) (n : ℕ) (x : B) :
    (Option.iterate (c.e i) n x).isSome ↔ (n : WithBot ℤ) ≤ c.ε i x

/-- **Local characterization**: a crystal is upper seminormal exactly when every `εᵢ` is
nonnegative and `eᵢ b = 0 ↔ εᵢ b = 0`. -/
theorem isUpperSeminormal_iff {c : KashiwaraCrystal D B} :
    c.IsUpperSeminormal ↔ ∀ i x, 0 ≤ c.ε i x ∧ (c.e i x = none ↔ c.ε i x = 0) := by
  have he (i : ι) := Option.isSome_iterate_iff_forall (g := c.e i) (s := c.ε i) c.ε_of_e_eq_some
  exact ⟨fun h i => (he i).1 (h.isSome_iterate_e_iff i), fun h => ⟨fun i => (he i).2 (h i)⟩⟩

/-- **Generation by lowering operators.** Suppose that the raising operators of a crystal lower a
function `r` with values in the natural numbers, and that `u` is the only element that every raising
operator sends to `0`. Then every element is obtained from `u` by lowering operators. -/
theorem reflTransGen_f {c : KashiwaraCrystal D B} {r : B → ℕ}
    (hr : ∀ {i x y}, c.e i x = some y → r y < r x) {u : B}
    (hu : ∀ x, (∀ i, c.e i x = none) → x = u) (x : B) :
    Relation.ReflTransGen (fun x y => ∃ i, c.f i x = some y) u x := by
  induction hk : r x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases h : ∀ i, c.e i x = none
    · exact hu x h ▸ Relation.ReflTransGen.refl
    · obtain ⟨i, hi⟩ := not_forall.1 h
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hi
      exact (ih (r y) (hk ▸ hr hy) y rfl).tail ⟨i, c.f_eq_some_iff.2 hy⟩

namespace IsUpperSeminormal

variable {c d : KashiwaraCrystal D B}

theorem zero_le_ε (hc : c.IsUpperSeminormal) (i : ι) (x : B) : 0 ≤ c.ε i x :=
  (isUpperSeminormal_iff.1 hc i x).1

/-- In an upper seminormal crystal `eᵢ b = 0` exactly when `εᵢ b = 0`. -/
theorem e_eq_none_iff (hc : c.IsUpperSeminormal) (i : ι) (x : B) :
    c.e i x = none ↔ c.ε i x = 0 :=
  (isUpperSeminormal_iff.1 hc i x).2

/-- In an upper seminormal crystal the values of `εᵢ` are natural numbers. -/
theorem exists_natCast_eq_ε (hc : c.IsUpperSeminormal) (i : ι) (x : B) :
    ∃ n : ℕ, (n : WithBot ℤ) = c.ε i x := by
  have h0 := hc.zero_le_ε i x
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 (ne_bot_of_le_ne_bot WithBot.zero_ne_bot h0)
  rw [← ha] at h0 ⊢
  lift a to ℕ using mod_cast h0
  exact ⟨a, by norm_cast⟩

/-- In an upper seminormal crystal every `eᵢ`-string stops. -/
theorem exists_iterate_e_eq_none (hc : c.IsUpperSeminormal) (i : ι) (x : B) :
    ∃ n, Option.iterate (c.e i) n x = none :=
  Option.exists_iterate_eq_none_of_isSome_iff fun n => hc.isSome_iterate_e_iff i n x

/-- **An upper seminormal crystal is determined by its weights and its raising operators.** -/
theorem ext (hc : c.IsUpperSeminormal) (hd : d.IsUpperSeminormal) (hwt : c.wt = d.wt)
    (he : c.e = d.e) : c = d := by
  refine KashiwaraCrystal.ext hwt he (funext₂ fun i x => ?_)
  have key (n : ℕ) : (n : WithBot ℤ) ≤ c.ε i x ↔ (n : WithBot ℤ) ≤ d.ε i x := by
    rw [← hc.isSome_iterate_e_iff, ← hd.isSome_iterate_e_iff, he]
  obtain ⟨m, hm⟩ := hc.exists_natCast_eq_ε i x
  obtain ⟨n, hn⟩ := hd.exists_natCast_eq_ε i x
  exact le_antisymm (hm ▸ (key m).1 hm.le) (hn ▸ (key n).2 hn.le)

/-- **Generation by lowering operators**, in terms of the string functions: if the raising operators
of an upper seminormal crystal lower a function `r` with values in the natural numbers, and `u` is
the only element with all `εᵢ = 0`, then every element is obtained from `u` by lowering
operators. -/
theorem reflTransGen_f (hc : c.IsUpperSeminormal) {r : B → ℕ}
    (hr : ∀ {i x y}, c.e i x = some y → r y < r x) {u : B}
    (hu : ∀ x, (∀ i, c.ε i x = 0) → x = u) (x : B) :
    Relation.ReflTransGen (fun x y => ∃ i, c.f i x = some y) u x :=
  KashiwaraCrystal.reflTransGen_f hr
    (fun x hx => hu x fun i => (hc.e_eq_none_iff i x).1 (hx i)) x

end IsUpperSeminormal

/-! ### The crystal of a set with locally nilpotent raising operators -/

section OfLocallyNilpotent

variable (wt : B → X) (e f : ι → B → Option B) (hfe : ∀ i x y, f i x = some y ↔ e i y = some x)
  (hwt : ∀ i x y, e i x = some y → wt y = wt x + D.root i)
  (hnil : ∀ i x, ∃ n, Option.iterate (e i) n x = none)

/-- **The upper seminormal crystal with given weights and operators.** The operators `eᵢ` and `fᵢ`
are partial inverses, `eᵢ` adds the simple root `αᵢ` to the weight, and every `eᵢ`-string stops. The
string functions are `εᵢ b = max {n : eᵢⁿ b ≠ 0}` and `φᵢ b = εᵢ b + ⟨wt b, hᵢ⟩`. -/
noncomputable def ofLocallyNilpotent : KashiwaraCrystal D B where
  wt := wt
  e := e
  f := f
  ε i x := ((Option.iterateLength (e i) (hnil i) x : ℤ) : WithBot ℤ)
  φ i x := ((Option.iterateLength (e i) (hnil i) x + D.pairing (wt x) (D.coroot i) : ℤ) : WithBot ℤ)
  φ_eq_ε_add _ _ := WithBot.coe_add _ _
  f_eq_some_iff := hfe _ _ _
  wt_of_e_eq_some := hwt _ _ _
  ε_of_e_eq_some {i x y} h := by
    rw [← Option.iterateLength_add_one (hnil i) h]
    norm_cast
  e_eq_none_of_ε_eq_bot h := absurd h WithBot.coe_ne_bot

@[simp]
theorem ofLocallyNilpotent_wt (x : B) : (ofLocallyNilpotent wt e f hfe hwt hnil).wt x = wt x :=
  (rfl)

@[simp]
theorem ofLocallyNilpotent_e (i : ι) (x : B) :
    (ofLocallyNilpotent wt e f hfe hwt hnil).e i x = e i x := (rfl)

@[simp]
theorem ofLocallyNilpotent_f (i : ι) (x : B) :
    (ofLocallyNilpotent wt e f hfe hwt hnil).f i x = f i x := (rfl)

@[simp]
theorem ofLocallyNilpotent_ε (i : ι) (x : B) : (ofLocallyNilpotent wt e f hfe hwt hnil).ε i x =
    ((Option.iterateLength (e i) (hnil i) x : ℤ) : WithBot ℤ) := (rfl)

@[simp]
theorem ofLocallyNilpotent_φ (i : ι) (x : B) : (ofLocallyNilpotent wt e f hfe hwt hnil).φ i x =
    ((Option.iterateLength (e i) (hnil i) x + D.pairing (wt x) (D.coroot i) : ℤ) : WithBot ℤ) :=
  (rfl)

/-- The crystal `ofLocallyNilpotent` is upper seminormal. -/
theorem isUpperSeminormal_ofLocallyNilpotent :
    (ofLocallyNilpotent wt e f hfe hwt hnil).IsUpperSeminormal := by
  refine ⟨fun i n x => (Option.isSome_iterate_iff_le_iterateLength (hnil i) n x).trans ?_⟩
  rw [ofLocallyNilpotent_ε]
  norm_cast

end OfLocallyNilpotent

/-- **Every upper seminormal crystal is the one constructed from its weights and operators.** -/
theorem IsUpperSeminormal.eq_ofLocallyNilpotent {c : KashiwaraCrystal D B}
    (hc : c.IsUpperSeminormal) :
    c = ofLocallyNilpotent c.wt c.e c.f (fun _ _ _ => c.f_eq_some_iff)
      (fun _ _ _ => c.wt_of_e_eq_some) hc.exists_iterate_e_eq_none :=
  hc.ext (isUpperSeminormal_ofLocallyNilpotent ..) (by ext; simp) (by ext; simp)

/-- In an upper seminormal crystal `εᵢ` is the length of the `eᵢ`-string. -/
theorem IsUpperSeminormal.ε_eq_iterateLength {c : KashiwaraCrystal D B}
    (hc : c.IsUpperSeminormal) (i : ι) (x : B) :
    c.ε i x =
      ((Option.iterateLength (c.e i) (hc.exists_iterate_e_eq_none i) x : ℤ) : WithBot ℤ) := by
  conv_lhs => rw [hc.eq_ofLocallyNilpotent]
  exact ofLocallyNilpotent_ε ..

end KashiwaraCrystal

end TauCeti
