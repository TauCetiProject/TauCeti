/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
public import TauCeti.Data.Option.Iterate

/-!
# Kashiwara crystals over a Cartan datum

Fix a symmetrizable Cartan datum `D : CartanDatum ι X Y`, with simple roots `αᵢ = D.root i ∈ X`,
simple coroots `hᵢ = D.coroot i ∈ Y` and pairing `⟨λ, hᵢ⟩ = D.pairing λ hᵢ`. A *crystal* over `D`
in Kashiwara's sense is a type `B` with a weight map `wt : B → X`, string functions
`εᵢ, φᵢ : B → ℤ ∪ {−∞}` (here `WithBot ℤ`) and raising and lowering operators
`eᵢ, fᵢ : B → B ∪ {0}` (Kashiwara's operators, usually written with a tilde; here
`B → Option B`, with `none` playing the role of `0`), such that

* `φᵢ b = εᵢ b + ⟨wt b, hᵢ⟩`;
* if `eᵢ b = b'` then `wt b' = wt b + αᵢ` and `εᵢ b' = εᵢ b − 1`;
* `fᵢ b = b'` if and only if `eᵢ b' = b`;
* if `εᵢ b = −∞` then `eᵢ b = 0`.

The remaining axioms of Kashiwara's list (the shifts of `φᵢ` along `eᵢ`, the shifts of `wt`,
`εᵢ` and `φᵢ` along `fᵢ`, and `eᵢ b = fᵢ b = 0` when `φᵢ b = −∞`) follow from these and are
proved below.

Unlike `TauCeti.NormalCrystal`, the string functions are not required to measure the lengths of
the `eᵢ`- and `fᵢ`-strings, and they may take the value `−∞`. This generality is needed for the
crystals `T_λ` (`TauCeti.KashiwaraCrystal.ofWeight`) and `Bᵢ`
(`TauCeti.KashiwaraCrystal.elementary`), which are not seminormal, and for the crystal `B(∞)`.

A crystal records `φᵢ` and `fᵢ` as data, but `TauCeti.KashiwaraCrystal.ext` shows that it is
determined by `wt`, `eᵢ` and `εᵢ`.

## Main definitions

* `TauCeti.KashiwaraCrystal D B`: a crystal structure over `D` on the type `B`.
* `TauCeti.KashiwaraCrystal.transport`: the transport of a crystal along a bijection.
* `TauCeti.KashiwaraCrystal.ofWeight`: the one-element crystal `T_λ = {t_λ}` of weight `λ`, with
  `εᵢ = φᵢ = −∞` and `eᵢ = fᵢ = 0`.
* `TauCeti.KashiwaraCrystal.trivial`: the one-element crystal of weight `0` with `εᵢ = φᵢ = 0`.
* `TauCeti.KashiwaraCrystal.elementary`: the elementary crystal `Bᵢ = {bᵢ(n) : n ∈ ℤ}`, with
  `wt bᵢ(n) = n αᵢ`, `εᵢ bᵢ(n) = −n`, `φᵢ bᵢ(n) = n`, `eᵢ bᵢ(n) = bᵢ(n + 1)` and
  `fᵢ bᵢ(n) = bᵢ(n − 1)`, and `εⱼ = φⱼ = −∞`, `eⱼ = fⱼ = 0` for `j ≠ i`.
* `TauCeti.KashiwaraCrystal.equivWeight`: over a datum with empty index set, a crystal is a set with
  a weight map.

## Main results

* `TauCeti.KashiwaraCrystal.ext`: a crystal is determined by `wt`, `eᵢ` and `εᵢ`.
* `TauCeti.KashiwaraCrystal.wt_of_f_eq_some`, `TauCeti.KashiwaraCrystal.ε_of_f_eq_some`,
  `TauCeti.KashiwaraCrystal.φ_of_e_eq_some`, `TauCeti.KashiwaraCrystal.φ_of_f_eq_some`: the
  shifts of weights and string functions along the root operators.
* `TauCeti.KashiwaraCrystal.wt_of_iterate_e_eq_some`,
  `TauCeti.KashiwaraCrystal.wt_of_iterate_f_eq_some`: the shifts of weights along their iterates.
* `TauCeti.KashiwaraCrystal.iterate_e_eq_some_iff`: `eᵢⁿ` and `fᵢⁿ` are partial inverses.
* `TauCeti.KashiwaraCrystal.φ_of_iterate_f_eq_some`,
  `TauCeti.KashiwaraCrystal.ε_of_iterate_f_eq_some`: the string functions along `fᵢⁿ`.
* `TauCeti.KashiwaraCrystal.e_eq_none_of_φ_eq_bot`,
  `TauCeti.KashiwaraCrystal.f_eq_none_of_φ_eq_bot`: the root operators vanish where `φᵢ = −∞`.
* `TauCeti.KashiwaraCrystal.e_ne_some_self`, `TauCeti.KashiwaraCrystal.f_ne_some_self`: no root
  operator fixes an element.
* `TauCeti.KashiwaraCrystal.reflTransGen_f`: if only one element is sent to `0` by every raising
  operator, and the raising operators lower a function with values in the natural numbers, then
  every element is obtained from that one by lowering operators.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.2, (7.1)–(7.5), and
  Examples 7.3–7.4.
-/

public section

namespace TauCeti

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- A **crystal** over the Cartan datum `D` in Kashiwara's sense, on the type `B`: a weight map
`wt`, raising and lowering operators `e i`, `f i` (the value `none` standing for Kashiwara's `0`)
and string functions `ε i`, `φ i` with values in `ℤ ∪ {−∞}`, such that `φᵢ = εᵢ + ⟨wt, hᵢ⟩`,
raising adds `αᵢ` to the weight and lowers `εᵢ` by one, `f i` is the partial inverse of `e i`,
and `e i` vanishes where `εᵢ = −∞`. -/
structure KashiwaraCrystal (B : Type*) where
  /-- The weight map. -/
  wt : B → X
  /-- The raising operator `eᵢ`. -/
  e : ι → B → Option B
  /-- The lowering operator `fᵢ`. -/
  f : ι → B → Option B
  /-- The string function `εᵢ`. -/
  ε : ι → B → WithBot ℤ
  /-- The string function `φᵢ`. -/
  φ : ι → B → WithBot ℤ
  /-- `φᵢ b = εᵢ b + ⟨wt b, hᵢ⟩`. -/
  φ_eq_ε_add (i : ι) (x : B) : φ i x = ε i x + (D.pairing (wt x) (D.coroot i) : WithBot ℤ)
  /-- Lowering and raising are partial inverses. -/
  f_eq_some_iff {i : ι} {x y : B} : f i x = some y ↔ e i y = some x
  /-- Raising adds the simple root to the weight. -/
  wt_of_e_eq_some {i : ι} {x y : B} : e i x = some y → wt y = wt x + D.root i
  /-- Raising lowers `εᵢ` by one. -/
  ε_of_e_eq_some {i : ι} {x y : B} : e i x = some y → ε i y + 1 = ε i x
  /-- Raising vanishes where `εᵢ = −∞`. -/
  e_eq_none_of_ε_eq_bot {i : ι} {x : B} : ε i x = ⊥ → e i x = none

namespace KashiwaraCrystal

variable {D} {B B' : Type*}

section Basic

variable (c : KashiwaraCrystal D B) {i : ι} {x y : B}

theorem e_eq_some_iff : c.e i x = some y ↔ c.f i y = some x :=
  c.f_eq_some_iff.symm

/-- Lowering subtracts the simple root from the weight. -/
theorem wt_of_f_eq_some (h : c.f i x = some y) : c.wt y = c.wt x - D.root i := by
  rw [c.wt_of_e_eq_some (c.f_eq_some_iff.1 h), add_sub_cancel_right]

/-- Raising `n` times adds `n` times the simple root to the weight. -/
theorem wt_of_iterate_e_eq_some {n : ℕ} (h : Option.iterate (c.e i) n x = some y) :
    c.wt y = c.wt x + n • D.root i :=
  Option.eq_add_nsmul_of_iterate_eq_some (fun _ _ => c.wt_of_e_eq_some) h

/-- Lowering `n` times subtracts `n` times the simple root from the weight. -/
theorem wt_of_iterate_f_eq_some {n : ℕ} (h : Option.iterate (c.f i) n x = some y) :
    c.wt y = c.wt x - n • D.root i :=
  eq_sub_of_add_eq (c.wt_of_iterate_e_eq_some
    ((Option.iterate_eq_some_iff_iterate_eq_some fun _ _ => c.f_eq_some_iff).1 h)).symm

/-- Lowering raises `εᵢ` by one. -/
theorem ε_of_f_eq_some (h : c.f i x = some y) : c.ε i y = c.ε i x + 1 :=
  (c.ε_of_e_eq_some (c.f_eq_some_iff.1 h)).symm

/-- Raising is defined only where `εᵢ` is finite. -/
theorem ε_ne_bot_of_e_eq_some (h : c.e i x = some y) : c.ε i x ≠ ⊥ :=
  fun hx => by simp [c.e_eq_none_of_ε_eq_bot hx] at h

/-- Lowering is defined only where `εᵢ` is finite. -/
theorem ε_ne_bot_of_f_eq_some (h : c.f i x = some y) : c.ε i x ≠ ⊥ := by
  intro hx
  have := c.ε_ne_bot_of_e_eq_some (c.f_eq_some_iff.1 h)
  rw [← c.ε_of_e_eq_some (c.f_eq_some_iff.1 h), hx] at this
  exact this rfl

/-- Lowering vanishes where `εᵢ = −∞`. -/
theorem f_eq_none_of_ε_eq_bot (hx : c.ε i x = ⊥) : c.f i x = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h => c.ε_ne_bot_of_f_eq_some h hx

theorem φ_eq_bot_iff : c.φ i x = ⊥ ↔ c.ε i x = ⊥ := by
  simp [c.φ_eq_ε_add]

/-- If `fᵢ x = y`, then `φᵢ y` is finite. -/
theorem φ_ne_bot_of_f_eq_some (h : c.f i x = some y) : c.φ i y ≠ ⊥ :=
  mt c.φ_eq_bot_iff.1 (c.ε_ne_bot_of_e_eq_some (c.f_eq_some_iff.1 h))

/-- Raising vanishes where `φᵢ = −∞`. -/
theorem e_eq_none_of_φ_eq_bot (hx : c.φ i x = ⊥) : c.e i x = none :=
  c.e_eq_none_of_ε_eq_bot (c.φ_eq_bot_iff.1 hx)

/-- Lowering vanishes where `φᵢ = −∞`. -/
theorem f_eq_none_of_φ_eq_bot (hx : c.φ i x = ⊥) : c.f i x = none :=
  c.f_eq_none_of_ε_eq_bot (c.φ_eq_bot_iff.1 hx)

/-- Raising raises `φᵢ` by one. -/
theorem φ_of_e_eq_some (h : c.e i x = some y) : c.φ i y = c.φ i x + 1 := by
  rw [c.φ_eq_ε_add, c.φ_eq_ε_add, c.wt_of_e_eq_some h, ← c.ε_of_e_eq_some h,
    D.pairing_add_root_coroot_self]
  induction c.ε i y using WithBot.recBotCoe with
  | bot => simp
  | coe n => norm_cast; omega

/-- Lowering lowers `φᵢ` by one. -/
theorem φ_of_f_eq_some (h : c.f i x = some y) : c.φ i y + 1 = c.φ i x :=
  (c.φ_of_e_eq_some (c.f_eq_some_iff.1 h)).symm

/-- If `εᵢ` has no negative values, then `eᵢ x` is not defined when `εᵢ x = 0`. -/
theorem e_eq_none_of_ε_eq_zero (h : ∀ y, 0 ≤ c.ε i y) (hx : c.ε i x = 0) : c.e i x = none :=
  Option.eq_none_iff_forall_ne_some.2 fun y hy =>
    (zero_lt_one.trans_le (le_add_of_nonneg_left (h y))).ne' ((c.ε_of_e_eq_some hy).trans hx)

/-- If `φᵢ` has no negative values, then `fᵢ x` is not defined when `φᵢ x = 0`. -/
theorem f_eq_none_of_φ_eq_zero (h : ∀ y, 0 ≤ c.φ i y) (hx : c.φ i x = 0) : c.f i x = none :=
  Option.eq_none_iff_forall_ne_some.2 fun y hy =>
    (zero_lt_one.trans_le (le_add_of_nonneg_left (h y))).ne' ((c.φ_of_f_eq_some hy).trans hx)

/-- No raising operator fixes an element, since it changes the weight by a simple root. -/
theorem e_ne_some_self : c.e i x ≠ some x := fun h =>
  D.linearIndependent_root.ne_zero i (by simpa using c.wt_of_e_eq_some h)

/-- No lowering operator fixes an element. -/
theorem f_ne_some_self : c.f i x ≠ some x :=
  fun h => c.e_ne_some_self (c.f_eq_some_iff.1 h)

/-- **A crystal is determined by its weight map, its raising operators and its string functions
`εᵢ`.** -/
@[ext]
theorem ext {c d : KashiwaraCrystal D B} (hwt : c.wt = d.wt) (he : c.e = d.e) (hε : c.ε = d.ε) :
    c = d := by
  have hφ : c.φ = d.φ := funext₂ fun i x => by rw [c.φ_eq_ε_add, d.φ_eq_ε_add, hwt, hε]
  have hf : c.f = d.f := funext₂ fun i x => Option.ext fun y => by
    rw [c.f_eq_some_iff, d.f_eq_some_iff, he]
  cases c; cases d
  simp_all

/-- Powers of `eᵢ` and `fᵢ` are partial inverses. -/
theorem iterate_e_eq_some_iff {n : ℕ} {x y : B} :
    Option.iterate (c.e i) n x = some y ↔ Option.iterate (c.f i) n y = some x :=
  Option.iterate_eq_some_iff_iterate_eq_some fun _ _ => c.e_eq_some_iff

/-- If `fᵢⁿ x = y` then `φᵢ y + n = φᵢ x`. -/
theorem φ_of_iterate_f_eq_some {n : ℕ} {x y : B} (h : Option.iterate (c.f i) n x = some y) :
    c.φ i y + (n : WithBot ℤ) = c.φ i x := by
  rw [Option.eq_add_nsmul_of_iterate_eq_some (fun _ _ => c.φ_of_e_eq_some)
    (c.iterate_e_eq_some_iff.2 h), nsmul_one]

/-- If `fᵢⁿ x = y` then `εᵢ y = εᵢ x + n`. -/
theorem ε_of_iterate_f_eq_some {n : ℕ} {x y : B} (h : Option.iterate (c.f i) n x = some y) :
    c.ε i y = c.ε i x + (n : WithBot ℤ) := by
  rw [Option.eq_add_nsmul_of_iterate_eq_some (fun _ _ => c.ε_of_f_eq_some) h, nsmul_one]

/-- If `fᵢᵃ u = v`, `0 ≤ εᵢ u`, and `εᵢ v = 0` or `φᵢ v = 0`, then `a = 0` or `φᵢ u = a`. -/
theorem eq_zero_or_φ_eq_of_iterate_f_eq_some {u v : B} {a : ℕ} (hu : 0 ≤ c.ε i u)
    (hv : c.ε i v = 0 ∨ c.φ i v = 0) (h : Option.iterate (c.f i) a u = some v) :
    a = 0 ∨ c.φ i u = a := by
  rcases hv with hv | hv
  · have hle : (a : WithBot ℤ) ≤ 0 := by
      rw [← hv, c.ε_of_iterate_f_eq_some h]
      exact le_add_of_nonneg_left hu
    exact Or.inl (Nat.le_zero.1 (by exact_mod_cast hle))
  · exact Or.inr (by rw [← c.φ_of_iterate_f_eq_some h, hv, zero_add])

/-- If `eᵢᵃ u = v`, `0 ≤ φᵢ u`, and `εᵢ v = 0` or `φᵢ v = 0`, then `a = 0` or `εᵢ u = a`. -/
theorem eq_zero_or_ε_eq_of_iterate_e_eq_some {u v : B} {a : ℕ} (hu : 0 ≤ c.φ i u)
    (hv : c.ε i v = 0 ∨ c.φ i v = 0) (h : Option.iterate (c.e i) a u = some v) :
    a = 0 ∨ c.ε i u = a := by
  rw [c.iterate_e_eq_some_iff] at h
  rcases hv with hv | hv
  · exact Or.inr (by rw [c.ε_of_iterate_f_eq_some h, hv, zero_add])
  · have hle : (a : WithBot ℤ) ≤ 0 := by
      rw [← hv, ← c.φ_of_iterate_f_eq_some h]
      exact le_add_of_nonneg_left hu
    exact Or.inl (Nat.le_zero.1 (by exact_mod_cast hle))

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

end Basic

/-! ### Transport along a bijection -/

section Transport

variable (c : KashiwaraCrystal D B) (σ : B ≃ B')

/-- The **transport** of a crystal along a bijection `σ : B ≃ B'`: the crystal on `B'` for which
`σ` preserves weights and string functions and commutes with the root operators. -/
def transport : KashiwaraCrystal D B' where
  wt y := c.wt (σ.symm y)
  e i y := (c.e i (σ.symm y)).map σ
  f i y := (c.f i (σ.symm y)).map σ
  ε i y := c.ε i (σ.symm y)
  φ i y := c.φ i (σ.symm y)
  φ_eq_ε_add i y := c.φ_eq_ε_add i (σ.symm y)
  f_eq_some_iff {i x y} := by
    simp only [Option.map_eq_some_iff, ← Equiv.eq_symm_apply, exists_eq_right, c.f_eq_some_iff]
  wt_of_e_eq_some {i x y} h := by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Equiv.symm_apply_apply, c.wt_of_e_eq_some hz]
  ε_of_e_eq_some {i x y} h := by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Equiv.symm_apply_apply, c.ε_of_e_eq_some hz]
  e_eq_none_of_ε_eq_bot {i x} h := by
    rw [c.e_eq_none_of_ε_eq_bot h, Option.map_none]

@[simp]
theorem transport_wt (y : B') : (c.transport σ).wt y = c.wt (σ.symm y) := (rfl)

@[simp]
theorem transport_e (i : ι) (y : B') : (c.transport σ).e i y = (c.e i (σ.symm y)).map σ := (rfl)

@[simp]
theorem transport_f (i : ι) (y : B') : (c.transport σ).f i y = (c.f i (σ.symm y)).map σ := (rfl)

@[simp]
theorem transport_ε (i : ι) (y : B') : (c.transport σ).ε i y = c.ε i (σ.symm y) := (rfl)

@[simp]
theorem transport_φ (i : ι) (y : B') : (c.transport σ).φ i y = c.φ i (σ.symm y) := (rfl)

@[simp]
theorem transport_refl : c.transport (Equiv.refl B) = c := by
  ext <;> simp

theorem transport_trans {B'' : Type*} (τ : B' ≃ B'') :
    c.transport (σ.trans τ) = (c.transport σ).transport τ := by
  ext <;> simp [Option.map_map]

end Transport

/-! ### The crystals `T_λ` -/

section OfWeight

variable (D) (μ : X)

/-- The crystal `T_λ = {t_λ}` of a weight `λ` (Kashiwara's Example 7.3): one element of weight `λ`,
with `εᵢ = φᵢ = −∞` and `eᵢ = fᵢ = 0`. It is not seminormal. -/
def ofWeight : KashiwaraCrystal D Unit where
  wt _ := μ
  e _ _ := none
  f _ _ := none
  ε _ _ := ⊥
  φ _ _ := ⊥
  φ_eq_ε_add _ _ := (WithBot.bot_add _).symm
  f_eq_some_iff := by simp
  wt_of_e_eq_some h := by simp at h
  ε_of_e_eq_some h := by simp at h
  e_eq_none_of_ε_eq_bot _ := rfl

@[simp]
theorem ofWeight_wt (x : Unit) : (ofWeight D μ).wt x = μ := (rfl)

@[simp]
theorem ofWeight_e (i : ι) (x : Unit) : (ofWeight D μ).e i x = none := (rfl)

@[simp]
theorem ofWeight_f (i : ι) (x : Unit) : (ofWeight D μ).f i x = none := (rfl)

@[simp]
theorem ofWeight_ε (i : ι) (x : Unit) : (ofWeight D μ).ε i x = ⊥ := (rfl)

@[simp]
theorem ofWeight_φ (i : ι) (x : Unit) : (ofWeight D μ).φ i x = ⊥ := (rfl)

end OfWeight

/-! ### The trivial crystal -/

variable (D) in
/-- The **trivial crystal**: one element of weight `0` with `εᵢ = φᵢ = 0`, killed by all root
operators. It is seminormal, unlike `TauCeti.KashiwaraCrystal.ofWeight D 0` when the index type is
nonempty. -/
def trivial : KashiwaraCrystal D Unit where
  wt _ := 0
  e _ _ := none
  f _ _ := none
  ε _ _ := 0
  φ _ _ := 0
  φ_eq_ε_add _ _ := by simp
  f_eq_some_iff := by simp
  wt_of_e_eq_some := by simp
  ε_of_e_eq_some := by simp
  e_eq_none_of_ε_eq_bot := by simp

section Trivial

variable (i : ι) (x : Unit)

@[simp] theorem trivial_wt : (trivial D).wt x = 0 := (rfl)

@[simp] theorem trivial_e : (trivial D).e i x = none := (rfl)

@[simp] theorem trivial_f : (trivial D).f i x = none := (rfl)

@[simp] theorem trivial_ε : (trivial D).ε i x = 0 := (rfl)

@[simp] theorem trivial_φ : (trivial D).φ i x = 0 := (rfl)

end Trivial

/-! ### The elementary crystals `Bᵢ` -/

section Elementary

variable (D) [DecidableEq ι] (i : ι)

/-- The **elementary crystal** `Bᵢ = {bᵢ(n) : n ∈ ℤ}` (Kashiwara's Example 7.4), with `bᵢ(n)`
represented by `n : ℤ`: `wt bᵢ(n) = n αᵢ`, `εᵢ bᵢ(n) = −n`, `φᵢ bᵢ(n) = n`,
`eᵢ bᵢ(n) = bᵢ(n + 1)` and `fᵢ bᵢ(n) = bᵢ(n − 1)`, while for `j ≠ i`, `εⱼ = φⱼ = −∞` and
`eⱼ = fⱼ = 0`. It is not seminormal: its `eᵢ`-strings are infinite. -/
def elementary : KashiwaraCrystal D ℤ where
  wt n := n • D.root i
  e j n := if j = i then some (n + 1) else none
  f j n := if j = i then some (n - 1) else none
  ε j n := if j = i then ((-n : ℤ) : WithBot ℤ) else ⊥
  φ j n := if j = i then ((n : ℤ) : WithBot ℤ) else ⊥
  φ_eq_ε_add j n := by
    split_ifs with hj
    · subst hj
      rw [map_zsmul, LinearMap.smul_apply, D.pairing_root_coroot_self, smul_eq_mul]
      norm_cast
      omega
    · rfl
  f_eq_some_iff {j m n} := by
    split_ifs
    · simp only [Option.some.injEq]
      omega
    · simp
  wt_of_e_eq_some {j m n} h := by
    split_ifs at h with hj
    · cases hj
      cases h
      rw [add_smul, one_smul]
  ε_of_e_eq_some {j m n} h := by
    split_ifs at h with hj
    · cases h
      simp only [hj, ↓reduceIte]
      norm_cast
      omega
  e_eq_none_of_ε_eq_bot {j n} h := by
    split_ifs at h ⊢ with hj
    · exact absurd h (WithBot.coe_ne_bot)
    · rfl

variable {i}

@[simp]
theorem elementary_wt (n : ℤ) : (elementary D i).wt n = n • D.root i := (rfl)

@[simp]
theorem elementary_e_self (n : ℤ) : (elementary D i).e i n = some (n + 1) := by simp [elementary]

@[simp]
theorem elementary_f_self (n : ℤ) : (elementary D i).f i n = some (n - 1) := by simp [elementary]

@[simp]
theorem elementary_ε_self (n : ℤ) : (elementary D i).ε i n = ((-n : ℤ) : WithBot ℤ) := by
  simp [elementary]

@[simp]
theorem elementary_φ_self (n : ℤ) : (elementary D i).φ i n = (n : WithBot ℤ) := by simp [elementary]

variable {j : ι}

@[simp]
theorem elementary_e_of_ne (hj : j ≠ i) (n : ℤ) : (elementary D i).e j n = none := by
  simp [elementary, hj]

@[simp]
theorem elementary_f_of_ne (hj : j ≠ i) (n : ℤ) : (elementary D i).f j n = none := by
  simp [elementary, hj]

@[simp]
theorem elementary_ε_of_ne (hj : j ≠ i) (n : ℤ) : (elementary D i).ε j n = ⊥ := by
  simp [elementary, hj]

@[simp]
theorem elementary_φ_of_ne (hj : j ≠ i) (n : ℤ) : (elementary D i).φ j n = ⊥ := by
  simp [elementary, hj]

end Elementary

/-! ### Crystals over a datum with no simple root -/

section IsEmpty

variable (D) [IsEmpty ι] (B : Type*)

/-- Over a Cartan datum with empty index set, a crystal is a set with a weight map. -/
def equivWeight : KashiwaraCrystal D B ≃ (B → X) where
  toFun c := c.wt
  invFun wt :=
    { wt := wt
      e := isEmptyElim
      f := isEmptyElim
      ε := isEmptyElim
      φ := isEmptyElim
      φ_eq_ε_add := isEmptyElim
      f_eq_some_iff := fun {i} => isEmptyElim i
      wt_of_e_eq_some := fun {i} => isEmptyElim i
      ε_of_e_eq_some := fun {i} => isEmptyElim i
      e_eq_none_of_ε_eq_bot := fun {i} => isEmptyElim i }
  left_inv _ := KashiwaraCrystal.ext rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  right_inv _ := rfl

@[simp]
theorem equivWeight_apply (c : KashiwaraCrystal D B) : equivWeight D B c = c.wt := (rfl)

@[simp]
theorem equivWeight_symm_wt (wt : B → X) : ((equivWeight D B).symm wt).wt = wt := (rfl)

end IsEmpty

end KashiwaraCrystal

end TauCeti
