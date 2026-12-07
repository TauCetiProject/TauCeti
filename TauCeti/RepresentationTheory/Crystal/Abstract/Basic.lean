/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Order.WithBot
public import TauCeti.Data.Option.Iterate

/-!
# Abstract crystals over a root-coroot datum

Fix a family of simple roots `α : ι → X` in an additive group `X` and simple coroots
`h : ι → X →ₗ[ℤ] ℤ`. An *abstract crystal* over `(α, h)` (Kashiwara, Banff §7.2) is a type `B`
equipped with a weight map `wt : B → X`, partial raising and lowering operators
`e i, f i : B → Option B` (with `none` standing for `0`), and string-length functions
`ε i, φ i : B → WithBot ℤ` (taking values in `ℤ ∪ {-∞}`) satisfying:

* `φ i x = ε i x + h i (wt x)`;
* `f i x = some y ↔ e i y = some x`;
* if `e i x = some y`, then `wt y = wt x + α i`, `ε i y + 1 = ε i x`, and `φ i y = φ i x + 1`;
* if `φ i x = ⊥`, then `e i x = none` and `f i x = none`.

This generalizes `TauCeti.NormalCrystal` in two directions: the string functions may take negative
integer values or `-∞` (`⊥`), and the pairing `h i` is not required to come from a Mathlib
`RootDatum` (so affine and indefinite Cartan data are included). Seminormal crystals
(`TauCeti.AbstractCrystal.IsSeminormal`) are the abstract crystals whose `ε i x` and `φ i x` are
nonnegative integers measuring the exact lengths of the `e i`- and `f i`-strings through `x`.

## Main definitions

* `TauCeti.AbstractCrystal`: an abstract crystal over `(α, h)`.
* `TauCeti.AbstractCrystal.dual`: the reversed crystal `B^∨`, exchanging `e` with `f`, `ε` with `φ`,
  and negating weights.
* `TauCeti.AbstractCrystal.eIter`, `TauCeti.AbstractCrystal.fIter`: iterated root operators.
* `TauCeti.AbstractCrystal.IsSeminormal`: seminormality of an abstract crystal.
* `TauCeti.AbstractCrystal.ofIsEmpty`: the canonical crystal over an empty index set.

## Main results

* `TauCeti.AbstractCrystal.ext`: an abstract crystal is determined by `wt`, `e`, and `ε`.
* `TauCeti.AbstractCrystal.e_ne_some_self`, `TauCeti.AbstractCrystal.f_ne_some_self`: no root
  operator fixes an element.
* `TauCeti.AbstractCrystal.IsSeminormal.isSome_eIter_iff`,
  `TauCeti.AbstractCrystal.IsSeminormal.isSome_fIter_iff`: in a seminormal crystal, `ε` and `φ`
  equal the lengths of the raising and lowering strings.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.2, §7.4.
-/

public section

namespace TauCeti

universe u v x₁

variable {ι : Type u} {X : Type v} [AddCommGroup X] (α : ι → X) (h : ι → X →ₗ[ℤ] ℤ)

/-- An **abstract crystal** over simple roots `α : ι → X` and simple coroots `h : ι → X →ₗ[ℤ] ℤ`
(Kashiwara, Banff §7.2): a weight map `wt : B → X`, partial raising and lowering operators
`e i, f i : B → Option B` (with `none` representing `0`), and `ℤ ∪ {-∞}`-valued functions
`ε i, φ i : B → WithBot ℤ`. -/
structure AbstractCrystal (B : Type x₁) where
  /-- The weight map. -/
  wt : B → X
  /-- The raising operator attached to a simple root. -/
  e : ι → B → Option B
  /-- The lowering operator attached to a simple root. -/
  f : ι → B → Option B
  /-- The `ε`-function with values in `ℤ ∪ {-∞}`. -/
  ε : ι → B → WithBot ℤ
  /-- The `φ`-function with values in `ℤ ∪ {-∞}`. -/
  φ : ι → B → WithBot ℤ
  /-- The relation `φ i x = ε i x + ⟨hᵢ, wt x⟩`. -/
  φ_eq (i : ι) (x : B) : φ i x = ε i x + (h i (wt x) : ℤ)
  /-- Lowering and raising are partial inverses. -/
  f_eq_some_iff {i : ι} {x y : B} : f i x = some y ↔ e i y = some x
  /-- Raising adds the simple root to the weight. -/
  wt_of_e_eq_some {i : ι} {x y : B} : e i x = some y → wt y = wt x + α i
  /-- Raising decreases `ε i` by `1`. -/
  ε_of_e_eq_some {i : ι} {x y : B} : e i x = some y → ε i y + 1 = ε i x
  /-- Raising increases `φ i` by `1`. -/
  φ_of_e_eq_some {i : ι} {x y : B} : e i x = some y → φ i y = φ i x + 1
  /-- Both operators vanish where `φ i = -∞`. -/
  e_eq_none_of_φ_eq_bot {i : ι} {x : B} : φ i x = ⊥ → e i x = none
  /-- Lowering vanishes where `φ i = -∞`. -/
  f_eq_none_of_φ_eq_bot {i : ι} {x : B} : φ i x = ⊥ → f i x = none

namespace AbstractCrystal

variable {α h} {B : Type x₁}

section Basic

variable (c : AbstractCrystal α h B) {i : ι} {x y : B}

theorem e_eq_some_iff : c.e i x = some y ↔ c.f i y = some x :=
  c.f_eq_some_iff.symm

@[simp]
theorem φ_eq_bot_iff : c.φ i x = ⊥ ↔ c.ε i x = ⊥ := by
  rw [c.φ_eq, WithBot.add_coe_eq_bot_iff]

theorem e_eq_none_of_ε_eq_bot (hε : c.ε i x = ⊥) : c.e i x = none :=
  c.e_eq_none_of_φ_eq_bot (c.φ_eq_bot_iff.mpr hε)

theorem f_eq_none_of_ε_eq_bot (hε : c.ε i x = ⊥) : c.f i x = none :=
  c.f_eq_none_of_φ_eq_bot (c.φ_eq_bot_iff.mpr hε)

theorem φ_ne_bot_of_e_eq_some (he : c.e i x = some y) : c.φ i x ≠ ⊥ := by
  intro hbot
  simp [c.e_eq_none_of_φ_eq_bot hbot] at he

theorem ε_ne_bot_of_e_eq_some (he : c.e i x = some y) : c.ε i x ≠ ⊥ :=
  mt c.φ_eq_bot_iff.mpr (c.φ_ne_bot_of_e_eq_some he)

theorem φ_ne_bot_of_f_eq_some (hf : c.f i x = some y) : c.φ i x ≠ ⊥ := by
  intro hbot
  simp [c.f_eq_none_of_φ_eq_bot hbot] at hf

theorem ε_ne_bot_of_f_eq_some (hf : c.f i x = some y) : c.ε i x ≠ ⊥ :=
  mt c.φ_eq_bot_iff.mpr (c.φ_ne_bot_of_f_eq_some hf)

/-- Lowering subtracts the simple root from the weight. -/
theorem wt_of_f_eq_some (hf : c.f i x = some y) : c.wt y = c.wt x - α i := by
  rw [c.wt_of_e_eq_some (c.f_eq_some_iff.1 hf), add_sub_cancel_right]

/-- Lowering increases `ε i` by `1`. -/
theorem ε_of_f_eq_some (hf : c.f i x = some y) : c.ε i y = c.ε i x + 1 :=
  (c.ε_of_e_eq_some (c.f_eq_some_iff.1 hf)).symm

/-- Lowering decreases `φ i` by `1`. -/
theorem φ_of_f_eq_some (hf : c.f i x = some y) : c.φ i y + 1 = c.φ i x :=
  (c.φ_of_e_eq_some (c.f_eq_some_iff.1 hf)).symm

/-- No raising operator fixes an element, since `ε i x + 1 ≠ ε i x` when `ε i x ≠ ⊥`. -/
theorem e_ne_some_self : c.e i x ≠ some x := by
  intro he
  have hne := c.ε_ne_bot_of_e_eq_some he
  have hε := c.ε_of_e_eq_some he
  cases hx : c.ε i x with
  | bot => exact hne hx
  | coe a =>
    rw [hx] at hε
    simp only [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj] at hε
    omega

/-- No lowering operator fixes an element. -/
theorem f_ne_some_self : c.f i x ≠ some x :=
  fun hf => c.e_ne_some_self (c.f_eq_some_iff.1 hf)

/-- **An abstract crystal is determined by `wt`, `e`, and `ε`.** -/
@[ext]
theorem ext {c d : AbstractCrystal α h B} (hwt : c.wt = d.wt) (he : c.e = d.e)
    (hε : c.ε = d.ε) : c = d := by
  have hφ : c.φ = d.φ := funext₂ fun i x => by rw [c.φ_eq, d.φ_eq, hwt, hε]
  have hf : c.f = d.f := funext₂ fun i x => by
    cases hcx : c.f i x with
    | none =>
      cases hdx : d.f i x with
      | none => rfl
      | some y =>
        have := c.f_eq_some_iff.mpr (he ▸ d.f_eq_some_iff.mp hdx)
        simp [hcx] at this
    | some y =>
      exact (d.f_eq_some_iff.mpr (he ▸ c.f_eq_some_iff.mp hcx)).symm
  cases c; cases d
  simp_all

end Basic

/-! ### The reversed (dual) crystal -/

section Dual

variable (c : AbstractCrystal α h B)

/-- The **reversed crystal** `B^∨` (Banff §7.4): the same underlying type with raising and
lowering operators and `ε` and `φ` exchanged, and weights negated. -/
def dual : AbstractCrystal α h B where
  wt x := -c.wt x
  e := c.f
  f := c.e
  ε := c.φ
  φ := c.ε
  φ_eq i x := by
    rw [c.φ_eq, map_neg]
    cases c.ε i x <;> simp [← WithBot.coe_add]
  f_eq_some_iff := c.e_eq_some_iff
  wt_of_e_eq_some hf := by rw [c.wt_of_f_eq_some hf, neg_sub, sub_eq_neg_add]
  ε_of_e_eq_some hf := c.φ_of_f_eq_some hf
  φ_of_e_eq_some hf := c.ε_of_f_eq_some hf
  e_eq_none_of_φ_eq_bot hbot := c.f_eq_none_of_ε_eq_bot hbot
  f_eq_none_of_φ_eq_bot hbot := c.e_eq_none_of_ε_eq_bot hbot

@[simp]
theorem dual_wt (x : B) : c.dual.wt x = -c.wt x := (rfl)

@[simp]
theorem dual_e : c.dual.e = c.f := (rfl)

@[simp]
theorem dual_f : c.dual.f = c.e := (rfl)

@[simp]
theorem dual_ε : c.dual.ε = c.φ := (rfl)

@[simp]
theorem dual_φ : c.dual.φ = c.ε := (rfl)

@[simp]
theorem dual_dual : c.dual.dual = c :=
  ext (funext fun _ => by simp) (by simp) (by simp)

end Dual

/-! ### Iterated operators -/

section Iter

variable (c : AbstractCrystal α h B)

/-- The `n`-fold raising operator `e i ^ n`, as a partial map. -/
def eIter (i : ι) : ℕ → B → Option B := Option.iterate (c.e i)

/-- The `n`-fold lowering operator `f i ^ n`, as a partial map. -/
def fIter (i : ι) : ℕ → B → Option B := Option.iterate (c.f i)

variable {i : ι} {n : ℕ} {x y : B}

@[simp]
theorem eIter_zero (x : B) : c.eIter i 0 x = some x :=
  Option.iterate_zero (c.e i) x

theorem eIter_succ (n : ℕ) (x : B) : c.eIter i (n + 1) x = (c.e i x).bind (c.eIter i n) :=
  Option.iterate_succ (c.e i) n x

@[simp]
theorem fIter_zero (x : B) : c.fIter i 0 x = some x :=
  Option.iterate_zero (c.f i) x

theorem fIter_succ (n : ℕ) (x : B) : c.fIter i (n + 1) x = (c.f i x).bind (c.fIter i n) :=
  Option.iterate_succ (c.f i) n x

@[simp]
theorem eIter_one (x : B) : c.eIter i 1 x = c.e i x :=
  Option.iterate_one (c.e i) x

@[simp]
theorem fIter_one (x : B) : c.fIter i 1 x = c.f i x :=
  Option.iterate_one (c.f i) x

theorem eIter_add (m n : ℕ) (x : B) :
    c.eIter i (m + n) x = (c.eIter i m x).bind (c.eIter i n) :=
  Option.iterate_add (c.e i) m n x

theorem fIter_add (m n : ℕ) (x : B) :
    c.fIter i (m + n) x = (c.fIter i m x).bind (c.fIter i n) :=
  Option.iterate_add (c.f i) m n x

theorem eIter_succ' (n : ℕ) (x : B) : c.eIter i (n + 1) x = (c.eIter i n x).bind (c.e i) :=
  Option.iterate_succ' (c.e i) n x

theorem fIter_succ' (n : ℕ) (x : B) : c.fIter i (n + 1) x = (c.fIter i n x).bind (c.f i) :=
  Option.iterate_succ' (c.f i) n x

@[simp]
theorem dual_eIter : c.dual.eIter = c.fIter :=
  funext fun _ => by simp only [eIter, fIter, dual_e]

@[simp]
theorem dual_fIter : c.dual.fIter = c.eIter :=
  funext fun _ => by simp only [eIter, fIter, dual_f]

/-- Iterated raising and lowering are partial inverses. -/
theorem fIter_eq_some_iff : c.fIter i n x = some y ↔ c.eIter i n y = some x := by
  induction n generalizing x y with
  | zero => simp [eq_comm]
  | succ n ih =>
    simp only [fIter_succ, eIter_succ', Option.bind_eq_some_iff, ih, c.f_eq_some_iff]
    exact ⟨fun ⟨z, hz, hy⟩ => ⟨z, hy, hz⟩, fun ⟨z, hy, hz⟩ => ⟨z, hz, hy⟩⟩

/-- Raising `n` times adds `n` copies of the simple root to the weight. -/
theorem wt_of_eIter_eq_some (he : c.eIter i n x = some y) : c.wt y = c.wt x + n • α i := by
  induction n generalizing x with
  | zero => simp_all
  | succ n ih =>
    rw [eIter_succ, Option.bind_eq_some_iff] at he
    obtain ⟨z, hz, hzx⟩ := he
    rw [ih hzx, c.wt_of_e_eq_some hz, succ_nsmul', add_assoc]

/-- Lowering `n` times subtracts `n` copies of the simple root from the weight. -/
theorem wt_of_fIter_eq_some (hf : c.fIter i n x = some y) : c.wt y = c.wt x - n • α i :=
  eq_sub_of_add_eq (c.wt_of_eIter_eq_some (c.fIter_eq_some_iff.mp hf)).symm

/-- Raising `n` times decreases `ε i` by `n`. -/
theorem ε_of_eIter_eq_some (he : c.eIter i n x = some y) :
    c.ε i y + ((n : ℤ) : WithBot ℤ) = c.ε i x := by
  induction n generalizing x with
  | zero => simp_all
  | succ n ih =>
    rw [eIter_succ, Option.bind_eq_some_iff] at he
    obtain ⟨z, hz, hzx⟩ := he
    have h1 := c.ε_of_e_eq_some hz
    have h2 := ih hzx
    rw [Nat.cast_add, Nat.cast_one, WithBot.coe_add, ← add_assoc, h2, WithBot.coe_one, h1]

/-- Raising `n` times increases `φ i` by `n`. -/
theorem φ_of_eIter_eq_some (he : c.eIter i n x = some y) :
    c.φ i y = c.φ i x + ((n : ℤ) : WithBot ℤ) := by
  induction n generalizing x with
  | zero => simp_all
  | succ n ih =>
    rw [eIter_succ, Option.bind_eq_some_iff] at he
    obtain ⟨z, hz, hzx⟩ := he
    rw [ih hzx, c.φ_of_e_eq_some hz, Nat.cast_add, Nat.cast_one, WithBot.coe_add, WithBot.coe_one,
      add_assoc (c.φ i x) 1 _, add_comm (1 : WithBot ℤ), ← add_assoc]

/-- Lowering `n` times increases `ε i` by `n`. -/
theorem ε_of_fIter_eq_some (hf : c.fIter i n x = some y) :
    c.ε i y = c.ε i x + ((n : ℤ) : WithBot ℤ) :=
  (c.ε_of_eIter_eq_some (c.fIter_eq_some_iff.mp hf)).symm

/-- Lowering `n` times decreases `φ i` by `n`. -/
theorem φ_of_fIter_eq_some (hf : c.fIter i n x = some y) :
    c.φ i y + ((n : ℤ) : WithBot ℤ) = c.φ i x :=
  (c.φ_of_eIter_eq_some (c.fIter_eq_some_iff.mp hf)).symm

end Iter

/-! ### Seminormal crystals -/

/-- A crystal is **seminormal** (Banff §7.2) when `ε i x` and `φ i x` are nonnegative integers
equal to the exact lengths of the raising and lowering strings through `x`, equivalently when
`0 ≤ ε i x`, `0 ≤ φ i x`, `ε i x = 0 ↔ e i x = none`, and `φ i x = 0 ↔ f i x = none`. -/
structure IsSeminormal (c : AbstractCrystal α h B) : Prop where
  /-- Raising string lengths are nonnegative integers. -/
  ε_nonneg (i : ι) (x : B) : 0 ≤ c.ε i x
  /-- Lowering string lengths are nonnegative integers. -/
  φ_nonneg (i : ι) (x : B) : 0 ≤ c.φ i x
  /-- Raising vanishes exactly where `ε i = 0`. -/
  ε_eq_zero_iff (i : ι) (x : B) : c.ε i x = 0 ↔ c.e i x = none
  /-- Lowering vanishes exactly where `φ i = 0`. -/
  φ_eq_zero_iff (i : ι) (x : B) : c.φ i x = 0 ↔ c.f i x = none

namespace IsSeminormal

variable {c : AbstractCrystal α h B} (hc : c.IsSeminormal)

include hc in
theorem ε_ne_bot (i : ι) (x : B) : c.ε i x ≠ ⊥ :=
  ne_bot_of_le_ne_bot (by simp) (hc.ε_nonneg i x)

include hc in
theorem φ_ne_bot (i : ι) (x : B) : c.φ i x ≠ ⊥ :=
  ne_bot_of_le_ne_bot (by simp) (hc.φ_nonneg i x)

include hc in
/-- In a seminormal crystal, `ε i x` is a natural number. -/
theorem exists_nat_ε (i : ι) (x : B) : ∃ n : ℕ, c.ε i x = (n : ℤ) := by
  have hne := hc.ε_ne_bot i x
  have hle := hc.ε_nonneg i x
  cases hε : c.ε i x with
  | bot => exact (hne hε).elim
  | coe a =>
    rw [hε] at hle
    exact ⟨a.toNat, by rw [Int.ofNat_toNat, max_eq_left (WithBot.coe_le_coe.mp hle)]⟩

include hc in
/-- In a seminormal crystal, `φ i x` is a natural number. -/
theorem exists_nat_φ (i : ι) (x : B) : ∃ n : ℕ, c.φ i x = (n : ℤ) := by
  have hne := hc.φ_ne_bot i x
  have hle := hc.φ_nonneg i x
  cases hφ : c.φ i x with
  | bot => exact (hne hφ).elim
  | coe a =>
    rw [hφ] at hle
    exact ⟨a.toNat, by rw [Int.ofNat_toNat, max_eq_left (WithBot.coe_le_coe.mp hle)]⟩

include hc in
/-- In a seminormal crystal, `e i ^ n x` is defined exactly when `n ≤ ε i x`. -/
theorem isSome_eIter_iff (i : ι) (n : ℕ) (x : B) :
    (c.eIter i n x).isSome ↔ ((n : ℤ) : WithBot ℤ) ≤ c.ε i x := by
  induction n generalizing x with
  | zero => simpa using hc.ε_nonneg i x
  | succ n ih =>
    rw [eIter_succ]
    cases he : c.e i x with
    | none =>
      have h0 : c.ε i x = 0 := (hc.ε_eq_zero_iff i x).mpr he
      simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, h0, Nat.cast_add,
        Nat.cast_one, ← WithBot.coe_zero, WithBot.coe_le_coe, false_iff, not_le]
      omega
    | some z =>
      rw [Option.bind_some, ih]
      have hε := c.ε_of_e_eq_some he
      obtain ⟨m, hm⟩ := hc.exists_nat_ε i z
      rw [hm] at hε ⊢
      rw [← hε]
      simp only [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe]
      omega

include hc in
theorem eIter_eq_none_iff (i : ι) (n : ℕ) (x : B) :
    c.eIter i n x = none ↔ c.ε i x < ((n : ℤ) : WithBot ℤ) := by
  rw [← Option.not_isSome_iff_eq_none, hc.isSome_eIter_iff, not_le]

include hc in
/-- The dual of a seminormal crystal is seminormal. -/
theorem dual : c.dual.IsSeminormal where
  ε_nonneg := hc.φ_nonneg
  φ_nonneg := hc.ε_nonneg
  ε_eq_zero_iff := hc.φ_eq_zero_iff
  φ_eq_zero_iff := hc.ε_eq_zero_iff

include hc in
/-- In a seminormal crystal, `f i ^ n x` is defined exactly when `n ≤ φ i x`. -/
theorem isSome_fIter_iff (i : ι) (n : ℕ) (x : B) :
    (c.fIter i n x).isSome ↔ ((n : ℤ) : WithBot ℤ) ≤ c.φ i x := by
  simpa using hc.dual.isSome_eIter_iff i n x

include hc in
theorem fIter_eq_none_iff (i : ι) (n : ℕ) (x : B) :
    c.fIter i n x = none ↔ c.φ i x < ((n : ℤ) : WithBot ℤ) := by
  rw [← Option.not_isSome_iff_eq_none, hc.isSome_fIter_iff, not_le]

end IsSeminormal

@[simp]
theorem isSeminormal_dual_iff (c : AbstractCrystal α h B) :
    c.dual.IsSeminormal ↔ c.IsSeminormal :=
  ⟨fun h0 => c.dual_dual ▸ h0.dual, fun h0 => h0.dual⟩

/-- A crystal is seminormal if and only if `ε i x` and `φ i x` are natural numbers equal to the
exact lengths of the `e i`- and `f i`-strings through `x`. -/
theorem isSeminormal_iff_string_length (c : AbstractCrystal α h B) :
    c.IsSeminormal ↔
      ∀ i x, (∃ n : ℕ, c.ε i x = (n : ℤ) ∧ ∀ k : ℕ, (c.eIter i k x).isSome ↔ k ≤ n) ∧
        (∃ m : ℕ, c.φ i x = (m : ℤ) ∧ ∀ k : ℕ, (c.fIter i k x).isSome ↔ k ≤ m) := by
  constructor
  · intro hc i x
    obtain ⟨n, hn⟩ := hc.exists_nat_ε i x
    obtain ⟨m, hm⟩ := hc.exists_nat_φ i x
    refine ⟨⟨n, hn, fun k => ?_⟩, ⟨m, hm, fun k => ?_⟩⟩
    · rw [hc.isSome_eIter_iff, hn, WithBot.coe_le_coe, Int.ofNat_le]
    · rw [hc.isSome_fIter_iff, hm, WithBot.coe_le_coe, Int.ofNat_le]
  · intro hstr
    refine ⟨fun i x => ?_, fun i x => ?_, fun i x => ?_, fun i x => ?_⟩
    · obtain ⟨⟨n, hn, _⟩, _⟩ := hstr i x
      rw [hn]
      exact WithBot.coe_le_coe.mpr (Int.natCast_nonneg n)
    · obtain ⟨_, ⟨m, hm, _⟩⟩ := hstr i x
      rw [hm]
      exact WithBot.coe_le_coe.mpr (Int.natCast_nonneg m)
    · obtain ⟨⟨n, hn, hk⟩, _⟩ := hstr i x
      have h1 := hk 1
      rw [eIter_one, Option.isSome_iff_ne_none, ← not_iff_not, not_ne_iff] at h1
      rw [hn, ← WithBot.coe_zero, WithBot.coe_inj, Int.natCast_eq_zero, h1]
      omega
    · obtain ⟨_, ⟨m, hm, hk⟩⟩ := hstr i x
      have h1 := hk 1
      rw [fIter_one, Option.isSome_iff_ne_none, ← not_iff_not, not_ne_iff] at h1
      rw [hm, ← WithBot.coe_zero, WithBot.coe_inj, Int.natCast_eq_zero, h1]
      omega

/-! ### Empty index set -/

section Empty

/-- Over an empty index set, any weight map `wt : B → X` defines an abstract crystal. -/
def ofIsEmpty [IsEmpty ι] (wt : B → X) : AbstractCrystal α h B where
  wt := wt
  e i := isEmptyElim i
  f i := isEmptyElim i
  ε i := isEmptyElim i
  φ i := isEmptyElim i
  φ_eq i := isEmptyElim i
  f_eq_some_iff {i} := isEmptyElim i
  wt_of_e_eq_some {i} := isEmptyElim i
  ε_of_e_eq_some {i} := isEmptyElim i
  φ_of_e_eq_some {i} := isEmptyElim i
  e_eq_none_of_φ_eq_bot {i} := isEmptyElim i
  f_eq_none_of_φ_eq_bot {i} := isEmptyElim i

theorem ext_of_isEmpty [IsEmpty ι] {c d : AbstractCrystal α h B} (hwt : c.wt = d.wt) :
    c = d :=
  ext hwt (funext fun i => isEmptyElim i) (funext fun i => isEmptyElim i)

end Empty

end AbstractCrystal

end TauCeti
