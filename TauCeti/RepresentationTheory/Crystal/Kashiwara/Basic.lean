/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import TauCeti.Data.Option.Iterate
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic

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
* `TauCeti.KashiwaraCrystal.dual`: the reversed crystal `B^∨`, exchanging `e` with `f`, `ε` with `φ`
  and negating weights.
* `TauCeti.KashiwaraCrystal.eIter`, `TauCeti.KashiwaraCrystal.fIter`: iterated root operators.
* `TauCeti.KashiwaraCrystal.transport`: the transport of a crystal along a bijection.
* `TauCeti.KashiwaraCrystal.ofWeight`: the one-element crystal `T_λ = {t_λ}` of weight `λ`, with
  `εᵢ = φᵢ = −∞` and `eᵢ = fᵢ = 0`.
* `TauCeti.KashiwaraCrystal.elementary`: the elementary crystal `Bᵢ = {bᵢ(n) : n ∈ ℤ}`, with
  `wt bᵢ(n) = n αᵢ`, `εᵢ bᵢ(n) = −n`, `φᵢ bᵢ(n) = n`, `eᵢ bᵢ(n) = bᵢ(n + 1)` and
  `fᵢ bᵢ(n) = bᵢ(n − 1)`, and `εⱼ = φⱼ = −∞`, `eⱼ = fⱼ = 0` for `j ≠ i`.
* `TauCeti.KashiwaraCrystal.rankOneString`: the seminormal rank-one string crystal `B(n)` of
  length `n`.
* `TauCeti.KashiwaraCrystal.ofIsEmpty`: a crystal over an empty index set with a prescribed weight
  map.

## Main results

* `TauCeti.KashiwaraCrystal.ext`: a crystal is determined by `wt`, `eᵢ` and `εᵢ`.
* `TauCeti.KashiwaraCrystal.wt_of_f_eq_some`, `TauCeti.KashiwaraCrystal.ε_of_f_eq_some`,
  `TauCeti.KashiwaraCrystal.φ_of_e_eq_some`, `TauCeti.KashiwaraCrystal.φ_of_f_eq_some`: the
  shifts of weights and string functions along the root operators.
* `TauCeti.KashiwaraCrystal.e_eq_none_of_φ_eq_bot`,
  `TauCeti.KashiwaraCrystal.f_eq_none_of_φ_eq_bot`: the root operators vanish where `φᵢ = −∞`.
* `TauCeti.KashiwaraCrystal.e_ne_some_self`, `TauCeti.KashiwaraCrystal.f_ne_some_self`: no root
  operator fixes an element.
* `TauCeti.KashiwaraCrystal.fIter_eq_some_iff`, `TauCeti.KashiwaraCrystal.wt_of_eIter_eq_some`,
  `TauCeti.KashiwaraCrystal.ε_of_eIter_eq_some`: iterated root-operator identities.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.2, §7.4, (7.1)–(7.5), and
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

end Basic

/-! ### The reversed (dual) crystal -/

section Dual

variable (c : KashiwaraCrystal D B)

/-- The **reversed crystal** `B^∨` (Banff §7.4): the same underlying type with raising and
lowering operators and `ε` and `φ` exchanged, and weights negated. -/
def dual : KashiwaraCrystal D B where
  wt x := -c.wt x
  e := c.f
  f := c.e
  ε := c.φ
  φ := c.ε
  φ_eq_ε_add i x := by
    rw [c.φ_eq_ε_add, map_neg, LinearMap.neg_apply, add_assoc, ← WithBot.coe_add, add_neg_cancel,
      WithBot.coe_zero, add_zero]
  f_eq_some_iff := c.e_eq_some_iff
  wt_of_e_eq_some hf := by rw [c.wt_of_f_eq_some hf, neg_sub, sub_eq_neg_add]
  ε_of_e_eq_some hf := c.φ_of_f_eq_some hf
  e_eq_none_of_ε_eq_bot hbot := c.f_eq_none_of_φ_eq_bot hbot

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
  ext (funext fun _ => by simp) rfl rfl

end Dual

/-! ### Iterated operators -/

section Iter

variable (c : KashiwaraCrystal D B)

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
theorem wt_of_eIter_eq_some (he : c.eIter i n x = some y) : c.wt y = c.wt x + n • D.root i := by
  induction n generalizing x with
  | zero => simp_all
  | succ n ih =>
    rw [eIter_succ, Option.bind_eq_some_iff] at he
    obtain ⟨z, hz, hzx⟩ := he
    rw [ih hzx, c.wt_of_e_eq_some hz, succ_nsmul', add_assoc]

/-- Lowering `n` times subtracts `n` copies of the simple root from the weight. -/
theorem wt_of_fIter_eq_some (hf : c.fIter i n x = some y) : c.wt y = c.wt x - n • D.root i :=
  eq_sub_of_add_eq (c.wt_of_eIter_eq_some (c.fIter_eq_some_iff.mp hf)).symm

/-- Raising `n` times decreases `ε i` by `n`. -/
theorem ε_of_eIter_eq_some (he : c.eIter i n x = some y) :
    c.ε i y + ((n : ℤ) : WithBot ℤ) = c.ε i x := by
  induction n generalizing x with
  | zero => simp_all
  | succ n ih =>
    rw [eIter_succ, Option.bind_eq_some_iff] at he
    obtain ⟨z, hz, hzx⟩ := he
    rw [← c.ε_of_e_eq_some hz, ← ih hzx, add_assoc]
    norm_cast

/-- Raising `n` times increases `φ i` by `n`. -/
theorem φ_of_eIter_eq_some (he : c.eIter i n x = some y) :
    c.φ i y = c.φ i x + ((n : ℤ) : WithBot ℤ) := by
  simpa using (c.dual.ε_of_eIter_eq_some (by simpa using c.fIter_eq_some_iff.mpr he)).symm

/-- Lowering `n` times increases `ε i` by `n`. -/
theorem ε_of_fIter_eq_some (hf : c.fIter i n x = some y) :
    c.ε i y = c.ε i x + ((n : ℤ) : WithBot ℤ) :=
  (c.ε_of_eIter_eq_some (c.fIter_eq_some_iff.mp hf)).symm

/-- Lowering `n` times decreases `φ i` by `n`. -/
theorem φ_of_fIter_eq_some (hf : c.fIter i n x = some y) :
    c.φ i y + ((n : ℤ) : WithBot ℤ) = c.φ i x :=
  (c.φ_of_eIter_eq_some (c.fIter_eq_some_iff.mp hf)).symm

end Iter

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

/-! ### Rank-one string crystals `B(n)` -/

section RankOneString

/-- The rank-one seminormal crystal string `B(n)` of length `n` starting at a weight `λ` with
`⟨λ, h⟩ = n`. -/
def rankOneString [Unique ι] (D : CartanDatum ι X Y) (n : ℕ) (lam : X)
    (hlam : D.pairing lam (D.coroot default) = n) : KashiwaraCrystal D (Fin (n + 1)) where
  wt k := lam - (k : ℕ) • D.root default
  e _ k := if hk : 0 < (k : ℕ) then some ⟨k - 1, by omega⟩ else none
  f _ k := if hk : (k : ℕ) < n then some ⟨k + 1, by omega⟩ else none
  ε _ k := ((k : ℤ) : WithBot ℤ)
  φ _ k := (((n - k : ℕ) : ℤ) : WithBot ℤ)
  φ_eq_ε_add i k := by
    rw [Unique.eq_default i]
    simp only [map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply, hlam,
      D.pairing_root_coroot_self default, nsmul_eq_mul, ← WithBot.coe_add, WithBot.coe_inj]
    omega
  f_eq_some_iff {_ x y} := by
    split_ifs with h1 h2
    · simp only [Option.some.injEq, Fin.ext_iff]
      omega
    · simp only [Option.some.injEq, iff_false]
      intro hxy
      have := congrArg Fin.val hxy
      dsimp at this
      omega
    · simp only [Option.some.injEq, false_iff]
      intro hxy
      have := congrArg Fin.val hxy
      dsimp at this
      omega
    · simp
  wt_of_e_eq_some {i x y} he := by
    rw [Unique.eq_default i]
    split_ifs at he with hk
    cases he
    have hk1 : (x : ℕ) = (x : ℕ) - 1 + 1 := by omega
    conv_rhs => rw [hk1, add_nsmul, one_nsmul, sub_add_eq_sub_sub, sub_add_cancel]
  ε_of_e_eq_some {_ x y} he := by
    split_ifs at he with hk
    cases he
    dsimp
    norm_cast
    omega
  e_eq_none_of_ε_eq_bot {_ x} hbot := absurd hbot WithBot.coe_ne_bot

@[simp]
theorem rankOneString_wt [Unique ι] (D : CartanDatum ι X Y) (n : ℕ) (lam : X)
    (hlam : D.pairing lam (D.coroot default) = n) (k : Fin (n + 1)) :
    (rankOneString D n lam hlam).wt k = lam - (k : ℕ) • D.root default := (rfl)

@[simp]
theorem rankOneString_e [Unique ι] (D : CartanDatum ι X Y) (n : ℕ) (lam : X)
    (hlam : D.pairing lam (D.coroot default) = n) (i : ι) (k : Fin (n + 1)) :
    (rankOneString D n lam hlam).e i k =
      if hk : 0 < (k : ℕ) then some ⟨k - 1, by omega⟩ else none := (rfl)

@[simp]
theorem rankOneString_f [Unique ι] (D : CartanDatum ι X Y) (n : ℕ) (lam : X)
    (hlam : D.pairing lam (D.coroot default) = n) (i : ι) (k : Fin (n + 1)) :
    (rankOneString D n lam hlam).f i k =
      if hk : (k : ℕ) < n then some ⟨k + 1, by omega⟩ else none := (rfl)

@[simp]
theorem rankOneString_ε [Unique ι] (D : CartanDatum ι X Y) (n : ℕ) (lam : X)
    (hlam : D.pairing lam (D.coroot default) = n) (i : ι) (k : Fin (n + 1)) :
    (rankOneString D n lam hlam).ε i k = ((k : ℤ) : WithBot ℤ) := (rfl)

@[simp]
theorem rankOneString_φ [Unique ι] (D : CartanDatum ι X Y) (n : ℕ) (lam : X)
    (hlam : D.pairing lam (D.coroot default) = n) (i : ι) (k : Fin (n + 1)) :
    (rankOneString D n lam hlam).φ i k = (((n - k : ℕ) : ℤ) : WithBot ℤ) := (rfl)

end RankOneString

/-! ### Empty index set -/

section Empty

/-- Over an empty index set, any weight map `wt : B → X` defines a crystal. -/
def ofIsEmpty [IsEmpty ι] (D : CartanDatum ι X Y) (wt : B → X) : KashiwaraCrystal D B where
  wt := wt
  e i := isEmptyElim i
  f i := isEmptyElim i
  ε i := isEmptyElim i
  φ i := isEmptyElim i
  φ_eq_ε_add i := isEmptyElim i
  f_eq_some_iff {i} := isEmptyElim i
  wt_of_e_eq_some {i} := isEmptyElim i
  ε_of_e_eq_some {i} := isEmptyElim i
  e_eq_none_of_ε_eq_bot {i} := isEmptyElim i

@[simp]
theorem ofIsEmpty_wt [IsEmpty ι] (D : CartanDatum ι X Y) (wt : B → X) :
    (ofIsEmpty D wt).wt = wt := (rfl)

/-- Over an empty index set, a crystal is determined by its weight map. -/
theorem ext_of_isEmpty [IsEmpty ι] {c d : KashiwaraCrystal D B} (hwt : c.wt = d.wt) :
    c = d :=
  ext hwt (funext fun i => isEmptyElim i) (funext fun i => isEmptyElim i)

end Empty

end KashiwaraCrystal

end TauCeti
