/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Tensor.Basic
import TauCeti.Algebra.Order.WithBot.Int
import TauCeti.RepresentationTheory.Crystal.Kashiwara.Dual

/-!
# Powers of the root operators on a tensor product of crystals

The tensor product rule says on which factor of `x ⊗ y` one application of `fᵢ` acts. This file
gives the rule for powers of `fᵢ` and `eᵢ`. If `fᵢⁿ (x ⊗ y)` is defined, then its first `a`
applications act on the left factor and the other `b` on the right factor, where `a = 0` or
`εᵢ y + a ≤ φᵢ x`, and `b = 0` or `φᵢ x' ≤ εᵢ y` with `x' = fᵢᵃ x`. So, if `fᵢⁿ (x ⊗ y)` is defined
and `φᵢ x` and `εᵢ y` are finite, then exactly `min n (max 0 (φᵢ x - εᵢ y))` of the `n`
applications act on the left factor.

## Main results

* `TauCeti.KashiwaraCrystal.iterate_tensor_f_left`,
  `TauCeti.KashiwaraCrystal.iterate_tensor_f_right`: `fᵢᵐ` acts on the left factor of `x ⊗ y` if
  `εᵢ y + m ≤ φᵢ x`, and on the right factor if `φᵢ x ≤ εᵢ y`.
* `TauCeti.KashiwaraCrystal.iterate_tensor_e_left`,
  `TauCeti.KashiwaraCrystal.iterate_tensor_e_right`: `eᵢᵐ` acts on the left factor of `x ⊗ y` if
  `εᵢ y ≤ φᵢ x`, and on the right factor if `φᵢ x + m ≤ εᵢ y`.
* `TauCeti.KashiwaraCrystal.iterate_tensor_f_eq_some_iff`,
  `TauCeti.KashiwaraCrystal.iterate_tensor_e_eq_some_iff`: the powers of `fᵢ` and `eᵢ` on a tensor
  product.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {B B' : Type*} {c : KashiwaraCrystal D B} {d : KashiwaraCrystal D B'} {i : ι}

/-- `fᵢᵐ` acts on the left factor of `x ⊗ y` if `εᵢ y + m ≤ φᵢ x`. -/
theorem iterate_tensor_f_left {m : ℕ} {x : B} {y : B'}
    (hxy : d.ε i y + (m : WithBot ℤ) ≤ c.φ i x) :
    Option.iterate ((c.tensor d).f i) m (x, y) = (Option.iterate (c.f i) m x).map (·, y) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Option.iterate_succ, Option.iterate_succ]
    cases hz : c.f i x with
    | none =>
      rcases eq_or_ne (d.ε i y) ⊥ with hy | hy
      · rcases lt_or_ge (d.ε i y) (c.φ i x) with h | h
        · simp [tensor_f_of_lt h, hz]
        · simp [tensor_f_of_le h, d.f_eq_none_of_ε_eq_bot hy]
      · simp [tensor_f_of_lt (WithBot.lt_of_add_natCast_succ_le hy hxy), hz]
    | some z =>
      rw [← c.φ_of_f_eq_some hz,
        WithBot.add_natCast_succ_le_add_one_iff (c.φ_ne_bot_of_f_eq_some hz),
        c.φ_of_f_eq_some hz] at hxy
      rw [tensor_f_of_lt hxy.1, hz, Option.map_some, Option.bind_some, Option.bind_some]
      rcases hxy.2 with rfl | h
      · simp
      · exact ih h

/-- `fᵢᵐ` acts on the right factor of `x ⊗ y` if `φᵢ x ≤ εᵢ y`. -/
theorem iterate_tensor_f_right {m : ℕ} {x : B} {y : B'} (hxy : c.φ i x ≤ d.ε i y) :
    Option.iterate ((c.tensor d).f i) m (x, y) = (Option.iterate (d.f i) m y).map (x, ·) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [Option.iterate_succ, Option.iterate_succ, tensor_f_of_le hxy]
    cases hz : d.f i y with
    | none => simp
    | some z =>
      refine ih (hxy.trans ?_)
      rw [d.ε_of_f_eq_some hz]
      exact le_add_of_nonneg_right zero_le_one

/-- Exchanging the factors turns powers of `eᵢ` on `B ⊗ B'` into powers of `fᵢ` on the tensor
product of the dual crystals in the opposite order. -/
private lemma map_swap_iterate_tensor_e {m : ℕ} {p : B × B'} :
    (Option.iterate ((c.tensor d).e i) m p).map Prod.swap =
      Option.iterate ((d.dual.tensor c.dual).f i) m p.swap := by
  have hswap : ⇑(StrictIso.dualTensor c d) = Prod.swap := funext (StrictIso.dualTensor_apply c d)
  have h := (StrictIso.dualTensor c d).iterate_f_apply (i := i) (n := m) (x := p)
  rw [hswap, dual_f] at h
  exact h.symm

/-- `eᵢᵐ` acts on the left factor of `x ⊗ y` if `εᵢ y ≤ φᵢ x`. -/
theorem iterate_tensor_e_left {m : ℕ} {x : B} {y : B'} (hxy : d.ε i y ≤ c.φ i x) :
    Option.iterate ((c.tensor d).e i) m (x, y) = (Option.iterate (c.e i) m x).map (·, y) := by
  refine Option.map_injective Prod.swap_injective ?_
  rw [map_swap_iterate_tensor_e, Prod.swap_prod_mk, iterate_tensor_f_right (by simpa using hxy)]
  simp [Function.comp_def]

/-- `eᵢᵐ` acts on the right factor of `x ⊗ y` if `φᵢ x + m ≤ εᵢ y`. -/
theorem iterate_tensor_e_right {m : ℕ} {x : B} {y : B'}
    (hxy : c.φ i x + (m : WithBot ℤ) ≤ d.ε i y) :
    Option.iterate ((c.tensor d).e i) m (x, y) = (Option.iterate (d.e i) m y).map (x, ·) := by
  refine Option.map_injective Prod.swap_injective ?_
  rw [map_swap_iterate_tensor_e, Prod.swap_prod_mk, iterate_tensor_f_left (by simpa using hxy)]
  simp [Function.comp_def]

/-- **Powers of `fᵢ` on a tensor product**: `fᵢⁿ (x ⊗ y) = x' ⊗ y'` exactly when `n = a + b` with
`fᵢᵃ x = x'` and `fᵢᵇ y = y'`, where `a = 0` or `εᵢ y + a ≤ φᵢ x`, and `b = 0` or `φᵢ x' ≤ εᵢ y`.
The first `a` steps act on the left factor and the other `b` steps on the right factor. -/
theorem iterate_tensor_f_eq_some_iff {n : ℕ} {x x' : B} {y y' : B'} :
    Option.iterate ((c.tensor d).f i) n (x, y) = some (x', y') ↔
      ∃ a b : ℕ, a + b = n ∧ Option.iterate (c.f i) a x = some x' ∧
        Option.iterate (d.f i) b y = some y' ∧
        (a = 0 ∨ d.ε i y + (a : WithBot ℤ) ≤ c.φ i x) ∧ (b = 0 ∨ c.φ i x' ≤ d.ε i y) := by
  constructor
  · intro h
    induction n generalizing x y with
    | zero => exact ⟨0, 0, by simp_all⟩
    | succ n ih =>
      by_cases hxy : d.ε i y < c.φ i x
      · rw [Option.iterate_succ, tensor_f_of_lt hxy, Option.bind_eq_some_iff] at h
        obtain ⟨_, hz, h⟩ := h
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hz
        obtain ⟨a, b, rfl, ha, hb, hac, hbc⟩ := ih h
        refine ⟨a + 1, b, by omega, by simp [Option.iterate_succ, hu, ha], hb, Or.inr ?_, hbc⟩
        rw [← c.φ_of_f_eq_some hu] at hxy ⊢
        exact (WithBot.add_natCast_succ_le_add_one_iff (c.φ_ne_bot_of_f_eq_some hu)).2 ⟨hxy, hac⟩
      · have hyx := not_lt.1 hxy
        rw [iterate_tensor_f_right hyx, Option.map_eq_some_iff] at h
        obtain ⟨u, hu, h⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨0, n + 1, by omega, by simp, hu, Or.inl rfl, Or.inr hyx⟩
  · rintro ⟨a, b, rfl, ha, hb, hac, hbc⟩
    have hl : Option.iterate ((c.tensor d).f i) a (x, y) = some (x', y) := by
      rcases hac with rfl | hac
      · simp_all
      · rw [iterate_tensor_f_left hac, ha, Option.map_some]
    rw [Option.iterate_add, hl, Option.bind_some]
    rcases hbc with rfl | hbc
    · simp_all
    · rw [iterate_tensor_f_right hbc, hb, Option.map_some]

/-- **Powers of `eᵢ` on a tensor product**: `eᵢⁿ (x' ⊗ y') = x ⊗ y` exactly when `n = a + b` with
`eᵢᵃ x' = x` and `eᵢᵇ y' = y`, where `a = 0` or `εᵢ y + a ≤ φᵢ x`, and `b = 0` or `φᵢ x' ≤ εᵢ y`.
The first `b` steps act on the right factor and the other `a` steps on the left factor. -/
theorem iterate_tensor_e_eq_some_iff {n : ℕ} {x x' : B} {y y' : B'} :
    Option.iterate ((c.tensor d).e i) n (x', y') = some (x, y) ↔
      ∃ a b : ℕ, a + b = n ∧ Option.iterate (c.e i) a x' = some x ∧
        Option.iterate (d.e i) b y' = some y ∧
        (a = 0 ∨ d.ε i y + (a : WithBot ℤ) ≤ c.φ i x) ∧ (b = 0 ∨ c.φ i x' ≤ d.ε i y) := by
  simp only [iterate_e_eq_some_iff, iterate_tensor_f_eq_some_iff]

end KashiwaraCrystal

end TauCeti
