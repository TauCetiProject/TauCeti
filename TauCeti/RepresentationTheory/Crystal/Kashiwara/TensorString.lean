/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Seminormal

/-!
# Powers of the root operators on a tensor product of crystals

The tensor product rule says on which factor of `x ⊗ y` one application of `fᵢ` acts. This file
gives the rule for powers of `fᵢ` and `eᵢ`. In `fᵢⁿ (x ⊗ y)` the first `φᵢ x - εᵢ y` applications
act on the left factor, if this number is positive, and the others act on the right factor.

## Main results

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

/-! ### Strings in one crystal -/

/-- The string functions of a seminormal crystal are natural numbers. -/
theorem IsSeminormal.exists_natCast (hc : c.IsSeminormal) (i : ι) (x : B) :
    ∃ e p : ℕ, c.ε i x = e ∧ c.φ i x = p := by
  have key {a : WithBot ℤ} (h : 0 ≤ a) : ∃ k : ℕ, a = k := by
    induction a using WithBot.recBotCoe with
    | bot => simp at h
    | coe a =>
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (WithBot.coe_le_coe.1 h)
      exact ⟨k, rfl⟩
  obtain ⟨e, he⟩ := key (hc.zero_le_ε i x)
  obtain ⟨p, hp⟩ := key (hc.zero_le_φ i x)
  exact ⟨e, p, he, hp⟩

/-- If `fᵢⁿ x = y` then `φᵢ y + n = φᵢ x`. -/
theorem φ_add_of_iterate_f_eq_some {n : ℕ} {x y : B} (h : Option.iterate (c.f i) n x = some y) :
    c.φ i y + (n : WithBot ℤ) = c.φ i x := by
  induction n generalizing x with
  | zero => simp_all
  | succ n ih =>
    rw [Option.iterate_succ, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, h⟩ := h
    rw [← c.φ_of_f_eq_some hz, ← ih h, Nat.cast_succ, add_assoc]

/-- If `fᵢⁿ x = y` then `εᵢ y = εᵢ x + n`. -/
theorem ε_of_iterate_f_eq_some {n : ℕ} {x y : B} (h : Option.iterate (c.f i) n x = some y) :
    c.ε i y = c.ε i x + (n : WithBot ℤ) := by
  induction n generalizing x with
  | zero => simp_all
  | succ n ih =>
    rw [Option.iterate_succ, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, h⟩ := h
    rw [ih h, c.ε_of_f_eq_some hz, Nat.cast_succ, add_assoc, add_comm (1 : WithBot ℤ)]

/-- Powers of `eᵢ` and `fᵢ` are partial inverses. -/
theorem iterate_e_eq_some_iff {n : ℕ} {x y : B} :
    Option.iterate (c.e i) n x = some y ↔ Option.iterate (c.f i) n y = some x := by
  induction n generalizing x with
  | zero => simp [eq_comm]
  | succ n ih =>
    rw [Option.iterate_succ, Option.iterate_succ', Option.bind_eq_some_iff,
      Option.bind_eq_some_iff]
    exact exists_congr fun z => by rw [ih, c.e_eq_some_iff, and_comm]

/-- If `fᵢ x = z` then `φᵢ z` is an integer. -/
private theorem exists_φ_eq_coe_of_f_eq_some {x z : B} (h : c.f i x = some z) :
    ∃ b : ℤ, c.φ i z = b := by
  refine (WithBot.ne_bot_iff_exists.1 fun h0 => ?_).imp fun _ => Eq.symm
  have hx : c.φ i x = ⊥ := by rw [← c.φ_of_f_eq_some h, h0, WithBot.bot_add]
  simp [c.f_eq_none_of_φ_eq_bot hx] at h

/-- If `fᵢ y = z` then `εᵢ y` is an integer. -/
private theorem exists_ε_eq_coe_of_f_eq_some {y z : B} (h : c.f i y = some z) :
    ∃ a : ℤ, c.ε i y = a :=
  (WithBot.ne_bot_iff_exists.1 (c.ε_ne_bot_of_f_eq_some h)).imp fun _ => Eq.symm

/-! ### Tensor products -/

/-- `fᵢᵐ` acts on the left factor of `x ⊗ y` if `εᵢ y + m ≤ φᵢ x`. -/
theorem iterate_tensor_f_left {m : ℕ} {x x' : B} {y : B'}
    (hxy : d.ε i y + (m : WithBot ℤ) ≤ c.φ i x) (h : Option.iterate (c.f i) m x = some x') :
    Option.iterate ((c.tensor d).f i) m (x, y) = some (x', y) := by
  induction m generalizing x with
  | zero => simp_all
  | succ m ih =>
    rw [Option.iterate_succ, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨z, hz, h⟩ := h
    obtain ⟨b, hb⟩ := exists_φ_eq_coe_of_f_eq_some hz
    have key : d.ε i y < c.φ i x ∧ d.ε i y + (m : WithBot ℤ) ≤ c.φ i z := by
      rw [← c.φ_of_f_eq_some hz, hb] at hxy ⊢
      revert hxy
      induction d.ε i y using WithBot.recBotCoe with
      | bot => simp [← WithBot.coe_one, ← WithBot.coe_add]
      | coe a => norm_cast; omega
    exact ⟨(z, y), by rw [tensor_f_of_lt key.1, hz, Option.map_some], ih key.2 h⟩

/-- `fᵢᵐ` acts on the right factor of `x ⊗ y` if `φᵢ x ≤ εᵢ y`. -/
theorem iterate_tensor_f_right {m : ℕ} {x : B} {y y' : B'} (hxy : c.φ i x ≤ d.ε i y)
    (h : Option.iterate (d.f i) m y = some y') :
    Option.iterate ((c.tensor d).f i) m (x, y) = some (x, y') := by
  induction m generalizing y with
  | zero => simp_all
  | succ m ih =>
    rw [Option.iterate_succ, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨z, hz, h⟩ := h
    refine ⟨(x, z), by rw [tensor_f_of_le hxy, hz, Option.map_some], ih (hxy.trans ?_) h⟩
    rw [d.ε_of_f_eq_some hz]
    exact le_add_of_nonneg_right zero_le_one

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
      rw [Option.iterate_succ, Option.bind_eq_some_iff] at h
      obtain ⟨z, hz, h⟩ := h
      by_cases hxy : d.ε i y < c.φ i x
      · rw [tensor_f_of_lt hxy, Option.map_eq_some_iff] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        obtain ⟨a, b, rfl, ha, hb, hac, hbc⟩ := ih h
        refine ⟨a + 1, b, by omega, by simp [Option.iterate_succ, hu, ha], hb, Or.inr ?_, hbc⟩
        obtain ⟨q, hq⟩ := exists_φ_eq_coe_of_f_eq_some hu
        rw [← c.φ_of_f_eq_some hu, hq] at hxy ⊢
        rw [hq] at hac
        revert hxy hac
        induction d.ε i y using WithBot.recBotCoe with
        | bot => simp
        | coe e => norm_cast; omega
      · rw [tensor_f_of_le (not_lt.1 hxy), Option.map_eq_some_iff] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        obtain ⟨a, b, rfl, ha, hb, hac, -⟩ := ih h
        obtain rfl : a = 0 := by
          refine hac.resolve_right fun hac => hxy ?_
          obtain ⟨e, he⟩ := exists_ε_eq_coe_of_f_eq_some hu
          rw [d.ε_of_f_eq_some hu, he] at hac
          rw [he]
          revert hac
          induction c.φ i x using WithBot.recBotCoe with
          | bot => norm_cast; simp
          | coe p => norm_cast; omega
        obtain rfl : x = x' := by simpa using ha
        exact ⟨0, b + 1, by omega, by simp, by simp [Option.iterate_succ, hu, hb], Or.inl rfl,
          Or.inr (not_lt.1 hxy)⟩
  · rintro ⟨a, b, rfl, ha, hb, hac, hbc⟩
    have hl : Option.iterate ((c.tensor d).f i) a (x, y) = some (x', y) := by
      rcases hac with rfl | hac
      · simp_all
      · exact iterate_tensor_f_left hac ha
    rw [Option.iterate_add, hl, Option.bind_some]
    rcases hbc with rfl | hbc
    · simp_all
    · exact iterate_tensor_f_right hbc hb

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
