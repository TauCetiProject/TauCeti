/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung
public import TauCeti.RingTheory.WittVector.Teichmuller.Basic

import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.Units

/-!
# Teichmüller representatives in finite Witt rings

The finite Teichmüller map is the truncation of the full Witt representative.
Multiplication by `[a]` scales coordinate `i` by `a ^ p ^ i`, and Frobenius
sends `[a]` to `[a] ^ p`. Every finite Witt vector `x` of positive length is
`[x₀] + V(y)` for some `y`.
-/

public section

noncomputable section

namespace TruncatedWittVector

variable (p : ℕ) [Fact p.Prime] (n : ℕ)
variable {A B : Type*} [CommRing A] [CommRing B]

/-- The Teichmüller representative in a finite Witt ring. -/
def teichmuller : A →* TruncatedWittVector p n A :=
  (WittVector.truncate n).toMonoidHom.comp (WittVector.teichmuller p)

/-- Truncating a full Teichmüller representative gives the finite representative. -/
@[simp]
theorem wittVector_truncate_teichmuller (a : A) :
    WittVector.truncate n (WittVector.teichmuller p a) = teichmuller p n a := (rfl)

/-- Truncation preserves finite Teichmüller representatives. -/
@[simp]
theorem truncate_teichmuller {m : ℕ} (hm : n ≤ m) (a : A) :
    truncate hm (teichmuller p m a) = teichmuller p n a := by
  rw [← wittVector_truncate_teichmuller, truncate_wittVector_truncate,
    wittVector_truncate_teichmuller]

/-- The Teichmüller representative of zero is zero. -/
@[simp]
theorem teichmuller_zero : teichmuller p n (0 : A) = 0 := by
  rw [← wittVector_truncate_teichmuller, WittVector.teichmuller_zero, map_zero]

/-- Changing coefficients preserves finite Teichmüller representatives. -/
@[simp]
theorem map_teichmuller (f : A →+* B) (a : A) :
    map n f (teichmuller p n a) = teichmuller p n (f a) := by
  rw [← wittVector_truncate_teichmuller, map_wittVector_truncate,
    WittVector.map_teichmuller, wittVector_truncate_teichmuller]

/-- The finite Frobenius sends a Teichmüller representative `[a]` to `[a] ^ p = [a ^ p]`. -/
@[simp]
theorem frobenius_teichmuller (a : A) :
    frobenius n (teichmuller p (n + 1) a) = teichmuller p n a ^ p := by
  rw [← wittVector_truncate_teichmuller, frobenius_wittVector_truncate,
    WittVector.frobenius_teichmuller, map_pow, wittVector_truncate_teichmuller]

/-- The coordinates of a finite Teichmüller representative. -/
@[simp]
theorem teichmuller_coeff (a : A) (i : Fin n) :
    (teichmuller p n a).coeff i = if i.val = 0 then a else 0 := by
  rw [← wittVector_truncate_teichmuller, WittVector.coeff_truncate]
  split_ifs with h
  · simp only [h, WittVector.teichmuller_coeff_zero]
  · exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.pos_of_ne_zero h)

/-- The finite Teichmüller map is injective at positive lengths, as its zeroth coordinate
recovers the input. -/
theorem teichmuller_injective (hn : 0 < n) : Function.Injective (teichmuller p n : A → _) := by
  intro a b h
  simpa using congrArg (fun x : TruncatedWittVector p n A ↦ x.coeff ⟨0, hn⟩) h

/-- Two Teichmüller representatives at successor length are equal exactly when their inputs
are equal. -/
@[simp]
theorem teichmuller_inj {a b : A} :
    teichmuller p (n + 1) a = teichmuller p (n + 1) b ↔ a = b :=
  (teichmuller_injective p (n + 1) (Nat.zero_lt_succ n)).eq_iff

/-- Multiplication by a Teichmüller representative scales coordinate `i` by `a ^ p ^ i`. -/
@[simp]
theorem teichmuller_mul_coeff (a : A) (x : TruncatedWittVector p n A) (i : Fin n) :
    (teichmuller p n a * x).coeff i = a ^ p ^ i.val * x.coeff i := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective (p := p) n A x
  rw [← wittVector_truncate_teichmuller, ← map_mul, WittVector.coeff_truncate,
    WittVector.teichmuller_mul_coeff, WittVector.coeff_truncate]

/-- Every finite Witt vector `x` of positive length is `[x₀] + V(y)` for some `y`. -/
theorem exists_teichmuller_add_verschiebung (x : TruncatedWittVector p (n + 1) A) :
    ∃ y, teichmuller p (n + 1) (x.coeff 0) + verschiebung n y = x := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (n + 1) A x
  refine ⟨WittVector.truncate n (x.shift 1), ?_⟩
  rw [verschiebung_wittVector_truncate, ← wittVector_truncate_teichmuller, ← map_add,
    WittVector.coeff_truncate, Fin.val_zero, ← WittVector.eq_teichmuller_add_verschiebung_shift]

end TruncatedWittVector
