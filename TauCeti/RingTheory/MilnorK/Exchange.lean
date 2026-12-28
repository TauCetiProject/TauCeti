/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.Data.List.OfFn

/-!
# The exchange identity for Milnor symbols

Over a field `F`, let `a₁, …, aₙ` and `l₁, …, lₙ` be units, the `lᵢ` pairwise distinct. The exchange
identity expresses the difference `{l₁ a₁, …, lₙ aₙ} - {a₁, …, aₙ}` of Milnor symbols through
symbols in the differences `lₖ - lᵢ`. The classes `⟨a₁, …, aₙ⟩` in the coinvariants of the top
homology of the complex of frames of `Fⁿ` satisfy the same relation
(`TauCeti.topFrameClass_mul_sub_topFrameClass`). If `F` is infinite or `n ≤ 1`, these are all the
relations between the classes, which gives Suslin's homomorphism from the coinvariants to Milnor
K-theory.

## Main results

* `TauCeti.MilnorK.symbol_ofFn_mul_sub_symbol_ofFn`: the exchange identity.

## References

* A. A. Suslin, *Homology of `GL_n`, characteristic classes and Milnor K-theory*, in Algebraic
  K-theory, number theory, geometry and analysis, Lecture Notes in Math. 1046, Springer, 1984,
  357–375, §2.
-/

public section

noncomputable section

namespace TauCeti

namespace MilnorK

variable {F : Type*} [Field F]

/-- The symbol of the tuple `f` with its `i`-th entry omitted. -/
private def omitSymbol {n : ℕ} (i : Fin n) (f : Fin n → Fˣ) : MilnorK F :=
  symbol ((List.ofFn f).eraseIdx i)

private theorem omitSymbol_castSucc {n : ℕ} (i : Fin n) (f : Fin (n + 1) → Fˣ) :
    omitSymbol i.castSucc f = omitSymbol i (fun k ↦ f k.castSucc) * ofUnit (f (Fin.last n)) := by
  rw [omitSymbol, omitSymbol, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc,
    List.eraseIdx_append_of_lt_length (by simp), symbol_append, symbol_singleton]

private theorem omitSymbol_last {n : ℕ} (f : Fin (n + 1) → Fˣ) :
    omitSymbol (Fin.last n) f = symbol (List.ofFn fun k ↦ f k.castSucc) := by
  simp only [omitSymbol, List.eraseIdx_ofFn, Fin.succAbove_last]

private theorem symbol_ofFn_removeNth_snoc {n : ℕ} (i : Fin n) (f : Fin n → Fˣ) (x : Fˣ) :
    symbol (List.ofFn (i.castSucc.removeNth (Fin.snoc f x : Fin (n + 1) → Fˣ))) =
      omitSymbol i f * ofUnit x := by
  have h := omitSymbol_castSucc i (Fin.snoc f x : Fin (n + 1) → Fˣ)
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
  rw [← h, omitSymbol, List.eraseIdx_ofFn]
  exact congrArg (fun g ↦ symbol (List.ofFn g)) (funext fun _ ↦ Fin.removeNth_apply ..)

/-- Let `f` be a tuple with last entry `b e` and let `s` be the symbol of its other entries, the
`i`-th one omitted. For `d = x - y` and `e = y - x`, the symbol of `f` with its `i`-th entry
omitted, multiplied by `{x}`, is `s {d} {y} - s {x} ({b} + {y})`. -/
private theorem omitSymbol_castSucc_mul_ofUnit {n : ℕ} (i : Fin n) (f : Fin (n + 1) → Fˣ)
    {b x y d e : Fˣ} (hf : f (Fin.last n) = b * e) (hd : (x : F) - y = d) (he : (y : F) - x = e) :
    omitSymbol i.castSucc f * ofUnit x =
      omitSymbol i (fun k ↦ f k.castSucc) * ofUnit d * ofUnit y -
        omitSymbol i (fun k ↦ f k.castSucc) * ofUnit x * (ofUnit b + ofUnit y) := by
  -- the last entry `b e` splits off, and the two-entry identity separates `x` from `y`
  have hx := ofUnit_mul_ofUnit_eq_sub_of_sub_eq hd he
  have hy := ofUnit_mul_ofUnit_comm b x
  rw [omitSymbol_castSucc, hf, ofUnit_mul]
  simp only [mul_add, add_mul, mul_assoc]
  rw [hx, hy]
  noncomm_ring

/-- The exchange identity, with the omissions written as `omitSymbol`. -/
private theorem symbol_ofFn_mul_sub_symbol_ofFn_eq_sum_omitSymbol {n : ℕ} (a l : Fin n → Fˣ)
    (u : Fin n → Fin n → Fˣ) (hu : ∀ i k, k ≠ i → (u i k : F) = l k - l i) :
    symbol (List.ofFn (l * a)) - symbol (List.ofFn a) =
      ∑ i : Fin n, (-1 : ℤ) ^ (n + 1 + i : ℕ) • (omitSymbol i (a * u i) * ofUnit (l i)) := by
  -- the two-entry identity for `lᵢ` and the last entry of `l` splits each term, and the pieces are
  -- the identities for the first `n` entries, with the scalars `lᵢ` and with their differences from
  -- the last entry of `l`
  induction n with
  | zero => simp
  | succ n ih =>
    let a' : Fin n → Fˣ := fun k ↦ a k.castSucc
    let l' : Fin n → Fˣ := fun k ↦ l k.castSucc
    let μ : Fin n → Fˣ := fun k ↦ u (Fin.last n) k.castSucc
    let u' : Fin n → Fin n → Fˣ := fun i k ↦ u i.castSucc k.castSucc
    have hμ (k) : (μ k : F) = l' k - l (Fin.last n) := hu _ _ (Fin.castSucc_ne_last k)
    have hu' (i k) (h : k ≠ i) : (u' i k : F) = l' k - l' i :=
      hu _ _ ((Fin.castSucc_injective n).ne h)
    have h₁ := ih a' l' u' hu'
    have h₂ := ih a' μ u' fun i k h ↦ by rw [hu' i k h, hμ, hμ, sub_sub_sub_cancel_right]
    have key (i : Fin n) := omitSymbol_castSucc_mul_ofUnit i (a * u i.castSucc)
      (Pi.mul_apply _ _ _) (hμ i).symm (hu _ _ (Fin.castSucc_ne_last i).symm).symm
    have hlast : (fun k : Fin n ↦ (a * u (Fin.last n)) k.castSucc) = μ * a' :=
      funext fun _ ↦ mul_comm _ _
    have hla : (fun k : Fin n ↦ (l * a) k.castSucc) = l' * a' :=
      funext fun _ ↦ Pi.mul_apply _ _ _
    have hau (i : Fin n) : (fun k : Fin n ↦ (a * u i.castSucc) k.castSucc) = a' * u' i :=
      funext fun _ ↦ Pi.mul_apply _ _ _
    have hsplit (f : Fin (n + 1) → Fˣ) : symbol (List.ofFn f) =
        symbol (List.ofFn fun k ↦ f k.castSucc) * ofUnit (f (Fin.last n)) := by
      rw [← Fin.init_def, ← symbol_ofFn_snoc, Fin.snoc_init_self]
    have hs : (-1 : ℤ) ^ (n + 1 + 1 + n) = 1 := Even.neg_one_pow ⟨n + 1, by omega⟩
    have hsum : ∑ i : Fin n, (-1 : ℤ) ^ (n + 1 + 1 + (i.castSucc : ℕ)) •
        (omitSymbol i.castSucc (a * u i.castSucc) * ofUnit (l i.castSucc)) =
        (symbol (List.ofFn (l' * a')) - symbol (List.ofFn a')) *
            (ofUnit (a (Fin.last n)) + ofUnit (l (Fin.last n))) -
          (symbol (List.ofFn (μ * a')) - symbol (List.ofFn a')) * ofUnit (l (Fin.last n)) := by
      rw [h₁, h₂, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [key, hau, Fin.val_castSucc, add_right_comm (n + 1), pow_succ]
      simp only [smul_mul_assoc, ← smul_sub, mul_neg_one, neg_smul, ← smul_neg, neg_sub]
    rw [Fin.sum_univ_castSucc, hsum, Fin.val_last, hs, omitSymbol_last, hlast,
      hsplit (l * a), hsplit a, hla, Pi.mul_apply, ofUnit_mul]
    noncomm_ring

/-- **The exchange identity for Milnor symbols** (Suslin). Let `a` and `l` be `n`-tuples of
units of a field, the entries of `l` being pairwise distinct. Then
`{l₁ a₁, …, lₙ aₙ} - {a₁, …, aₙ} = ∑ᵢ (-1) ^ (n + i) {a₁ (l₁ - lᵢ), …, aₙ (lₙ - lᵢ), lᵢ}`,
where the `i`-th entry `aᵢ (lᵢ - lᵢ)` is omitted from the `i`-th term and `i` runs from `1` to `n`.
Here the index `i : Fin n` starts at `0`, which changes the sign to `(-1) ^ (n + 1 + i)`, and
`u i k` is the unit `lₖ - lᵢ`; the values `u i i` do not matter.

The classes `⟨a₁, …, aₙ⟩` in the coinvariants of the top homology of the complex of frames of `Fⁿ`
satisfy the same relations, see `TauCeti.topFrameClass_mul_sub_topFrameClass`. If `F` is infinite or
`n ≤ 1`, these are all the relations between them, see `TauCeti.topFrameCoinvariantsLift`. -/
theorem symbol_ofFn_mul_sub_symbol_ofFn {n : ℕ} (a l : Fin n → Fˣ) (u : Fin n → Fin n → Fˣ)
    (hu : ∀ i k, k ≠ i → (u i k : F) = l k - l i) :
    symbol (List.ofFn (l * a)) - symbol (List.ofFn a) =
      ∑ i : Fin n, (-1 : ℤ) ^ (n + 1 + i : ℕ) •
        symbol (List.ofFn
          (i.castSucc.removeNth (Fin.snoc (a * u i) (l i) : Fin (n + 1) → Fˣ))) := by
  simp only [symbol_ofFn_removeNth_snoc, symbol_ofFn_mul_sub_symbol_ofFn_eq_sum_omitSymbol a l u hu]

end MilnorK

end TauCeti
