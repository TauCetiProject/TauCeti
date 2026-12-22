/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Seminormal

/-!
# The finite strings `B(n)` in rank one

Let `D` be a Cartan datum with one simple root `α` and simple coroot `h`, and let `λ` be a weight
with `⟨λ, h⟩ = n ≥ 0`. The crystal `B(n)`, which for `q` not a root of unity is the crystal of the
simple module of highest weight `λ` over the quantized enveloping algebra of `D`, is the
string `b₀ → b₁ → ⋯ → bₙ`, with

* `wt bₖ = λ − kα`,
* `f bₖ = bₖ₊₁` for `k < n` and `f bₙ = 0`; `e bₖ = bₖ₋₁` for `k > 0` and `e b₀ = 0`,
* `ε bₖ = k` and `φ bₖ = n − k`.

This is `TauCeti.KashiwaraCrystal.string`, on the type `Fin (n + 1)`. The weight `λ` is part of the
data, since `h` need not determine it: `D` may have central directions. The crystal is seminormal.

The square of the two-element string `B(1)` fixes the convention of the tensor product: with
Kashiwara's rule, `f (b₀ ⊗ b₀) = b₁ ⊗ b₀` and `f (b₁ ⊗ b₀) = b₁ ⊗ b₁`, and the other component of
`B(1) ⊗ B(1)` is the single element `b₀ ⊗ b₁`. In the opposite convention it is `b₁ ⊗ b₀`.

## Main definitions

* `TauCeti.KashiwaraCrystal.string`: the crystal `B(n)`.

## Main results

* `TauCeti.KashiwaraCrystal.string_e_eq_none_iff`, `TauCeti.KashiwaraCrystal.string_f_eq_none_iff`:
  the elements at which `e` and `f` vanish.
* `TauCeti.KashiwaraCrystal.isSeminormal_string`: `B(n)` is seminormal.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §4 and §7.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Unique ι] (D : CartanDatum ι X Y)
  (μ : X) {n : ℕ} (hμ : D.pairing μ (D.coroot default) = n)

/-- The crystal `B(n) = {b₀, …, bₙ}` over a Cartan datum with one simple root `α`, for a weight
`μ` with `⟨μ, h⟩ = n`: the element `bₖ` has weight `μ − kα`, `f bₖ = bₖ₊₁`, `ε bₖ = k` and
`φ bₖ = n − k`. -/
def string : KashiwaraCrystal D (Fin (n + 1)) where
  wt k := μ - (k : ℕ) • D.root default
  e _ k := if (k : ℕ) = 0 then none else some ⟨k - 1, by omega⟩
  f _ k := if h : (k : ℕ) < n then some ⟨k + 1, by omega⟩ else none
  ε _ k := (((k : ℕ) : ℤ) : WithBot ℤ)
  φ _ k := ((n - k : ℤ) : WithBot ℤ)
  φ_eq_ε_add i k := by
    rw [Subsingleton.elim i default, D.pairing_sub_nsmul_root_coroot_self, hμ, ← WithBot.coe_add]
    congr 1
    ring
  f_eq_some_iff {_ k l} := by
    have hk := k.isLt
    have hl := l.isLt
    split_ifs <;> simp only [Option.some.injEq, Fin.ext_iff, false_iff, iff_false] <;>
      omega
  wt_of_e_eq_some {i k l} h := by
    split_ifs at h with hk
    obtain rfl := Option.some_injective _ h
    have hsucc : (k : ℕ) • D.root default = ((k : ℕ) - 1) • D.root default + D.root default := by
      rw [← succ_nsmul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
    dsimp only
    rw [Subsingleton.elim i default, hsucc]
    abel
  ε_of_e_eq_some {i k l} h := by
    split_ifs at h with hk
    obtain rfl := Option.some_injective _ h
    norm_cast
    exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
  e_eq_none_of_ε_eq_bot h := absurd h WithBot.coe_ne_bot

section Apply

variable (i : ι) (k : Fin (n + 1))

@[simp]
theorem string_wt : (string D μ hμ).wt k = μ - (k : ℕ) • D.root default := (rfl)

@[simp]
theorem string_ε : (string D μ hμ).ε i k = (((k : ℕ) : ℤ) : WithBot ℤ) := (rfl)

@[simp]
theorem string_φ : (string D μ hμ).φ i k = ((n - k : ℤ) : WithBot ℤ) := (rfl)

/-- `e bₖ = bₖ₋₁` for `k > 0`. -/
theorem string_e_of_ne_zero (hk : (k : ℕ) ≠ 0) :
    (string D μ hμ).e i k = some ⟨k - 1, by omega⟩ := by
  simpa [string] using hk

/-- `f bₖ = bₖ₊₁` for `k < n`. -/
theorem string_f_of_lt (hk : (k : ℕ) < n) :
    (string D μ hμ).f i k = some ⟨k + 1, by omega⟩ := by
  simp [string, hk]

/-- `e` vanishes only at `b₀`. -/
@[simp]
theorem string_e_eq_none_iff : (string D μ hμ).e i k = none ↔ k = 0 := by
  simp [string]

/-- `f` vanishes only at `bₙ`. -/
@[simp]
theorem string_f_eq_none_iff : (string D μ hμ).f i k = none ↔ k = Fin.last n := by
  have hk := k.isLt
  simp only [string, dite_eq_right_iff, reduceCtorEq, imp_false, Fin.ext_iff, Fin.val_last]
  omega

@[simp]
theorem string_e_zero : (string D μ hμ).e i 0 = none :=
  (string_e_eq_none_iff D μ hμ i 0).2 rfl

@[simp]
theorem string_e_succ (j : Fin n) : (string D μ hμ).e i j.succ = some j.castSucc := by
  rw [string_e_of_ne_zero D μ hμ i _ (by simp), Option.some_inj]
  simp [Fin.ext_iff]

@[simp]
theorem string_f_last : (string D μ hμ).f i (Fin.last n) = none :=
  (string_f_eq_none_iff D μ hμ i _).2 rfl

@[simp]
theorem string_f_castSucc (j : Fin n) : (string D μ hμ).f i j.castSucc = some j.succ := by
  rw [string_f_of_lt D μ hμ i _ (by simp), Option.some_inj]
  simp [Fin.ext_iff]

end Apply

/-- The crystal `B(n)` is seminormal. -/
theorem isSeminormal_string : (string D μ hμ).IsSeminormal := by
  refine isSeminormal_iff.2 fun i k ↦ ⟨?_, ?_, ?_, ?_⟩
  · exact WithBot.coe_nonneg.2 (Int.natCast_nonneg _)
  · rw [string_e_eq_none_iff, string_ε, WithBot.coe_eq_zero, Fin.ext_iff, Fin.val_zero]
    omega
  · rw [string_φ]
    exact WithBot.coe_nonneg.2 (by omega)
  · rw [string_f_eq_none_iff, string_φ, WithBot.coe_eq_zero, Fin.ext_iff, Fin.val_last]
    omega

/-! ### Checks

The crystal `B(1) ⊗ B(1)`, with `b₀` the highest element of `B(1)`. -/

section Checks

variable (ν : X) (hν : D.pairing ν (D.coroot default) = (1 : ℕ)) (i : ι)

/-- `f (b₀ ⊗ b₀) = b₁ ⊗ b₀`. -/
example : ((string D ν hν).tensor (string D ν hν)).f i (0, 0) = some (1, 0) := by
  rw [tensor_f_of_lt (by simp), string_f_of_lt D ν hν i 0 (by simp)]
  simp

/-- `f (b₁ ⊗ b₀) = b₁ ⊗ b₁`. -/
example : ((string D ν hν).tensor (string D ν hν)).f i (1, 0) = some (1, 1) := by
  rw [tensor_f_of_le (by simp), string_f_of_lt D ν hν i 0 (by simp)]
  simp

/-- `b₀ ⊗ b₁` is alone in its component: `e` and `f` send it to `0`. -/
example : ((string D ν hν).tensor (string D ν hν)).e i (0, 1) = none ∧
    ((string D ν hν).tensor (string D ν hν)).f i (0, 1) = none := by
  rw [tensor_e_of_le (by simp), tensor_f_of_le (by simp)]
  simp

end Checks

end KashiwaraCrystal

end TauCeti
