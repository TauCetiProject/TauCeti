/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import TauCeti.Data.Finsupp.Antidiagonal

/-!
# Partial derivatives of power series in supercommuting variables

For a label `γ`, this file constructs the right partial derivative `∂/∂p_γ` of power series in the
supercommuting variables `p_η` (`TauCeti.SuperMvPowerSeries.pderiv`). It removes one copy of `p_γ`
from the right end of each normal-ordered monomial: since
`p^J p_γ = (-1) ^ ε(J, γ) p^(J + γ)`, where `ε(J, γ)` (`TauCeti.koszulExponent`) counts the odd
variables of `J` larger than `γ` when `γ` is odd, its coefficients are

`(∂f/∂p_γ)_J = (J γ + 1) • (-1) ^ ε(J, γ) • f_(J + γ)`

(`TauCeti.SuperMvPowerSeries.coeff_pderiv`). The coefficients stay on the left, so no twist by `σ`
enters. The factor `J γ + 1` is the exponent of an even variable; for an odd variable it is `1`
wherever `f_(J + γ)` can be nonzero.

The right derivative in an even variable is a derivation, and the one in an odd variable is a
derivation twisted on the right by the parity twist `TauCeti.SuperMvPowerSeries.twist`:

* `∂(x y) = x ∂y + ∂x y` for even `γ` (`TauCeti.SuperMvPowerSeries.pderiv_mul_of_even`);
* `∂(x y) = x ∂y + ∂x twist(y)` for odd `γ` (`TauCeti.SuperMvPowerSeries.pderiv_mul_of_odd`).

When `σ` is the parity involution of the coefficients, the second rule is the usual right Leibniz
rule `∂(x y) = x ∂y + (-1) ^ |y| ∂x y` for homogeneous `y`. Derivatives in two variables
supercommute, `∂_γ ∂_η = (-1) ^ (par γ * par η) ∂_η ∂_γ`
(`TauCeti.SuperMvPowerSeries.pderiv_pderiv_comm`), and in particular the derivative in an odd
variable squares to zero (`TauCeti.SuperMvPowerSeries.pderiv_pderiv_self_of_odd`).

In symplectic field theory the variables `p_γ` are attached to the positive ends of holomorphic
curves. Their right derivatives enter the Poisson bracket of rational SFT, and the right action
`q_γ ↦ κ_γ ℏ ∂/∂p_γ` of the variables of a positive end on the potential of a cobordism
(Eliashberg–Givental–Hofer, §2.2, the two representations of the Weyl algebra on p. 49;
Latschev, §2.1).

## Main definitions

* `TauCeti.SuperMvPowerSeries.pderiv γ`: the right partial derivative in `p_γ`, an `R`-linear map.

## Main results

* `TauCeti.SuperMvPowerSeries.coeff_pderiv`: the coefficients of a derivative.
* `TauCeti.SuperMvPowerSeries.pderiv_X`: `∂p_η/∂p_γ` is `1` if `η = γ` and `0` otherwise.
* `TauCeti.SuperMvPowerSeries.pderiv_C_mul`: the derivative is linear over the coefficients.
* `TauCeti.SuperMvPowerSeries.pderiv_mul_of_even`, `TauCeti.SuperMvPowerSeries.pderiv_mul_of_odd`:
  the Leibniz rules.
* `TauCeti.SuperMvPowerSeries.pderiv_pderiv_comm`: partial derivatives supercommute.

## References

* Y. Eliashberg, A. Givental and H. Hofer, *Introduction to symplectic field theory*, Geom. Funct.
  Anal. (2000), Special Volume, Part II, 560–673, §2.2.
* J. Latschev, *Remarks on the rational SFT formalism*, arXiv:2212.01814, §2.1.
-/

public section

noncomputable section

open Finset
open Finsupp (single single_apply)

namespace TauCeti

namespace SuperMvPowerSeries

variable {Γ : Type*} [LinearOrder Γ] {par : Γ → ZMod 2} {R Q : Type*} [CommSemiring R] [Ring Q]
  [Algebra R Q] {σ : Q →ₐ[R] Q}

/-! ### Sign identities for removing a variable -/

/-- The sign for removing `p_γ` from the right of `p^K p^(L + γ)`, read through `p^L`. -/
private theorem neg_one_pow_koszulExponent_add_single_snd (K L : Γ →₀ ℕ) (γ : Γ) :
    (-1 : ℤˣ) ^ koszulExponent par (K + L) (single γ 1) *
        (-1) ^ koszulExponent par K (L + single γ 1) =
      (-1) ^ koszulExponent par K L * (-1) ^ koszulExponent par L (single γ 1) := by
  simp only [map_add, AddMonoidHom.add_apply, ← pow_add]
  rw [Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two (n := _ + _)]
  congr 1
  omega

/-- Moving `p_γ` once across all of `p^L`, in both directions, costs the odd degree of `L` when `γ`
is odd, apart from `p_γ` itself; when `γ` is even it costs nothing. -/
private theorem koszulExponent_single_add_koszulExponent_single (γ : Γ) (L : Γ →₀ ℕ) :
    koszulExponent par L (single γ 1) + koszulExponent par (single γ 1) L +
        oddDegree par (single γ 1) * L γ =
      oddDegree par (single γ 1) * oddDegree par L := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  induction L using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, AddMonoidHom.add_apply, Finsupp.add_apply, mul_add, ← hf, ← hg]
    omega
  | single η n =>
    simp only [koszulExponent_single_single, oddDegree_single, single_apply]
    rcases lt_trichotomy η γ with h | rfl | h
    · rcases h2 (par γ) with hγ | hγ <;> rcases h2 (par η) with hη | hη <;>
        simp [hγ, hη, h, h.ne, h.not_gt]
    · rcases h2 (par η) with hη | hη <;> simp [hη]
    · rcases h2 (par γ) with hγ | hγ <;> rcases h2 (par η) with hη | hη <;>
        simp [hγ, hη, h, h.ne', h.not_gt]

/-- The sign for removing `p_γ` from the right of `p^(K + γ) p^L`, read through `p^K`. -/
private theorem neg_one_pow_koszulExponent_add_single_fst (K L : Γ →₀ ℕ) (γ : Γ) :
    (-1 : ℤˣ) ^ koszulExponent par K L * (-1) ^ (oddDegree par (single γ 1) * oddDegree par L) *
        (-1) ^ koszulExponent par K (single γ 1) =
      (-1) ^ (oddDegree par (single γ 1) * L γ) * (-1) ^ koszulExponent par (K + L) (single γ 1) *
        (-1) ^ koszulExponent par (K + single γ 1) L := by
  have h := koszulExponent_single_add_koszulExponent_single (par := par) γ L
  simp only [map_add, AddMonoidHom.add_apply, ← pow_add]
  rw [Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two (n := _ + _)]
  congr 1
  omega

/-! ### The partial derivative -/

variable (par σ) in
/-- The **right partial derivative** `∂/∂p_γ` of a power series in supercommuting variables. It
removes `p_γ` from the right end of each normal-ordered monomial, so that
`(∂f/∂p_γ)_J = (J γ + 1) • (-1) ^ ε(J, γ) • f_(J + γ)` (`coeff_pderiv`), where `ε` is the Koszul
exponent. -/
def pderiv (γ : Γ) : SuperMvPowerSeries par σ →ₗ[R] SuperMvPowerSeries par σ where
  toFun x := ⟨fun J => ((J γ : Q) + 1) * ((-1 : ℤˣ) ^ koszulExponent par J (single γ 1) •
      x.coeff (J + single γ 1)), fun hJ => by
    rw [x.coeff_eq_zero_of_not_oddSquarefree fun h => hJ (h.mono le_self_add), smul_zero,
      mul_zero]⟩
  map_add' x y := by
    ext J
    simp [mul_add]
  map_smul' r x := by
    ext J
    simp only [coeff_smul, RingHom.id_apply]
    rw [smul_comm _ r, mul_smul_comm]

@[simp]
theorem coeff_pderiv (γ : Γ) (x : SuperMvPowerSeries par σ) (J : Γ →₀ ℕ) :
    (pderiv par σ γ x).coeff J =
      ((J γ : Q) + 1) *
        ((-1 : ℤˣ) ^ koszulExponent par J (single γ 1) • x.coeff (J + single γ 1)) :=
  (rfl)

/-- The derivative of a monomial containing `p_γ`. -/
theorem pderiv_monomial_add_single {γ : Γ} {J : Γ →₀ ℕ}
    (hJ : OddSquarefree par (J + single γ 1)) (a : Q) :
    pderiv par σ γ (monomial par σ (J + single γ 1) a) =
      (J γ + 1) • ((-1 : ℤˣ) ^ koszulExponent par J (single γ 1)) • monomial par σ J a := by
  ext K
  rw [coeff_pderiv, coeff_smul, coeff_smul, nsmul_eq_mul, Nat.cast_add_one]
  rcases eq_or_ne K J with rfl | hK
  · rw [coeff_monomial_same hJ, coeff_monomial_same (hJ.mono le_self_add)]
  · rw [coeff_monomial_ne hK, coeff_monomial_ne (add_left_injective _ |>.ne hK)]
    simp

/-- The derivative of a monomial not containing `p_γ` vanishes. -/
theorem pderiv_monomial_of_eq_zero {γ : Γ} {J : Γ →₀ ℕ} (hJ : J γ = 0) (a : Q) :
    pderiv par σ γ (monomial par σ J a) = 0 := by
  ext K
  have hK : K + single γ 1 ≠ J := fun h => by simp [← h] at hJ
  simp [coeff_monomial_ne hK]

@[simp]
theorem pderiv_C (γ : Γ) (a : Q) : pderiv par σ γ (C par σ a) = 0 := by
  rw [C_apply]
  exact pderiv_monomial_of_eq_zero Finsupp.zero_apply a

@[simp]
theorem pderiv_one (γ : Γ) : pderiv par σ γ (1 : SuperMvPowerSeries par σ) = 0 := by
  rw [← map_one (C par σ), pderiv_C]

@[simp]
theorem pderiv_X_self (γ : Γ) : pderiv par σ γ (X par σ γ) = 1 := by
  classical
  ext J
  rw [coeff_pderiv, coeff_X, coeff_one]
  by_cases hJ : J = 0 <;> simp [hJ]

@[simp]
theorem pderiv_X_of_ne {γ η : Γ} (h : η ≠ γ) : pderiv par σ γ (X par σ η) = 0 := by
  rw [X_def]
  exact pderiv_monomial_of_eq_zero (Finsupp.single_eq_of_ne' h) 1

theorem pderiv_X [DecidableEq Γ] (γ η : Γ) :
    pderiv par σ γ (X par σ η) = if η = γ then 1 else 0 := by
  split_ifs with h
  · subst h
    exact pderiv_X_self η
  · exact pderiv_X_of_ne h

/-- The right derivative is linear over the coefficients, which multiply from the left. -/
@[simp]
theorem pderiv_C_mul (γ : Γ) (a : Q) (x : SuperMvPowerSeries par σ) :
    pderiv par σ γ (C par σ a * x) = C par σ a * pderiv par σ γ x := by
  ext J
  simp only [coeff_pderiv, coeff_C_mul, mul_smul_comm, ← mul_assoc, ← Nat.cast_add_one]
  rw [Nat.cast_comm]

/-! ### The Leibniz rules -/

/-- The coefficient of `x * ∂y/∂p_γ` at `J`, as a sum over the splittings of `J + γ`, each
weighted by its exponent of `p_γ` on the right. -/
private theorem coeff_mul_pderiv (γ : Γ) (x y : SuperMvPowerSeries par σ) {J : Γ →₀ ℕ}
    (hJ : OddSquarefree par J) :
    (x * pderiv par σ γ y).coeff J =
      ∑ q ∈ (antidiagonal (J + single γ 1) : Finset ((Γ →₀ ℕ) × (Γ →₀ ℕ))), q.2 γ •
        ((-1 : ℤˣ) ^ koszulExponent par J (single γ 1) * (-1) ^ koszulExponent par q.1 q.2) •
          (x.coeff q.1 * (σ ^ oddDegree par q.1) (y.coeff q.2)) := by
  rw [coeff_mul _ _ hJ]
  refine Eq.trans ?_ (Finsupp.sum_antidiagonal_add_single_nsmul_snd J γ fun K L =>
    ((-1 : ℤˣ) ^ koszulExponent par J (single γ 1) * (-1) ^ koszulExponent par K L) •
      (x.coeff K * (σ ^ oddDegree par K) (y.coeff L))).symm
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  simp only [coeff_pderiv, ← Nat.cast_add_one, ← nsmul_eq_mul, map_nsmul, map_zsmul_unit,
    mul_smul_comm, ← hp, neg_one_pow_koszulExponent_add_single_snd, smul_comm _ (_ + 1),
    smul_smul]

/-- The coefficient of `∂x/∂p_γ * w` at `J`, for `w` the `|γ|₁`-fold parity twist of `y`, as a sum
over the splittings of `J + γ`, each weighted by its exponent of `p_γ` on the left. -/
private theorem coeff_pderiv_mul (γ : Γ) (x y w : SuperMvPowerSeries par σ)
    (hw : ∀ L, w.coeff L = ((-1 : ℤˣ) ^ (oddDegree par (single γ 1) * oddDegree par L)) •
      (σ ^ oddDegree par (single γ 1)) (y.coeff L)) {J : Γ →₀ ℕ} (hJ : OddSquarefree par J) :
    (pderiv par σ γ x * w).coeff J =
      ∑ q ∈ (antidiagonal (J + single γ 1) : Finset ((Γ →₀ ℕ) × (Γ →₀ ℕ))),
        q.1 γ • ((-1 : ℤˣ) ^ (oddDegree par (single γ 1) * q.2 γ)) •
          ((-1 : ℤˣ) ^ koszulExponent par J (single γ 1) * (-1) ^ koszulExponent par q.1 q.2) •
            (x.coeff q.1 * (σ ^ oddDegree par q.1) (y.coeff q.2)) := by
  rw [coeff_mul _ _ hJ]
  refine Eq.trans ?_ (Finsupp.sum_antidiagonal_add_single_nsmul_fst J γ fun K L =>
    ((-1 : ℤˣ) ^ (oddDegree par (single γ 1) * L γ)) •
      ((-1 : ℤˣ) ^ koszulExponent par J (single γ 1) * (-1) ^ koszulExponent par K L) •
        (x.coeff K * (σ ^ oddDegree par K) (y.coeff L))).symm
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  have hσ : (σ ^ oddDegree par p.1) ((σ ^ oddDegree par (single γ 1)) (y.coeff p.2)) =
      (σ ^ oddDegree par (p.1 + single γ 1)) (y.coeff p.2) := by
    rw [← AlgHom.mul_apply, ← pow_add, map_add]
  simp only [hw, coeff_pderiv, ← Nat.cast_add_one, ← nsmul_eq_mul, map_zsmul_unit,
    smul_mul_assoc, mul_smul_comm, hσ, ← hp, smul_comm _ (_ + 1), smul_smul, ← mul_assoc]
  rw [neg_one_pow_koszulExponent_add_single_fst]

/-- The Leibniz rule for the derivative in `p_γ`, for a factor `w` on the right which is `y`
twisted `|γ|₁` times by the parity twist. -/
private theorem pderiv_mul_of_coeff_eq (γ : Γ) (x y w : SuperMvPowerSeries par σ)
    (hw : ∀ L, w.coeff L = ((-1 : ℤˣ) ^ (oddDegree par (single γ 1) * oddDegree par L)) •
      (σ ^ oddDegree par (single γ 1)) (y.coeff L)) :
    pderiv par σ γ (x * y) = x * pderiv par σ γ y + pderiv par σ γ x * w := by
  refine ext_of_oddSquarefree fun J hJ => ?_
  have hoγ : oddDegree par (single γ 1) = if par γ = 1 then 1 else 0 := oddDegree_single par γ 1
  rw [coeff_add, coeff_mul_pderiv γ x y hJ, coeff_pderiv_mul γ x y w hw hJ, ← sum_add_distrib,
    coeff_pderiv, ← Nat.cast_add_one, ← nsmul_eq_mul]
  by_cases hJγ : OddSquarefree par (J + single γ 1)
  · -- Each splitting `(K, L)` of `J + γ` contributes `L γ + K γ = J γ + 1` times its term; for odd
    -- `γ`, exactly one of `K γ` and `L γ` is `1`.
    rw [coeff_mul _ _ hJγ, smul_sum, smul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_antidiagonal] at hq
    have hqγ : q.1 γ + q.2 γ = J γ + 1 := by simpa using congr($hq γ)
    have key : ∀ V : Q, (J γ + 1) • V =
        q.2 γ • V + q.1 γ • ((-1 : ℤˣ) ^ (oddDegree par (single γ 1) * q.2 γ)) • V := by
      intro V
      by_cases hγ : par γ = 1
      · have hJ0 := (oddSquarefree_add_single_iff.mp hJγ).2 hγ
        obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ : (q.1 γ = 0 ∧ q.2 γ = 1) ∨ (q.1 γ = 1 ∧ q.2 γ = 0) := by
          omega
        all_goals simp [h₁, h₂, hJ0]
      · simp [hoγ, hγ, ← hqγ, add_smul, add_comm]
    rw [smul_smul]
    exact key _
  · -- Here `γ` is odd and `J γ = 1`; the splittings with both parts odd-squarefree have
    -- `K γ = L γ = 1`, and their two contributions cancel.
    have hγ : par γ = 1 ∧ J γ = 1 := by
      rw [oddSquarefree_add_single_iff, not_and, not_imp] at hJγ
      obtain ⟨hγ, hJγ⟩ := hJγ hJ
      exact ⟨hγ, by have := oddSquarefree_iff.mp hJ γ hγ; omega⟩
    rw [coeff_eq_zero_of_not_oddSquarefree _ hJγ, smul_zero, smul_zero]
    refine (sum_eq_zero fun q hq => ?_).symm
    rw [mem_antidiagonal] at hq
    have hqγ : q.1 γ + q.2 γ = 2 := by simpa [hγ.2] using congr($hq γ)
    by_cases hK : OddSquarefree par q.1
    · by_cases hL : OddSquarefree par q.2
      · obtain ⟨h₁, h₂⟩ : q.1 γ = 1 ∧ q.2 γ = 1 := by
          have := oddSquarefree_iff.mp hK γ hγ.1
          have := oddSquarefree_iff.mp hL γ hγ.1
          omega
        simp [h₁, h₂, hoγ, hγ.1]
      · simp [coeff_eq_zero_of_not_oddSquarefree _ hL]
    · simp [coeff_eq_zero_of_not_oddSquarefree _ hK]

/-- **The Leibniz rule in an even variable**: the right derivative in an even variable `p_γ` is a
derivation. -/
theorem pderiv_mul_of_even {γ : Γ} (hγ : par γ = 0) (x y : SuperMvPowerSeries par σ) :
    pderiv par σ γ (x * y) = x * pderiv par σ γ y + pderiv par σ γ x * y :=
  pderiv_mul_of_coeff_eq γ x y y fun L => by simp [hγ]

/-- **The Leibniz rule in an odd variable**: the right derivative in an odd variable `p_γ` is a
derivation twisted on the right by the parity twist, `∂(x y) = x ∂y + ∂x twist(y)`. -/
theorem pderiv_mul_of_odd {γ : Γ} (hγ : par γ = 1) (x y : SuperMvPowerSeries par σ) :
    pderiv par σ γ (x * y) = x * pderiv par σ γ y + pderiv par σ γ x * twist par σ y :=
  pderiv_mul_of_coeff_eq γ x y _ fun L => by simp [hγ]

/-! ### Supercommutation of partial derivatives -/

/-- **The derivative in an odd variable squares to zero.** -/
theorem pderiv_pderiv_self_of_odd {γ : Γ} (hγ : par γ = 1) (x : SuperMvPowerSeries par σ) :
    pderiv par σ γ (pderiv par σ γ x) = 0 := by
  ext J
  have hJ : ¬OddSquarefree par (J + single γ 1 + single γ 1) := fun h => by
    simpa using (oddSquarefree_add_single_iff.mp h).2 hγ
  simp [coeff_eq_zero_of_not_oddSquarefree _ hJ]

/-- **Partial derivatives supercommute**: `∂_γ ∂_η = (-1) ^ (par γ * par η) ∂_η ∂_γ`. -/
theorem pderiv_pderiv_comm (γ η : Γ) (x : SuperMvPowerSeries par σ) :
    pderiv par σ γ (pderiv par σ η x) =
      ((-1 : ℤˣ) ^ (par γ * par η)) • pderiv par σ η (pderiv par σ γ x) := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases eq_or_ne γ η with rfl | hne
  · rcases h2 (par γ) with hγ | hγ
    · simp [hγ]
    · simp [pderiv_pderiv_self_of_odd hγ]
  -- The Koszul exponents of `p_γ` past `p_η` and of `p_η` past `p_γ` differ by `par γ * par η`.
  have hsign : (-1 : ℤˣ) ^ koszulExponent par (single γ 1) (single η 1) =
      (-1) ^ (par γ * par η) * (-1) ^ koszulExponent par (single η 1) (single γ 1) := by
    rcases hne.lt_or_gt with h | h <;> rcases h2 (par γ) with hγ | hγ <;>
      rcases h2 (par η) with hη | hη <;> simp [h, h.not_gt, hγ, hη]
  ext J
  simp only [coeff_pderiv, coeff_smul, Finsupp.add_apply, Finsupp.single_eq_of_ne' hne,
    Finsupp.single_eq_of_ne' hne.symm, add_zero, add_right_comm J (single γ 1), mul_smul_comm,
    smul_smul, ← mul_assoc]
  have hcast : ((J γ : Q) + 1) * ((J η : Q) + 1) = ((J η : Q) + 1) * ((J γ : Q) + 1) := by
    rw [← Nat.cast_add_one, ← Nat.cast_add_one, ← Nat.cast_mul, ← Nat.cast_mul, mul_comm]
  rw [hcast]
  congr 1
  simp only [map_add, AddMonoidHom.add_apply, pow_add, hsign]
  simp only [mul_left_comm, mul_assoc]

/-- The derivative in `p_γ` has parity `par γ` for the parity twist. -/
theorem pderiv_twist (γ : Γ) (x : SuperMvPowerSeries par σ) :
    pderiv par σ γ (twist par σ x) = ((-1 : ℤˣ) ^ par γ) • twist par σ (pderiv par σ γ x) := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  ext J
  simp only [coeff_pderiv, coeff_twist, coeff_smul, map_mul, map_add, map_natCast, map_one,
    map_zsmul_unit, mul_smul_comm, smul_smul]
  congr 1
  rcases h2 (par γ) with hγ | hγ <;> simp [hγ, pow_add, mul_comm]

end SuperMvPowerSeries

end TauCeti
