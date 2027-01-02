/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Whittaker.Spherical
import TauCeti.Algebra.Ring.GeomSum

/-!
# The spherical Whittaker function of `GL₂`

Let `R` be a discrete valuation ring with uniformizer `ϖ`, finite residue field of `q` elements
and fraction field `K`, let `K₀ = GL₂(R)`, and let `ψ` be an additive character of `K` that is
trivial on `R` but not on `ϖ⁻¹ R`. Let `ℓ` be a Whittaker functional of a representation `ρ` of
`GL₂(K)` for `ψ`, and `v` a vector fixed by `K₀` on which the Hecke operators
`T₁ = [K₀ diag(ϖ, 1) K₀]` and `T₂ = [K₀ diag(ϖ, ϖ) K₀]` act by `q^{1/2} (α + β)` and `α β`.
So `α` and `β` are the Satake parameters of `v`, in the unitary normalization. This file computes
the Whittaker function `W_v(g) = ℓ (ρ g v)` on the matrices `diag(ϖ^m, 1)`:

`W_v(diag(ϖ^m, 1)) = q^{-m/2} h_m(α, β) ℓ(v)` for `m ≥ 0`, and `W_v(diag(ϖ^m, 1)) = 0` for `m < 0`,

where `h_m(α, β) = ∑_{i ≤ m} α^i β^{m-i}` is the complete homogeneous symmetric polynomial of degree
`m` in two variables. It satisfies `h₀ = 1`, `h₁ = α + β` and
`h_{m+2} = (α + β) h_{m+1} - α β h_m` (`TauCeti.geom_sum₂_add_two`), it is symmetric
(`geom_sum₂_comm`), and `h_m(α, α) = (m + 1) α^m` (`geom_sum₂_self`); its generating function is
`((1 - α Y)(1 - β Y))⁻¹` (`PowerSeries.mk_geom_sum₂_mul_one_sub_C_mul_X_add_C_mul_X_sq`,
`TauCeti.hasSum_geom_sum₂_mul_pow`). No case distinction `α ≠ β` is needed, and `α` and `β` need
not be units.

The proof reads the Hecke eigenvalues off the right cosets of the two double cosets: on the diagonal
values `w(a, b) = W_v(diag(ϖ^a, ϖ^b))` with `a ≥ b`, the operator `T₁` gives
`w(a + 1, b) q + w(a, b + 1)` and `T₂` gives `w(a + 1, b + 1)`
(`Representation.whittakerMap_doubleCosetOperator_minusculeDiag_apply_diagonal_zpow`), while
`w(a, b) = 0` for `a < b`. With `w(m + 1, 1) = α β w(m, 0)` the first identity becomes the
recurrence of `h_m` for `q^{m/2} w(m, 0)`. This is the rank-two case of Shintani's formula
(`Representation.whittakerMap_apply_diagonal_zpow_eq_diagramSchurPoly`), proved here directly from
the recurrence, without Schur polynomials.

The results are also stated intrinsically, for functions `W` on `GL₂(K)` with `W(u g) = ψ(x) W(g)`
for `u = !![1, x; 0, 1]`: these are the vectors of the representation coinduced from the character
`ψ` of the upper unitriangular group, with evaluation at `1` as Whittaker functional. A function of
this kind that is right invariant under `K₀` and an eigenfunction of `T₁` and `T₂` is determined by
its value `W(1)`.

## Main results

* `Representation.whittakerMap_apply_diagonal_zpow_one_eq_zero`: `W_v(diag(ϖ^m, 1)) = 0` for
  `m < 0`.
* `Representation.whittakerMap_apply_diagonal_pow_one`:
  `W_v(diag(ϖ^m, 1)) = q^{-m/2} h_m(α, β) ℓ(v)` for `m ≥ 0`.
* `Representation.coind_apply_diagonal_pow_one`: the same for a Whittaker function `W` that is
  spherical with the same Hecke eigenvalues, with `W(1)` in place of `ℓ(v)`.
* `Representation.coind_eq_of_apply_one_eq`: such a function is determined by `W(1)`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §3, Proposition 3.5 and its proof.
* D. Bump, *Automorphic Forms and Representations*, Cambridge Studies in Advanced Mathematics 55,
  Cambridge University Press (1997), §4.6, Theorem 4.6.5.
-/

public section

open Finset HeckeRing.GLn IsLocalRing Matrix Module TauCeti TauCeti.UpperUnitriangularGroup

namespace Representation

variable {R K k V : Type*} [CommRing R] [Field K] [Algebra R K] {ϖ : R} {π : Kˣ}
  [CommRing k] [AddCommGroup V] [Module k V] {ρ : Representation k (GL (Fin 2) K) V}
  {ψ : AddChar K kˣ}

/-- A diagonal matrix with entries `π ^ lᵢ`, for `l : Fin 2 → ℤ`, in the notation `![_, _]`. -/
private theorem fun_zpow_eq_vecCons (l : Fin 2 → ℤ) : (fun i ↦ π ^ l i) = ![π ^ l 0, π ^ l 1] := by
  ext i
  fin_cases i <;> rfl

private theorem antitone_vecCons_iff {a b : ℤ} : Antitone ![a, b] ↔ b ≤ a := by
  rw [Fin.antitone_iff_succ_le]
  simp [Fin.forall_fin_one]

/-- The solution of the recurrence of the diagonal values of a spherical Whittaker function of
`GL₂`: if `f(0) = c`, `s (α + β) f(0) = s² f(1)` and
`s (α + β) f(m + 1) = s² f(m + 2) + α β f(m)`, then `s^m f(m) = h_m(α, β) c` with
`h_m(α, β) = ∑_{i ≤ m} α^i β^{m-i}`. -/
private theorem pow_mul_eq_geom_sum₂_mul {s : kˣ} {α β c : k} {f : ℕ → k} (h0 : f 0 = c)
    (h1 : (s : k) * (α + β) * f 0 = (s : k) ^ 2 * f (0 + 1))
    (hrec : ∀ m, (s : k) * (α + β) * f (m + 1) = (s : k) ^ 2 * f (m + 2) + α * β * f m) (m : ℕ) :
    (s : k) ^ m * f m = (∑ i ∈ range (m + 1), α ^ i * β ^ (m - i)) * c := by
  let h (m : ℕ) : k := ∑ i ∈ range (m + 1), α ^ i * β ^ (m - i)
  suffices key : (s : k) ^ m * f m = h m * c ∧ (s : k) ^ (m + 1) * f (m + 1) = h (m + 1) * c from
    key.1
  induction m with
  | zero =>
    refine ⟨by simp [h, h0], (Units.mul_right_inj s).1 ?_⟩
    have e : h (0 + 1) = α + β := by simp [h, sum_range_succ, add_comm]
    rw [e, ← h0]
    linear_combination -h1
  | succ m ih =>
    refine ⟨ih.2, (Units.mul_right_inj s).1 ?_⟩
    have hh : h (m + 1 + 1) = (α + β) * h (m + 1) - α * β * h m := geom_sum₂_add_two α β m
    rw [hh]
    linear_combination (-(s : k) ^ (m + 1)) * hrec m + (α + β) * (s : k) * ih.2 -
      α * β * (s : k) * ih.1

/-! ### The diagonal values -/

section Diagonal

/-- **The support of a spherical Whittaker function of `GL₂` on the torus.** If `v` is fixed by
`GL₂(R)` and `ψ` is nontrivial on `ϖ⁻¹ R`, then `W_v(diag(ϖ^a, ϖ^b)) = 0` for `a < b`. -/
theorem whittakerMap_apply_diagonal_vecCons_zpow_eq_zero [NoZeroDivisors k]
    (hπ : algebraMap R K ϖ = π) (hψ : ∃ x : R, ψ ((π : K)⁻¹ * algebraMap R K x) ≠ 1)
    (ℓ : ρ.whittakerFunctionals ψ) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (integralGL R K (Fin 2)).subtype) 1) {a b : ℤ} (hab : a < b) :
    (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal ![π ^ a, π ^ b]) = 0 := by
  have h := whittakerMap_apply_diagonal_zpow_eq_zero (n := 1) hπ hψ ℓ hv (l := ![a, b])
    (by rw [antitone_vecCons_iff]; omega)
  rwa [fun_zpow_eq_vecCons] at h

/-- `W_v(diag(ϖ^m, 1)) = 0` for `m < 0`, if `v` is fixed by `GL₂(R)` and `ψ` is nontrivial on
`ϖ⁻¹ R`. -/
theorem whittakerMap_apply_diagonal_zpow_one_eq_zero [NoZeroDivisors k]
    (hπ : algebraMap R K ϖ = π) (hψ : ∃ x : R, ψ ((π : K)⁻¹ * algebraMap R K x) ≠ 1)
    (ℓ : ρ.whittakerFunctionals ψ) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (integralGL R K (Fin 2)).subtype) 1) {m : ℤ} (hm : m < 0) :
    (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal ![π ^ m, 1]) = 0 := by
  simpa using whittakerMap_apply_diagonal_vecCons_zpow_eq_zero hπ hψ ℓ hv (b := 0) hm

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- **The Hecke operator `T₁` on a spherical Whittaker function of `GL₂`.** If `ψ` is trivial on
`R`, `v` is fixed by `K₀ = GL₂(R)` and `a ≥ b`, then for `T₁ = [K₀ diag(ϖ, 1) K₀]`,
`W_{T₁ v}(diag(ϖ^a, ϖ^b)) = q W_v(diag(ϖ^{a+1}, ϖ^b)) + W_v(diag(ϖ^a, ϖ^{b+1}))`. -/
theorem whittakerMap_doubleCosetOperator_minusculeDiag_one_apply_diagonal_vecCons_zpow
    [Finite (ResidueField R)] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hψ : ∀ x : R, ψ (algebraMap R K x) = 1)
    (ℓ : ρ.whittakerFunctionals ψ) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (integralGL R K (Fin 2)).subtype) 1) {a b : ℤ} (hab : b ≤ a) :
    (whittakerMap ℓ (ρ.doubleCosetOperator (integralGL R K (Fin 2)) (minusculeDiag π 2 1) v)).val
        (GeneralLinearGroup.diagonal ![π ^ a, π ^ b]) =
      Nat.card (ResidueField R) *
          (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal ![π ^ (a + 1), π ^ b]) +
        (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal ![π ^ a, π ^ (b + 1)]) := by
  have h := whittakerMap_doubleCosetOperator_minusculeDiag_apply_diagonal_zpow (n := 1) hϖ hπ hψ
    ℓ hv (l := ![a, b]) (antitone_vecCons_iff.2 hab) (j := 1) (by norm_num)
  have h₀ : #((univ : Finset (Fin 2)).inversions fun i ↦ decide (i ∈ ({0} : Finset (Fin 2)))) =
      1 := by
    rw [card_eq_one]
    refine ⟨(0, 1), ?_⟩
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  have h₁ : #((univ : Finset (Fin 2)).inversions fun i ↦ decide (i ∈ ({1} : Finset (Fin 2)))) =
      0 := by
    rw [card_eq_zero]
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  simp only [fun_zpow_eq_vecCons] at h
  rw [show (univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} by decide, sum_pair (by decide),
    h₀, h₁] at h
  simpa using h

/-- **The Hecke operator `T₂` on a spherical Whittaker function of `GL₂`.** If `ψ` is trivial on
`R`, `v` is fixed by `K₀ = GL₂(R)` and `a ≥ b`, then for `T₂ = [K₀ diag(ϖ, ϖ) K₀]`,
`W_{T₂ v}(diag(ϖ^a, ϖ^b)) = W_v(diag(ϖ^{a+1}, ϖ^{b+1}))`. -/
theorem whittakerMap_doubleCosetOperator_minusculeDiag_two_apply_diagonal_vecCons_zpow
    [Finite (ResidueField R)] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hψ : ∀ x : R, ψ (algebraMap R K x) = 1)
    (ℓ : ρ.whittakerFunctionals ψ) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (integralGL R K (Fin 2)).subtype) 1) {a b : ℤ} (hab : b ≤ a) :
    (whittakerMap ℓ (ρ.doubleCosetOperator (integralGL R K (Fin 2)) (minusculeDiag π 2 2) v)).val
        (GeneralLinearGroup.diagonal ![π ^ a, π ^ b]) =
      (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal ![π ^ (a + 1), π ^ (b + 1)]) := by
  have h := whittakerMap_doubleCosetOperator_minusculeDiag_apply_diagonal_zpow (n := 1) hϖ hπ hψ
    ℓ hv (l := ![a, b]) (antitone_vecCons_iff.2 hab) (j := 2) le_rfl
  have h₀ : #((univ : Finset (Fin 2)).inversions fun i ↦ decide (i ∈ (univ : Finset (Fin 2)))) =
      0 := by
    rw [card_eq_zero]
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  simp only [fun_zpow_eq_vecCons] at h
  rw [show (univ : Finset (Fin 2)).powersetCard 2 = {univ} by decide, sum_singleton, h₀] at h
  simpa using h

variable [NoZeroDivisors k]

/-- **The spherical Whittaker function of `GL₂`.** Let `ψ` be trivial on `R` and not on `ϖ⁻¹ R`,
let `ℓ` be a Whittaker functional for `ψ` and `v` a vector fixed by `K₀ = GL₂(R)`. Let `s² = q` be
the size of the residue field, and suppose that `T₁ = [K₀ diag(ϖ, 1) K₀]` acts on `v` by
`s (α + β)` and `T₂ = [K₀ diag(ϖ, ϖ) K₀]` by `α β`. Then for `m ≥ 0`,

`W_v(diag(ϖ^m, 1)) = s^{-m} h_m(α, β) ℓ(v)`, with `h_m(α, β) = ∑_{i ≤ m} α^i β^{m-i}`.

For `m < 0` see `Representation.whittakerMap_apply_diagonal_zpow_one_eq_zero`. -/
theorem whittakerMap_apply_diagonal_pow_one (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hψ : ∀ x : R, ψ (algebraMap R K x) = 1)
    (hψ' : ∃ x : R, ψ ((π : K)⁻¹ * algebraMap R K x) ≠ 1) (ℓ : ρ.whittakerFunctionals ψ) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (integralGL R K (Fin 2)).subtype) 1)
    {s : kˣ} (hs : (s : k) ^ 2 = Nat.card (ResidueField R)) {α β : k}
    (hT₁ : ρ.doubleCosetOperator (integralGL R K (Fin 2)) (minusculeDiag π 2 1) v =
      ((s : k) * (α + β)) • v)
    (hT₂ : ρ.doubleCosetOperator (integralGL R K (Fin 2)) (minusculeDiag π 2 2) v = (α * β) • v)
    (m : ℕ) :
    (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal ![π ^ m, 1]) =
      (((s ^ m)⁻¹ : kˣ) : k) * (∑ i ∈ range (m + 1), α ^ i * β ^ (m - i)) *
        (ℓ : Dual k V) v := by
  -- an infinite residue field would give `s² = 0`, so `k = 0`
  nontriviality k
  have : Finite (ResidueField R) := by
    by_contra h
    rw [not_finite_iff_infinite] at h
    exact pow_ne_zero 2 s.ne_zero (by rw [hs, Nat.card_eq_zero_of_infinite, Nat.cast_zero])
  -- the diagonal values `w(a, b) = W_v(diag(ϖ^a, ϖ^b))`
  set w : ℤ → ℤ → k := fun a b ↦
    (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal ![π ^ a, π ^ b]) with hw
  have hT₁' {a b : ℤ} (hab : b ≤ a) :
      (s : k) * (α + β) * w a b = Nat.card (ResidueField R) * w (a + 1) b + w a (b + 1) := by
    have h := whittakerMap_doubleCosetOperator_minusculeDiag_one_apply_diagonal_vecCons_zpow hϖ hπ
      hψ ℓ hv hab
    rwa [hT₁, whittakerMap_apply_apply, map_smul, map_smul, ← whittakerMap_apply_apply,
      smul_eq_mul] at h
  have hT₂' {a b : ℤ} (hab : b ≤ a) : α * β * w a b = w (a + 1) (b + 1) := by
    have h := whittakerMap_doubleCosetOperator_minusculeDiag_two_apply_diagonal_vecCons_zpow hϖ hπ
      hψ ℓ hv hab
    rwa [hT₂, whittakerMap_apply_apply, map_smul, map_smul, ← whittakerMap_apply_apply,
      smul_eq_mul] at h
  have hw₀ : w 0 0 = (ℓ : Dual k V) v := by
    have h1 : GeneralLinearGroup.diagonal ![π ^ (0 : ℤ), π ^ (0 : ℤ)] = 1 := by
      rw [← map_one GeneralLinearGroup.diagonal]
      congr 1
      ext i
      fin_cases i <;> simp
    simp only [hw, h1, whittakerMap_apply_apply, map_one, one_apply_eq_self]
  have h₀ : (s : k) * (α + β) * w 0 0 = (s : k) ^ 2 * w (0 + 1 : ℕ) 0 := by
    have h := hT₁' (a := 0) (b := 0) le_rfl
    have hz : w 0 1 = 0 :=
      whittakerMap_apply_diagonal_vecCons_zpow_eq_zero hπ hψ' ℓ hv (by norm_num)
    rwa [zero_add, hz, add_zero, ← hs] at h
  have hrec (m : ℕ) : (s : k) * (α + β) * w (m + 1 : ℕ) 0 =
      (s : k) ^ 2 * w (m + 2 : ℕ) 0 + α * β * w m 0 := by
    have h := hT₁' (a := ((m + 1 : ℕ) : ℤ)) (b := 0) (by positivity)
    have h2 := hT₂' (a := (m : ℤ)) (b := 0) (by positivity)
    rw [zero_add] at h2
    rw [zero_add, ← hs, show ((m + 1 : ℕ) : ℤ) = m + 1 by push_cast; ring, ← h2] at h
    rwa [show ((m + 2 : ℕ) : ℤ) = m + 1 + 1 by push_cast; ring,
      show ((m + 1 : ℕ) : ℤ) = m + 1 by push_cast; ring]
  have hd : GeneralLinearGroup.diagonal ![π ^ m, (1 : Kˣ)] =
      GeneralLinearGroup.diagonal ![π ^ (m : ℤ), π ^ (0 : ℤ)] := by
    simp
  rw [hd, mul_assoc, ← pow_mul_eq_geom_sum₂_mul (f := fun m : ℕ ↦ w m 0) hw₀ h₀ hrec m,
    ← Units.val_pow_eq_pow_val, Units.inv_mul_cancel_left]

end Diagonal

/-! ### Whittaker functions -/

section Coind

variable (ψ) in
/-- Evaluation at `1`, as a Whittaker functional on the space of Whittaker functions. -/
private noncomputable def evalOne :
    ((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin 2) K).subtype).whittakerFunctionals ψ :=
  (whittakerFunctionalsEquiv _ ψ).symm (IntertwiningMap.id _)

private theorem whittakerMap_evalOne
    (W : coindV (upperUnitriangularGroup (Fin 2) K).subtype
      (ofLinearCharacter (adjacentChar ψ 1))) :
    whittakerMap (evalOne ψ) W = W := by
  rw [← whittakerFunctionalsEquiv_apply, evalOne, LinearEquiv.apply_symm_apply,
    IntertwiningMap.id_apply]

private theorem evalOne_apply
    (W : coindV (upperUnitriangularGroup (Fin 2) K).subtype
      (ofLinearCharacter (adjacentChar ψ 1))) :
    (evalOne ψ : Dual k _) W = W 1 := by
  rw [evalOne, coe_whittakerFunctionalsEquiv_symm_apply, IntertwiningMap.id_apply]

variable [IsDomain R] [IsDiscreteValuationRing R] [NoZeroDivisors k]

/-- **The spherical Whittaker function of `GL₂`, intrinsically.** Let `ψ` be trivial on `R` and not
on `ϖ⁻¹ R`, and let `W` be a Whittaker function for `ψ` (a function with
`W(u g) = ψ(u₀₁) W(g)` for `u` upper unitriangular) that is right invariant under `K₀ = GL₂(R)`.
Let `s² = q` be the size of the residue field, and suppose that `T₁ = [K₀ diag(ϖ, 1) K₀]` acts on
`W` by `s (α + β)` and `T₂ = [K₀ diag(ϖ, ϖ) K₀]` by `α β`. Then for `m ≥ 0`,

`W(diag(ϖ^m, 1)) = s^{-m} h_m(α, β) W(1)`, with `h_m(α, β) = ∑_{i ≤ m} α^i β^{m-i}`. -/
theorem coind_apply_diagonal_pow_one (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hψ : ∀ x : R, ψ (algebraMap R K x) = 1)
    (hψ' : ∃ x : R, ψ ((π : K)⁻¹ * algebraMap R K x) ≠ 1)
    {W : coindV (upperUnitriangularGroup (Fin 2) K).subtype (ofLinearCharacter (adjacentChar ψ 1))}
    (hW : W ∈ weightSpace (((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin 2) K).subtype).comp (integralGL R K (Fin 2)).subtype) 1)
    {s : kˣ} (hs : (s : k) ^ 2 = Nat.card (ResidueField R)) {α β : k}
    (hT₁ : ((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin 2) K).subtype).doubleCosetOperator (integralGL R K (Fin 2))
        (minusculeDiag π 2 1) W = ((s : k) * (α + β)) • W)
    (hT₂ : ((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin 2) K).subtype).doubleCosetOperator (integralGL R K (Fin 2))
        (minusculeDiag π 2 2) W = (α * β) • W)
    (m : ℕ) :
    W (GeneralLinearGroup.diagonal ![π ^ m, 1]) =
      (((s ^ m)⁻¹ : kˣ) : k) * (∑ i ∈ range (m + 1), α ^ i * β ^ (m - i)) * W 1 := by
  have h := whittakerMap_apply_diagonal_pow_one hϖ hπ hψ hψ' (evalOne ψ) hW hs hT₁ hT₂ m
  rwa [whittakerMap_evalOne, evalOne_apply] at h

/-- **Uniqueness of the spherical Whittaker function of `GL₂`.** Let `ψ` be trivial on `R` and not
on `ϖ⁻¹ R`. Two Whittaker functions for `ψ` that are right invariant under `K₀ = GL₂(R)` and
eigenfunctions of `T₁ = [K₀ diag(ϖ, 1) K₀]` and `T₂ = [K₀ diag(ϖ, ϖ) K₀]` with the same eigenvalues
are equal as soon as they agree at `1`. -/
theorem coind_eq_of_apply_one_eq [Finite (ResidueField R)] [IsFractionRing R K] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π)
    (hψ : ∀ x : R, ψ (algebraMap R K x) = 1)
    (hψ' : ∃ x : R, ψ ((π : K)⁻¹ * algebraMap R K x) ≠ 1)
    {W W' : coindV (upperUnitriangularGroup (Fin 2) K).subtype
      (ofLinearCharacter (adjacentChar ψ 1))}
    (hW : W ∈ weightSpace (((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin 2) K).subtype).comp (integralGL R K (Fin 2)).subtype) 1)
    (hW' : W' ∈ weightSpace (((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin 2) K).subtype).comp (integralGL R K (Fin 2)).subtype) 1)
    {c₁ c₂ : k}
    (hT₁ : ((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin 2) K).subtype).doubleCosetOperator (integralGL R K (Fin 2))
        (minusculeDiag π 2 1) W = c₁ • W)
    (hT₁' : ((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin 2) K).subtype).doubleCosetOperator (integralGL R K (Fin 2))
        (minusculeDiag π 2 1) W' = c₁ • W')
    (hT₂ : ((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin 2) K).subtype).doubleCosetOperator (integralGL R K (Fin 2))
        (minusculeDiag π 2 2) W = c₂ • W)
    (hT₂' : ((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin 2) K).subtype).doubleCosetOperator (integralGL R K (Fin 2))
        (minusculeDiag π 2 2) W' = c₂ • W')
    (h1 : W 1 = W' 1) : W = W' := by
  have hd := sub_mem hW hW'
  have hT (j : ℕ) (hj : j ≤ 2) : ∃ c : k, ((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin 2) K).subtype).doubleCosetOperator (integralGL R K (Fin 2))
        (minusculeDiag π 2 j) (W - W') = c • (W - W') := by
    interval_cases j
    · refine ⟨1, ?_⟩
      rw [minusculeDiag_zero, doubleCosetOperator_apply_of_mem_normalizer (one_mem _) hd, map_one,
        one_smul, one_apply_eq_self]
    · exact ⟨c₁, by rw [map_sub, hT₁, hT₁', smul_sub]⟩
    · exact ⟨c₂, by rw [map_sub, hT₂, hT₂', smul_sub]⟩
  have h := whittakerMap_apply_eq_zero_of_apply_eq_zero (n := 1) hϖ hπ hψ hψ' (evalOne ψ) hd hT
    (by rw [evalOne_apply, Submodule.coe_sub, Pi.sub_apply, h1, sub_self])
  rwa [whittakerMap_evalOne, sub_eq_zero] at h

end Coind

end Representation
