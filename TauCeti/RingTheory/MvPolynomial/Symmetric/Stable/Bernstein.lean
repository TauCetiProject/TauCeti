/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Straightening
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.AdjacentColumns

/-!
# Bernstein's creation operators

For an integer `m`, **Bernstein's operator** on the ring `Λ_R` of symmetric functions over a
commutative ring `R` is

`B_m = ∑_(i ≥ 0) (-1)ⁱ h_(m+i) e_i^⊥`,

where `h_(m+i)` acts by multiplication (and vanishes when `m + i < 0`) and `e_i^⊥` is the skewing
operator of the elementary symmetric function `e_i`, the adjoint of multiplication by `e_i`
(`TauCeti.SymmetricFunction.skew`). On a symmetric function of degree `n` only the terms with
`i ≤ n` are nonzero, so the sum is finite on each element
(`TauCeti.SymmetricFunction.bernstein_apply_eq_sum`).

The operators `B_m` create Jacobi--Trudi determinants one row at a time. For an integer sequence
`α = (α₀, …, α_(l-1))` let `s_α = det (h_(αᵢ - i + j))` (`TauCeti.SymmetricFunction.schurInt`).
Then `B_m s_α = s_(m, α)` (`TauCeti.SymmetricFunction.bernstein_schurInt`), so

`B_(α₀) ⋯ B_(α_(l-1)) (1) = s_α`

(`TauCeti.SymmetricFunction.list_prod_bernstein_apply_one`); for a partition `λ` this produces
the Schur function `s_λ`. Together with the adjacent exchange relation of the straightening
rule, this gives the commutation relation `B_m B_n = - B_(n-1) B_(m+1)`
(`TauCeti.SymmetricFunction.bernstein_mul_bernstein`), and the vanishing rule for repeated
shifted entries gives `B_m B_(m+1) = 0`
(`TauCeti.SymmetricFunction.bernstein_mul_bernstein_add_one`).

The proof of `B_m s_α = s_(m, α)` expands `s_(m, α)` along its first row `(h_(m+c))_c`. The
minor of the entry `h_(m+c)` is `e_c^⊥ s_α`. To see this, collect the operators `e_c^⊥` into
the generating series `g ↦ ∑_c tᶜ e_c^⊥ g`. It is a ring homomorphism from `Λ_R` to power series
over `Λ_R`, because `Δ(e_c) = ∑_(a+b=c) e_a ⊗ e_b`, and it sends `h_k` to `h_k + t h_(k-1)`. So it
sends `s_α` to the determinant of the matrix `(h_(αᵢ - i + j) + t h_(αᵢ - i + j - 1))`, whose
coefficient of `tᶜ` is that minor (`Matrix.det_submatrix_succ_add_smul_submatrix_castSucc`).

## Main definitions

* `TauCeti.SymmetricFunction.bernstein R m`: Bernstein's operator `B_m` on `Λ_R`.

## Main results

* `TauCeti.SymmetricFunction.bernstein_apply_eq_sum`: `B_m x = ∑_(i < N) (-1)ⁱ h_(m+i) e_i^⊥ x`
  for every `N` beyond which the `e_i^⊥ x` vanish.
* `TauCeti.SymmetricFunction.bernstein_schurInt`: `B_m s_α = s_(m, α)`.
* `TauCeti.SymmetricFunction.bernstein_apply_one`: `B_m 1 = h_m`.
* `TauCeti.SymmetricFunction.list_prod_bernstein_apply_one`:
  `B_(α₀) ⋯ B_(α_(l-1)) (1) = s_α`.
* `TauCeti.SymmetricFunction.bernstein_mul_bernstein`: `B_m B_n = - B_(n-1) B_(m+1)`.
* `TauCeti.SymmetricFunction.bernstein_mul_bernstein_add_one`: `B_m B_(m+1) = 0`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Example 29.
* A. V. Zelevinsky, *Representations of Finite Classical Groups: A Hopf Algebra Approach*,
  Lecture Notes in Mathematics 869, Springer, 1981, Section 4.20.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Exercise 2.9.1.
-/

public section

namespace TauCeti

namespace SymmetricFunction

open DirectSum Finset

variable {R : Type*} [CommRing R]

/-! ### Skewing by elementary symmetric functions -/

/-- `⟨e_c, h_a⟩` is `1` when `c = a ≤ 1` and `0` otherwise: for `c = a` it pairs the Schur
functions of the one-column and the one-row partition, which agree only when `a ≤ 1`. -/
private theorem hallInner_esymm_hsymm (c a : ℕ) :
    hallInner R (of _ c (stableEsymm R c)) (of _ a (stableHsymm R a)) =
      if c = a ∧ a ≤ 1 then 1 else 0 := by
  rcases eq_or_ne c a with rfl | h
  · rw [hallInner_of_of, ← stableSchur_ones, ← stableSchur_indiscrete,
      stableHallInner_stableSchur]
    exact if_congr (by rw [← Nat.Partition.card_parts_le_one_iff]; simp) rfl rfl
  · simp [h]

/-- `e_c^⊥ h_k` is `h_k` for `c = 0`, `h_(k-1)` for `c = 1`, and `0` for `c ≥ 2`. -/
private theorem skew_esymm_hsymmInt (c : ℕ) (k : ℤ) :
    skew R (of _ c (stableEsymm R c)) (hsymmInt R k) =
      if c = 0 then hsymmInt R k else if c = 1 then hsymmInt R (k - 1) else 0 := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [hsymmInt_of_neg hk, hsymmInt_of_neg (show k - 1 < 0 by omega)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [hsymmInt_natCast, skew_apply, comul_of_stableHsymm]
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hallInner_esymm_hsymm,
    ite_smul, one_smul, zero_smul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases le_or_gt c 1 with hc | hc
  · simp_rw [show ∀ x : ℕ, (c = x ∧ x ≤ 1) ↔ c = x from fun _ => ⟨And.left, fun h => ⟨h, h ▸ hc⟩⟩,
      Finset.sum_ite_eq, Finset.mem_range]
    interval_cases c
    · simp
    · rcases n with _ | n <;> simp
  · simp only [show c ≠ 0 by omega, show c ≠ 1 by omega, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ => by simp only [ite_eq_right_iff]; omega

/-- The generating series `g ↦ ∑_c tᶜ e_c^⊥ g` of the skewing operators of the elementary
symmetric functions, a ring homomorphism into power series over `Λ_R` because
`Δ(e_c) = ∑_(a+b=c) e_a ⊗ e_b`. -/
private noncomputable def skewEsymmSeries :
    SymmetricFunction R →+* PowerSeries (SymmetricFunction R) where
  toFun g := PowerSeries.mk fun c => skew R (of _ c (stableEsymm R c)) g
  map_one' := PowerSeries.ext fun c => by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simp only [hc, ↓reduceIte]
      rw [← of_stableSymmetricOne, skew_of_of_eq_zero_of_lt _ _ (by omega)]
  map_mul' g g' := PowerSeries.ext fun c => by
    let 𝓡 : Coalgebra.Repr R (of _ c (stableEsymm R c) : SymmetricFunction R) (ℕ × ℕ) :=
      { index := antidiagonal c
        left p := of _ p.1 (stableEsymm R p.1)
        right p := of _ p.2 (stableEsymm R p.2)
        eq := (comul_of_stableEsymm R c).symm }
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, skew_apply_mul 𝓡, 𝓡]
  map_zero' := PowerSeries.ext fun c => by simp
  map_add' g g' := PowerSeries.ext fun c => by simp

private theorem coeff_skewEsymmSeries (c : ℕ) (g : SymmetricFunction R) :
    PowerSeries.coeff c (skewEsymmSeries g) = skew R (of _ c (stableEsymm R c)) g := by
  simp [skewEsymmSeries]

/-- The generating series of the `e_c^⊥` sends `h_k` to `h_k + t h_(k-1)`. -/
private theorem skewEsymmSeries_hsymmInt (k : ℤ) :
    skewEsymmSeries (hsymmInt R k) =
      PowerSeries.C (hsymmInt R k) + PowerSeries.X * PowerSeries.C (hsymmInt R (k - 1)) := by
  refine PowerSeries.ext fun c => ?_
  rw [coeff_skewEsymmSeries, skew_esymm_hsymmInt, map_add]
  rcases c with _ | _ | c <;> simp [PowerSeries.coeff_C, PowerSeries.coeff_X]

variable (R) in
/-- The minor `det (h_(αᵢ - i + j'))` of the matrix `(h_(αᵢ - i + j - 1))_(i < l, j ≤ l)` without
column `c`; it is `e_c^⊥ s_α`. -/
private noncomputable def schurIntMinor {l : ℕ} (α : Fin l → ℤ) (c : Fin (l + 1)) :
    SymmetricFunction R :=
  (Matrix.of fun i j : Fin l => hsymmInt R (α i - (i : ℕ) + (c.succAbove j : ℕ) - 1)).det

/-- The generating series of the `e_c^⊥` sends `s_α` to `∑_c tᶜ` times the minor without column
`c`. -/
private theorem skewEsymmSeries_schurInt {l : ℕ} (α : Fin l → ℤ) :
    skewEsymmSeries (schurInt R α) =
      ∑ c : Fin (l + 1), PowerSeries.X ^ (c : ℕ) * PowerSeries.C (schurIntMinor R α c) := by
  let X : Matrix (Fin l) (Fin (l + 1)) (PowerSeries (SymmetricFunction R)) :=
    Matrix.of fun i k => PowerSeries.C (hsymmInt R (α i - (i : ℕ) + (k : ℕ) - 1))
  rw [schurInt_def, RingHom.map_det]
  convert Matrix.det_submatrix_succ_add_smul_submatrix_castSucc X PowerSeries.X using 1
  · congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, skewEsymmSeries_hsymmInt,
      Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, id_eq, smul_eq_mul, X,
      Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring_nf
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [schurIntMinor, RingHom.map_det]
    refine congrArg (_ * Matrix.det ·) (Matrix.ext fun i j => ?_)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      id_eq, X]

/-- `e_c^⊥ s_α` is the minor of `(h_(αᵢ - i + j - 1))_(i < l, j ≤ l)` without column `c`, and
vanishes for `c > l`. -/
private theorem skew_esymm_schurInt {l : ℕ} (α : Fin l → ℤ) (c : ℕ) :
    skew R (of _ c (stableEsymm R c)) (schurInt R α) =
      if h : c < l + 1 then schurIntMinor R α ⟨c, h⟩ else 0 := by
  rw [← coeff_skewEsymmSeries, skewEsymmSeries_schurInt, map_sum]
  simp_rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨c, h⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ c := fun h' => hb (Fin.ext h')
      split_ifs with h₁ h₂
      · omega
      · rfl
      · rfl
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h₁ h₂
    · have := b.isLt
      omega
    · rfl
    · rfl

/-- Two `R`-linear endomorphisms of `Λ_R` are equal once they agree on every Jacobi--Trudi
determinant `s_α`: the Schur functions, which form a basis, are among them. -/
private theorem ext_schurInt {f g : Module.End R (SymmetricFunction R)}
    (h : ∀ (l : ℕ) (α : Fin l → ℤ), f (schurInt R α) = g (schurInt R α)) : f = g :=
  (schurBasis R).ext fun μ => by
    rw [schurBasis_apply, of_stableSchur_eq_det_hsymmInt μ.2 le_rfl, ← schurInt_def]
    exact h _ _

/-! ### Bernstein's operators -/

variable (R) in
/-- **Bernstein's creation operator** `B_m = ∑_(i ≥ 0) (-1)ⁱ h_(m+i) e_i^⊥` on the symmetric
functions, for an integer `m`, with `h_k = 0` for `k < 0`. On a symmetric function of degree `n`
the terms with `i > n` vanish, so the sum is finite on each element; this is how it is defined,
degree by degree. It is characterized by `TauCeti.SymmetricFunction.bernstein_apply_eq_sum`. -/
noncomputable def bernstein (m : ℤ) : Module.End R (SymmetricFunction R) :=
  toModule R ℕ (SymmetricFunction R) fun n =>
    ∑ i ∈ range (n + 1),
      (LinearMap.mulLeft R ((-1) ^ i * hsymmInt R (m + i)) ∘ₗ
        skew R (of _ i (stableEsymm R i))) ∘ₗ lof R ℕ (fun n => stableSymmetricSubmodule R n) n

/-- On each symmetric function, `B_m` agrees with every long enough truncation of its sum. -/
private theorem exists_bernstein_apply_eq_sum (m : ℤ) (x : SymmetricFunction R) :
    ∃ M, ∀ M', M ≤ M' → bernstein R m x =
      ∑ i ∈ range M', (-1) ^ i * hsymmInt R (m + i) * skew R (of _ i (stableEsymm R i)) x := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, fun M' _ => by simp⟩
  | of n f =>
    refine ⟨n + 1, fun M' hM' => ?_⟩
    rw [bernstein, ← lof_eq_of R, toModule_lof, LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, lof_eq_of]
    refine Finset.sum_subset (Finset.range_subset_range.mpr hM') fun i _ hi => ?_
    rw [skew_of_of_eq_zero_of_lt _ _ (by simpa using hi), mul_zero]
  | add x y hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨max M N, fun M' hM' => ?_⟩
    rw [map_add, hM M' (le_of_max_le_left hM'), hN M' (le_of_max_le_right hM'),
      ← Finset.sum_add_distrib]
    simp [mul_add]

/-- **Bernstein's operator as a finite sum**: if `e_i^⊥ x = 0` for all `i ≥ N`, then
`B_m x = ∑_(i < N) (-1)ⁱ h_(m+i) e_i^⊥ x`. Such an `N` exists for every `x`, one past its
largest degree (`TauCeti.SymmetricFunction.exists_forall_skew_of_eq_zero`). -/
theorem bernstein_apply_eq_sum (m : ℤ) {x : SymmetricFunction R} {N : ℕ}
    (hN : ∀ i, N ≤ i → skew R (of _ i (stableEsymm R i)) x = 0) :
    bernstein R m x =
      ∑ i ∈ range N, (-1) ^ i * hsymmInt R (m + i) * skew R (of _ i (stableEsymm R i)) x := by
  obtain ⟨M, hM⟩ := exists_bernstein_apply_eq_sum m x
  rw [hM (max M N) (le_max_left M N)]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right M N))
    fun i _ hi => ?_).symm
  rw [hN i (by simpa using hi), mul_zero]

/-- **Bernstein's operator adds a row to a Jacobi--Trudi determinant**: for an integer sequence
`α = (α₀, …, α_(l-1))`, `B_m s_α = s_(m, α₀, …, α_(l-1))`. -/
@[simp]
theorem bernstein_schurInt (m : ℤ) {l : ℕ} (α : Fin l → ℤ) :
    bernstein R m (schurInt R α) = schurInt R (Fin.cons m α) := by
  rw [bernstein_apply_eq_sum m (N := l + 1) fun i hi => by
      simp [skew_esymm_schurInt, show ¬i < l + 1 by omega],
    ← Fin.sum_univ_eq_sum_range, schurInt_def (Fin.cons m α), Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [skew_esymm_schurInt, c.isLt, ↓reduceDIte, schurIntMinor]
  simp only [Matrix.of_apply, Fin.cons_zero, Fin.val_zero, Nat.cast_zero, sub_zero, Fin.eta]
  congr 2
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Fin.val_succ]
  push_cast
  ring_nf

/-- **Bernstein's operator on `1`**: `B_m 1 = h_m`. -/
@[simp]
theorem bernstein_apply_one (m : ℤ) : bernstein R m 1 = hsymmInt R m := by
  simpa using bernstein_schurInt (R := R) m (Fin.elim0 : Fin 0 → ℤ)

/-- **Bernstein's operators create Jacobi--Trudi determinants**: for an integer sequence
`α = (α₀, …, α_(l-1))`, `B_(α₀) ⋯ B_(α_(l-1)) (1) = s_α`. For the row lengths of a Young diagram
`λ` with at most `l` rows this is the Schur function `s_λ`
(`TauCeti.SymmetricFunction.schurInt_rowLen`). -/
theorem list_prod_bernstein_apply_one {l : ℕ} (α : Fin l → ℤ) :
    (List.ofFn fun i => bernstein R (α i)).prod 1 = schurInt R α := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, ih, bernstein_schurInt]
    exact congrArg _ (Fin.cons_self_tail α)

/-- **The commutation relation of Bernstein's operators**: `B_m B_n = - B_(n-1) B_(m+1)`. -/
theorem bernstein_mul_bernstein (m n : ℤ) :
    bernstein R m * bernstein R n = -(bernstein R (n - 1) * bernstein R (m + 1)) := by
  refine ext_schurInt fun l α => ?_
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, bernstein_schurInt]
  rw [← schurInt_update_sub_one_update_add_one (i := 0) (j := 1) _ rfl]
  congr 1
  ext k
  refine Fin.cases ?_ (Fin.cases ?_ fun k => ?_) k <;> simp [Fin.succ_succ_ne_one]

/-- **Consecutive Bernstein operators annihilate each other**: `B_m B_(m+1) = 0`. The commutation
relation `TauCeti.SymmetricFunction.bernstein_mul_bernstein` only gives `2 B_m B_(m+1) = 0`; here
`B_m B_(m+1) s_α = s_(m, m+1, α)` vanishes because its first two rows agree. -/
@[simp]
theorem bernstein_mul_bernstein_add_one (m : ℤ) : bernstein R m * bernstein R (m + 1) = 0 := by
  refine ext_schurInt fun l α => ?_
  simp only [mul_apply_eq_comp, bernstein_schurInt, LinearMap.zero_apply]
  exact schurInt_eq_zero_of_sub_eq _ (i := 0) (j := 1) (by simp) (by simp)

end SymmetricFunction

end TauCeti
