/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Floor
public import TauCeti.LinearAlgebra.Matrix.Companion.Basic
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import Mathlib.FieldTheory.KummerPolynomial
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.AdjoinRoot.ChineseRemainder
import TauCeti.RingTheory.Isocrystal.DecentBasis.Realization

/-!
# Companion matrices with given Newton slopes and invariants

Let `L` be a field with a valuation `v` and an endomorphism `σ` which fixes an element `π ≠ 0` with
`v π < 1`. Let `ν` be a Newton vector of length `n` and let `w` be an integral vector with `ν ≼ w`
in the dominance order. This file constructs an integral companion matrix `k` with determinant of
valuation `1` such that `x ↦ k * diag(π ^ w) * σ(x)` has the Newton slopes `ν`. This
is the converse to Mazur's inequality (`LinearMap.HasNewtonSlopes.dominates_of_toMatrix_eq`) for the
group `GL_n`.

Let the distinct slopes `q` of `ν` have the multiplicities `k_q`, and put `m_q = k_q q`, which is an
integer. Consider the polynomial `P = ∏_q (X ^ k_q - π ^ m_q)`. Its coefficients are fixed by `σ`,
so `Φ(p) = X * σ(p)` defines a `σ`-semilinear endomorphism of `L[X] / (P)`.

* On `L[X] / (X ^ k - π ^ m)` the powers of `X` form a basis with `Φ ^ k (X ^ i) = π ^ m X ^ i`, so
  the slope is `m / k` with multiplicity `k`. The factors of `P` are pairwise coprime, since the
  slopes are distinct, so by the Chinese remainder theorem `Φ` has the Newton slopes `ν`.
* The coefficient of `X ^ i` in `P` is a sum of terms `± π ^ s`, where `s` is a sum of `n - i` of
  the coordinates of `ν`, so `s ≥ νᵢ + ⋯ + νₙ₋₁`. By `ν ≼ w` this is at least `wᵢ + ⋯ + wₙ₋₁`.
  Therefore, in the basis
  `π ^ (-(w₀ + ⋯ + wᵢ₋₁)) X ^ i` the matrix of `Φ` is an integral companion matrix times
  `diag(π ^ w)`.

## Main results

* `TauCeti.exists_monic_semilinearMap_hasNewtonSlopes`: the polynomial `P` and the endomorphism `Φ`
  of `L[X] / (P)` for a Newton vector `ν`, with bounds for the coefficients of `P`.
* `TauCeti.exists_companion_mul_diagonal_hasNewtonSlopes`: the companion matrix of a Newton vector
  `ν ≼ w`.

## References

* R. Kottwitz and M. Rapoport, *On the existence of F-crystals*, Comment. Math. Helv. 78 (2003),
  153–184.
* J.-M. Fontaine and M. Rapoport, *Existence de filtrations admissibles sur des isocristaux*,
  Bull. Soc. Math. France 133 (2005), 73–86.
-/

public section

open Finset Module Polynomial

namespace TauCeti

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
  {σ : L →+* L} {π : L}

/-! ### The semilinear map `p ↦ X * σ(p)` -/

/-- If the coefficients of `P` are fixed by `σ`, then `p ↦ X * σ(p)` defines a `σ`-semilinear
endomorphism of `L[X] / (P)`. -/
private theorem exists_semilinearMap_mk_eq (σ : L →+* L) {P : L[X]} (h : P.map σ = P) :
    ∃ Φ : AdjoinRoot P →ₛₗ[σ] AdjoinRoot P,
      ∀ p, Φ (AdjoinRoot.mk P p) = AdjoinRoot.mk P (X * p.map σ) := by
  refine ⟨{ toFun x := AdjoinRoot.root P * AdjoinRoot.map σ P P h.symm.dvd x
            map_add' x y := by rw [map_add, mul_add]
            map_smul' c x := by
              rw [Algebra.smul_def, map_mul, AdjoinRoot.algebraMap_eq, AdjoinRoot.map_of,
                Algebra.smul_def, AdjoinRoot.algebraMap_eq, mul_left_comm] }, fun p ↦ ?_⟩
  rw [LinearMap.coe_mk, AddHom.coe_mk, AdjoinRoot.map_mk, map_mul, AdjoinRoot.mk_X]

/-- The iterates of `p ↦ X * σ(p)` on the powers of the root. -/
private theorem iterate_root_pow {P : L[X]} {Φ : AdjoinRoot P →ₛₗ[σ] AdjoinRoot P}
    (hΦ : ∀ p, Φ (AdjoinRoot.mk P p) = AdjoinRoot.mk P (X * p.map σ)) (r i : ℕ) :
    Φ^[r] (AdjoinRoot.root P ^ i) = AdjoinRoot.root P ^ (i + r) := by
  induction r with
  | zero => rw [Function.iterate_zero_apply, add_zero]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, ← AdjoinRoot.mk_X, ← map_pow, hΦ, Polynomial.map_pow,
      map_X, ← pow_succ', map_pow, add_assoc]

/-- On `L[X] / (X ^ k - π ^ m)`, the map `p ↦ X * σ(p)` has the slope `m / k` with multiplicity
`k`. -/
private theorem hasNewtonSlopes_X_pow_sub_C (m : ℤ) {k : ℕ} (hk : k ≠ 0)
    {Φ : AdjoinRoot (X ^ k - C (π ^ m)) →ₛₗ[σ] AdjoinRoot (X ^ k - C (π ^ m))}
    (hΦ : ∀ p, Φ (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ (X * p.map σ)) :
    Φ.HasNewtonSlopes π fun _ : Fin k ↦ (m / k : ℚ) := by
  refine LinearMap.hasNewtonSlopes_iff.2
    ⟨AdjoinRoot.rootPowBasis (monic_X_pow_sub_C _ hk) (natDegree_X_pow_sub_C _), k, fun _ ↦ m,
      hk.bot_lt, fun _ ↦ by field_simp, fun i ↦ ?_⟩
  rw [AdjoinRoot.rootPowBasis_apply, iterate_root_pow hΦ, pow_add, root_X_pow_sub_C_pow,
    Algebra.smul_def, AdjoinRoot.algebraMap_eq, mul_comm]

/-- Let the fractions `m q / k q` be distinct and let the powers of `π` be distinct. On the quotient
of `L[X]` by the product of the polynomials `X ^ (k q) - π ^ (m q)`, the map `p ↦ X * σ(p)` has the
slopes `m q / k q` with multiplicities `k q`. -/
private theorem hasNewtonSlopes_prod_X_pow_sub_C {J : Type*} [Fintype J]
    (hπ : Function.Injective fun i : ℤ ↦ π ^ i) (hσπ : σ π = π) {k : J → ℕ} {m : J → ℤ}
    (hk : ∀ q, k q ≠ 0) (hinj : Function.Injective fun q ↦ (m q / k q : ℚ))
    {Φ : AdjoinRoot (∏ q, (X ^ k q - C (π ^ m q))) →ₛₗ[σ]
      AdjoinRoot (∏ q, (X ^ k q - C (π ^ m q)))}
    (hΦ : ∀ p, Φ (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ (X * p.map σ)) :
    Φ.HasNewtonSlopes π fun x : Σ q, Fin (k q) ↦ (m x.1 / k x.1 : ℚ) := by
  choose Ψ hΨ using fun q ↦ exists_semilinearMap_mk_eq σ
    (show (X ^ k q - C (π ^ m q)).map σ = X ^ k q - C (π ^ m q) by simp [hσπ])
  have hcop : Pairwise fun q q' ↦
      IsCoprime (X ^ k q - C (π ^ m q)) (X ^ k q' - C (π ^ m q')) := fun q q' hqq' ↦ by
    refine isCoprime_X_pow_sub_C_X_pow_sub_C (sub_ne_zero.2 fun h ↦ hqq' (hinj ?_)).isUnit
    simp only [← zpow_natCast, ← zpow_mul] at h
    exact (div_eq_div_iff (Nat.cast_ne_zero.2 (hk q)) (Nat.cast_ne_zero.2 (hk q'))).2
      (mod_cast hπ h)
  let E := AdjoinRoot.equivPiOfPairwiseCoprime hcop (Associated.refl _)
  let Ψ' : (∀ q, AdjoinRoot (X ^ k q - C (π ^ m q))) →ₛₗ[σ]
      ∀ q, AdjoinRoot (X ^ k q - C (π ^ m q)) :=
    { toFun x q := Ψ q (x q)
      map_add' x y := funext fun q ↦ map_add _ _ _
      map_smul' c x := funext fun q ↦ map_smulₛₗ (Ψ q) c (x q) }
  refine (LinearMap.HasNewtonSlopes.piMap (Ψ := Ψ') hσπ (fun _ _ ↦ rfl) fun q ↦
    hasNewtonSlopes_X_pow_sub_C (m q) (hk q) (hΨ q)).of_linearEquiv E.symm.toLinearEquiv fun x ↦ ?_
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AlgEquiv.toLinearEquiv_apply, AlgEquiv.toLinearEquiv_apply, E.symm_apply_apply, hΦ,
    E.symm_apply_eq]
  ext q
  simp only [Ψ', LinearMap.coe_mk, AddHom.coe_mk, E, AdjoinRoot.equivPiOfPairwiseCoprime_mk, hΨ]

/-- For a monic polynomial `P` of degree `n`, the map `p ↦ X * σ(p)` on `L[X] / (P)` has the matrix
`k * diag(π ^ w)` in the basis `π ^ (-(w₀ + ⋯ + wᵢ₋₁)) X ^ i`, where `k` is a companion matrix. -/
private theorem exists_basis_toMatrix_eq_companion_mul_diagonal (hπ : π ≠ 0) (hσπ : σ π = π)
    {n : ℕ} {P : L[X]} (hP : P.Monic) (hPn : P.natDegree = n)
    {Φ : AdjoinRoot P →ₛₗ[σ] AdjoinRoot P}
    (hΦ : ∀ p, Φ (AdjoinRoot.mk P p) = AdjoinRoot.mk P (X * p.map σ)) (w : Fin n → ℤ) :
    ∃ e : Basis (Fin n) L (AdjoinRoot P), e.toMatrix (Φ ∘ e) =
      Matrix.companion (fun i : Fin n ↦ -P.coeff i * π ^ (prefixSum i w - ∑ i, w i)) *
        Matrix.diagonal fun i ↦ π ^ w i := by
  let e := (AdjoinRoot.rootPowBasis hP hPn).unitsSMul
    fun i : Fin n ↦ Units.mk0 π hπ ^ (-prefixSum i w)
  have he (i : Fin n) : e i = π ^ (-prefixSum i w) • AdjoinRoot.root P ^ (i : ℕ) := by
    rw [Basis.unitsSMul_apply, AdjoinRoot.rootPowBasis_apply, Units.smul_def,
      Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have hΦe (i : Fin n) : Φ (e i) = π ^ (-prefixSum i w) • AdjoinRoot.root P ^ (i + 1 : ℕ) := by
    rw [he, map_smulₛₗ, map_zpow₀, hσπ, ← iterate_root_pow hΦ 1 i, Function.iterate_one]
  refine ⟨e, Matrix.ext fun i j ↦ ?_⟩
  -- it suffices to expand `Φ (e j)` along the columns of the right-hand side
  suffices h : Φ (e j) = ∑ i, (Matrix.companion (fun i : Fin n ↦
      -P.coeff i * π ^ (prefixSum i w - ∑ i, w i)) * Matrix.diagonal fun i ↦ π ^ w i) i j • e i by
    rw [Basis.toMatrix_apply, Function.comp_apply, h, e.repr_sum_self]
  rw [hΦe]
  simp only [Matrix.mul_diagonal]
  obtain _ | n := n
  · exact j.elim0
  induction j using Fin.lastCases with
  | cast j =>
    have hsucc : prefixSum (j + 1) w = prefixSum j w + w j.castSucc := by
      rw [← Fin.val_castSucc j, prefixSum_succ j.castSucc.isLt, Fin.eta]
    simp only [Matrix.companion_apply_castSucc, ite_mul, one_mul, zero_mul, ite_smul, zero_smul,
      sum_ite_eq, mem_univ, ite_true]
    rw [he, smul_smul, ← zpow_add₀ hπ, Fin.val_succ, Fin.val_castSucc, hsucc]
    congr 2
    ring
  | last =>
    have hlast : ∑ i, w i = prefixSum n w + w (Fin.last n) := by
      have h := prefixSum_succ (Fin.last n).isLt w
      rwa [Fin.eta, Fin.val_last, prefixSum_of_le le_rfl] at h
    simp only [Matrix.companion_apply_last]
    -- the last column expresses the relation `P = 0`
    rw [Fin.val_last, AdjoinRoot.root_pow_eq_sum hP hPn, smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [he, smul_smul, smul_smul, mul_assoc, mul_assoc, ← zpow_add₀ hπ, ← zpow_add₀ hπ, mul_comm,
      hlast]
    congr 3
    ring

/-! ### The coefficients of the product -/

/-- The coefficients of `∏ q, (X ^ (k q) - π ^ (m q))`: if the sum of the `m q` over the complement
of every set `S` with `∑ q ∈ S, k q = i` is at least `c`, then the `i`-th coefficient has valuation
at most `v π ^ c`. -/
private theorem valuation_coeff_prod_X_pow_sub_C_le {J : Type*} [Fintype J] (hπ : π ≠ 0)
    (hvπ : v π < 1) {k : J → ℕ} {m : J → ℤ} {i : ℕ} {c : ℤ}
    (h : ∀ S : Finset J, ∑ q ∈ S, k q = i → c + ∑ q ∈ S, m q ≤ ∑ q, m q) :
    v ((∏ q, (X ^ k q - C (π ^ m q))).coeff i) ≤ v π ^ c := by
  classical
  have hvπ0 : 0 < v π := pos_iff_ne_zero.2 (v.ne_zero_iff.2 hπ)
  simp only [sub_eq_add_neg, ← C_neg]
  rw [Finset.prod_add, finsetSum_coeff]
  refine v.map_sum_le fun S _ ↦ ?_
  rw [prod_pow_eq_pow_sum, ← map_prod, mul_comm, coeff_C_mul_X_pow]
  split_ifs with hi
  · simp only [map_prod, v.map_neg, map_zpow₀]
    rw [prod_zpow_eq_zpow_sum_of_isUnit _ hvπ0.ne'.isUnit]
    refine zpow_le_zpow_right_of_le_one₀ hvπ0 hvπ.le ?_
    linarith [sum_sdiff (f := m) (subset_univ S), h S hi.symm]
  · rw [v.map_zero]
    exact zero_le

/-- Let the decreasing vector `ν` consist of the fractions `m q / k q`, each repeated `k q` times.
Then `∑ i, ν i = ∑ q, m q`, and the `i`-th coefficient of `∏ q, (X ^ (k q) - π ^ (m q))` has
valuation at most `v π ^ c`, where `c` is the least integer with `c ≥ νᵢ + ⋯ + νₙ₋₁`. -/
private theorem valuation_coeff_prod_X_pow_sub_C_le_ceil {J : Type*} [Fintype J]
    (hπ : π ≠ 0) (hvπ : v π < 1) {n : ℕ} {ν : Fin n → ℚ} (hν : Antitone ν) {k : J → ℕ} {m : J → ℤ}
    (hk : ∀ q, k q ≠ 0) (ε : Fin n ≃ Σ q, Fin (k q)) (hε : ∀ i, ν i = m (ε i).1 / k (ε i).1) :
    ∑ i, ν i = ∑ q, m q ∧ ∀ i, v ((∏ q, (X ^ k q - C (π ^ m q))).coeff i) ≤
      v π ^ ⌈∑ i, ν i - prefixSum i ν⌉ := by
  -- the blocks in `S` make up `∑ q ∈ S, k q` of the coordinates of `ν`
  have hblock (S : Finset J) :
      (∑ q ∈ S, m q : ℚ) = ∑ i ∈ (S.sigma fun _ ↦ univ).map ε.symm.toEmbedding, ν i := by
    rw [sum_map, sum_sigma]
    refine sum_congr rfl fun q _ ↦ ?_
    have := Nat.cast_ne_zero (R := ℚ).2 (hk q)
    simp [hε]
    field_simp
  have hsum : ∑ i, ν i = ∑ q, m q := by
    rw [Int.cast_sum, hblock univ, univ_sigma_univ, map_univ_equiv]
  refine ⟨hsum, fun i ↦ valuation_coeff_prod_X_pow_sub_C_le hπ hvπ fun S hS ↦ ?_⟩
  have h := hν.sum_le_prefixSum ((S.sigma fun _ ↦ univ).map ε.symm.toEmbedding)
  rw [← hblock, card_map, card_sigma] at h
  simp only [card_univ, Fintype.card_fin, hS] at h
  rw [← le_sub_iff_add_le, Int.ceil_le, hsum]
  push_cast
  linarith

/-! ### The isocrystal of a Newton vector -/

/-- Let `σ` fix an element `π ≠ 0` with `v π < 1`, and let `ν` be a Newton vector of length `n`.
Then there is a monic polynomial `P` of degree `n` with coefficients fixed by `σ` such that
`p ↦ X * σ(p)` has the Newton slopes `ν` on `L[X] / (P)`, the `i`-th coefficient of `P` has
valuation at most `v π ^ c` for the least integer `c ≥ νᵢ + ⋯ + νₙ₋₁`, and the constant coefficient
has valuation `v π ^ (ν₀ + ⋯ + νₙ₋₁)`, where the exponent is an integer. -/
theorem exists_monic_semilinearMap_hasNewtonSlopes (hπ : π ≠ 0) (hvπ : v π < 1) (hσπ : σ π = π)
    {n : ℕ} {ν : Fin n → ℚ} (hν : IsNewtonVector ν) :
    ∃ (P : L[X]) (Φ : AdjoinRoot P →ₛₗ[σ] AdjoinRoot P), P.Monic ∧ P.natDegree = n ∧
      P.map σ = P ∧ (∀ i, v (P.coeff i) ≤ v π ^ ⌈∑ i, ν i - prefixSum i ν⌉) ∧
      (∀ m : ℤ, ∑ i, ν i = m → v (P.coeff 0) = v π ^ m) ∧
      (∀ p, Φ (AdjoinRoot.mk P p) = AdjoinRoot.mk P (X * p.map σ)) ∧ Φ.HasNewtonSlopes π ν := by
  have hvπ0 : 0 < v π := pos_iff_ne_zero.2 (v.ne_zero_iff.2 hπ)
  have hπinj : Function.Injective fun i : ℤ ↦ π ^ i := fun i j hij ↦
    zpow_right_injective₀ hvπ0 hvπ.ne (by simpa using congrArg v hij)
  -- the slope `q = m q / k q` occurs `k q` times
  obtain ⟨k, m, ε, hk, hm, hε⟩ := exists_equiv_sigma_fin_and_eq_div hν.exists_int_card_mul_eq
  set P : L[X] := ∏ q, (X ^ k q - C (π ^ m q)) with hPdef
  have hPσ : P.map σ = P := by simp [hPdef, Polynomial.map_prod, hσπ]
  obtain ⟨Φ, hΦ⟩ := exists_semilinearMap_mk_eq σ hPσ
  obtain ⟨hsum, hcoeff⟩ := valuation_coeff_prod_X_pow_sub_C_le_ceil hπ hvπ hν.antitone hk ε
    fun i ↦ (hε i).symm.trans (hm _)
  refine ⟨P, Φ, monic_prod_of_monic _ _ fun q _ ↦ monic_X_pow_sub_C _ (hk q), ?_, hPσ, hcoeff,
    fun M hM ↦ ?_, hΦ, ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun q _ ↦ monic_X_pow_sub_C _ (hk q)]
    simpa using (Fintype.card_congr ε).symm
  · simp only [hPdef, coeff_zero_prod, map_prod, coeff_sub, coeff_X_pow, (hk _).symm,
      coeff_C_zero, ite_false, zero_sub, v.map_neg, map_zpow₀]
    rw [prod_zpow_eq_zpow_sum_of_isUnit _ hvπ0.ne'.isUnit]
    exact congrArg _ (mod_cast hsum.symm.trans hM)
  · convert (hasNewtonSlopes_prod_X_pow_sub_C hπinj hσπ hk (fun q q' h ↦
      Subtype.ext ((hm q).trans (h.trans (hm q').symm))) hΦ).comp_equiv ε using 1
    ext i
    rw [Function.comp_apply, ← hm, hε]

/-- **The converse to Mazur's inequality, by companion matrices.** Let `σ` fix an element
`π ≠ 0` with `v π < 1`. Let `ν` be a Newton vector and `w` an integral vector with `ν ≼ w`; it need
not be decreasing. Then there is a companion matrix `k` with integral entries and determinant of
valuation `1` such that `x ↦ k * diag(π ^ w) * σ(x)` has the Newton slopes `ν`. -/
theorem exists_companion_mul_diagonal_hasNewtonSlopes (hπ : π ≠ 0) (hvπ : v π < 1)
    (hσπ : σ π = π) {n : ℕ} {ν : Fin n → ℚ} (hν : IsNewtonVector ν) {w : Fin n → ℤ}
    (h : Dominates ν fun i ↦ (w i : ℚ)) :
    ∃ a : Fin n → L, (∀ i, v (a i) ≤ 1) ∧ v (Matrix.companion a).det = 1 ∧
      ((Matrix.companion a * Matrix.diagonal fun i ↦ π ^ w i).mulVecSemilinear σ).HasNewtonSlopes
        π ν := by
  have hvπ0 : 0 < v π := pos_iff_ne_zero.2 (v.ne_zero_iff.2 hπ)
  obtain ⟨hsum, hle⟩ := dominates_iff_forall_prefixSum_le.1 h
  obtain ⟨P, Φ, hP, hPn, -, hcoeff, hP0, hΦ, hs⟩ :=
    exists_monic_semilinearMap_hasNewtonSlopes hπ hvπ hσπ hν
  replace hcoeff (i : ℕ) : v (P.coeff i) ≤ v π ^ (∑ i, w i - prefixSum i w) := by
    refine (hcoeff i).trans (zpow_le_zpow_right_of_le_one₀ hvπ0 hvπ.le ?_)
    refine Int.cast_le.1 (le_trans (b := ∑ i, ν i - prefixSum i ν) ?_ (Int.le_ceil _))
    push_cast [Int.cast_prefixSum]
    linarith [hle i]
  obtain ⟨e, he⟩ := exists_basis_toMatrix_eq_companion_mul_diagonal hπ hσπ hP hPn hΦ w
  refine ⟨_, fun i ↦ ?_, ?_, he ▸ (Φ.hasNewtonSlopes_mulVecSemilinear_toMatrix_iff e).2 hs⟩
  · rw [v.map_mul, v.map_neg, map_zpow₀]
    refine (mul_le_mul_left (hcoeff i) _).trans_eq ?_
    rw [← zpow_add₀ hvπ0.ne', sub_add_sub_cancel', sub_self, zpow_zero]
  · -- up to sign the determinant is `a 0 = ± π ^ (∑ i, ν i - ∑ i, w i)`
    obtain _ | n := n
    · simp
    rw [Matrix.det_companion_succ, v.map_mul, v.map_mul, v.map_neg, map_zpow₀, Fin.val_zero,
      hP0 (∑ i, w i) (by push_cast; exact hsum.symm), prefixSum_zero, ← zpow_add₀ hvπ0.ne']
    simp

end TauCeti
