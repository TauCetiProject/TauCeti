/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Companion.Basic
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Polynomial.XPow.SubC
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
  the coordinates of `ν`. By `ν ≼ w` it is at least `wᵢ + ⋯ + wₙ₋₁`. Therefore in the basis
  `π ^ (-(w₀ + ⋯ + wᵢ₋₁)) X ^ i` the matrix of `Φ` is an integral companion matrix times
  `diag(π ^ w)`.

## Main results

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
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, mul_add, map_add]
  | monomial i a => simp [← C_mul_X_pow_eq_monomial]

/-- The iterates of `p ↦ X * σ(p)` on the powers of the root. -/
private theorem iterate_root_pow {P : L[X]} {Φ : AdjoinRoot P →ₛₗ[σ] AdjoinRoot P}
    (hΦ : ∀ p, Φ (AdjoinRoot.mk P p) = AdjoinRoot.mk P (X * p.map σ)) (r i : ℕ) :
    Φ^[r] (AdjoinRoot.root P ^ i) = AdjoinRoot.root P ^ (i + r) := by
  induction r with
  | zero => rfl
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
    ⟨(AdjoinRoot.powerBasis' (monic_X_pow_sub_C _ hk)).basis.reindex
      (finCongr ((AdjoinRoot.powerBasis'_dim _).trans (natDegree_X_pow_sub_C _))), k, fun _ ↦ m,
      hk.bot_lt, fun _ ↦ by field_simp, fun i ↦ ?_⟩
  have hroot : (AdjoinRoot.root (X ^ k - C (π ^ m))) ^ k = algebraMap L _ (π ^ m) := by
    have := AdjoinRoot.mk_self (f := X ^ k - C (π ^ m))
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
  rw [Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
    iterate_root_pow hΦ, pow_add, hroot, Algebra.smul_def, mul_comm]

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

/-- The relation given by a monic polynomial `P` of degree `n` in `L[X] / (P)`. -/
private theorem root_pow_eq_sum {P : L[X]} (hP : P.Monic) {n : ℕ} (hPn : P.natDegree = n) :
    AdjoinRoot.root P ^ n = ∑ i : Fin n, (-P.coeff i) • AdjoinRoot.root P ^ (i : ℕ) := by
  have h := congrArg (AdjoinRoot.mk P) hP.as_sum
  rw [AdjoinRoot.mk_self, map_add, map_pow, AdjoinRoot.mk_X, map_sum, eq_comm,
    add_eq_zero_iff_eq_neg, hPn, Finset.sum_range] at h
  simpa [Algebra.smul_def] using h

/-- For a monic polynomial `P` of degree `n`, the map `p ↦ X * σ(p)` on `L[X] / (P)` has the matrix
`k * diag(π ^ w)` in the basis `π ^ (-(w₀ + ⋯ + wᵢ₋₁)) X ^ i`, where `k` is a companion matrix. -/
private theorem exists_basis_toMatrix_eq_companion_mul_diagonal (hπ : π ≠ 0) (hσπ : σ π = π)
    {n : ℕ} {P : L[X]} (hP : P.Monic) (hPn : P.natDegree = n)
    {Φ : AdjoinRoot P →ₛₗ[σ] AdjoinRoot P}
    (hΦ : ∀ p, Φ (AdjoinRoot.mk P p) = AdjoinRoot.mk P (X * p.map σ)) (w : Fin n → ℤ) :
    ∃ e : Basis (Fin n) L (AdjoinRoot P), e.toMatrix (Φ ∘ e) =
      Matrix.companion (fun i : Fin n ↦ -P.coeff i * π ^ (prefixSum i w - ∑ i, w i)) *
        Matrix.diagonal fun i ↦ π ^ w i := by
  let b := (AdjoinRoot.powerBasis' hP).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim hP).trans hPn))
  have hb (i : Fin n) : b i = AdjoinRoot.root P ^ (i : ℕ) := by
    rw [Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, finCongr_symm,
      finCongr_apply_coe]
  let e := b.unitsSMul fun i : Fin n ↦ Units.mk0 π hπ ^ (-prefixSum i w)
  have he (i : Fin n) : e i = π ^ (-prefixSum i w) • AdjoinRoot.root P ^ (i : ℕ) := by
    rw [Basis.unitsSMul_apply, hb, Units.smul_def, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have hΦe (i : Fin n) : Φ (e i) = π ^ (-prefixSum i w) • AdjoinRoot.root P ^ (i + 1 : ℕ) := by
    rw [he, map_smulₛₗ, map_zpow₀, hσπ]
    exact congrArg _ (iterate_root_pow hΦ 1 i)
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
    have hsucc : prefixSum (j + 1) w = prefixSum j w + w j.castSucc :=
      prefixSum_succ (j.isLt.trans n.lt_succ_self) w
    simp only [Matrix.companion_apply_castSucc, ite_mul, one_mul, zero_mul, ite_smul, zero_smul,
      sum_ite_eq, mem_univ, ite_true]
    rw [he, smul_smul, ← zpow_add₀ hπ, Fin.val_succ, Fin.val_castSucc, hsucc]
    congr 2
    ring
  | last =>
    have hlast : ∑ i, w i = prefixSum n w + w (Fin.last n) := by
      rw [← prefixSum_of_le le_rfl w]
      exact prefixSum_succ n.lt_succ_self w
    simp only [Matrix.companion_apply_last]
    -- the last column expresses the relation `P = 0`
    rw [Fin.val_last, root_pow_eq_sum hP hPn, smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [he, smul_smul, smul_smul, mul_assoc, mul_assoc, ← zpow_add₀ hπ, ← zpow_add₀ hπ, mul_comm,
      hlast]
    congr 3
    ring

/-! ### The coefficients of the product -/

/-- The coefficients of `∏ q, (X ^ (k q) - π ^ (m q))`: if the sum of the `m q` over the complement
of every set `S` is at least `c (∑ q ∈ S, k q)`, then the `i`-th coefficient has valuation at most
`v π ^ c i`. -/
private theorem valuation_coeff_prod_X_pow_sub_C_le {J : Type*} [Fintype J] (hπ : π ≠ 0)
    (hvπ : v π < 1) {k : J → ℕ} {m : J → ℤ} {c : ℕ → ℤ}
    (h : ∀ S : Finset J, c (∑ q ∈ S, k q) + ∑ q ∈ S, m q ≤ ∑ q, m q) (i : ℕ) :
    v ((∏ q, (X ^ k q - C (π ^ m q))).coeff i) ≤ v π ^ c i := by
  classical
  have hvπ0 : 0 < v π := pos_iff_ne_zero.2 (v.ne_zero_iff.2 hπ)
  simp only [sub_eq_add_neg, ← C_neg]
  rw [Finset.prod_add, finsetSum_coeff]
  refine v.map_sum_le fun S _ ↦ ?_
  rw [prod_pow_eq_pow_sum, ← map_prod, mul_comm, coeff_C_mul_X_pow]
  split_ifs with hi
  · simp only [map_prod, v.map_neg, map_zpow₀]
    rw [prod_zpow_eq_zpow_sum_of_isUnit _ hvπ0.ne'.isUnit, hi]
    refine zpow_le_zpow_right_of_le_one₀ hvπ0 hvπ.le ?_
    linarith [sum_sdiff (f := m) (subset_univ S), h S]
  · rw [v.map_zero]
    exact zero_le

/-- Let the decreasing vector `ν ≼ w` consist of the fractions `m q / k q`, each repeated `k q`
times. Then `∑ q, m q = ∑ i, w i`, and the `i`-th coefficient of `∏ q, (X ^ (k q) - π ^ (m q))` has
valuation at most `v π ^ (wᵢ + ⋯ + wₙ₋₁)`. -/
private theorem valuation_coeff_prod_X_pow_sub_C_le_of_dominates {J : Type*} [Fintype J]
    (hπ : π ≠ 0) (hvπ : v π < 1) {n : ℕ} {ν : Fin n → ℚ} (hν : Antitone ν)
    {w : Fin n → ℤ} (h : Dominates ν fun i ↦ (w i : ℚ)) {k : J → ℕ} {m : J → ℤ}
    (hk : ∀ q, k q ≠ 0) (ε : Fin n ≃ Σ q, Fin (k q)) (hε : ∀ i, ν i = m (ε i).1 / k (ε i).1) :
    ∑ q, m q = ∑ i, w i ∧ ∀ i, v ((∏ q, (X ^ k q - C (π ^ m q))).coeff i) ≤
      v π ^ (∑ i, w i - prefixSum i w) := by
  obtain ⟨hsum, hle⟩ := dominates_iff_forall_prefixSum_le.1 h
  -- the blocks in `S` make up `∑ q ∈ S, k q` of the coordinates of `ν`
  have hblock (S : Finset J) :
      (∑ q ∈ S, m q : ℚ) = ∑ i ∈ (S.sigma fun _ ↦ univ).map ε.symm.toEmbedding, ν i := by
    rw [sum_map, sum_sigma]
    refine sum_congr rfl fun q _ ↦ ?_
    have := Nat.cast_ne_zero (R := ℚ).2 (hk q)
    simp [hε]
    field_simp
  have hmw : ∑ q, m q = ∑ i, w i := by
    have huniv := hblock univ
    rw [univ_sigma_univ, map_univ_equiv, ← hsum] at huniv
    exact_mod_cast huniv
  refine ⟨hmw, valuation_coeff_prod_X_pow_sub_C_le (c := fun i ↦ ∑ i, w i - prefixSum i w) hπ hvπ
    fun S ↦ ?_⟩
  have hS := hν.sum_le_prefixSum ((S.sigma fun _ ↦ univ).map ε.symm.toEmbedding)
  rw [← hblock, card_map, card_sigma] at hS
  simp only [card_univ, Fintype.card_fin] at hS
  rw [hmw, ← Int.cast_le (R := ℚ)]
  push_cast [Int.cast_prefixSum]
  linarith [hle (∑ q ∈ S, k q)]

/-! ### The companion matrix of a Newton vector -/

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
  have hπinj : Function.Injective fun i : ℤ ↦ π ^ i := fun i j hij ↦
    zpow_right_injective₀ hvπ0 hvπ.ne (by simpa using congrArg v hij)
  -- the slope `q = m q / k q` occurs `k q` times
  obtain ⟨k, m, ε, hk, hm, hε⟩ := exists_equiv_sigma_fin_and_eq_div hν.exists_int_card_mul_eq
  set P : L[X] := ∏ q, (X ^ k q - C (π ^ m q)) with hPdef
  have hP : P.Monic := monic_prod_of_monic _ _ fun q _ ↦ monic_X_pow_sub_C _ (hk q)
  have hPn : P.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun q _ ↦ monic_X_pow_sub_C _ (hk q)]
    simpa using (Fintype.card_congr ε).symm
  obtain ⟨Φ, hΦ⟩ := exists_semilinearMap_mk_eq σ
    (show P.map σ = P by simp [hPdef, Polynomial.map_prod, hσπ])
  have hs : Φ.HasNewtonSlopes π ν := by
    convert (hasNewtonSlopes_prod_X_pow_sub_C hπinj hσπ hk (fun q q' h ↦
      Subtype.ext ((hm q).trans (h.trans (hm q').symm))) hΦ).comp_equiv ε using 1
    ext i
    rw [Function.comp_apply, ← hm, hε]
  obtain ⟨hmw, hcoeff⟩ := valuation_coeff_prod_X_pow_sub_C_le_of_dominates hπ hvπ hν.antitone
    h hk ε fun i ↦ (hε i).symm.trans (hm _)
  obtain ⟨e, he⟩ := exists_basis_toMatrix_eq_companion_mul_diagonal hπ hσπ hP hPn hΦ w
  refine ⟨_, fun i ↦ ?_, ?_, he ▸ (Φ.hasNewtonSlopes_mulVecSemilinear_toMatrix_iff e).2 hs⟩
  · rw [v.map_mul, v.map_neg, map_zpow₀]
    refine (mul_le_mul_left (hcoeff i) _).trans_eq ?_
    rw [← zpow_add₀ hvπ0.ne', sub_add_sub_cancel', sub_self, zpow_zero]
  · -- up to sign the determinant is `a 0 = ± π ^ (∑ i, ν i - ∑ i, w i)`
    obtain _ | n := n
    · simp
    have hP0 : v (P.coeff 0) = v π ^ ∑ i, w i := by
      simp only [hPdef, coeff_zero_prod, map_prod, coeff_sub, coeff_X_pow, (hk _).symm,
        coeff_C_zero, ite_false, zero_sub, v.map_neg, map_zpow₀]
      rw [prod_zpow_eq_zpow_sum_of_isUnit _ hvπ0.ne'.isUnit, hmw]
    rw [Matrix.det_companion_succ, v.map_mul, v.map_mul, v.map_neg, map_zpow₀, Fin.val_zero, hP0,
      prefixSum_zero, ← zpow_add₀ hvπ0.ne']
    simp

end TauCeti
