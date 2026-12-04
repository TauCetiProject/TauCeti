/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Data.Matrix.Mul
public import TauCeti.RepresentationTheory.PeriodRing.Regular
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Transition matrices and scaled period matrices over period rings

For a ring homomorphism `ι : A →+* B` (such as `B⁺ → B_max`) and a subsemiring `S : Subsemiring A`
(such as `S_B`), we establish the algebraic identities for transition matrices and scaled period
matrices of crystalline lattices: fixed-element lifting (`exists_mem_subsemiring_of_pow_mul_eq`),
`σ`-invariance and invertible lifting of `M⁻¹ * N` (`map_inv_mul_eq_self_of_mul_map_eq`,
`exists_transition_matrix_inv_of_mul_map_eq`, `exists_transition_matrix_of_isRegularPeriodRing`),
Frobenius-twist invariance (`mul_map_map_eq_of_commute`), height product
(`mul_eq_pow_smul_one_of_map_eq_pow_smul`), Galois scaling (`smul_mul_map_eq_of_map_eq_pow_smul`),
and the Frobenius matrix `U.map φA = v ^ a • (U * F)` (`exists_frob_transition_of_map_eq_pow_smul`).

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` (`frobTwist`, `exists_mem_bicommutant_of_fixed`,
`exists_transition_matrix`, `exists_map_mul_smul_eq`, `exists_frob_of_hasInvariantColumns`, and
the height product in `exists_isPeriodMatrixOf`).
-/

public section

namespace TauCeti.PeriodMatrix

section Semiring

variable {κ A B : Type*} [Semiring A] [Semiring B]

/-- If `ι u * ι p = 1` with `u ∈ S` and `ι p ^ m * b = ι w` with `w ∈ S`, then `b` lifts to `S`. -/
theorem exists_mem_subsemiring_of_pow_mul_eq (ι : A →+* B) {S : Subsemiring A}
    {p u w : A} {b : B} {m : ℕ} (hu : u ∈ S) (hw : w ∈ S)
    (hup : ι u * ι p = 1) (hb : ι p ^ m * b = ι w) : ∃ s ∈ S, ι s = b := by
  have hpow : ∀ n : ℕ, ι u ^ n * ι p ^ n = 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (ι u), hup, one_mul, ih]
  exact ⟨u ^ m * w, S.mul_mem (S.pow_mem hu m) hw, by
    rw [map_mul, map_pow, ← hb, ← mul_assoc, hpow m, one_mul]⟩

/-- If `M, N` satisfy `R * M.map σ = M` and `R * N.map σ = N`, then `σ` fixes `M⁻¹ * N`. -/
theorem map_inv_mul_eq_self_of_mul_map_eq [Fintype κ] [DecidableEq κ] (σ : B →+* B)
    {R : Matrix κ κ B} {M N : (Matrix κ κ B)ˣ}
    (hM : R * M.val.map σ = M.val) (hN : R * N.val.map σ = N.val) :
    (M⁻¹.val * N.val).map σ = M⁻¹.val * N.val := by
  have hmap : (M.val * (M⁻¹.val * N.val)).map σ = _ := Matrix.ext (σ.map_matrix_mul _ _)
  apply M.isUnit.mul_left_cancel
  calc M.val * (M⁻¹.val * N.val).map σ
      = R * (M.val.map σ * (M⁻¹.val * N.val).map σ) := by rw [← mul_assoc, hM]
    _ = R * (M.val * (M⁻¹.val * N.val)).map σ := by rw [← hmap]
    _ = N.val := by rw [← mul_assoc, M.mul_inv, one_mul, hN]
    _ = M.val * (M⁻¹.val * N.val) := by rw [← mul_assoc, M.mul_inv, one_mul]

/-- If `M, N` satisfy `R g * M.map (σ g) = M` and `R g * N.map (σ g) = N`, and `σ`-fixed elements
lift to `S ⊆ A` along injective `ι`, then `M⁻¹ * N` and `N⁻¹ * M` lift to mutual inverses over
`S`. -/
theorem exists_transition_matrix_inv_of_mul_map_eq [Fintype κ] [DecidableEq κ] {G : Type*}
    {ι : A →+* B} (hι : Function.Injective ι) {S : Subsemiring A} {σ : G → B →+* B}
    {R : G → Matrix κ κ B} {M N : (Matrix κ κ B)ˣ} (hM : ∀ g, R g * M.val.map (σ g) = M.val)
    (hN : ∀ g, R g * N.val.map (σ g) = N.val)
    (hlift : ∀ b : B, (∀ g, σ g b = b) → ∃ s ∈ S, ι s = b) :
    ∃ X X' : Matrix κ κ A, (∀ i j, X i j ∈ S) ∧ (∀ i j, X' i j ∈ S) ∧
      X.map ι = M⁻¹.val * N.val ∧ X'.map ι = N⁻¹.val * M.val ∧ X' * X = 1 ∧ X * X' = 1 := by
  choose X hX_mem hX using fun i j ↦ hlift ((M⁻¹.val * N.val) i j) fun g ↦
    congrFun (congrFun (map_inv_mul_eq_self_of_mul_map_eq (σ g) (hM g) (hN g)) i) j
  choose X' hX'_mem hX' using fun i j ↦ hlift ((N⁻¹.val * M.val) i j) fun g ↦
    congrFun (congrFun (map_inv_mul_eq_self_of_mul_map_eq (σ g) (hN g) (hM g)) i) j
  have hXm : (Matrix.of X).map ι = M⁻¹.val * N.val := Matrix.ext hX
  have hX'm : (Matrix.of X').map ι = N⁻¹.val * M.val := Matrix.ext hX'
  refine ⟨Matrix.of X, Matrix.of X', hX_mem, hX'_mem, hXm, hX'm, Matrix.map_injective hι ?_,
    Matrix.map_injective hι ?_⟩
  · have hm : (Matrix.of X' * Matrix.of X).map ι = _ := Matrix.ext (ι.map_matrix_mul _ _)
    dsimp only; rw [hm, hX'm, hXm, mul_assoc, ← mul_assoc M.val, M.mul_inv, one_mul, N.inv_mul,
      Matrix.map_one ι (map_zero ι) (map_one ι)]
  · have hm : (Matrix.of X * Matrix.of X').map ι = _ := Matrix.ext (ι.map_matrix_mul _ _)
    dsimp only; rw [hm, hXm, hX'm, mul_assoc, ← mul_assoc N.val, N.mul_inv, one_mul, M.inv_mul,
      Matrix.map_one ι (map_zero ι) (map_one ι)]

/-- Over a regular period ring `B` for `G` with invariant field `E`, the transition matrix
`M⁻¹ * N` between two solutions of `R g * g(M) = M` lifts to an invertible matrix over `E`. -/
theorem exists_transition_matrix_of_isRegularPeriodRing [Fintype κ] [DecidableEq κ]
    {F E G B : Type*} [Field F] [Field E] [CommRing B] [Algebra F B] [Algebra E B]
    [Monoid G] [MulSemiringAction G B] (h : IsRegularPeriodRing F E G B)
    {R : G → Matrix κ κ B} {M N : (Matrix κ κ B)ˣ}
    (hM : ∀ g, R g * M.val.map (MulSemiringAction.toRingHom G B g) = M.val)
    (hN : ∀ g, R g * N.val.map (MulSemiringAction.toRingHom G B g) = N.val) :
    ∃ X X' : Matrix κ κ E, X.map (algebraMap E B) = M⁻¹.val * N.val ∧
      X'.map (algebraMap E B) = N⁻¹.val * M.val ∧ X' * X = 1 ∧ X * X' = 1 := by
  have := h.isDomain
  obtain ⟨X, X', -, -, hX, hX', h1, h2⟩ := exists_transition_matrix_inv_of_mul_map_eq
    (S := ⊤) (algebraMap E B).injective hM hN fun b hb ↦ by
      obtain ⟨e, he⟩ := h.exists_algebraMap_mul_eq one_ne_zero fun g ↦ by simpa using hb g
      exact ⟨e, trivial, by simpa using he⟩
  exact ⟨X, X', hX, hX', h1, h2⟩

/-- If `φ` commutes with `σ` and fixes `R`, then `R * M.map σ = M` passes to `M.map φ`. -/
theorem mul_map_map_eq_of_commute [Fintype κ] {φ σ : B →+* B} {R M : Matrix κ κ B}
    (hcomm : ∀ b, φ (σ b) = σ (φ b)) (hR : R.map φ = R) (hM : R * M.map σ = M) :
    R * (M.map φ).map σ = M.map φ := by
  have hm : (R * M.map σ).map φ = _ := Matrix.ext (φ.map_matrix_mul _ _)
  have h := congrArg (Matrix.map · φ) hM
  rw [hm, hR] at h; simpa only [Matrix.map_map, Function.comp_def, hcomm] using h

end Semiring

section CommSemiring

variable {κ A B : Type*} [Fintype κ] [CommSemiring A] [CommSemiring B]

/-- If `U` lifts `c ^ a • M` and `U'` lifts `c ^ b • M⁻¹` along injective `ι`, then
`U * U' = c ^ (a + b) • 1`. -/
theorem mul_eq_pow_smul_one_of_map_eq_pow_smul [DecidableEq κ] {ι : A →+* B}
    (hι : Function.Injective ι) {c : A} {a b : ℕ} {M : (Matrix κ κ B)ˣ} {U U' : Matrix κ κ A}
    (hU : U.map ι = ι c ^ a • M.val) (hU' : U'.map ι = ι c ^ b • M⁻¹.val) :
    U * U' = c ^ (a + b) • (1 : Matrix κ κ A) := by
  have hm : (U * U').map ι = U.map ι * U'.map ι := Matrix.ext (ι.map_matrix_mul U U')
  apply Matrix.map_injective hι; dsimp only
  rw [hm, hU, hU', smul_mul_smul, ← pow_add, M.mul_inv]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- If `U` lifts `c ^ a • M` along injective `ι`, `gA` and `g` are compatible,
`R_A.map ι * M.map g = M`, and `g (ι c) * ι r = ι c`, then `(r ^ a • R_A) * U.map gA = U`. -/
theorem smul_mul_map_eq_of_map_eq_pow_smul {ι : A →+* B} (hι : Function.Injective ι)
    {gA : A →+* A} {g : B →+* B} (hcomp : ∀ x, ι (gA x) = g (ι x))
    {c r : A} (hcr : g (ι c) * ι r = ι c) {a : ℕ} {R_A U : Matrix κ κ A} {M : Matrix κ κ B}
    (hU : U.map ι = ι c ^ a • M) (hM : R_A.map ι * M.map g = M) :
    (r ^ a • R_A) * U.map gA = U := by
  have hm : ((r ^ a • R_A) * U.map gA).map ι = _ := Matrix.ext (ι.map_matrix_mul _ _)
  have hUg : (U.map gA).map ι = g (ι c) ^ a • M.map g := by
    ext i j; simpa [hcomp] using congrArg g (congrFun (congrFun hU i) j)
  have hR : (r ^ a • R_A).map ι = ι r ^ a • R_A.map ι := by ext i j; simp
  apply Matrix.map_injective hι; dsimp only
  rw [hm, hR, hUg, smul_mul_smul, ← mul_pow, mul_comm (ι r), hcr, hM, hU]

/-- If `U` lifts `(e * τ) ^ a • M`, `φ(ι τ) = ι(e * τ * v)`, `φA e ∈ S` has inverse `w ∈ S`, and
`X, X'` over `S` are mutual inverses with `X.map ι = M⁻¹ * φ(M)`, then `F = (φA e) ^ a • X` and
`F' = w ^ a • X'` lie over `S`, satisfy `F' * F = F * F' = 1`, and give
`U.map φA = v ^ a • (U * F)`. -/
theorem exists_frob_transition_of_map_eq_pow_smul [DecidableEq κ] {ι : A →+* B}
    (hι : Function.Injective ι) {φA : A →+* A} {φ : B →+* B}
    (hcomp : ∀ x, ι (φA x) = φ (ι x)) {S : Subsemiring A} {e τ v w : A} {a : ℕ}
    {M : (Matrix κ κ B)ˣ} {U : Matrix κ κ A} (hU : U.map ι = ι (e * τ) ^ a • M.val)
    (hφτ : φ (ι τ) = ι (e * τ * v)) (hφe : φA e ∈ S) (hw : w ∈ S) (hwe : w * φA e = 1)
    {X X' : Matrix κ κ A} (hX_mem : ∀ i j, X i j ∈ S) (hX'_mem : ∀ i j, X' i j ∈ S)
    (hX : X.map ι = M⁻¹.val * M.val.map φ) (hX'X : X' * X = 1) (hXX' : X * X' = 1) :
    ∃ F F' : Matrix κ κ A, (∀ i j, F i j ∈ S) ∧ (∀ i j, F' i j ∈ S) ∧
      F' * F = 1 ∧ F * F' = 1 ∧ U.map φA = v ^ a • (U * F) := by
  refine ⟨φA e ^ a • X, w ^ a • X', fun i j ↦ S.mul_mem (S.pow_mem hφe a) (hX_mem i j),
    fun i j ↦ S.mul_mem (S.pow_mem hw a) (hX'_mem i j),
    by rw [smul_mul_smul, ← mul_pow, hwe, one_pow, one_smul, hX'X],
    by rw [smul_mul_smul, ← mul_pow, mul_comm (φA e), hwe, one_pow, one_smul, hXX'],
    Matrix.map_injective hι ?_⟩
  have hUφ : (U.map φA).map ι = (φ (ι e) * ι (e * τ * v)) ^ a • M.val.map φ := by
    ext i j; simpa [hcomp, hφτ, map_mul, mul_pow] using congrArg φ (congrFun (congrFun hU i) j)
  have hF : (φA e ^ a • X).map ι = φ (ι e) ^ a • (M⁻¹.val * M.val.map φ) := by
    ext i j; simpa [hcomp] using congrArg (φ (ι e) ^ a * ·) (congrFun (congrFun hX i) j)
  have hmul : (U * (φA e ^ a • X)).map ι = (ι (e * τ) * φ (ι e)) ^ a • M.val.map φ := by
    have h1 : (U * (φA e ^ a • X)).map ι = _ := Matrix.ext (ι.map_matrix_mul _ _)
    rw [h1, hU, hF, smul_mul_smul, ← mul_pow, ← mul_assoc, M.mul_inv, one_mul]
  dsimp only; rw [hUφ]; ext i j
  have he := congrFun (congrFun hmul i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow] at he ⊢
  rw [he]; simp only [mul_pow]; ac_rfl

end CommSemiring

end TauCeti.PeriodMatrix
