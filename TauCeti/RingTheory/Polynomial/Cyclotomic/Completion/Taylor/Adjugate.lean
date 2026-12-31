/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Adjugate.Signed
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Graded
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Matrix
import Mathlib.Data.Nat.Factorial.NatCast
import TauCeti.Algebra.Regular.Basic
import TauCeti.Algebra.Regular.NatCast
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Reindex

/-!
# The image of the joint Taylor map

Let `M_N` be the integral Taylor matrix, the matrix of the finite Taylor map `ι_{ℤ,N}` in the digit
and jet bases (`TauCeti.CycloCompletion.taylorMatrix`). It has as many rows as columns, and for any
bijection between them its determinant is nonzero. Let

`δ_N = |det M_N| > 0` and `M_N^* = sign(det M_N) adj(M_N)`,

which do not depend on the bijection. Then `M_N M_N^* = δ_N` and `M_N^* M_N = δ_N`, over `ℤ` and
hence over every ring `R`, and `M_N^* = δ_N M_N⁻¹` over `ℚ`. Every prime factor of `δ_N` is less
than `N`: the finite Taylor map at precision `N` is bijective as soon as `(N - 1)!` is a unit, so
`δ_N` divides a power of `(N - 1)!`.

These identities describe the image of the Taylor maps by congruences. Let `γ_N(f)` be the vector of
jet coordinates of a Taylor collection `f` at precision `N`. If `(N - 1)!` is not a zero divisor of
`R`, then `f` agrees modulo `P_{R,N}` with the Taylor collection of an element of the completion
exactly when `δ_N` divides every coordinate of `M_N^* γ_N(f)` in `R`. The quotients are then the
coefficients of the factorial digits of the element. If `R` is torsion-free as a `ℤ`-module, the
elements found at the various precisions are compatible, as the finite Taylor maps are injective.
So `f` lies in the image of `ι : R[q]^{>0} → TaylorProduct R` exactly when these congruences hold at
every precision. Over a `ℚ`-algebra they always hold.

Without a hypothesis on `R` this fails. Over `𝔽_3` and at precision `4` the matrix `M_4` has corank
`2`, so `M_4^* = 0` and the congruences are empty, but `M_4` is not surjective.

## Main definitions

* `TauCeti.CycloCompletion.taylorAbsDet N`: the absolute determinant `δ_N`, a natural number.
* `TauCeti.CycloCompletion.taylorSignedAdjugate N`: the signed adjugate `M_N^*`, an integral matrix.

## Main results

* `TauCeti.CycloCompletion.taylorAbsDet_eq`, `TauCeti.CycloCompletion.taylorSignedAdjugate_eq`: both
  are computed by any bijection between the columns and the rows.
* `TauCeti.CycloCompletion.taylorMatrix_int_mul_taylorSignedAdjugate`,
  `TauCeti.CycloCompletion.taylorSignedAdjugate_mul_taylorMatrix_int`: the adjugate identities
  over `ℤ`.
* `TauCeti.CycloCompletion.taylorMatrix_mul_taylorSignedAdjugate`,
  `TauCeti.CycloCompletion.taylorSignedAdjugate_mul_taylorMatrix`,
  `TauCeti.CycloCompletion.taylorSignedAdjugate_eq_smul_inv`: the adjugate identities over every
  ring `R`, the last one when `(N - 1)!` is a unit of `R`.
* `TauCeti.CycloCompletion.taylorAbsDet_pos`,
  `TauCeti.CycloCompletion.exists_taylorAbsDet_dvd_factorial_pow`: `δ_N` is positive, and divides a
  power of `(N - 1)!`.
* `TauCeti.CycloCompletion.taylorSignedAdjugate_mulVec_jet_iota`: `M_N^* γ_N(ι(x))` is `δ_N` times
  the digit vector of `x`.
* `TauCeti.CycloCompletion.taylorMatrix_mulVec_injective`,
  `TauCeti.CycloCompletion.taylorMatrix_mulVec_eq_jet_iota_iff`: the digits of `x` are the only
  solution of `M_N a = γ_N(ι(x))` when `(N - 1)!` is not a zero divisor.
* `TauCeti.CycloCompletion.jet_iota_eq_jet_iota_iff`: the digits below `N - 1` and the jets at
  precision `N` determine each other when `(N - 1)!` is not a zero divisor.
* `TauCeti.CycloCompletion.exists_taylorAbsDet_mul_sub_iota_mem_weightIdeal`: `δ_N` times a Taylor
  collection is in the image at precision `N`, over every ring `R`.
* `TauCeti.CycloCompletion.exists_mem_factorialIdeal_taylorAbsDet_mul_sub_iota_mem_weightIdeal`: for
  a collection of weight at least `N`, the multiple by `δ_{N+1}` is at precision `N + 1` the image
  of an element of the factorial ideal of level `N`.
* `TauCeti.CycloCompletion.exists_mem_factorialIdeal_forall_taylorAbsDet_mul_coeff_eq`: the same for
  the coefficients of the additive Taylor expansions.
* `TauCeti.CycloCompletion.mem_range_finiteIota_iff`,
  `TauCeti.CycloCompletion.exists_sub_iota_mem_weightIdeal_iff`: the image at finite precision.
* `TauCeti.CycloCompletion.mem_range_iota_iff`: the image of the joint Taylor map.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, Proposition 5.2, (317)–(319), p. 63.
-/

public section

open Polynomial

open scoped Matrix nonZeroDivisors

namespace TauCeti.CycloCompletion

open PolyFamilyLimit TaylorProduct

variable {R : Type*} [CommRing R]

/-- The Taylor matrix `M_N` has as many rows as columns: over `ℚ` it is the matrix of an
isomorphism. -/
theorem nonempty_sigma_equiv_jetIndex (N : ℕ) :
    Nonempty ((Σ n : Fin (N - 1), Fin (n + 1)) ≃ jetIndex N) :=
  ⟨((factorialDigitBasis ℚ (N - 1)).map (LinearEquiv.ofBijective (finiteIota ℚ N).toLinearMap
    (finiteIota_bijective (IsUnit.natCast_factorial_of_algebra ℚ (N - 1))))).indexEquiv
      (jetBasis ℚ N)⟩

/-- **The absolute determinant** `δ_N = |det M_N|` of the integral Taylor matrix, for any bijection
between its columns and its rows (`taylorAbsDet_eq`). -/
noncomputable def taylorAbsDet (N : ℕ) : ℕ :=
  ((taylorMatrix ℤ N).submatrix id
    (nonempty_sigma_equiv_jetIndex N).some.symm).det.natAbs

/-- **The signed adjugate** `M_N^* = sign(det M_N) adj(M_N)` of the integral Taylor matrix, for any
bijection between its columns and its rows (`taylorSignedAdjugate_eq`). -/
noncomputable def taylorSignedAdjugate (N : ℕ) :
    Matrix (Σ n : Fin (N - 1), Fin (n + 1)) (jetIndex N) ℤ :=
  (taylorMatrix ℤ N).signedAdjugate (nonempty_sigma_equiv_jetIndex N).some

/-- `δ_N` is the absolute determinant of `M_N` for every bijection between the columns and the
rows. -/
theorem taylorAbsDet_eq {N : ℕ} (e : (Σ n : Fin (N - 1), Fin (n + 1)) ≃ jetIndex N) :
    taylorAbsDet N = ((taylorMatrix ℤ N).submatrix id e.symm).det.natAbs := by
  rw [taylorAbsDet, ← Nat.cast_inj (R := ℤ), Int.natCast_natAbs, Int.natCast_natAbs,
    Matrix.abs_det_submatrix_id_symm_eq]

/-- `M_N^*` is the signed adjugate of `M_N` for every bijection between the columns and the
rows. -/
theorem taylorSignedAdjugate_eq {N : ℕ} (e : (Σ n : Fin (N - 1), Fin (n + 1)) ≃ jetIndex N) :
    taylorSignedAdjugate N = (taylorMatrix ℤ N).signedAdjugate e := by
  rw [taylorSignedAdjugate, Matrix.signedAdjugate_eq]

/-- **The first adjugate identity** `M_N M_N^* = δ_N` over `ℤ`. -/
@[simp]
theorem taylorMatrix_int_mul_taylorSignedAdjugate (N : ℕ) :
    taylorMatrix ℤ N * taylorSignedAdjugate N =
      (taylorAbsDet N : ℤ) • (1 : Matrix (jetIndex N) (jetIndex N) ℤ) := by
  obtain ⟨e⟩ := nonempty_sigma_equiv_jetIndex N
  rw [taylorSignedAdjugate_eq e, Matrix.mul_signedAdjugate, taylorAbsDet_eq e, Int.natCast_natAbs]

/-- **The second adjugate identity** `M_N^* M_N = δ_N` over `ℤ`. -/
@[simp]
theorem taylorSignedAdjugate_mul_taylorMatrix_int (N : ℕ) :
    taylorSignedAdjugate N * taylorMatrix ℤ N = (taylorAbsDet N : ℤ) •
      (1 : Matrix (Σ n : Fin (N - 1), Fin (n + 1)) (Σ n : Fin (N - 1), Fin (n + 1)) ℤ) := by
  obtain ⟨e⟩ := nonempty_sigma_equiv_jetIndex N
  rw [taylorSignedAdjugate_eq e, Matrix.signedAdjugate_mul, taylorAbsDet_eq e, Int.natCast_natAbs]

/-- **The first adjugate identity** `M_N M_N^* = δ_N`, over every ring. -/
@[simp]
theorem taylorMatrix_mul_taylorSignedAdjugate (N : ℕ) :
    taylorMatrix R N * (taylorSignedAdjugate N).map Int.cast =
      (taylorAbsDet N : R) • (1 : Matrix (jetIndex N) (jetIndex N) R) := by
  simpa using Matrix.map_mul_eq_smul_one (Int.castRingHom R)
    (taylorMatrix_int_mul_taylorSignedAdjugate N)

/-- **The second adjugate identity** `M_N^* M_N = δ_N`, over every ring. -/
@[simp]
theorem taylorSignedAdjugate_mul_taylorMatrix (N : ℕ) :
    (taylorSignedAdjugate N).map Int.cast * taylorMatrix R N = (taylorAbsDet N : R) •
      (1 : Matrix (Σ n : Fin (N - 1), Fin (n + 1)) (Σ n : Fin (N - 1), Fin (n + 1)) R) := by
  simpa using Matrix.map_mul_eq_smul_one (Int.castRingHom R)
    (taylorSignedAdjugate_mul_taylorMatrix_int N)

/-- The Taylor matrix over `R` is invertible when `(N - 1)!` is a unit of `R`, as the finite Taylor
map over `R` is then bijective. -/
theorem isUnit_det_taylorMatrix {N : ℕ} (hN : IsUnit ((N - 1).factorial : R))
    (e : (Σ n : Fin (N - 1), Fin (n + 1)) ≃ jetIndex N) :
    IsUnit ((taylorMatrix R N).submatrix id e.symm).det := by
  let g := LinearEquiv.ofBijective (finiteIota R N).toLinearMap (finiteIota_bijective hN)
  have hg : (g : _ →ₗ[R] _) = (finiteIota R N).toLinearMap :=
    LinearMap.ext fun x ↦ LinearEquiv.ofBijective_apply _ x
  have h := g.isUnit_det ((factorialDigitBasis R (N - 1)).reindex e) (jetBasis R N)
  rw [hg] at h
  convert h using 2
  ext
  simp [taylorMatrix_def, LinearMap.toMatrix_apply]

/-- `δ_N` is a unit of `R` when `(N - 1)!` is. In particular it is one in every `ℚ`-algebra. -/
theorem isUnit_taylorAbsDet {N : ℕ} (hN : IsUnit ((N - 1).factorial : R)) :
    IsUnit (taylorAbsDet N : R) := by
  obtain ⟨e⟩ := nonempty_sigma_equiv_jetIndex N
  have h := isUnit_det_taylorMatrix hN e
  rw [← map_intCast_taylorMatrix, ← Int.coe_castRingHom, Matrix.submatrix_map,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
  rw [taylorAbsDet_eq e, ← Int.cast_natCast]
  exact ((Int.associated_natAbs _).map (Int.castRingHom R)).isUnit h

/-- **The absolute determinant `δ_N` is positive.** -/
theorem taylorAbsDet_pos (N : ℕ) : 0 < taylorAbsDet N :=
  Nat.pos_of_ne_zero <| (Nat.cast_ne_zero (R := ℚ)).1 <| IsUnit.ne_zero <|
    isUnit_taylorAbsDet (IsUnit.natCast_factorial_of_algebra ℚ (N - 1))

/-- `δ_N` divides a power of `(N - 1)!`, so its prime factors are less than `N`. -/
theorem exists_taylorAbsDet_dvd_factorial_pow (N : ℕ) :
    ∃ k, taylorAbsDet N ∣ (N - 1).factorial ^ k := by
  have h : IsUnit (taylorAbsDet N : Localization.Away ((N - 1).factorial : ℤ)) :=
    isUnit_taylorAbsDet <| by
      simpa using IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away ((N - 1).factorial : ℤ)) ((N - 1).factorial : ℤ)
  obtain ⟨k, hk⟩ := (IsLocalization.Away.algebraMap_isUnit_iff ((N - 1).factorial : ℤ)
    (S := Localization.Away ((N - 1).factorial : ℤ)) (y := (taylorAbsDet N : ℤ))).1
      (by simpa using h)
  exact ⟨k, by exact_mod_cast hk⟩

/-- `δ_N` is not a zero divisor of `R` when `(N - 1)!` is not. -/
theorem isLeftRegular_taylorAbsDet {N : ℕ} (hN : IsLeftRegular ((N - 1).factorial : R)) :
    IsLeftRegular (taylorAbsDet N : R) := by
  obtain ⟨k, hk⟩ := exists_taylorAbsDet_dvd_factorial_pow N
  exact (hN.pow k).of_dvd (by exact_mod_cast Nat.cast_dvd_cast (α := R) hk)

/-- **The third adjugate identity** `M_N^* = δ_N M_N⁻¹`, when `(N - 1)!` is a unit of `R`, for
instance over `ℚ`. The inverse is taken for any bijection between the columns and the rows. -/
theorem taylorSignedAdjugate_eq_smul_inv {N : ℕ} (hN : IsUnit ((N - 1).factorial : R))
    (e : (Σ n : Fin (N - 1), Fin (n + 1)) ≃ jetIndex N) :
    (taylorSignedAdjugate N).map Int.cast =
      (taylorAbsDet N : R) • ((taylorMatrix R N).submatrix id e.symm)⁻¹.submatrix e id := by
  -- The reindexed inverse is a right inverse of `M_N`.
  have h : taylorMatrix R N * ((taylorMatrix R N).submatrix id e.symm)⁻¹.submatrix e id = 1 := by
    rw [← Matrix.mul_nonsing_inv _ (isUnit_det_taylorMatrix hN e), ← Matrix.submatrix_id_mul_left,
      Matrix.submatrix_id_id]
  rw [← Matrix.mul_one ((taylorSignedAdjugate N).map _), ← h, ← Matrix.mul_assoc,
    taylorSignedAdjugate_mul_taylorMatrix, Matrix.smul_mul, Matrix.one_mul]

/-- **Recovery of the digits.** For an element `x = ∑_n a_n P_n` of the full cyclotomic completion,
`M_N^*` sends the jet coordinates of `ι(x)` at precision `N` to `δ_N` times the coefficients of the
digits `a_n`, `n < N - 1`. -/
theorem taylorSignedAdjugate_mulVec_jet_iota (N : ℕ) (x : CycloCompletion R {n | 0 < n}) :
    (taylorSignedAdjugate N).map Int.cast *ᵥ jet N (iota R x) =
      (taylorAbsDet N : R) • fun c ↦ (x.factorialDigit c.1).coeff c.2 := by
  rw [← taylorMatrix_mulVec_factorialDigit, Matrix.mulVec_mulVec,
    taylorSignedAdjugate_mul_taylorMatrix, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- If `(N - 1)!` is not a zero divisor of `R`, a vector is determined by its image under `M_N`. -/
theorem taylorMatrix_mulVec_injective {N : ℕ} (hN : IsLeftRegular ((N - 1).factorial : R)) :
    Function.Injective (taylorMatrix R N *ᵥ ·) := fun a b h ↦ by
  have h' := congrArg ((taylorSignedAdjugate N).map Int.cast *ᵥ ·) h
  simp only [Matrix.mulVec_mulVec, taylorSignedAdjugate_mul_taylorMatrix, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h'
  exact funext fun c ↦ isLeftRegular_taylorAbsDet hN (congrFun h' c)

/-- **Digits as the solution of the matrix equation.** If `(N - 1)!` is not a zero divisor of `R`,
the only solution `a` of `M_N a = γ_N(ι(x))` is the vector of the coefficients of the digits of `x`
below `N - 1`. -/
theorem taylorMatrix_mulVec_eq_jet_iota_iff {N : ℕ} (hN : IsLeftRegular ((N - 1).factorial : R))
    {a : (Σ n : Fin (N - 1), Fin (n + 1)) → R} {x : CycloCompletion R {n | 0 < n}} :
    taylorMatrix R N *ᵥ a = jet N (iota R x) ↔ ∀ c, (x.factorialDigit c.1).coeff c.2 = a c := by
  rw [← taylorMatrix_mulVec_factorialDigit, (taylorMatrix_mulVec_injective hN).eq_iff, eq_comm,
    funext_iff]

/-- If `(N - 1)!` is not a zero divisor of `R`, the Taylor collections of two elements have the same
jet coordinates at precision `N` exactly when the elements have the same digits below `N - 1`. -/
theorem jet_iota_eq_jet_iota_iff {N : ℕ} (hN : IsLeftRegular ((N - 1).factorial : R))
    {x y : CycloCompletion R {n | 0 < n}} :
    jet N (iota R x) = jet N (iota R y) ↔
      ∀ n < N - 1, x.factorialDigit n = y.factorialDigit n := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← LinearMap.mem_ker, ker_jet,
    Submodule.restrictScalars_mem, iota_mem_weightIdeal_iff hN,
    mem_factorialIdeal_iff_factorialDigit_eq_zero]
  simp only [factorialDigit_sub, sub_eq_zero, Nat.lt_sub_iff_add_lt]

/-- **`δ_N` kills the cokernel at precision `N`.** Over every ring `R`, the multiple `δ_N f` of a
Taylor collection `f` agrees modulo `P_{R,N}` with the Taylor collection of an element of the
completion. -/
theorem exists_taylorAbsDet_mul_sub_iota_mem_weightIdeal (N : ℕ) (f : TaylorProduct R) :
    ∃ x, taylorAbsDet N * f - iota R x ∈ weightIdeal R N := by
  obtain ⟨x, hx⟩ := ((quotientFactorialIdealAlgEquiv R N).surjective.comp
    Ideal.Quotient.mk_surjective) ((factorialDigitBasis R (N - 1)).equivFun.symm
      ((taylorSignedAdjugate N).map Int.cast *ᵥ jet N f))
  rw [Function.comp_apply] at hx
  refine ⟨x, ?_⟩
  have hdigit : (fun c ↦ (x.factorialDigit c.1).coeff c.2) =
      (taylorSignedAdjugate N).map Int.cast *ᵥ jet N f := by
    rw [← funext (factorialDigitBasis_repr_quotientFactorialIdealAlgEquiv_mk N x), hx,
      ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have h : jet N (iota R x) = (taylorAbsDet N : R) • jet N f := by
    rw [← taylorMatrix_mulVec_factorialDigit, hdigit, Matrix.mulVec_mulVec,
      taylorMatrix_mul_taylorSignedAdjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← Submodule.restrictScalars_mem R, ← ker_jet, LinearMap.mem_ker, map_sub, h]
  simp [← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]

/-- **`δ_{N+1}` kills the cokernel in weight `N`.** Over every ring `R`, if a Taylor collection `f`
has weight at least `N`, then `δ_{N+1} f` agrees modulo `P_{R,N+1}` with the Taylor collection of an
element of the factorial ideal `H_{R,N}`. -/
theorem exists_mem_factorialIdeal_taylorAbsDet_mul_sub_iota_mem_weightIdeal {N : ℕ}
    {f : TaylorProduct R} (hf : f ∈ weightIdeal R N) :
    ∃ x ∈ factorialIdeal R N, taylorAbsDet (N + 1) * f - iota R x ∈ weightIdeal R (N + 1) := by
  classical
  -- Lift `f` to a collection of weight at least `N` over the torsion-free ring `ℤ[R]`.
  let φ : MvPolynomial R ℤ →+* R := (MvPolynomial.aeval id).toRingHom
  have hφ (r : R) : φ (.X r) = r := MvPolynomial.aeval_X id r
  obtain ⟨g, hg⟩ := exists_coord_eq fun (m : ℕ+) (k j : ℕ) ↦
    if (m : ℕ) * (k + 1) < N then (0 : MvPolynomial R ℤ) else .X (coord m k j f)
  have hgN : g ∈ weightIdeal _ N :=
    mem_weightIdeal_iff_coord_eq_zero.2 fun m k j hk hj ↦ by rw [hg m k j hj, ite_eq_left hk]
  have hgf : TaylorProduct.map φ g = f := ext_coord fun m k j hj ↦ by
    rw [coord_map, hg m k j hj]
    split_ifs with hk
    · rw [map_zero, mem_weightIdeal_iff_coord_eq_zero.1 hf m k j hk hj]
    · exact hφ _
  obtain ⟨y, hy⟩ := exists_taylorAbsDet_mul_sub_iota_mem_weightIdeal (N + 1) g
  -- There the element that is found has weight at least `N`, so it lies in the factorial ideal.
  have : HasUniqueDiv (MvPolynomial R ℤ) := .of_isTorsionFree ℤ _
  have hyN : y ∈ factorialIdeal _ N := by
    refine (iota_mem_weightIdeal_iff
      (isRegular_natCast_of_ne_zero (N - 1).factorial_ne_zero).left).1 ?_
    simpa using sub_mem (Ideal.mul_mem_left _ (taylorAbsDet (N + 1) : TaylorProduct _) hgN)
      (PowerSeries.weightIdeal_antitone N.le_succ hy)
  refine ⟨CycloCompletion.map φ _ y, ?_, ?_⟩
  · rw [factorialIdeal_eq_span, Ideal.mem_span_singleton] at hyN ⊢
    simpa using _root_.map_dvd (CycloCompletion.map φ _) hyN
  · simpa [iota_map, hgf] using map_mem_weightIdeal φ hy

/-- For a family `f` of weight at least `N`, the coefficients of `δ_{N+1} f` of weight at most `N`
are those of the Taylor expansions of an element of the factorial ideal of level `N`. -/
theorem exists_mem_factorialIdeal_forall_taylorAbsDet_mul_coeff_eq {N : ℕ} {f : TaylorProduct R}
    (hf : f ∈ weightIdeal R N) :
    ∃ x ∈ factorialIdeal R N, ∀ (m : ℕ+) (k : ℕ), (m : ℕ) * (k + 1) < N + 1 →
      taylorAbsDet (N + 1) * PowerSeries.coeff k (f m) =
        PowerSeries.coeff k (taylorAt m.pos _ (aeval_root_cyclotomic R R m) x) := by
  obtain ⟨x, hx, h⟩ := exists_mem_factorialIdeal_taylorAbsDet_mul_sub_iota_mem_weightIdeal
    (multiplicativeCoordinates_mem_weightIdeal_iff.2 hf)
  rw [← map_natCast (multiplicativeCoordinates R), ← map_mul,
    multiplicativeCoordinates_sub_iota_mem_weightIdeal_iff] at h
  exact ⟨x, hx, fun m k hk ↦ by simpa [← nsmul_eq_mul] using h m k hk⟩

/-- **The image criterion in coordinates.** If `(N - 1)!` is not a zero divisor of `R`, a vector `γ`
of jet coordinates has the form `M_N a` exactly when `δ_N` divides every coordinate of `M_N^* γ`. -/
theorem exists_taylorMatrix_mulVec_eq_iff {N : ℕ} (hN : IsLeftRegular ((N - 1).factorial : R))
    {γ : jetIndex N → R} :
    (∃ a, taylorMatrix R N *ᵥ a = γ) ↔
      ∀ c, (taylorAbsDet N : R) ∣ ((taylorSignedAdjugate N).map Int.cast *ᵥ γ) c :=
  Matrix.exists_mulVec_eq_iff_forall_dvd (isLeftRegular_taylorAbsDet hN)
    (taylorMatrix_mul_taylorSignedAdjugate N) (taylorSignedAdjugate_mul_taylorMatrix N)

/-- **The image of the finite Taylor map.** If `(N - 1)!` is not a zero divisor of `R`, a class `z`
modulo `P_{R,N}` lies in the image of the finite Taylor map exactly when `δ_N` divides every
coordinate of `M_N^* γ`, where `γ` is the vector of the jet coordinates of `z`. -/
theorem mem_range_finiteIota_iff {N : ℕ} (hN : IsLeftRegular ((N - 1).factorial : R))
    {z : TaylorProduct R ⧸ weightIdeal R N} :
    z ∈ Set.range (finiteIota R N) ↔
      ∀ c, (taylorAbsDet N : R) ∣
        ((taylorSignedAdjugate N).map Int.cast *ᵥ (jetBasis R N).repr z) c := by
  rw [← exists_taylorMatrix_mulVec_eq_iff hN]
  have h (y) : taylorMatrix R N *ᵥ (factorialDigitBasis R (N - 1)).repr y =
      (jetBasis R N).repr (finiteIota R N y) := by
    rw [taylorMatrix_def, LinearMap.toMatrix_mulVec_repr, AlgHom.toLinearMap_apply]
  refine ⟨?_, fun ⟨a, ha⟩ ↦ ⟨(factorialDigitBasis R (N - 1)).equivFun.symm a, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, h y⟩
  · refine (jetBasis R N).repr.injective (DFunLike.coe_injective ?_)
    rw [← h, ← ha, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- **The image of the joint Taylor map at finite precision.** If `(N - 1)!` is not a zero divisor
of `R`, a Taylor collection `f` agrees modulo `P_{R,N}` with the Taylor collection of an element of
the completion exactly when `δ_N` divides every coordinate of `M_N^* γ_N(f)`. -/
theorem exists_sub_iota_mem_weightIdeal_iff {N : ℕ} (hN : IsLeftRegular ((N - 1).factorial : R))
    {f : TaylorProduct R} :
    (∃ x, f - iota R x ∈ weightIdeal R N) ↔
      ∀ c, (taylorAbsDet N : R) ∣ ((taylorSignedAdjugate N).map Int.cast *ᵥ jet N f) c := by
  have h : ⇑((jetBasis R N).repr (Ideal.Quotient.mk _ f)) = jet N f :=
    funext fun i ↦ by rw [jetBasis_repr_mk, jet_apply]
  rw [← h, ← mem_range_finiteIota_iff hN, Set.mem_range,
    ((quotientFactorialIdealAlgEquiv R N).surjective.comp Ideal.Quotient.mk_surjective).exists]
  refine exists_congr fun x ↦ ?_
  rw [Function.comp_apply, finiteIota_quotientFactorialIdealAlgEquiv_mk, eq_comm, Ideal.Quotient.eq]

/-- **The image of the joint Taylor map.** Let `R` be torsion-free as a `ℤ`-module. A Taylor
collection `f` is the Taylor collection of an element of the full cyclotomic completion of `R[q]`
exactly when, for every precision `N`, the integer `δ_N` divides every coordinate of
`M_N^* γ_N(f)` in `R`. -/
theorem mem_range_iota_iff [Module.IsTorsionFree ℤ R] {f : TaylorProduct R} :
    f ∈ Set.range (iota R) ↔
      ∀ N c, (taylorAbsDet N : R) ∣ ((taylorSignedAdjugate N).map Int.cast *ᵥ jet N f) c := by
  have : HasUniqueDiv R := .of_isTorsionFree ℤ R
  rw [mem_range_iota_iff_forall_exists_sub_mem]
  exact forall_congr' fun N ↦ exists_sub_iota_mem_weightIdeal_iff
    (isRegular_natCast_of_ne_zero (N - 1).factorial_ne_zero).left

end TauCeti.CycloCompletion
