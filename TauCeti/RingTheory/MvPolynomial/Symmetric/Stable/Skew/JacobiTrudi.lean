/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Straightening

/-!
# The skew Jacobi--Trudi identities

For Young diagrams `μ` and `λ` with at most `l` rows, the skew Schur function
`s_(λ/μ) = s_μ^⊥ s_λ` of the ring `Λ_R` of symmetric functions over a commutative ring `R` is the
determinant

`s_(λ/μ) = det (h_(λᵢ - μⱼ - i + j))_(0 ≤ i, j < l)`,

with `λᵢ`, `μⱼ` the row lengths and `h_m = 0` for `m < 0`
(`TauCeti.SymmetricFunction.skewSchur_eq_det_hsymmInt`). For `μ = ∅` this is the Jacobi--Trudi
identity for `s_λ`. No containment `μ ≤ λ` is assumed: when it fails both sides vanish. Since the
skew `h`-determinant of the rows equals the skew `e`-determinant of the columns
(`TauCeti.SymmetricFunction.det_skew_hsymmInt_eq_det_skew_esymmInt`), this gives the dual identity
`s_(λ/μ) = det (e_(λᵗᵢ - μᵗⱼ - i + j))_(0 ≤ i, j < l)` for diagrams with at most `l` columns
(`TauCeti.SymmetricFunction.skewSchur_eq_det_esymmInt`). These determinants express the skew Schur
functions, defined through the Hall inner product, as polynomials in the `h_m` or in the `e_m`.

## Main results

* `TauCeti.SymmetricFunction.comul_hsymmInt`: `Δ h_m = ∑_(0 ≤ p ≤ m) h_p ⊗ h_(m - p)` in every
  integer degree.
* `TauCeti.SymmetricFunction.skewSchur_eq_det_hsymmInt`: **the skew Jacobi--Trudi identity**
  `s_(λ/μ) = det (h_(λᵢ - μⱼ - i + j))`.
* `TauCeti.SymmetricFunction.skewSchur_eq_det_esymmInt`: **the dual skew Jacobi--Trudi
  identity** `s_(λ/μ) = det (e_(λᵗᵢ - μᵗⱼ - i + j))`.

## Implementation notes

Since `s_(λ/μ) = (⟨s_μ, ·⟩ ⊗ id)(Δ s_λ)`, the identity is read off an expansion of `Δ s_λ`. The
comultiplication `Δ` is an algebra homomorphism with `Δ h_m = ∑_(p + q = m) h_p ⊗ h_q`, so applying
it to the Jacobi--Trudi determinant of `s_λ` gives the determinant of a product of an
`l × (c + l)` matrix and a `(c + l) × l` matrix, with entries `1 ⊗ h_(λᵢ - i - (c - k))` and
`h_(c - k + j) ⊗ 1`, for any `c ≥ λ₀`. The Cauchy--Binet formula expands it over the `l`-subsets
`k₀ < ⋯ < k_(l-1)` of the middle index `Fin (c + l)`. The left factor of the term of such a subset
is the Jacobi--Trudi determinant of the integer sequence `(c - k_r + r)_r`; its shifted entries
`c + l - 1 - k_r` strictly decrease, so by the straightening rule it is the Schur function `s_ν`
of the diagram `ν` with these beta-numbers. This gives

`Δ s_λ = ∑_ν s_ν ⊗ det (h_(λᵢ - νⱼ - i + j))`,

the sum over the diagrams `ν` inside the `l × c` rectangle. Pairing the left factor with `s_μ`,
for `c ≥ μ₀`, picks out the term `ν = μ`, since the Schur functions are orthonormal.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, (5.4) and (5.5).
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Theorem 7.16.1.
-/

public section

open DirectSum TensorProduct Set.powersetCard

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

/-- **The coproduct of a complete homogeneous symmetric function of integer degree**:
`Δ h_m = ∑_(0 ≤ p ≤ m) h_p ⊗ h_(m - p)`. For `m < 0` both sides vanish. -/
@[simp]
theorem comul_hsymmInt (m : ℤ) :
    Coalgebra.comul (R := R) (hsymmInt R m) =
      ∑ p ∈ Finset.Icc 0 m, hsymmInt R p ⊗ₜ[R] hsymmInt R (m - p) := by
  rcases lt_or_ge m 0 with hm | hm
  · simp [hsymmInt_of_neg hm, Finset.Icc_eq_empty_of_lt hm]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  rw [hsymmInt_natCast, comul_of_stableHsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_nbij' (fun i => (i : ℤ)) (fun p => p.toNat) (fun i hi => ?_)
    (fun p hp => ?_) (fun i _ => by simp) (fun p hp => ?_) (fun i hi => ?_)
  · simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · simp only [Finset.mem_Icc] at hp
    simp only [Finset.mem_range]
    omega
  · simp only [Finset.mem_Icc] at hp
    omega
  · simp only [Finset.mem_range] at hi
    rw [hsymmInt_natCast, ← Nat.cast_sub (by omega), hsymmInt_natCast]

/-- `Δ h_m` as a sum over a window `Fin N` of the degrees of the left factor, listed downwards
from `c`: when `m ≤ c < N`, every splitting `m = p + (m - p)` with `0 ≤ p ≤ m` has
`p = c - k` for exactly one `k < N`, and the other terms vanish. -/
private theorem comul_hsymmInt_eq_sum_fin (m c : ℤ) {N : ℕ} (hm : m ≤ c) (hN : c < N) :
    Coalgebra.comul (R := R) (hsymmInt R m) =
      ∑ k : Fin N, hsymmInt R (c - (k : ℕ)) ⊗ₜ[R] hsymmInt R (m - (c - (k : ℕ))) := by
  rw [comul_hsymmInt]
  refine (Finset.sum_subset (s₂ := Finset.univ.image fun k : Fin N => c - ((k : ℕ) : ℤ))
    (fun p hp => ?_) (fun p _ hp => ?_)).trans
      (Finset.sum_image fun k _ k' _ h => by simp at h; omega)
  · rw [Finset.mem_Icc] at hp
    exact Finset.mem_image.mpr ⟨⟨(c - p).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hp
    rcases hp with hp | hp
    · rw [hsymmInt_of_neg hp, TensorProduct.zero_tmul]
    · rw [hsymmInt_of_neg (show m - p < 0 by omega), TensorProduct.tmul_zero]

/-- **The coproduct of a Schur function as a sum of skew Jacobi--Trudi determinants.** For a
diagram `λ` with at most `l` rows and `c ≥ λ₀`, `Δ s_λ` is the sum, over the `l`-subsets
`k₀ < ⋯ < k_(l-1)` of `Fin (c + l)`, of the Jacobi--Trudi determinant of `(c - k_r + r)_r` tensored
with `det (h_(λᵢ - i - (c - k_j)))`. This is the Cauchy--Binet expansion of `Δ` applied to the
Jacobi--Trudi determinant of `s_λ`. -/
private theorem comul_of_stableSchur_eq_sum (outer : YoungDiagram) {l c : ℕ}
    (houter : outer.colLen 0 ≤ l) (hc : outer.rowLen 0 ≤ c) :
    Coalgebra.comul (R := R) (of _ outer.card (stableSchur R (shapePartition outer))) =
      ∑ T : Set.powersetCard (Fin (c + l)) l,
        schurInt R (fun r : Fin l => (c : ℤ) - (ofFinEmbEquiv.symm T r : ℕ) + (r : ℕ)) ⊗ₜ[R]
          (Matrix.of fun i j : Fin l => hsymmInt R
            ((outer.rowLen i : ℤ) - (i : ℕ) - (c - (ofFinEmbEquiv.symm T j : ℕ)))).det := by
  -- The two rectangular factors of the image of the Jacobi--Trudi matrix under `Δ`.
  set A : Matrix (Fin l) (Fin (c + l)) (SymmetricFunction R ⊗[R] SymmetricFunction R) :=
    Matrix.of fun i k => 1 ⊗ₜ hsymmInt R ((outer.rowLen i : ℤ) - (i : ℕ) - (c - (k : ℕ)))
  set B : Matrix (Fin (c + l)) (Fin l) (SymmetricFunction R ⊗[R] SymmetricFunction R) :=
    Matrix.of fun k j => hsymmInt R ((c : ℤ) - (k : ℕ) + (j : ℕ)) ⊗ₜ 1
  have hAB : (Bialgebra.comulAlgHom R (SymmetricFunction R)).mapMatrix
      (Matrix.of fun i j : Fin l => hsymmInt R ((outer.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))) =
        A * B := by
    ext i j : 1
    have hi : outer.rowLen i ≤ c := (outer.rowLen_anti 0 i (Nat.zero_le _)).trans hc
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Bialgebra.comulAlgHom_apply,
      comul_hsymmInt_eq_sum_fin (N := c + l) _ ((c : ℤ) + (j : ℕ)) (by omega) (by omega),
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [A, B, Matrix.of_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    congr 2 <;> ring
  rw [of_stableSchur_shapePartition_eq_det_hsymmInt outer houter, ← Bialgebra.comulAlgHom_apply,
    AlgHom.map_det, hAB, ← Matrix.submatrix_id_id (A * B), Matrix.det_submatrix_mul_eq_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  -- The left minor lies in `1 ⊗ Λ_R` and the right minor in `Λ_R ⊗ 1`.
  have hA : A.submatrix id (ofFinEmbEquiv.symm T) =
      (Algebra.TensorProduct.includeRight :
        SymmetricFunction R →ₐ[R] SymmetricFunction R ⊗[R] SymmetricFunction R).mapMatrix
        (Matrix.of fun i j : Fin l => hsymmInt R
          ((outer.rowLen i : ℤ) - (i : ℕ) - (c - (ofFinEmbEquiv.symm T j : ℕ)))) := by
    ext i j : 1
    simp [A]
  have hB : B.submatrix (ofFinEmbEquiv.symm T) id =
      (Algebra.TensorProduct.includeLeft :
        SymmetricFunction R →ₐ[R] SymmetricFunction R ⊗[R] SymmetricFunction R).mapMatrix
        (Matrix.of fun r j : Fin l => hsymmInt R
          (((c : ℤ) - (ofFinEmbEquiv.symm T r : ℕ) + (r : ℕ)) - (r : ℕ) + (j : ℕ))) := by
    ext r j : 1
    simp only [B, Matrix.submatrix_apply, Matrix.of_apply, id_eq, AlgHom.mapMatrix_apply,
      Matrix.map_apply, Algebra.TensorProduct.includeLeft_apply]
    congr 2
    ring
  rw [hA, hB, ← AlgHom.map_det, ← AlgHom.map_det, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, schurInt_def]

/-- For `μ₀ ≤ c`, the beta-numbers of `μ` relative to `l` are at most `c + l - 1`. -/
private theorem betaNumber_le (μ : YoungDiagram) {l c r : ℕ} (hc : μ.rowLen 0 ≤ c) (hr : r < l) :
    μ.betaNumber l r ≤ c + l - 1 := by
  have := μ.rowLen_anti 0 r (Nat.zero_le _)
  rw [YoungDiagram.betaNumber_def]
  omega

/-- The `l`-subset of the window `Fin (c + l)` attached to a diagram `μ` with `μ₀ ≤ c`, listed
increasingly: `k_r = c + l - 1 - βᵣ` for the beta-numbers `βᵣ` of `μ` relative to `l`. -/
private def betaEmbedding (μ : YoungDiagram) {l c : ℕ} (hc : μ.rowLen 0 ≤ c) :
    Fin l ↪o Fin (c + l) :=
  OrderEmbedding.ofStrictMono
    (fun r => ⟨c + l - 1 - μ.betaNumber l r, by have := r.isLt; omega⟩) fun r s hrs => by
      have h1 : μ.betaNumber l s < μ.betaNumber l r := μ.strictAnti_betaNumber l hrs
      have := betaNumber_le μ hc r.isLt
      simp only [Fin.mk_lt_mk]
      omega

/-- The entries of `betaEmbedding` are `c + l - 1 - βᵣ`. -/
private theorem coe_betaEmbedding (μ : YoungDiagram) {l c : ℕ} (hc : μ.rowLen 0 ≤ c) (r : Fin l) :
    (betaEmbedding μ hc r : ℕ) = c + l - 1 - μ.betaNumber l r :=
  (rfl)

open scoped Classical in
/-- **Pairing `s_μ` with the left factors of `Δ s_λ`.** For an `l`-subset `k₀ < ⋯ < k_(l-1)` of
the window `Fin (c + l)`, the Jacobi--Trudi determinant of `(c - k_r + r)_r` is a Schur function
`s_ν`, and its Hall inner product with `s_μ` is `1` if the subset is the one attached to `μ` and
`0` otherwise. -/
private theorem hallInner_schurInt_window (μ : YoungDiagram) {l c : ℕ} (hμ : μ.colLen 0 ≤ l)
    (hc : μ.rowLen 0 ≤ c) (e : Fin l ↪o Fin (c + l)) :
    hallInner R (of _ μ.card (stableSchur R (shapePartition μ)))
        (schurInt R fun r : Fin l => (c : ℤ) - (e r : ℕ) + (r : ℕ)) =
      if e = betaEmbedding μ hc then 1 else 0 := by
  have hek (r : Fin l) : (e r : ℕ) ≤ c + l - 1 := by have := (e r).isLt; omega
  -- The shifted entries `c + l - 1 - k_r` strictly decrease: they are the beta-numbers of some `ν`.
  obtain ⟨ν, hν, hνβ⟩ := YoungDiagram.exists_eq_betaNumber_of_strictAnti
    (η := fun r : Fin l => c + l - 1 - (e r : ℕ)) fun r s hrs => by
      have hlt := Fin.lt_def.mp (e.strictMono hrs)
      have := hek s
      beta_reduce
      omega
  rw [schurInt_eq_sign_mul_of_betaNumber _ ν hν 1 fun r => by
      have h1 : ν.betaNumber l r = c + l - 1 - (e r : ℕ) := hνβ r
      have := hek r
      rw [Equiv.Perm.coe_one, id_eq]
      omega,
    Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
  have h := hallInner_schurBasis (R := R) ⟨μ.card, shapePartition μ⟩ ⟨ν.card, shapePartition ν⟩
  rw [schurBasis_apply, schurBasis_apply] at h
  rw [h]
  -- Both conditions say `ν = μ`: a diagram is determined by its beta-numbers.
  refine if_congr ⟨fun h' => ?_, fun h' => ?_⟩ rfl rfl
  · have hμν : μ = ν := by
      simpa using congrArg (fun p : Σ n : ℕ, n.Partition => YoungDiagram.ofPartition p.2) h'
    ext r
    have h1 : ν.betaNumber l r = c + l - 1 - (e r : ℕ) := hνβ r
    have := hek r
    rw [← hμν] at h1
    rw [coe_betaEmbedding]
    omega
  · have hμν : μ = ν := YoungDiagram.eq_of_betaNumber_eq hμ hν fun r hr => by
      have h1 : ν.betaNumber l r = c + l - 1 - (e ⟨r, hr⟩ : ℕ) := hνβ ⟨r, hr⟩
      have h2 : (e ⟨r, hr⟩ : ℕ) = c + l - 1 - μ.betaNumber l r := by
        rw [h', coe_betaEmbedding]
      have := hek ⟨r, hr⟩
      have := betaNumber_le μ hc hr
      omega
    rw [hμν]

/-- **The skew Jacobi--Trudi identity**: for Young diagrams `μ` and `λ` with at most `l` rows,
`s_(λ/μ) = det (h_(λᵢ - μⱼ - i + j))_(0 ≤ i, j < l)`, where `λᵢ`, `μⱼ` are the row lengths and
`h_m = 0` for `m < 0`. This holds in particular for `μ ≤ λ` and every `l` at least the number of
rows of `λ`. The bound on the rows of `μ` is needed: for `l = 0`, `μ = (1)` and `λ = ∅` the
determinant is `1` while `s_(λ/μ) = 0`. -/
theorem skewSchur_eq_det_hsymmInt {inner outer : YoungDiagram} {l : ℕ}
    (hinner : inner.colLen 0 ≤ l) (houter : outer.colLen 0 ≤ l) :
    skewSchur R inner outer =
      (Matrix.of fun i j : Fin l =>
        hsymmInt R ((outer.rowLen i : ℤ) - inner.rowLen j - (i : ℕ) + (j : ℕ))).det := by
  have hc : inner.rowLen 0 ≤ max (inner.rowLen 0) (outer.rowLen 0) := le_max_left _ _
  -- Pair the left factors of `Δ s_λ` with `s_μ`: only the subset attached to `μ` survives.
  rw [skewSchur_def, skew_apply, comul_of_stableSchur_eq_sum outer houter (le_max_right _ _),
    map_sum, map_sum, Finset.sum_eq_single (ofFinEmbEquiv (betaEmbedding inner hc))]
  · rw [Equiv.symm_apply_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      hallInner_schurInt_window inner hinner hc, ite_eq_left rfl, one_smul]
    congr 1
    ext i j : 1
    have := inner.rowLen_anti 0 j (Nat.zero_le _)
    have := j.isLt
    rw [Matrix.of_apply, Matrix.of_apply, coe_betaEmbedding, YoungDiagram.betaNumber_def]
    congr 1
    omega
  · intro T _ hT
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hallInner_schurInt_window inner hinner hc,
      ite_eq_right fun h : ofFinEmbEquiv.symm T = betaEmbedding inner hc =>
        hT (by rw [← h, Equiv.apply_symm_apply]), zero_smul]
  · simp

/-- **The dual skew Jacobi--Trudi identity**: for Young diagrams `μ` and `λ` with at most `l`
columns, `s_(λ/μ) = det (e_(λᵗᵢ - μᵗⱼ - i + j))_(0 ≤ i, j < l)`, where `λᵗᵢ`, `μᵗⱼ` are the
column lengths and `e_m = 0` for `m < 0`. -/
theorem skewSchur_eq_det_esymmInt {inner outer : YoungDiagram} {l : ℕ}
    (hinner : inner.rowLen 0 ≤ l) (houter : outer.rowLen 0 ≤ l) :
    skewSchur R inner outer =
      (Matrix.of fun i j : Fin l =>
        esymmInt R ((outer.colLen i : ℤ) - inner.colLen j - (i : ℕ) + (j : ℕ))).det := by
  rw [skewSchur_eq_det_hsymmInt (l := max (inner.colLen 0) (outer.colLen 0)) (le_max_left _ _)
    (le_max_right _ _)]
  exact det_skew_hsymmInt_eq_det_skew_esymmInt inner outer (le_max_left _ _) hinner
    (le_max_right _ _) houter

end TauCeti.SymmetricFunction
