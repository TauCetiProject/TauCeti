/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Finite
public import TauCeti.RingTheory.Polynomial.Cyclotomic.TaylorProduct.JetBasis

/-!
# The integral Taylor matrix

The finite Taylor map `ι_{R,N} : R[q]/(P_{N-1}) → TaylorProduct R ⧸ P_{R,N}` of
`TauCeti.CycloCompletion.finiteIota` sends the class of a polynomial `g` to the class of
`(g(z_m (1 - u)))_m`. Its source has the digit basis, of the classes of `q ^ i P_n` for
`i ≤ n < N - 1`. Its target has the jet basis, of the classes of `z_m ^ j u ^ k` in order `m` for
`m (k + 1) < N` and `j < φ(m)`. The *Taylor matrix* `M_N` is the matrix of `ι_{R,N}` in these two
bases. So its entry in row `(m, k, j)` and column `(n, i)` is the `j`th coefficient of the reduced
representative, modulo `Φ_m`, of the coefficient of `u ^ k` in
`(z_m (1 - u)) ^ i P_n(z_m (1 - u))`.

The entries are integers: the matrix over `R` is the image of the matrix over `ℤ`. For an element
`x = ∑_n a_n P_n` of the full cyclotomic completion, `M_N` sends the coefficients of the digits
`a_n`, `n < N - 1`, to the jet coordinates of the Taylor collection `ι(x)` at precision `N`.

Give the row `(m, k, j)` the weight `m (k + 1)` and the column `(n, i)` the weight `n + 1`. For
`0 < w < N` there are `w` rows and `w` columns of weight `w`. An entry whose row has smaller weight
than its column is zero, as `P_n(z_m (1 - u))` is divisible by `u ^ ⌊n / m⌋`. So `M_N` is block
lower triangular for the weight.

## Main definitions

* `TauCeti.CycloCompletion.taylorMatrix R N`: the Taylor matrix `M_N` over `R`.

## Main results

* `TauCeti.CycloCompletion.taylorMatrix_def`, `TauCeti.CycloCompletion.taylorMatrix_apply`: it is
  the matrix of the finite Taylor map, and its entries are the reduced coordinates of the
  `ι(q ^ i P_n)`.
* `TauCeti.CycloCompletion.map_taylorMatrix`, `TauCeti.CycloCompletion.map_intCast_taylorMatrix`:
  coefficient change, and the matrix over any ring as the image of the integral one.
* `TauCeti.CycloCompletion.taylorMatrix_mulVec_factorialDigit`: the matrix equation
  `M_N a_N(x) = γ_N(ι(x))` between digit and jet coordinates.
* `TauCeti.CycloCompletion.taylorMatrix_eq_zero_of_weight_le`: block triangularity.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, (312) and the discussion before it, pp. 61–62.
-/

public section

open Polynomial

open scoped Matrix

namespace TauCeti.CycloCompletion

open PolyFamilyLimit TaylorProduct

variable {R : Type*} [CommRing R]

variable (R) in
/-- **The Taylor matrix** `M_N` over `R`: the matrix of the finite Taylor map `ι_{R,N}` in the digit
basis of `R[q]/(P_{N-1})` and the jet basis of `TaylorProduct R ⧸ P_{R,N}`. Its rows are the jet
indices `(m, k, j)` at precision `N`. Its columns are the indices `(n, i)` of the digit basis
vectors `q ^ i P_n`, for `i ≤ n < N - 1`. -/
noncomputable def taylorMatrix (N : ℕ) :
    Matrix (jetIndex N) (Σ n : Fin (N - 1), Fin (n + 1)) R :=
  LinearMap.toMatrix (factorialDigitBasis R (N - 1)) (jetBasis R N) (finiteIota R N).toLinearMap

/-- The Taylor matrix is the matrix of the finite Taylor map in the digit and jet bases. -/
theorem taylorMatrix_def (N : ℕ) :
    taylorMatrix R N = LinearMap.toMatrix (factorialDigitBasis R (N - 1)) (jetBasis R N)
      (finiteIota R N).toLinearMap := by
  rw [taylorMatrix]

/-- The entry of `M_N` in row `(m, k, j)` and column `(n, i)` is the reduced coordinate
`γ_{m,k+1,j}` of `ι(q ^ i P_n)`. It is computed by `coord_iota_fromPoly`. -/
theorem taylorMatrix_apply (N : ℕ) (r : jetIndex N) (c : Σ n : Fin (N - 1), Fin (n + 1)) :
    taylorMatrix R N r c = coord r.val.1 r.val.2.1 r.val.2.2
      (iota R (fromPoly R _ (X ^ (c.2 : ℕ) * factorialPoly R c.1))) := by
  rw [taylorMatrix_def, LinearMap.toMatrix_apply, factorialDigitBasis_apply,
    AlgHom.toLinearMap_apply, ← quotientFactorialIdealAlgEquiv_mk_fromPoly,
    finiteIota_quotientFactorialIdealAlgEquiv_mk, jetBasis_repr_mk]

/-- **Coefficient change.** For `φ : R →+* S`, the Taylor matrix over `S` is the image under `φ` of
the Taylor matrix over `R`. -/
@[simp]
theorem map_taylorMatrix {S : Type*} [CommRing S] (φ : R →+* S) (N : ℕ) :
    (taylorMatrix R N).map φ = taylorMatrix S N := by
  ext r c
  rw [Matrix.map_apply, taylorMatrix_apply, taylorMatrix_apply, ← coord_map, ← iota_map,
    map_fromPoly]
  simp

/-- **Integrality.** The Taylor matrix over any ring is the entrywise integer cast of the Taylor
matrix over `ℤ`. -/
@[simp]
theorem map_intCast_taylorMatrix (N : ℕ) :
    (taylorMatrix ℤ N).map (Int.cast : ℤ → R) = taylorMatrix R N :=
  map_taylorMatrix (Int.castRingHom R) N

/-- **The matrix equation** `M_N a_N(x) = γ_N(ι(x))`. For an element `x = ∑_n a_n P_n` of the full
cyclotomic completion, `M_N` sends the vector of the coefficients of the digits `a_n`, `n < N - 1`,
to the vector of the jet coordinates of `ι(x)` at precision `N`. -/
theorem taylorMatrix_mulVec_factorialDigit (N : ℕ) (x : CycloCompletion R {n | 0 < n}) :
    taylorMatrix R N *ᵥ (fun c ↦ (x.factorialDigit c.1).coeff c.2) = jet N (iota R x) := by
  have h := LinearMap.toMatrix_mulVec_repr (factorialDigitBasis R (N - 1)) (jetBasis R N)
    (finiteIota R N).toLinearMap (quotientFactorialIdealAlgEquiv R N (Ideal.Quotient.mk _ x))
  rw [← taylorMatrix_def, funext (factorialDigitBasis_repr_quotientFactorialIdealAlgEquiv_mk N x),
    AlgHom.toLinearMap_apply, finiteIota_quotientFactorialIdealAlgEquiv_mk] at h
  rw [h]
  funext r
  rw [jetBasis_repr_mk, jet_apply]

/-- **Block triangularity.** The entry of `M_N` in row `(m, k, j)` and column `(n, i)` is zero when
the weight `m (k + 1)` of the row is less than the weight `n + 1` of the column. -/
theorem taylorMatrix_eq_zero_of_weight_le {N : ℕ} {r : jetIndex N}
    {c : Σ n : Fin (N - 1), Fin (n + 1)} (h : (r.val.1 : ℕ) * (r.val.2.1 + 1) ≤ c.1) :
    taylorMatrix R N r c = 0 := by
  -- The multiple `q ^ i P_n` of `P_n` lies in `H_{R,n+1}`, so its Taylor collection lies in
  -- `P_{R,n+1}`.
  have hmem : iota R (fromPoly R _ (X ^ (c.2 : ℕ) * factorialPoly R c.1)) ∈
      weightIdeal R (c.1 + 1) :=
    iota_mem_weightIdeal (fromPoly_mem_factorialIdeal_iff.2 (by simp))
  rw [taylorMatrix_apply, coord_apply,
    PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.1 hmem _ _ (Nat.lt_succ_of_le h), map_zero,
    Pi.zero_apply]

end TauCeti.CycloCompletion
