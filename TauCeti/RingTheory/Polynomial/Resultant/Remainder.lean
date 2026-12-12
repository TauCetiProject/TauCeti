/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# The simultaneous remainder map and the resultant

Let `f` and `g` be monic polynomials over a commutative ring `R`, of degrees `m` and `n`. The
simultaneous remainder map

`R[X]_(m + n) → R[X]_m × R[X]_n`, `p ↦ (p %ₘ f, p %ₘ g)`,

is the map `R[X]/(f g) → R[X]/(f) × R[X]/(g)` read on the representatives of degree below the
degree of the modulus. Its determinant in the monomial bases, with the remainders modulo `f`
first, is the resultant of `g` and `f`, so up to sign the resultant of `f` and `g`. Nothing is
assumed about `f` and `g` beyond monicity: over `ℤ`, for instance, they need not generate the unit
ideal, and the determinant is zero when they have a common root in a domain.

The map and its matrix follow Mathlib's `Polynomial.sylvesterMap` and
`Polynomial.toMatrix_sylvesterMap'`: a linear map out of polynomials of bounded degree, and its
matrix in the monomial bases, with the product basis of the target reindexed by `finSumFinEquiv`.

## Main definitions

* `Polynomial.remainderMap` — the simultaneous remainder map `p ↦ (p %ₘ f, p %ₘ g)`.
* `Polynomial.remainderMatrix` — its matrix in the monomial bases: the column `k` holds the
  coefficients of `X ^ k %ₘ f`, followed by those of `X ^ k %ₘ g`.

## Main results

* `Polynomial.toMatrix_remainderMap` — `remainderMatrix` is the matrix of `remainderMap`.
* `Polynomial.det_remainderMatrix` — for monic `f` and `g`, the determinant of the remainder
  matrix is `g.resultant f`.
-/

public section

noncomputable section

open LinearMap Matrix

namespace Polynomial

section Ring

variable {R : Type*} [Ring R]

/-- The matrix of the simultaneous remainder map in the monomial bases, at the degree bounds `m`
and `n`: the column `k` holds the coefficients of `X ^ k %ₘ f` below `m`, followed by those of
`X ^ k %ₘ g` below `n`. For monic `f` and `g` of degrees `m` and `n` it is the matrix of
`remainderMap` (`Polynomial.toMatrix_remainderMap`). -/
def remainderMatrix (f g : R[X]) (m n : ℕ) : Matrix (Fin (m + n)) (Fin (m + n)) R :=
  .of fun i k ↦ Fin.addCases (motive := fun _ ↦ R) (fun j ↦ (X ^ (k : ℕ) %ₘ f).coeff j)
    (fun j ↦ (X ^ (k : ℕ) %ₘ g).coeff j) i

@[simp]
theorem remainderMatrix_castAdd (f g : R[X]) {m n : ℕ} (j : Fin m) (k : Fin (m + n)) :
    remainderMatrix f g m n (Fin.castAdd n j) k = (X ^ (k : ℕ) %ₘ f).coeff j := by
  simp [remainderMatrix]

@[simp]
theorem remainderMatrix_natAdd (f g : R[X]) {m n : ℕ} (j : Fin n) (k : Fin (m + n)) :
    remainderMatrix f g m n (Fin.natAdd m j) k = (X ^ (k : ℕ) %ₘ g).coeff j := by
  simp [remainderMatrix]

end Ring

variable {R : Type*} [CommRing R] {f g : R[X]}

/-- The simultaneous remainder map `p ↦ (p %ₘ f, p %ₘ g)` from the polynomials of degree below
`f.natDegree + g.natDegree` to the pairs of remainders modulo the monic polynomials `f` and `g`.
On these representatives it is the map `R[X]/(f g) → R[X]/(f) × R[X]/(g)`. It pairs Mathlib's
remainder maps `modByMonicHom f` and `modByMonicHom g`, whose values have degree below that of the
modulus. -/
def remainderMap (hf : f.Monic) (hg : g.Monic) :
    degreeLT R (f.natDegree + g.natDegree) →ₗ[R] degreeLT R f.natDegree × degreeLT R g.natDegree :=
  .domRestrict (.prod
    ((modByMonicHom f).codRestrict _ fun p ↦ by simpa using modByMonic_mem_degreeLT hf p)
    ((modByMonicHom g).codRestrict _ fun p ↦ by simpa using modByMonic_mem_degreeLT hg p)) _

@[simp]
theorem coe_remainderMap_apply_fst (hf : f.Monic) (hg : g.Monic)
    (p : degreeLT R (f.natDegree + g.natDegree)) :
    ((remainderMap hf hg p).1 : R[X]) = (p : R[X]) %ₘ f := by
  simp [remainderMap]

@[simp]
theorem coe_remainderMap_apply_snd (hf : f.Monic) (hg : g.Monic)
    (p : degreeLT R (f.natDegree + g.natDegree)) :
    ((remainderMap hf hg p).2 : R[X]) = (p : R[X]) %ₘ g := by
  simp [remainderMap]

/-- `remainderMatrix` is the matrix of `remainderMap` in the monomial bases, with the remainders
modulo `f` first. -/
theorem toMatrix_remainderMap (hf : f.Monic) (hg : g.Monic) :
    toMatrix (degreeLT.basis R (f.natDegree + g.natDegree))
        (((degreeLT.basis R f.natDegree).prod (degreeLT.basis R g.natDegree)).reindex
          finSumFinEquiv) (remainderMap hf hg) =
      remainderMatrix f g f.natDegree g.natDegree := by
  ext i k
  induction i using Fin.addCases <;> simp [toMatrix_apply]

/-- **The determinant of the simultaneous remainder map is a resultant.** For monic `f` and `g`,
the matrix of `p ↦ (p %ₘ f, p %ₘ g)` in the monomial bases has determinant the resultant of `g`
and `f`. By `Polynomial.resultant_comm` this is the resultant of `f` and `g` up to the sign
`(-1) ^ (f.natDegree * g.natDegree)`. -/
theorem det_remainderMatrix (hf : f.Monic) (hg : g.Monic) :
    (remainderMatrix f g f.natDegree g.natDegree).det = g.resultant f := by
  -- Precompose with `S (u, v) = f * v + u`, whose matrix is the Sylvester matrix of `f` and `1`,
  -- of determinant `1`. The composite `T (u, v) = (u, (f * v + u) %ₘ g)` is block lower
  -- triangular with diagonal blocks `1` and `mulModByMonic hg f`, and the determinant of the
  -- latter is the norm of `f` modulo `g`, that is, the resultant of `g` and `f`.
  nontriviality R
  set bm := degreeLT.basis R f.natDegree
  set bn := degreeLT.basis R g.natDegree
  have hS : (toMatrix (bm.prod bn |>.reindex finSumFinEquiv)
      (degreeLT.basis R (f.natDegree + g.natDegree))
        (sylvesterEquivOne hf g.natDegree).toLinearMap).det = 1 := by
    rw [coe_sylvesterEquivOne, toMatrix_sylvesterMap', ← resultant, resultant_one_right,
      hf.coeff_natDegree, one_pow]
  have hT (w : degreeLT R f.natDegree × degreeLT R g.natDegree) :
      remainderMap hf hg (sylvesterEquivOne hf g.natDegree w) =
        (w.1, ⟨(f * w.2 + w.1 : R[X]) %ₘ g, modByMonic_mem_degreeLT hg _⟩) := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [coe_remainderMap_apply_fst, coe_sylvesterEquivOne_apply, hf.modByMonic_mul_add,
        (modByMonic_eq_self_iff hf).2 ((mem_degreeLT_natDegree_iff hf.ne_zero).1 w.1.property)]
    · rw [coe_remainderMap_apply_snd, coe_sylvesterEquivOne_apply]
  have h₁₁ : fst R _ _ ∘ₗ (remainderMap hf hg ∘ₗ (sylvesterEquivOne hf g.natDegree).toLinearMap)
      ∘ₗ inl R _ _ = LinearMap.id := by
    ext u : 1
    simp only [LinearMap.comp_apply, inl_apply, LinearEquiv.coe_toLinearMap, hT, fst_apply,
      id_coe, id_eq]
  have h₁₂ : fst R _ _ ∘ₗ (remainderMap hf hg ∘ₗ (sylvesterEquivOne hf g.natDegree).toLinearMap)
      ∘ₗ inr R _ _ = 0 := by
    ext v : 1
    simp only [LinearMap.comp_apply, inr_apply, LinearEquiv.coe_toLinearMap, hT, fst_apply,
      LinearMap.zero_apply]
  have h₂₂ : snd R _ _ ∘ₗ (remainderMap hf hg ∘ₗ (sylvesterEquivOne hf g.natDegree).toLinearMap)
      ∘ₗ inr R _ _ = mulModByMonic hg f := by
    ext v : 1
    simp only [LinearMap.comp_apply, inr_apply, LinearEquiv.coe_toLinearMap, hT, snd_apply]
    exact Subtype.ext (by simp)
  have hdet : LinearMap.det (remainderMap hf hg ∘ₗ (sylvesterEquivOne hf g.natDegree).toLinearMap)
      = LinearMap.det (mulModByMonic hg f) := by
    rw [← det_toMatrix (bm.prod bn), toMatrix_prod_eq_fromBlocks, h₁₁, h₁₂, h₂₂, toMatrix_id,
      map_zero, det_fromBlocks_zero₁₂, det_one, one_mul, det_toMatrix]
  rw [← toMatrix_remainderMap hf hg, ← mul_one (det _), ← hS, ← det_mul, ← toMatrix_comp,
    det_toMatrix, hdet, ← AdjoinRoot.norm_mk_eq_det_mulModByMonic,
    AdjoinRoot.norm_mk_eq_resultant hg]

end Polynomial
