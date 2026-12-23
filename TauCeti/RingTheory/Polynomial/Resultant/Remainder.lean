/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.LinearAlgebra.Determinant.Prod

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

More generally, for a list `L` of indices and polynomials `F a` with degree bounds `d a`,
`Polynomial.listRemainderMatrix F d L` is the coefficient matrix of the remainders of the powers of
`X` modulo all the `F a`, the blocks of rows taken in the order of `L`. For monic `F a` of degrees
`d a`, adjoining an index in front multiplies its determinant by a resultant, and along a strictly
increasing list the determinant is the product of the resultants `Res(F b, F a)` over the pairs
`a < b`. Again nothing is assumed beyond monicity.

## Main definitions

* `Polynomial.remainderMap` — the simultaneous remainder map `p ↦ (p %ₘ f, p %ₘ g)`.
* `Polynomial.remainderMatrix` — the coefficient matrix of the remainders of the powers of `X`,
  over any ring: the column `k` holds the coefficients of `X ^ k %ₘ f`, followed by those of
  `X ^ k %ₘ g`.
* `Polynomial.listRemainderLabels`, `Polynomial.listRemainderMatrix` — the row labels `(a, j)` and
  the coefficient matrix of the remainders of the powers of `X` modulo the polynomials `F a` of a
  list, over any ring.

## Main results

* `Polynomial.toMatrix_remainderMap` — over a commutative ring, for monic `f` and `g`,
  `remainderMatrix` is the matrix of `remainderMap` in the monomial bases.
* `Polynomial.det_remainderMatrix` — for monic `f` and `g`, the determinant of the remainder
  matrix is `g.resultant f`.
* `Polynomial.nodup_listRemainderLabels`, `Polynomial.prod_map_listRemainderLabels` — the row
  labels are distinct along a list without duplicates, and a product over them of a function of the
  index `a` alone is `∏_{a ∈ L} f(a) ^ d a`.
* `Polynomial.listRemainderMatrix_apply` — the row labelled `(a, j)` holds the coefficients of
  `X ^ j` in the remainders modulo `F a`.
* `Polynomial.det_listRemainderMatrix_cons` — adjoining a monic `F a` in front multiplies the
  determinant by the resultant `Res(∏_{b ∈ L} F b, F a)`.
* `Polynomial.det_listRemainderMatrix` — along a strictly increasing list of indices with monic
  polynomials `F a` of degrees `d a`, the determinant is `∏_{a < b} Res(F b, F a)`.
-/

public section

noncomputable section

open LinearMap Matrix

namespace Polynomial

section Ring

variable {R : Type*} [Ring R]

/-- The coefficient matrix of the simultaneous remainders modulo `f` and `g` at the degree bounds
`m` and `n`, over any ring: the column `k` holds the coefficients of `X ^ k %ₘ f` below `m`,
followed by those of `X ^ k %ₘ g` below `n`. Over a commutative ring, for monic `f` and `g` of
degrees `m` and `n`, it is the matrix of `remainderMap` (`Polynomial.toMatrix_remainderMap`). -/
def remainderMatrix (f g : R[X]) (m n : ℕ) : Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.reindex finSumFinEquiv (.refl _) <| fromRows
    (.of fun (j : Fin m) (k : Fin (m + n)) ↦ (X ^ (k : ℕ) %ₘ f).coeff j)
    (.of fun (j : Fin n) (k : Fin (m + n)) ↦ (X ^ (k : ℕ) %ₘ g).coeff j)

@[simp]
theorem remainderMatrix_castAdd (f g : R[X]) {m n : ℕ} (j : Fin m) (k : Fin (m + n)) :
    remainderMatrix f g m n (Fin.castAdd n j) k = (X ^ (k : ℕ) %ₘ f).coeff j := by
  simp [remainderMatrix]

@[simp]
theorem remainderMatrix_natAdd (f g : R[X]) {m n : ℕ} (j : Fin n) (k : Fin (m + n)) :
    remainderMatrix f g m n (Fin.natAdd m j) k = (X ^ (k : ℕ) %ₘ g).coeff j := by
  simp [remainderMatrix]

variable {ι : Type*}

/-- The labels of the rows of `Polynomial.listRemainderMatrix F d L`: the pairs `(a, j)` for the
indices `a` of `L` in order, each followed by the `j < d a` in increasing order. -/
def listRemainderLabels (d : ι → ℕ) (L : List ι) : List (ι × ℕ) :=
  L.flatMap fun a ↦ (List.range (d a)).map (a, ·)

@[simp]
theorem listRemainderLabels_nil (d : ι → ℕ) : listRemainderLabels d [] = [] := by
  simp [listRemainderLabels]

@[simp]
theorem listRemainderLabels_cons (d : ι → ℕ) (a : ι) (L : List ι) :
    listRemainderLabels d (a :: L) =
      (List.range (d a)).map (a, ·) ++ listRemainderLabels d L := by
  simp [listRemainderLabels]

@[simp]
theorem length_listRemainderLabels (d : ι → ℕ) (L : List ι) :
    (listRemainderLabels d L).length = (L.map d).sum := by
  simp [listRemainderLabels, List.length_flatMap]

@[simp]
theorem mem_listRemainderLabels {d : ι → ℕ} {L : List ι} {a : ι} {j : ℕ} :
    (a, j) ∈ listRemainderLabels d L ↔ a ∈ L ∧ j < d a := by
  simp [listRemainderLabels]

/-- The labels of the rows of `Polynomial.listRemainderMatrix F d L` are distinct when the indices
of `L` are. -/
theorem nodup_listRemainderLabels (d : ι → ℕ) {L : List ι} (hL : L.Nodup) :
    (listRemainderLabels d L).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [listRemainderLabels_cons, List.nodup_append]
    refine ⟨List.nodup_range.map (Prod.mk_right_injective a), ih hL.2, ?_⟩
    rintro _ h ⟨b, j⟩ hb rfl
    obtain ⟨j, -, h⟩ := List.mem_map.1 h
    obtain rfl : a = b := congrArg Prod.fst h
    exact hL.1 (mem_listRemainderLabels.1 hb).1

/-- A product over the labels `(a, j)` of the rows of `Polynomial.listRemainderMatrix F d L` of a
function of `a` alone is the product over the indices `a` of `L` of its `d a`th powers. -/
theorem prod_map_listRemainderLabels {M : Type*} [Monoid M] (f : ι → M) (d : ι → ℕ)
    (L : List ι) :
    ((listRemainderLabels d L).map fun p ↦ f p.1).prod = (L.map fun a ↦ f a ^ d a).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp [ih, Function.comp_def, List.map_const', List.prod_replicate]

/-- The coefficient matrix of the simultaneous remainders modulo the polynomials `F a`, for the
indices `a` of a list `L`, at the degree bounds `d a`, over any ring. Its rows and columns are
indexed by the numbers below `∑_{a ∈ L} d a`. The column `k` holds, for the indices `a` of `L` in
order, the coefficients of `X ^ k %ₘ F a` below `d a`: the row labelled `(a, j)` by
`Polynomial.listRemainderLabels d L` holds the coefficients of `X ^ j`. -/
def listRemainderMatrix (F : ι → R[X]) (d : ι → ℕ) (L : List ι) :
    Matrix (Fin (L.map d).sum) (Fin (L.map d).sum) R :=
  .of fun r k ↦ (X ^ (k : ℕ) %ₘ F ((listRemainderLabels d L)[(r : ℕ)]'(by simp)).1).coeff
    ((listRemainderLabels d L)[(r : ℕ)]'(by simp)).2

/-- The row of `Polynomial.listRemainderMatrix F d L` labelled `(a, j)` holds the coefficients of
`X ^ j` in the remainders modulo `F a`. -/
theorem listRemainderMatrix_apply (F : ι → R[X]) (d : ι → ℕ) {L : List ι}
    {r : Fin (L.map d).sum} {a : ι} {j : ℕ}
    (h : (listRemainderLabels d L)[(r : ℕ)]? = some (a, j)) (k : Fin (L.map d).sum) :
    listRemainderMatrix F d L r k = (X ^ (k : ℕ) %ₘ F a).coeff j := by
  obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.1 h
  simp [listRemainderMatrix, h]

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
        (degreeLT.basisProd R f.natDegree g.natDegree) (remainderMap hf hg) =
      remainderMatrix f g f.natDegree g.natDegree := by
  ext i k
  induction i using Fin.addCases <;> simp [toMatrix_apply, degreeLT.basisProd]

/-- **The determinant of the simultaneous remainder map is a resultant.** For monic `f` and `g`,
the matrix of `p ↦ (p %ₘ f, p %ₘ g)` in the monomial bases has determinant the resultant of `g`
and `f`. By `Polynomial.resultant_comm` this is the resultant of `f` and `g` up to the sign
`(-1) ^ (f.natDegree * g.natDegree)`. -/
theorem det_remainderMatrix (hf : f.Monic) (hg : g.Monic) :
    (remainderMatrix f g f.natDegree g.natDegree).det = g.resultant f := by
  -- This adapts the block-triangular argument of `Polynomial.det_sylvesterBlock` and
  -- `AdjoinRoot.norm_mk_eq_resultant`, which are ported from Michael Stoll's `EllipticCurves`
  -- (see the provenance note of `TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot`).
  -- Precompose with `S (u, v) = f * v + u`, whose matrix is the Sylvester matrix of `f` and `1`,
  -- of determinant `1`. The composite `T (u, v) = (u, (f * v + u) %ₘ g)` fixes the first
  -- coordinate, so its determinant is that of `v ↦ f * v %ₘ g`, the norm of `f` modulo `g`.
  nontriviality R
  have hS : (toMatrix (degreeLT.basisProd R f.natDegree g.natDegree)
      (degreeLT.basis R (f.natDegree + g.natDegree))
        (sylvesterEquivOne hf g.natDegree).toLinearMap).det = 1 := by
    rw [degreeLT.basisProd, coe_sylvesterEquivOne, toMatrix_sylvesterMap', ← resultant]
    simp [hf.coeff_natDegree]
  have hT (w : degreeLT R f.natDegree × degreeLT R g.natDegree) :
      ((remainderMap hf hg ∘ₗ (sylvesterEquivOne hf g.natDegree).toLinearMap) w).1 = w.1 := by
    refine Subtype.ext ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_remainderMap_apply_fst,
      ← coe_sylvesterEquivOne_symm_fst hf g.natDegree (sylvesterEquivOne hf g.natDegree w),
      LinearEquiv.symm_apply_apply]
  have h₂₂ : snd R _ _ ∘ₗ (remainderMap hf hg ∘ₗ (sylvesterEquivOne hf g.natDegree).toLinearMap)
      ∘ₗ inr R _ _ = mulModByMonic hg f := by
    ext v : 1
    exact Subtype.ext (by simp)
  calc (remainderMatrix f g f.natDegree g.natDegree).det
      = LinearMap.det (remainderMap hf hg ∘ₗ (sylvesterEquivOne hf g.natDegree).toLinearMap) := by
        rw [← toMatrix_remainderMap hf hg, ← mul_one (det _), ← hS, ← det_mul, ← toMatrix_comp,
          det_toMatrix]
    _ = LinearMap.det (mulModByMonic hg f) := by
        rw [det_eq_det_snd_comp_comp_inr hT, h₂₂]
    _ = g.resultant f := by
        rw [← AdjoinRoot.norm_mk_eq_det_mulModByMonic, AdjoinRoot.norm_mk_eq_resultant hg]


variable {ι : Type*} {F : ι → R[X]} {d : ι → ℕ}

/-- **Factorization of the simultaneous remainder matrix.** For monic `F b`, `b ∈ L`, of degrees
`d b`, the remainders modulo the `F b` factor through the remainder modulo their product: the
simultaneous remainder matrix of `a :: L` is, after reindexing, the block matrix of the identity on
the first `d a` rows and the matrix of `L`, times the remainder matrix of `F a` and `∏_{b ∈ L} F b`.
The polynomial `F a` is arbitrary. -/
theorem reindex_listRemainderMatrix_cons {a : ι} {L : List ι} (hF : ∀ b ∈ L, (F b).Monic)
    (hd : ∀ b ∈ L, (F b).natDegree = d b) :
    reindex (finCongr (by simp)) (finCongr (by simp)) (listRemainderMatrix F d (a :: L)) =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 0 (listRemainderMatrix F d L)) *
        remainderMatrix (F a) (L.map F).prod (d a) (L.map d).sum := by
  have hP := monic_prod_map hF
  have hPd := natDegree_prod_map hF hd
  have hsum : ((a :: L).map d).sum = d a + (L.map d).sum := by simp
  ext r k
  rw [reindex_apply, submatrix_apply, finCongr_symm]
  induction r using Fin.addCases with
  | left j =>
    have hl : (listRemainderLabels d (a :: L))[(finCongr hsum.symm
        (Fin.castAdd (L.map d).sum j) : ℕ)]? = some (a, (j : ℕ)) := by
      simp [List.getElem?_append_left]
    rw [listRemainderMatrix_apply F d hl]
    simp [Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]
  | right r =>
    obtain ⟨⟨b, j⟩, h⟩ : ∃ p, (listRemainderLabels d L)[(r : ℕ)]? = some p :=
      ⟨_, List.getElem?_eq_getElem (by simp)⟩
    have hb : b ∈ L := (mem_listRemainderLabels.1 (List.mem_of_getElem? h)).1
    have hl : (listRemainderLabels d (a :: L))[(finCongr hsum.symm
        (Fin.natAdd (d a) r) : ℕ)]? = some (b, j) := by
      simpa [List.getElem?_append_right] using h
    have hk := modByMonic_mem_degreeLT hP (X ^ (k : ℕ))
    rw [hPd] at hk
    rw [listRemainderMatrix_apply F d hl]
    simp only [Matrix.mul_apply, Fin.sum_univ_add, reindex_apply, submatrix_apply,
      finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
      remainderMatrix_natAdd, listRemainderMatrix_apply F d h, finCongr_apply, Fin.val_cast]
    have hdvd : F b ∣ X ^ (k : ℕ) %ₘ (L.map F).prod - X ^ (k : ℕ) :=
      (List.dvd_prod (List.mem_map_of_mem hb)).trans (dvd_modByMonic_sub _ _)
    rw [← modByMonic_eq_of_dvd_sub (hF b hb) hdvd, coeff_modByMonic_eq_sum hk,
      ← Fin.sum_univ_eq_sum_range (fun l ↦
        (X ^ (k : ℕ) %ₘ (L.map F).prod).coeff l * (X ^ l %ₘ F b).coeff j)]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Adjoining a polynomial to the simultaneous remainder matrix.** For monic polynomials `F a`
and `F b`, `b ∈ L`, of degrees `d a` and `d b`, the simultaneous remainder matrix of `a :: L` has
the determinant of that of `L` times the resultant `Res(∏_{b ∈ L} F b, F a)`. -/
theorem det_listRemainderMatrix_cons {a : ι} {L : List ι} (ha : (F a).Monic)
    (hda : (F a).natDegree = d a) (hF : ∀ b ∈ L, (F b).Monic)
    (hd : ∀ b ∈ L, (F b).natDegree = d b) :
    (listRemainderMatrix F d (a :: L)).det =
      (L.map F).prod.resultant (F a) * (listRemainderMatrix F d L).det := by
  have hP := monic_prod_map hF
  have hPd := natDegree_prod_map hF hd
  have hsum : ((a :: L).map d).sum = d a + (L.map d).sum := by simp
  -- The remainders modulo the `F b`, `b ∈ L`, factor through the remainder modulo their product.
  have key := reindex_listRemainderMatrix_cons (a := a) hF hd
  have hRM : ∀ {m n : ℕ}, (F a).natDegree = m → (L.map F).prod.natDegree = n →
      (remainderMatrix (F a) (L.map F).prod m n).det = (L.map F).prod.resultant (F a) := by
    rintro _ _ rfl rfl
    exact det_remainderMatrix ha hP
  rw [← det_reindex_self (finCongr hsum), key, det_mul, det_reindex_self, det_fromBlocks_zero₂₁,
    det_one, one_mul, hRM hda hPd, mul_comm]

/-- **The determinant of the simultaneous remainder matrix.** For a strictly increasing list `L`
of indices and monic polynomials `F a` of degrees `d a`, the simultaneous remainder matrix of `L`
has determinant the product of the resultants `Res(F b, F a)` over the pairs `a < b` of `L`. -/
theorem det_listRemainderMatrix [Preorder ι] [DecidableEq ι] [DecidableLT ι] {L : List ι}
    (hL : L.SortedLT) (hF : ∀ a ∈ L, (F a).Monic) (hd : ∀ a ∈ L, (F a).natDegree = d a) :
    (listRemainderMatrix F d L).det =
      ∏ a ∈ L.toFinset, ∏ b ∈ L.toFinset with a < b, (F b).resultant (F a) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, hL'⟩ := List.pairwise_cons.mp hL.pairwise
    have hF' : ∀ b ∈ L, (F b).Monic := fun b hb ↦ hF b (List.mem_cons_of_mem _ hb)
    have hd' : ∀ b ∈ L, (F b).natDegree = d b := fun b hb ↦ hd b (List.mem_cons_of_mem _ hb)
    have haL : a ∉ L.toFinset := fun h ↦ lt_irrefl a (ha a (List.mem_toFinset.1 h))
    rw [det_listRemainderMatrix_cons (hF a List.mem_cons_self) (hd a List.mem_cons_self) hF' hd',
      ih hL'.sortedLT hF' hd', ← List.prod_toFinset _ hL'.sortedLT.nodup,
      resultant_prod_left_of_monic _ (fun b hb ↦ hF' b (List.mem_toFinset.1 hb)),
      List.toFinset_cons, Finset.prod_insert haL]
    congr 1
    · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl a),
        Finset.filter_true_of_mem fun b hb ↦ ha b (List.mem_toFinset.1 hb)]
    · refine Finset.prod_congr rfl fun c hc ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
      rw [Finset.filter_insert, ite_eq_right (lt_asymm (ha c (List.mem_toFinset.1 hc)))]

end Polynomial
