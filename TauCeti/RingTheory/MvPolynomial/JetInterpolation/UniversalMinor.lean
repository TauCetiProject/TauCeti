/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The universal first-jet matrix and its maximal minors

Treat the coordinates of the points as indeterminates: the *universal first-jet matrix*
`TauCeti.universalJetMatrix R ι σ d` is the first-jet matrix `TauCeti.firstJetMatrix` of the
points `i ↦ (X (i, j))ⱼ` over the polynomial ring `R[X_{i j}]` in the coordinates. Its
`(i, none)` entry at the exponent `α` is the monomial `∏ⱼ X_{i j} ^ αⱼ`, and its `(i, some j)` entry
is `αⱼ ∏ₖ X_{i k} ^ (α - eⱼ)ₖ`. Evaluating the coordinates at a configuration `P` gives the
first-jet matrix of `P`, so every minor of the first-jet matrix of a configuration is the value at
`P` of the corresponding minor of the universal matrix. Its entries have total degree at most `d`,
so an `m × m` minor has total degree at most `m d`.

For `|ι| (|σ| + 1)` columns, one for each jet row, the *selected minor*
`TauCeti.selectedMinor R d cols` is the determinant of the square submatrix of the universal matrix
in those columns. Where it does not vanish the points of the configuration are distinct, since two
equal points give two equal value rows, and over a field the configuration is well poised. Its total
degree is at most `|ι| (|σ| + 1) d`.

By the combinatorial Nullstellensatz a nonzero integer selected minor therefore does not vanish at
some configuration whose coordinates are integers between `0` and `|ι| (|σ| + 1) d`, and such a
configuration is well poised over every field of characteristic zero. The same argument applies to a
configuration given by integer polynomials in finitely many parameters, provided the selected minor
does not vanish identically on it, with the parameters bounded by its partial degrees. These are the
specialization steps of Couveignes' effective double-point interpolation; they take a nonzero
selected minor as input.

## Main definitions

* `TauCeti.universalJetMatrix R ι σ d`: the first-jet matrix of the points with indeterminate
  coordinates `X (i, j)`.
* `TauCeti.selectedMinor R d cols`: the maximal minor of the universal first-jet matrix in the
  columns `cols`.

## Main results

* `TauCeti.map_aeval_universalJetMatrix`, `TauCeti.aeval_selectedMinor`: evaluating the coordinates
  at a configuration gives its first-jet matrix and its selected minor.
* `TauCeti.totalDegree_det_submatrix_universalJetMatrix_le`, `TauCeti.totalDegree_selectedMinor_le`:
  the degree bound for minors of the universal first-jet matrix.
* `TauCeti.injective_of_det_submatrix_firstJetMatrix_ne_zero`,
  `TauCeti.wellPoised_of_isUnit_det_submatrix_firstJetMatrix`: a configuration at which a maximal
  minor of the first-jet matrix does not vanish consists of distinct points, and it is well poised
  when that minor is a unit, for instance a nonzero element of a field.
* `TauCeti.exists_bounded_wellPoised_of_aeval_selectedMinor_ne_zero`: a polynomial parametrization
  on which a selected minor does not vanish identically has a well-poised specialization at natural
  parameter values bounded by its partial degrees.
* `TauCeti.exists_bounded_wellPoised_of_selectedMinor_ne_zero`: a nonzero integer selected minor has
  a well-poised configuration with natural coordinates at most `|ι| (|σ| + 1) d`.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), no. 2, 487–497, §3.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R ι σ : Type*}

section CommSemiring

variable [CommSemiring R]

variable (R ι σ) in
/-- The universal first-jet matrix in degree `d`: the first-jet matrix `TauCeti.firstJetMatrix` of
the points `i ↦ (X (i, j))ⱼ` whose coordinates are the indeterminates of `R[X_{i j}]`. Evaluating
the indeterminates at a configuration `P` gives the first-jet matrix of `P`
(`TauCeti.map_aeval_universalJetMatrix`). -/
noncomputable def universalJetMatrix (d : ℕ) :
    Matrix (ι × Option σ) {s : σ →₀ ℕ // s.degree ≤ d} (MvPolynomial (ι × σ) R) :=
  firstJetMatrix (fun i j ↦ X (i, j)) d

/-- The universal first-jet matrix is the first-jet matrix of the indeterminate coordinates. -/
theorem universalJetMatrix_def (d : ℕ) :
    universalJetMatrix R ι σ d = firstJetMatrix (fun i j ↦ X (i, j)) d := (rfl)

/-- A value entry of the universal first-jet matrix is the monomial `∏ⱼ X (i, j) ^ αⱼ`. -/
@[simp]
theorem universalJetMatrix_apply_none (d : ℕ) (i : ι) (s : {s : σ →₀ ℕ // s.degree ≤ d}) :
    universalJetMatrix R ι σ d (i, none) s = s.val.prod fun j e ↦ X (i, j) ^ e :=
  firstJetMatrix_apply_none _ _ _ _

/-- A derivative entry of the universal first-jet matrix is `αⱼ ∏ₖ X (i, k) ^ (α - eⱼ)ₖ`. -/
@[simp]
theorem universalJetMatrix_apply_some (d : ℕ) (i : ι) (j : σ)
    (s : {s : σ →₀ ℕ // s.degree ≤ d}) :
    universalJetMatrix R ι σ d (i, some j) s =
      s.val j * (s.val - Finsupp.single j 1).prod fun k e ↦ X (i, k) ^ e :=
  firstJetMatrix_apply_some _ _ _ _ _

/-- Evaluating the indeterminate coordinates of the universal first-jet matrix at a configuration
`P` gives the first-jet matrix of `P`. -/
@[simp]
theorem map_aeval_universalJetMatrix {S : Type*} [CommSemiring S] [Algebra R S]
    (P : ι → σ → S) (d : ℕ) :
    (universalJetMatrix R ι σ d).map (aeval fun z : ι × σ ↦ P z.1 z.2) = firstJetMatrix P d := by
  rw [universalJetMatrix_def, ← AlgHom.coe_toRingHom, firstJetMatrix_map]
  simp

/-- Changing the coefficient ring of the universal first-jet matrix gives the universal first-jet
matrix over the new ring. -/
@[simp]
theorem map_map_universalJetMatrix {S : Type*} [CommSemiring S] (f : R →+* S) (d : ℕ) :
    (universalJetMatrix R ι σ d).map (MvPolynomial.map f) = universalJetMatrix S ι σ d := by
  rw [universalJetMatrix_def, firstJetMatrix_map, universalJetMatrix_def]
  simp

/-- Every entry of the universal first-jet matrix in degree `d` has total degree at most `d`. -/
theorem totalDegree_universalJetMatrix_apply_le (d : ℕ) (z : ι × Option σ)
    (s : {s : σ →₀ ℕ // s.degree ≤ d}) :
    (universalJetMatrix R ι σ d z s).totalDegree ≤ d := by
  -- A product of powers of the coordinates of a point has total degree at most the sum of the
  -- exponents.
  have hprod (i : ι) (t : σ →₀ ℕ) :
      (t.prod fun j e ↦ (X (i, j) : MvPolynomial (ι × σ) R) ^ e).totalDegree ≤ t.degree :=
    (totalDegree_finsetProd _ _).trans <| Finset.sum_le_sum fun j _ ↦ (totalDegree_pow _ _).trans <|
      (Nat.mul_le_mul_left (t j) (totalDegree_X_le _)).trans_eq (mul_one _)
  obtain ⟨i, _ | j⟩ := z
  · rw [universalJetMatrix_apply_none]
    exact (hprod i s.val).trans s.prop
  · rw [universalJetMatrix_apply_some]
    refine (totalDegree_mul _ _).trans ?_
    rw [← map_natCast C, totalDegree_C, zero_add]
    exact (hprod i _).trans ((Finsupp.degree_mono tsub_le_self).trans s.prop)

end CommSemiring

section CommRing

variable [CommRing R]

/-- A square submatrix of the universal first-jet matrix in degree `d` of size `m` has a
determinant of total degree at most `m d`. -/
theorem totalDegree_det_submatrix_universalJetMatrix_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (d : ℕ) (r : κ → ι × Option σ) (c : κ → {s : σ →₀ ℕ // s.degree ≤ d}) :
    ((universalJetMatrix R ι σ d).submatrix r c).det.totalDegree ≤ Fintype.card κ * d :=
  totalDegree_det_le fun _ _ ↦ totalDegree_universalJetMatrix_apply_le _ _ _

/-- If a maximal minor, with all the jet rows, of the first-jet matrix of a configuration does not
vanish, the points of the configuration are distinct: two equal points give two equal value rows. -/
theorem injective_of_det_submatrix_firstJetMatrix_ne_zero [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] {P : ι → σ → R} {d : ℕ}
    {cols : ι × Option σ → {s : σ →₀ ℕ // s.degree ≤ d}}
    (h : ((firstJetMatrix P d).submatrix id cols).det ≠ 0) : Function.Injective P := by
  intro i i' hii'
  by_contra hne
  refine h (Matrix.det_zero_of_row_eq (i := (i, none)) (j := (i', none)) (by simpa using hne) ?_)
  funext s
  simp [hii']

/-- A configuration at which some maximal minor, with all the jet rows, of the first-jet matrix is
a unit is well poised. Over a field, this means that the minor does not vanish. -/
theorem wellPoised_of_isUnit_det_submatrix_firstJetMatrix [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] {P : ι → σ → R} {d : ℕ} {cols : ι × Option σ → {s : σ →₀ ℕ // s.degree ≤ d}}
    (h : IsUnit ((firstJetMatrix P d).submatrix id cols).det) : WellPoised P d := by
  -- The column submatrix is the product of the first-jet matrix with a column selection matrix.
  have hM : (firstJetMatrix P d).submatrix id cols =
      firstJetMatrix P d * (1 : Matrix _ _ R).submatrix (Equiv.refl _) cols := by
    rw [Matrix.mul_submatrix_one]
    simp
  rw [wellPoised_iff, firstJetMap_surjective_iff_mulVec_surjective]
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit, hM] at h
  intro v
  obtain ⟨x, rfl⟩ := h v
  exact ⟨_, Matrix.mulVec_mulVec _ _ _⟩

variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

variable (R) in
/-- The selected minor of the universal first-jet matrix in the columns `cols`: the determinant of
its square submatrix with all the jet rows `ι × Option σ`, in their given order, and the columns
`cols`. -/
noncomputable def selectedMinor (d : ℕ) (cols : ι × Option σ → {s : σ →₀ ℕ // s.degree ≤ d}) :
    MvPolynomial (ι × σ) R :=
  ((universalJetMatrix R ι σ d).submatrix id cols).det

/-- The selected minor is the determinant of the universal first-jet matrix in the columns
`cols`. -/
theorem selectedMinor_def (d : ℕ) (cols : ι × Option σ → {s : σ →₀ ℕ // s.degree ≤ d}) :
    selectedMinor R d cols = ((universalJetMatrix R ι σ d).submatrix id cols).det := (rfl)

/-- Evaluating a selected minor at a configuration `P` gives the corresponding maximal minor of the
first-jet matrix of `P`. -/
theorem aeval_selectedMinor {S : Type*} [CommRing S] [Algebra R S] (P : ι → σ → S) (d : ℕ)
    (cols : ι × Option σ → {s : σ →₀ ℕ // s.degree ≤ d}) :
    aeval (fun z : ι × σ ↦ P z.1 z.2) (selectedMinor R d cols) =
      ((firstJetMatrix P d).submatrix id cols).det := by
  rw [selectedMinor_def, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map,
    map_aeval_universalJetMatrix]

/-- Evaluating a selected minor at a configuration `P` with coordinates in the coefficient ring
gives the corresponding maximal minor of the first-jet matrix of `P`. -/
theorem eval_selectedMinor (P : ι → σ → R) (d : ℕ)
    (cols : ι × Option σ → {s : σ →₀ ℕ // s.degree ≤ d}) :
    eval (fun z : ι × σ ↦ P z.1 z.2) (selectedMinor R d cols) =
      ((firstJetMatrix P d).submatrix id cols).det := by
  rw [selectedMinor_def, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map,
    universalJetMatrix_def, firstJetMatrix_map]
  simp

/-- Changing the coefficient ring of a selected minor gives the selected minor over the new ring. -/
@[simp]
theorem map_selectedMinor {S : Type*} [CommRing S] (f : R →+* S) (d : ℕ)
    (cols : ι × Option σ → {s : σ →₀ ℕ // s.degree ≤ d}) :
    MvPolynomial.map f (selectedMinor R d cols) = selectedMinor S d cols := by
  rw [selectedMinor_def, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map,
    map_map_universalJetMatrix, selectedMinor_def]

/-- A selected minor in degree `d` has total degree at most `|ι| (|σ| + 1) d`. -/
theorem totalDegree_selectedMinor_le (d : ℕ)
    (cols : ι × Option σ → {s : σ →₀ ℕ // s.degree ≤ d}) :
    (selectedMinor R d cols).totalDegree ≤ Fintype.card ι * (Fintype.card σ + 1) * d := by
  rw [selectedMinor_def]
  simpa using totalDegree_det_submatrix_universalJetMatrix_le (R := R) d id cols

/-- A selected minor in degree `d` has degree at most `|ι| (|σ| + 1) d` in each coordinate. -/
theorem degreeOf_selectedMinor_le (d : ℕ)
    (cols : ι × Option σ → {s : σ →₀ ℕ // s.degree ≤ d}) (z : ι × σ) :
    (selectedMinor R d cols).degreeOf z ≤ Fintype.card ι * (Fintype.card σ + 1) * d :=
  (degreeOf_le_totalDegree _ z).trans (totalDegree_selectedMinor_le d cols)

end CommRing

section IntegerGrid

variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {k : Type*} [Field k] [CharZero k]
  {d : ℕ} {cols : ι × Option σ → {s : σ →₀ ℕ // s.degree ≤ d}}

/-- **Polynomial parameter pullback.** Let `θ` be a configuration given by integer polynomials in
finitely many parameters `S`, on which the integer selected minor does not vanish identically, and
let `B s` bound the degree of the pulled-back minor in the parameter `s`. Some natural parameter
values `u s ≤ B s` give a configuration at which the minor does not vanish; it consists of distinct
points and is well poised over every field of characteristic zero. -/
theorem exists_bounded_wellPoised_of_aeval_selectedMinor_ne_zero {S : Type*} [Finite S]
    {θ : ι × σ → MvPolynomial S ℤ} (hΔ : aeval θ (selectedMinor ℤ d cols) ≠ 0) {B : S → ℕ}
    (hB : ∀ s, (aeval θ (selectedMinor ℤ d cols)).degreeOf s ≤ B s) :
    ∃ u : S → ℕ, (∀ s, u s ≤ B s) ∧
      eval (fun s ↦ (u s : ℤ)) (aeval θ (selectedMinor ℤ d cols)) ≠ 0 ∧
      Function.Injective (fun i j ↦ eval (fun s ↦ (u s : ℤ)) (θ (i, j))) ∧
      WellPoised (fun i j ↦ (eval (fun s ↦ (u s : ℤ)) (θ (i, j)) : k)) d := by
  obtain ⟨u, hu, hne⟩ := exists_natCast_eval_ne_zero_of_degreeOf_le hΔ hB
  set Q : ι → σ → ℤ := fun i j ↦ eval (fun s ↦ (u s : ℤ)) (θ (i, j))
  have hQ : eval (fun z : ι × σ ↦ Q z.1 z.2) (selectedMinor ℤ d cols) ≠ 0 := by
    have h := comp_aeval_apply (aeval fun s ↦ (u s : ℤ)) (f := θ) (selectedMinor ℤ d cols)
    simp only [aeval_eq_eval] at h
    rwa [h] at hne
  rw [eval_selectedMinor] at hQ
  have hQk := Matrix.isUnit_det_map_intCast (K := k) hQ
  have hmap := firstJetMatrix_map Q d (Int.castRingHom k)
  rw [Int.coe_castRingHom] at hmap
  rw [← Matrix.submatrix_map, hmap] at hQk
  exact ⟨u, hu, hne, injective_of_det_submatrix_firstJetMatrix_ne_zero hQ,
    by simpa using wellPoised_of_isUnit_det_submatrix_firstJetMatrix hQk⟩

/-- **Bounded integer specialization.** A nonzero integer selected minor in degree `d` does not
vanish at some configuration with natural coordinates at most `|ι| (|σ| + 1) d`; this configuration
consists of distinct points and is well poised over every field of characteristic zero. -/
theorem exists_bounded_wellPoised_of_selectedMinor_ne_zero (hΔ : selectedMinor ℤ d cols ≠ 0) :
    ∃ P : ι → σ → ℕ, (∀ i j, P i j ≤ Fintype.card ι * (Fintype.card σ + 1) * d) ∧
      eval (fun z : ι × σ ↦ (P z.1 z.2 : ℤ)) (selectedMinor ℤ d cols) ≠ 0 ∧
      Function.Injective P ∧ WellPoised (fun i j ↦ (P i j : k)) d := by
  obtain ⟨u, hu, hne, hinj, hwp⟩ :=
    exists_bounded_wellPoised_of_aeval_selectedMinor_ne_zero (k := k) (θ := X)
      (by rwa [aeval_X_left_apply]) (B := fun _ ↦ Fintype.card ι * (Fintype.card σ + 1) * d)
      (by simpa [aeval_X_left_apply] using degreeOf_selectedMinor_le d cols)
  refine ⟨fun i j ↦ u (i, j), fun i j ↦ hu (i, j), by simpa [aeval_X_left_apply] using hne,
    fun i i' h ↦ hinj ?_, by simpa using hwp⟩
  funext j
  simpa using congrFun h j

end IntegerGrid

end TauCeti
