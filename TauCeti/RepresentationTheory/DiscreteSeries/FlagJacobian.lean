/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.LowerLiePart
public import TauCeti.Algebra.Lie.GeneralLinear.TwoRho
public import Mathlib.LinearAlgebra.Matrix.StdBasis
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The Jacobian of the unitary factor on flags

Let `ε, ε' : n → ℤˣ` be sign vectors, `J = diag ε`, `J' = diag ε'`, `o : n → ℤ` an injective order
and `b` an invertible matrix upper triangular for `o` with positive diagonal entries. Write
`L = lowerLiePart ε 1 o 2⁻¹`, the map `X ↦ N - J Nᴴ J` with `N` the part of `X` below the diagonal
for `o` plus half its diagonal. The real linear map

`X ↦ J * L (b * (J' * X) * b⁻¹)`

of the skew-Hermitian matrices (`TauCeti.DiscreteSeries.flagTangentMap ε ε' o b`) has determinant
of absolute value `|∏ i, b i i ^ (2ρ) i| ^ 2`, where `2ρ = twoRhoOn o ⊤` sums the roots positive
for `o` (`TauCeti.DiscreteSeries.abs_det_flagTangentMap`). In Cayley coordinates on unitary groups,
this map relates the logarithmic derivative of a parametrisation of `g` in `U(J')` to that of the
unitary factor of `x * g = Φ * b` in `U(J)`, so the determinant is the Jacobian of `g ↦ Φ`.

The determinant is computed in the real coordinates
`TauCeti.DiscreteSeries.skewAdjointCoords`, which send a skew-Hermitian `X` to the real matrix with
entries `re (X a b) + im (X a b)`. Ordering the pairs `(i, j)` by their distance `|o i - o j|` from
the diagonal, conjugation by `b` multiplies the entry `(i, j)` by `b i i / b j j` and adds only
entries further from the diagonal, so the matrix of the map is triangular.

## Main definitions and results

* `TauCeti.DiscreteSeries.skewAdjointCoords`: real coordinates on the skew-Hermitian matrices.
* `TauCeti.DiscreteSeries.flagTangentMap ε ε' o b`: the map `X ↦ J * L (b * (J' * X) * b⁻¹)`.
* `TauCeti.DiscreteSeries.abs_det_flagTangentMap`: its determinant has absolute value
  `|∏ i, b i i ^ (2ρ) i| ^ 2`.

## Provenance

Ported from leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
lsernau/grh-lean), file `src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean`:
`New.abs_det_lowerLiePart` and its helpers `New.skewCoords_signMatrix_mul_lowerLiePart_apply`,
`New.IsBorelMatrix.mul_mul_inv_apply` and `New.prod_prod_ite_div_eq_prod_zpow_twoRho_sq`. There
the map is stated on real matrices through the coordinates `New.skewCoords` and `New.skewOfReal` of
`src/Lib/General/LinearAlgebra/HermitianMatrices.lean`, which carry a factor `√2` off the
diagonal; here it is an endomorphism of `skewAdjoint.submodule ℝ (Matrix n n ℂ)`, and the
coordinates have no normalising factor, which does not change the determinant.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ}

section Jacobian

open Complex

omit [Fintype n] [DecidableEq n] in
/-- Real coordinates on the skew-Hermitian matrices: the entry `(a, b)` of the coordinate matrix of
`X` is `re (X a b) + im (X a b)`. Since `X b a = -conj (X a b)`, the entries `(a, b)` and `(b, a)`
of the coordinate matrix determine `X a b`. -/
noncomputable def skewAdjointCoords :
    skewAdjoint.submodule ℝ (Matrix n n ℂ) ≃ₗ[ℝ] Matrix n n ℝ where
  toFun X := of fun a b ↦ ((X : Matrix n n ℂ) a b).re + ((X : Matrix n n ℂ) a b).im
  map_add' X Y := by ext; simp; ring
  map_smul' c X := by ext; simp; ring
  invFun y := ⟨of fun a b ↦ ((1 + I) * y a b - (1 - I) * y b a) / 2,
    skewAdjoint.mem_iff.2 <| by
      ext a b
      simp [star_apply]
      ring⟩
  left_inv X := by
    have hX0 : star (X : Matrix n n ℂ) = -X := skewAdjoint.mem_iff.1 X.property
    have hX (a b : n) : (X : Matrix n n ℂ) b a = -star ((X : Matrix n n ℂ) a b) := by
      have h := congrFun₂ hX0 b a
      rw [star_apply, Matrix.neg_apply] at h
      linear_combination h
    ext a b
    simp only [of_apply, ofReal_add, hX a b]
    apply Complex.ext
    · simp
    · simp
      ring
  right_inv y := by
    ext a b
    simp
    ring

omit [Fintype n] [DecidableEq n] in
@[simp]
theorem skewAdjointCoords_apply (X : skewAdjoint.submodule ℝ (Matrix n n ℂ)) (a b : n) :
    skewAdjointCoords X a b = ((X : Matrix n n ℂ) a b).re + ((X : Matrix n n ℂ) a b).im := by
  simp [skewAdjointCoords]

omit [Fintype n] [DecidableEq n] in
@[simp]
theorem coe_skewAdjointCoords_symm_apply (y : Matrix n n ℝ) (a b : n) :
    (skewAdjointCoords.symm y : Matrix n n ℂ) a b = ((1 + I) * y a b - (1 - I) * y b a) / 2 := by
  simp [skewAdjointCoords]

/-- For `Y` in the Lie algebra of `U(J)`, with `J` Hermitian, `J * Y` is skew-Hermitian. -/
theorem signMatrix_mul_mem_skewAdjoint {Y : Matrix n n ℂ}
    (hY : Y ∈ unitaryLieAlgebraOf (Fock.signMatrix ε)) :
    Fock.signMatrix ε * Y ∈ skewAdjoint.submodule ℝ (Matrix n n ℂ) :=
  skewAdjoint.mem_iff.2 <| by
    rw [star_mul, star_eq_conjTranspose, star_eq_conjTranspose, Fock.conjTranspose_signMatrix,
      mem_unitaryLieAlgebraOf_iff.1 hY]

/-- The real linear map `X ↦ J * L (b * (J' * X) * b⁻¹)` of the skew-Hermitian matrices, where
`J = diag ε`, `J' = diag ε'` and `L = lowerLiePart ε 1 o 2⁻¹`. When `x * g = Φ * b` factors a
translate of `g` in `U(diag ε')` through `U(diag ε)`, this map carries the logarithmic derivative
`gᴴ J' dg` of a parametrisation of `g` to that of the unitary factor `Φ`. -/
noncomputable def flagTangentMap (ε ε' : n → ℤˣ) (o : n → ℤ) (b : GL n ℂ) :
    skewAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] skewAdjoint.submodule ℝ (Matrix n n ℂ) :=
  LinearMap.codRestrict _
    (LinearMap.mulLeft ℝ (Fock.signMatrix ε) ∘ₗ
      (lowerLiePart ε 1 o 2⁻¹ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) ∘ₗ
      LinearMap.mulLeftRight ℝ ((b : Matrix n n ℂ), (↑b⁻¹ : Matrix n n ℂ)) ∘ₗ
      LinearMap.mulLeft ℝ (Fock.signMatrix ε') ∘ₗ (skewAdjoint.submodule ℝ (Matrix n n ℂ)).subtype)
    fun _ ↦ signMatrix_mul_mem_skewAdjoint (lowerLiePart_mem_unitaryLieAlgebraOf ε 1 o 2⁻¹ _)

@[simp]
theorem coe_flagTangentMap_apply (ε ε' : n → ℤˣ) (o : n → ℤ) (b : GL n ℂ)
    (X : skewAdjoint.submodule ℝ (Matrix n n ℂ)) :
    (flagTangentMap ε ε' o b X : Matrix n n ℂ) =
      Fock.signMatrix ε * lowerLiePart ε 1 o 2⁻¹
        ((b : Matrix n n ℂ) * (Fock.signMatrix ε' * X) * (↑b⁻¹ : Matrix n n ℂ)) := by
  simp [flagTangentMap]

/-- The coordinates `re + im` of the entries of `J * lowerLiePart ε 1 o 2⁻¹ Z`, in terms of the
entries of `Z` on and below the diagonal. -/
private theorem re_add_im_signMatrix_mul_lowerLiePart_apply (ho : o.Injective) (Z : Matrix n n ℂ)
    (i j : n) :
    ((Fock.signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i j).re +
        ((Fock.signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i j).im =
      if o j < o i then (ε i : ℝ) * ((Z i j).re + (Z i j).im)
      else if o i < o j then (ε j : ℝ) * ((Z j i).im - (Z j i).re)
      else (ε i : ℝ) * (Z i i).im := by
  have h_sign (k : n) : ((ε k : ℤ) : ℂ) * ((ε k : ℤ) : ℂ) = 1 := Fock.sign_mul_sign k
  rcases lt_trichotomy (o i) (o j) with h_lt | h_eq | h_gt
  · have h_ne : i ≠ j := ne_of_apply_ne o h_lt.ne
    have h_entry : (Fock.signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i j =
        -(star (Z j i) * ((ε j : ℤ) : ℂ)) := by
      simp [lowerLiePart_apply, Fock.signMatrix_eq_diagonal, h_lt, h_lt.not_gt, h_ne,
        h_ne.symm, ← mul_assoc, h_sign]
    simp [h_entry, h_lt, h_lt.not_gt]
    ring
  · obtain rfl : i = j := ho h_eq
    have h_entry : (Fock.signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i i =
        ((ε i : ℤ) : ℂ) * (Z i i).im * I := by
      simp [lowerLiePart_apply, Fock.signMatrix_eq_diagonal, mul_sub, ← mul_assoc, h_sign,
        Complex.im_eq_sub_conj]
      field_simp
    simp [h_entry]
  · have h_ne : i ≠ j := ne_of_apply_ne o h_gt.ne'
    have h_entry : (Fock.signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i j =
        ((ε i : ℤ) : ℂ) * Z i j := by
      simp [lowerLiePart_apply, Fock.signMatrix_eq_diagonal, h_gt, h_gt.not_gt, h_ne, h_ne.symm]
    simp [h_entry, h_gt]
    ring

omit [DecidableEq n] in
/-- Let `o` be injective and `b`, `c` upper triangular for `o`. If `y` vanishes at all entries
further below the diagonal than `(i, j)`, then the entry `(i, j)` of `b * y * c` is
`b i i * y i j * c j j`. -/
private theorem mul_mul_apply_of_apply_eq_zero (ho : o.Injective) {b c y : Matrix n n ℂ}
    (hb : b.BlockTriangular o) (hc : c.BlockTriangular o) {i j : n}
    (hy : ∀ k l : n, o i - o j < o k - o l → y k l = 0) :
    (b * y * c) i j = b i i * y i j * c j j := by
  simp_rw [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_product']
  refine Finset.sum_eq_single_of_mem (j, i) (by simp) fun p _ h_ne ↦ ?_
  obtain ⟨l, k⟩ := p
  -- An outer factor vanishes unless `o i ≤ o k` and `o l ≤ o j`; then `y k l` vanishes.
  by_cases hk : o k < o i
  · simp [hb hk]
  by_cases hl : o j < o l
  · simp [hc hl]
  have h_further : o i - o j < o k - o l := by
    rcases (not_lt.1 hk).lt_or_eq with hk' | hk'
    · omega
    rcases (not_lt.1 hl).lt_or_eq with hl' | hl'
    · omega
    exact absurd (Prod.ext (ho hl') (ho hk').symm) h_ne
  simp [hy k l h_further]

omit [DecidableEq n] in
/-- Let `o` be injective and `d` a vector with nonzero entries. The product over all pairs
`(i, j)` of the ratio of `d` at the later index to `d` at the earlier index is
`(∏ i, d i ^ (2ρ) i) ^ 2`, where `2ρ = twoRhoOn o ⊤`. -/
private theorem prod_prod_ite_div_eq_prod_zpow_twoRhoOn_sq (ho : o.Injective) {d : n → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    (∏ i : n, ∏ j : n, if o i < o j then d j / d i else d i / d j) =
      (∏ i : n, d i ^ twoRhoOn o (fun _ _ ↦ True) i) ^ 2 := by
  let r (i j : n) : ℝ := (if o j < o i then d i else 1) / if o i < o j then d i else 1
  have h_row (i : n) : d i ^ twoRhoOn o (fun _ _ ↦ True) i = ∏ j : n, r i j := by
    simp [r, twoRhoOn_def, zpow_sub₀ (hd i), Finset.prod_div_distrib, ← Finset.prod_filter]
  have h_pair (i j : n) : (if o i < o j then d j / d i else d i / d j) = r i j * r j i := by
    rcases lt_trichotomy (o i) (o j) with h_lt | h_eq | h_gt
    · simp [r, h_lt, h_lt.not_gt, div_eq_inv_mul]
    · simp [r, hd, ho h_eq]
    · simp [r, h_gt, h_gt.not_gt, div_eq_mul_inv]
  calc _ = (∏ i : n, ∏ j : n, r i j) * ∏ i : n, ∏ j : n, r j i := by
        simp only [h_pair, Finset.prod_mul_distrib]
    _ = (∏ i : n, ∏ j : n, r i j) ^ 2 := by rw [sq, Finset.prod_comm (f := fun i j : n ↦ r j i)]
    _ = _ := by simp only [h_row]

/-- The entries of the matrix of `flagTangentMap ε ε' o b` in the coordinates
`skewAdjointCoords`, on and below its diagonal for the order of the pairs `(i, j)` by
`|o i - o j|`: the image of the coordinate vector `single q.1 q.2 1` has coordinate `(i, j)`
equal to `0` unless `q = (i, j)`. -/
private theorem skewAdjointCoords_flagTangentMap_single (ho : o.Injective) (ε ε' : n → ℤˣ)
    {b : GL n ℂ} (hb : b ∈ blockTriangularGroup ℂ o) {d : n → ℝ}
    (hd : ∀ i, (d i : ℂ) = (b : Matrix n n ℂ) i i) (i j : n) (q : n × n)
    (h_dist : |o q.1 - o q.2| ≤ |o i - o j|) :
    skewAdjointCoords (flagTangentMap ε ε' o b
        (skewAdjointCoords.symm (Matrix.single q.1 q.2 1))) i j =
      (if o i < o j then (ε j : ℝ) * (ε' j * d j / d i) else ε i * (ε' i * d i / d j)) *
        Matrix.single q.1 q.2 (1 : ℝ) i j := by
  set y : Matrix n n ℝ := Matrix.single q.1 q.2 1
  set Y : Matrix n n ℂ := (skewAdjointCoords.symm y : Matrix n n ℂ)
  have hb_inv (c : n) : (↑b⁻¹ : Matrix n n ℂ) c c = (d c : ℂ)⁻¹ := by
    have h : (b : Matrix n n ℂ) c c * (↑b⁻¹ : Matrix n n ℂ) c c = 1 := by
      rw [← (mem_blockTriangularGroup_iff.1 hb).mul_apply_self
        (mem_blockTriangularGroup_iff.1 (inv_mem hb)) ho, Units.mul_inv, one_apply_eq]
    rw [hd]
    exact eq_inv_of_mul_eq_one_right h
  -- Conjugation by `b` multiplies an entry by `d a / d c`, and adds only entries further below
  -- the diagonal, where `J' * Y` vanishes.
  have Z_apply (a c : n) (h_ac : |o q.1 - o q.2| ≤ o a - o c) :
      ((b : Matrix n n ℂ) * (Fock.signMatrix ε' * Y) * (↑b⁻¹ : Matrix n n ℂ)) a c =
        (ε' a * d a / d c : ℝ) * Y a c := by
    have h_zero (k l : n) (h_further : o a - o c < o k - o l) :
        (Fock.signMatrix ε' * Y) k l = 0 := by
      have h_ne : ¬(q.1 = k ∧ q.2 = l) ∧ ¬(q.1 = l ∧ q.2 = k) := by
        constructor <;> rintro ⟨rfl, rfl⟩ <;> grind
      simp [Y, y, Fock.signMatrix_eq_diagonal, h_ne]
    rw [mul_mul_apply_of_apply_eq_zero ho (mem_blockTriangularGroup_iff.1 hb)
      (mem_blockTriangularGroup_iff.1 (inv_mem hb)) h_zero, hb_inv, ← hd]
    simp [Fock.signMatrix_eq_diagonal]
    field_simp
  rw [skewAdjointCoords_apply, coe_flagTangentMap_apply,
    re_add_im_signMatrix_mul_lowerLiePart_apply ho]
  rcases lt_trichotomy (o i) (o j) with h_lt | h_eq | h_gt
  · simp only [h_lt, h_lt.not_gt, ↓reduceIte]
    rw [Z_apply j i (by grind)]
    simp [Y]
    ring
  · obtain rfl : i = j := ho h_eq
    simp only [lt_irrefl, ↓reduceIte]
    rw [Z_apply i i (by simpa using h_dist)]
    simp [Y]
    ring
  · simp only [h_gt, h_gt.not_gt, ↓reduceIte]
    rw [Z_apply i j (by grind)]
    simp [Y]
    ring

/-- **The Jacobian of the unitary factor.** Let `o` be injective and `b` invertible, upper
triangular for `o`, with positive diagonal entries. The determinant of the map
`X ↦ J * L (b * (J' * X) * b⁻¹)` of the skew-Hermitian matrices (`flagTangentMap ε ε' o b`) has
absolute value `|∏ i, b i i ^ (2ρ) i| ^ 2`, where `2ρ = twoRhoOn o ⊤`. -/
theorem abs_det_flagTangentMap (ho : o.Injective) (ε ε' : n → ℤˣ) {b : GL n ℂ}
    (hb : b ∈ blockTriangularGroup ℂ o) (h_pos : ∀ i, 0 < (b : Matrix n n ℂ) i i) :
    |LinearMap.det (flagTangentMap ε ε' o b)| =
      ‖diagChar (twoRhoOn o fun _ _ ↦ True) (b : Matrix n n ℂ)‖ ^ 2 := by
  -- Order the pairs `(i, j)` first by their distance `|o i - o j|` from the diagonal. In the
  -- coordinates `skewAdjointCoords`, the matrix `T` of the map is triangular for this order, and
  -- we multiply its diagonal entries.
  have h_real (i : n) : ∃ d : ℝ, 0 < d ∧ (d : ℂ) = (b : Matrix n n ℂ) i i :=
    RCLike.pos_iff_exists_ofReal.1 (h_pos i)
  choose d hd_pos hd using h_real
  let key (p : n × n) : ℤ ×ₗ ℤ ×ₗ ℤ := toLex (|o p.1 - o p.2|, toLex (o p.1, o p.2))
  have key_inj : key.Injective := fun p q h ↦ by
    simp only [key, toLex_inj, Prod.mk.injEq] at h
    exact Prod.ext (ho h.2.1) (ho h.2.2)
  rw [← LinearMap.det_conj _ skewAdjointCoords, ← LinearMap.det_toMatrix (stdBasis ℝ n n)]
  set T : Matrix (n × n) (n × n) ℝ := LinearMap.toMatrix (stdBasis ℝ n n) (stdBasis ℝ n n) _
    with hT_def
  have hT (p q : n × n) (hq : key q ≤ key p) :
      T p q = (if o p.1 < o p.2 then (ε p.2 : ℝ) * (ε' p.2 * d p.2 / d p.1)
        else ε p.1 * (ε' p.1 * d p.1 / d p.2)) * Matrix.single q.1 q.2 (1 : ℝ) p.1 p.2 := by
    rw [hT_def, LinearMap.toMatrix_apply, stdBasis_eq_single]
    have h_repr (M : Matrix n n ℝ) : (stdBasis ℝ n n).repr M p = M p.1 p.2 := by
      simp [stdBasis]
    rw [h_repr, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap]
    exact skewAdjointCoords_flagTangentMap_single ho ε ε' hb hd p.1 p.2 q
      (Prod.Lex.monotone_fst _ _ hq)
  have h_tri : T.BlockTriangular key := fun p q hq ↦ by
    rw [hT p q hq.le, Matrix.single_apply_of_ne _ _ _ _ _ fun h ↦ hq.ne (by rw [Prod.ext h.1 h.2]),
      mul_zero]
  have h_abs (i j : n) : |T (i, j) (i, j)| = if o i < o j then d j / d i else d i / d j := by
    simp [hT, apply_ite abs, abs_div, abs_mul, abs_of_pos (hd_pos _), abs_unit_intCast]
  calc |T.det| = ∏ i : n, ∏ j : n, if o i < o j then d j / d i else d i / d j := by
        rw [h_tri.det_eq_prod_diag key_inj, Finset.abs_prod, Fintype.prod_prod_type]
        simp only [h_abs]
    _ = (∏ i : n, d i ^ twoRhoOn o (fun _ _ ↦ True) i) ^ 2 :=
        prod_prod_ite_div_eq_prod_zpow_twoRhoOn_sq ho fun i ↦ (hd_pos i).ne'
    _ = _ := by simp [diagChar_def, ← hd, abs_of_pos (hd_pos _)]

end Jacobian

end TauCeti.DiscreteSeries
