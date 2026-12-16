/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.Flag.Orbit
public import TauCeti.Algebra.Lie.GeneralLinear.TwoRho
public import Mathlib.LinearAlgebra.Matrix.StdBasis
import TauCeti.LinearAlgebra.Matrix.SkewHermitian
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular.TwoSided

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
`Matrix.skewAdjointCoords`, which send a skew-Hermitian `X` to the real matrix with
entries `re (X a b) + im (X a b)`. Order the pairs `(i, j)` by their distance `|o i - o j|` from
the diagonal. On an entry `(i, j)` on or below the diagonal for `o`, conjugation by `b` multiplies
it by `b i i / b j j` and adds only entries further below the diagonal. The map `L` reads only the
entries on and below the diagonal, and reconstructs the entries above it from those, so each
coordinate of the image involves a single entry on or below the diagonal of the conjugate, and the
matrix of the map is triangular.

## Main definitions and results

* `TauCeti.DiscreteSeries.flagTangentMap ε ε' o b`: the map `X ↦ J * L (b * (J' * X) * b⁻¹)`.
* `TauCeti.DiscreteSeries.abs_det_flagTangentMap`: its determinant has absolute value
  `|∏ i, b i i ^ (2ρ) i| ^ 2`.
* `TauCeti.DiscreteSeries.coe_flagTangentMap_eq_star_mul_mul_fderiv_unitaryFactor_comp`: at
  `B p`, with `p = x c y`, it carries the logarithmic derivative `(c y)ᴴ J' dc v` of a map `c`
  into `U(J')` to the logarithmic derivative `(Φ p)ᴴ J d(z ↦ Φ (x c z))_y v` of the unitary
  factor.
* `TauCeti.DiscreteSeries.abs_det_comp_flagTangentMap_comp`: read through any linear coordinates,
  the absolute determinant of a linear map into the skew-Hermitian matrices is multiplied by
  `|∏ i, b i i ^ (2ρ) i| ^ 2` after composing with `flagTangentMap ε ε' o b`. With the previous
  result, this scales the absolute determinant of the logarithmic derivative of `c` to that of
  `z ↦ Φ (x c z)`: the Jacobian of the unitary factor.

## Provenance

Ported from leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
lsernau/grh-lean), file `src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean`:
`New.abs_det_lowerLiePart` and its helper `New.skewCoords_signMatrix_mul_lowerLiePart_apply`. There
the map is stated on real matrices through the coordinates `New.skewCoords` and `New.skewOfReal` of
`src/Lib/General/LinearAlgebra/HermitianMatrices.lean`, which carry a factor `√2` off the
diagonal; here it is an endomorphism of `skewAdjoint.submodule ℝ (Matrix n n ℂ)`, and the
coordinates have no normalising factor, which does not change the determinant.

The last two results are adapted from `New.abs_det_logDerivU_unitary_factor` in the same file of
[lsernau/grh-lean][grh] at `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). There the
logarithmic derivatives are a fixed operator `New.logDerivU` read in real coordinates.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ}

section Jacobian

open Complex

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
    fun _ ↦ (mul_mem_skewAdjoint_iff_mem_unitaryLieAlgebraOf Fock.conjTranspose_signMatrix).2
      (lowerLiePart_mem_unitaryLieAlgebraOf ε 1 o 2⁻¹ _)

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
    rw [BlockTriangular.mul_mul_apply_of_apply_eq_zero ho (mem_blockTriangularGroup_iff.1 hb)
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
        prod_prod_ite_div_eq_prod_zpow_twoRhoOn_sq fun i ↦ (hd_pos i).ne'
    _ = _ := by simp [diagChar_def, ← hd, abs_of_pos (hd_pos _)]

open scoped Matrix.Norms.L2Operator in
/-- **The tangent map of the unitary factor.** In the setting of
`star_mul_mul_fderiv_unitaryFactor_comp`, if the logarithmic derivative `(c y)ᴴ J' dc v` of `c`
is skew-Hermitian, then `flagTangentMap ε ε' o (B p)`, with `p = x c y`, carries it to the
logarithmic derivative `(Φ p)ᴴ J d(z ↦ Φ (x c z))_y v` of the unitary factor. -/
theorem coe_flagTangentMap_eq_star_mul_mul_fderiv_unitaryFactor_comp {ε' : n → ℤˣ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ B : Matrix n n ℂ → GL n ℂ} (ho : o.Injective)
    (hΦ : ∀ y ∈ openFlagOrbit ε o, Φ y ∈ Fock.unitaryGroup ε)
    (hB : ∀ y ∈ openFlagOrbit ε o, B y ∈ blockTriangularGroup ℂ o)
    (h_pos : ∀ y ∈ openFlagOrbit ε o, ∀ i, 0 < (B y : Matrix n n ℂ) i i)
    (h_factor : ∀ y ∈ openFlagOrbit ε o, ((Φ y * B y : GL n ℂ) : Matrix n n ℂ) = y)
    (x : Matrix n n ℂ) {c : V → Matrix n n ℂ} {dc : V →L[ℝ] Matrix n n ℂ} {y : V}
    (hc : star (c y) * Fock.signMatrix ε' * c y = Fock.signMatrix ε')
    (hdc : HasFDerivAt c dc y) (hy : x * c y ∈ openFlagOrbit ε o) {v : V}
    (hv : star (c y) * Fock.signMatrix ε' * dc v ∈ skewAdjoint.submodule ℝ (Matrix n n ℂ)) :
    (flagTangentMap ε ε' o (B (x * c y)) ⟨_, hv⟩ : Matrix n n ℂ) =
      star (Φ (x * c y) : Matrix n n ℂ) * Fock.signMatrix ε *
        fderiv ℝ (fun z ↦ (Φ (x * c z) : Matrix n n ℂ)) y v := by
  rw [coe_flagTangentMap_apply,
    star_mul_mul_fderiv_unitaryFactor_comp ho hΦ hB h_pos h_factor x hc hdc hy]

/-- **The Jacobian of `flagTangentMap`.** For `b` upper triangular for the injective order `o`
with positive diagonal, a real linear map `ℓ` into the skew-Hermitian matrices and linear
coordinates `S`, composing with `flagTangentMap ε ε' o b` multiplies the absolute determinant of
`ℓ` read through `S` by `|∏ i, b i i ^ (2ρ) i| ^ 2`, where `2ρ = twoRhoOn o ⊤`. For `ℓ` the
logarithmic derivative of `c`, by `coe_flagTangentMap_eq_star_mul_mul_fderiv_unitaryFactor_comp`
the composite is that of the unitary factor `z ↦ Φ (x c z)`. -/
theorem abs_det_comp_flagTangentMap_comp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ho : o.Injective) (ε ε' : n → ℤˣ) {b : GL n ℂ} (hb : b ∈ blockTriangularGroup ℂ o)
    (h_pos : ∀ i, 0 < (b : Matrix n n ℂ) i i)
    (S : skewAdjoint.submodule ℝ (Matrix n n ℂ) ≃ₗ[ℝ] V)
    (ℓ : V →ₗ[ℝ] skewAdjoint.submodule ℝ (Matrix n n ℂ)) :
    |LinearMap.det (S.toLinearMap ∘ₗ flagTangentMap ε ε' o b ∘ₗ ℓ)| =
      ‖diagChar (twoRhoOn o fun _ _ ↦ True) (b : Matrix n n ℂ)‖ ^ 2 *
        |LinearMap.det (S.toLinearMap ∘ₗ ℓ)| := by
  have h : S.toLinearMap ∘ₗ flagTangentMap ε ε' o b ∘ₗ ℓ =
      (S.toLinearMap ∘ₗ flagTangentMap ε ε' o b ∘ₗ S.symm.toLinearMap) ∘ₗ
        (S.toLinearMap ∘ₗ ℓ) := by
    ext v
    simp
  rw [h, LinearMap.det_comp, LinearMap.det_conj, abs_mul,
    abs_det_flagTangentMap ho ε ε' hb h_pos]

end Jacobian

end TauCeti.DiscreteSeries
