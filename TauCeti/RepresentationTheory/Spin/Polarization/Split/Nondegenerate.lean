/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Odd
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic

/-!
# Nondegeneracy of the standard split forms, and splitting by hyperbolic families

The standard split forms `TauCeti.splitEvenForm` and `TauCeti.splitOddForm` are nondegenerate in
the sense of `QuadraticForm.IsDiscrNondegenerate` over every commutative ring, with no
invertibility of `2`. In the basis of `M* × M` given by the dual coordinate functionals and the
coordinate vectors, the polar form of `(f, x) ↦ f x` has Gram matrix `fromBlocks 0 1 1 0`, of
determinant `±1`. The form `((f, x), z) ↦ f x + z²` is `xᵀ A x` for the block-diagonal matrix with
blocks `fromBlocks 0 1 0 0` and `1`, so its half-discriminant is `det (fromBlocks 0 1 1 0) * 1`.

This nondegeneracy gives a criterion for an even-rank form to be split. Let `q` be a quadratic
form on a free module of rank `2n` with `n` mutually orthogonal hyperbolic pairs `(eᵢ, fᵢ)`, and
let `δᵢ` be the coordinate vectors of `Kⁿ`. The map `(φ, u) ↦ Σ φ(δᵢ) eᵢ + Σ uᵢ fᵢ` carries the
split form to `q`, and it is bijective because the split form is nondegenerate
(`QuadraticForm.bijective_of_isUnit_normalizedDiscr_comp`). So `q` is isometric to
`TauCeti.splitEvenForm`, again with no invertibility of `2`.

## Main definitions

* `QuadraticMap.IsHyperbolicFamily.splitEvenFormIsometry`: the isometry from the standard split
  even form to `q` given by any finite hyperbolic family for `q`, full or not.
* `QuadraticMap.IsHyperbolicFamily.isometryEquivSplitEvenForm`: the isometry from `q` to the
  standard split even form given by a full hyperbolic family, the inverse of the previous one.

## Main results

* `TauCeti.isDiscrNondegenerate_splitEvenForm`: the standard split even form is nondegenerate.
* `TauCeti.isDiscrNondegenerate_splitForm_two_mul`: so is its coordinate version `q_{2n}`.
* `TauCeti.isDiscrNondegenerate_splitOddForm`: the standard split odd form is nondegenerate.
* `TauCeti.splitFormOddIsometryEquiv`: the coordinate version `q_{2n+1}` of the split odd form.
* `TauCeti.isDiscrNondegenerate_splitForm`: the split form `q_l` is nondegenerate in every rank.
* `QuadraticMap.IsHyperbolicFamily.equivalent_splitEvenForm`: a full hyperbolic family splits a
  quadratic form.

## References

* B. Conrad, *Reductive group schemes*, Appendix C.1 for nondegeneracy; Lemma C.2.1 and
  Remark C.2.3 for the normal form in even rank through hyperbolic planes.
-/

public section

open Module Matrix QuadraticForm

namespace TauCeti

variable (K : Type*) [CommRing K] (n : ℕ)

/-- The standard split even form is nondegenerate over every commutative ring. -/
theorem isDiscrNondegenerate_splitEvenForm : IsDiscrNondegenerate (splitEvenForm K n) := by
  rw [isDiscrNondegenerate_iff_of_even (splitEvenDualBasis K n) (by simp), polarDiscr_def,
    toMatrix_polarBilin_splitEvenForm]
  simpa using isUnit_neg_one.pow n

/-- The split form `q_{2n}(x) = Σ_{i < n} x_i x_{2n-1-i}` on `K^{2n}` is nondegenerate over every
commutative ring. -/
theorem isDiscrNondegenerate_splitForm_two_mul :
    IsDiscrNondegenerate (QuadraticForm.splitForm K (2 * n)) :=
  (isDiscrNondegenerate_splitEvenForm K n).of_equivalent ⟨(splitFormIsometryEquiv K n).symm⟩

/-- The standard split odd form is nondegenerate over every commutative ring. -/
theorem isDiscrNondegenerate_splitOddForm : IsDiscrNondegenerate (splitOddForm K n) := by
  let B : LinearMap.BilinForm K (SplitOddSpace K n) :=
    LinearMap.mk₂ K (fun u v => u.1.1 v.1.2 + u.2 * v.2) (by intros; simp; ring)
      (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
  have hB : B.toQuadraticMap = splitOddForm K n := by ext; simp [B]
  let b := (splitEvenDualBasis K n).prod (Basis.singleton Unit K)
  rw [isDiscrNondegenerate_iff_of_odd b (by simp [Fintype.card_sum, ← two_mul]),
    halfDiscr_eq_halfDet b hB]
  have hM : LinearMap.BilinForm.toMatrix b B =
      fromBlocks (fromBlocks 0 1 0 0) 0 0 (of fun _ _ => 1) := by
    ext ((i | i) | i) ((j | j) | j) <;>
      simp [b, B, LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply, Pi.single_apply]
  rw [hM, halfDet_fromBlocks_zero₁₂_zero₂₁ (by simp), halfDet_unique,
    fromBlocks_transpose, fromBlocks_add]
  simpa using isUnit_neg_one.pow n

/-- The index `n` of the middle coordinate of `K^{2n+1}`. -/
private def middle : Fin (2 * n + 1) := ⟨n, by omega⟩

private theorem rev_middle : (middle n).rev = middle n := by
  ext
  simp only [middle, Fin.val_rev]
  omega

/-- The split form `q_{2n+1}` is `q_{2n}` in the outer coordinates plus the square of the middle
one. -/
private theorem splitForm_two_mul_add_one_apply (x : Fin (2 * n + 1) → K) :
    QuadraticForm.splitForm K (2 * n + 1) x =
      QuadraticForm.splitForm K (2 * n) (fun i ↦ x ((middle n).succAbove i)) +
        x (middle n) * x (middle n) := by
  have hlt (i : Fin (2 * n)) :
      2 * ((middle n).succAbove i : ℕ) < 2 * n + 1 ↔ 2 * (i : ℕ) < 2 * n := by
    simp only [Fin.succAbove, middle, Fin.lt_def, Fin.val_castSucc]
    split_ifs with h
    · simp only [Fin.val_castSucc]
      omega
    · simp only [Fin.val_succ]
      omega
  have hrev (i : Fin (2 * n)) :
      ((middle n).succAbove i).rev = (middle n).succAbove i.rev := by
    rw [Fin.rev_succAbove, rev_middle]
  rw [QuadraticForm.splitForm_apply, QuadraticForm.splitForm_apply,
    Fin.sum_univ_succAbove _ (middle n), rev_middle, ite_eq_left (by simp [middle]), add_comm]
  simp only [hlt, hrev]

/-- **The split form `q_{2n+1}` in coordinates.** The isometry from
`q_{2n+1}(x) = Σ_{i < n} x_i x_{2n-i} + x_n²` to the split odd form on `(M* × M) × K`, `M = Kⁿ`: the
isometry `TauCeti.splitFormIsometryEquiv` on the outer coordinates, and the middle coordinate. -/
noncomputable def splitFormOddIsometryEquiv :
    (QuadraticForm.splitForm K (2 * n + 1)).IsometryEquiv (splitOddForm K n) where
  toFun x := (splitFormIsometryEquiv K n fun i ↦ x ((middle n).succAbove i), x (middle n))
  invFun p := (middle n).insertNth (α := fun _ ↦ K) p.2 ((splitFormIsometryEquiv K n).symm p.1)
  map_add' x y := Prod.ext (map_add (splitFormIsometryEquiv K n) _ _) rfl
  map_smul' c x := Prod.ext (map_smul (splitFormIsometryEquiv K n) c _) rfl
  left_inv x := by
    dsimp only
    rw [QuadraticMap.IsometryEquiv.symm_apply_apply]
    exact Fin.insertNth_self_removeNth _ x
  right_inv p := by
    simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same,
      QuadraticMap.IsometryEquiv.apply_symm_apply]
  map_app' x := by
    refine (splitOddForm_apply K n _).trans ?_
    rw [splitForm_two_mul_add_one_apply, ← (splitFormIsometryEquiv K n).map_app,
      splitEvenForm_apply]

/-- The even part of the image of `x` is the image of its outer coordinates. -/
@[simp]
theorem splitFormOddIsometryEquiv_apply_fst (x : Fin (2 * n + 1) → K) :
    (splitFormOddIsometryEquiv K n x).1 =
      splitFormIsometryEquiv K n fun i ↦ x ((⟨n, by omega⟩ : Fin (2 * n + 1)).succAbove i) :=
  (rfl)

/-- The remaining coordinate of the image of `x` is its middle coordinate. -/
@[simp]
theorem splitFormOddIsometryEquiv_apply_snd (x : Fin (2 * n + 1) → K) :
    (splitFormOddIsometryEquiv K n x).2 = x ⟨n, by omega⟩ :=
  (rfl)

/-- The split form `q_l(x) = Σ_{2i < l} x_i x_{l-1-i}` on `Kˡ` is nondegenerate over every
commutative ring, in every rank. -/
theorem isDiscrNondegenerate_splitForm (l : ℕ) :
    IsDiscrNondegenerate (QuadraticForm.splitForm K l) := by
  obtain ⟨n, rfl | rfl⟩ := l.even_or_odd'
  · exact isDiscrNondegenerate_splitForm_two_mul K n
  · exact (isDiscrNondegenerate_splitOddForm K n).of_equivalent
      ⟨(splitFormOddIsometryEquiv K n).symm⟩

section HyperbolicFamily

open _root_.QuadraticMap

variable {K n} {W : Type*} [AddCommGroup W] [Module K W]

/-- The linear map sending the split basis to `e` and `f` is `(φ, u) ↦ Σ φ(δᵢ) eᵢ + Σ uᵢ fᵢ`. -/
private theorem constr_splitEvenDualBasis_apply (e f : Fin n → W) (x : SplitEvenSpace K n) :
    (splitEvenDualBasis K n).constr K (Sum.elim e f) x =
      ∑ i, (x.1 (Pi.single i 1) • e i + x.2 i • f i) := by
  have hx : x = ∑ i, (x.1 (Pi.single i 1) • splitEvenDualBasis K n (Sum.inl i) +
      x.2 i • splitEvenDualBasis K n (Sum.inr i)) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_add, map_smul, Basis.constr_basis, Sum.elim_inl, Sum.elim_inr]

variable {q : QuadraticForm K W} {e f : Fin n → W}

/-- The linear map `(φ, u) ↦ Σ φ(δᵢ) eᵢ + Σ uᵢ fᵢ` given by a hyperbolic family `(e i, f i)` for
`q` carries the standard split even form to `q`. -/
private theorem apply_constr_splitEvenDualBasis (h : IsHyperbolicFamily q e f)
    (x : SplitEvenSpace K n) :
    q ((splitEvenDualBasis K n).constr K (Sum.elim e f) x) = splitEvenForm K n x := by
  -- The planes of the family are mutually orthogonal.
  have horth : Set.Pairwise ((Finset.univ : Finset (Fin n)) : Set (Fin n)) fun i j ↦
      q.IsOrtho (x.1 (Pi.single i 1) • e i + x.2 i • f i)
        (x.1 (Pi.single j 1) • e j + x.2 j • f j) :=
    fun i _ j _ hij ↦ by
      dsimp only
      rw [← isOrtho_polarBilin, polarBilin_apply_apply]
      simp [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right,
        h.polar_left_left hij, h.polar_left_right_of_ne hij, h.polar_right_left_of_ne hij,
        h.polar_right_right hij]
  rw [constr_splitEvenDualBasis_apply, map_sum_of_pairwise_isOrtho q _ _ horth,
    splitEvenForm_apply]
  conv_rhs => rw [pi_eq_sum_univ' x.2, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [QuadraticForm.apply_smul_add_smul_of_polar_eq_one (h.left_isotropic i)
    (h.right_isotropic i) (h.polar_left_right i), map_smul, smul_eq_mul, mul_comm]

end HyperbolicFamily

end TauCeti

namespace QuadraticMap.IsHyperbolicFamily

open TauCeti

variable {K : Type*} [CommRing K] {n : ℕ} {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W} {e f : Fin n → W}

/-- **The isometry of a hyperbolic family.** A family of `n` mutually orthogonal hyperbolic pairs
`(e i, f i)` for `q` gives an isometry from the standard split even form to `q`, sending the vectors
`δᵢ*` and `δᵢ` of `TauCeti.splitEvenDualBasis` to `e i` and `f i`. The family need not span. -/
noncomputable def splitEvenFormIsometry (h : IsHyperbolicFamily q e f) :
    splitEvenForm K n →qᵢ q where
  toLinearMap := (splitEvenDualBasis K n).constr K (Sum.elim e f)
  map_app' := apply_constr_splitEvenDualBasis h

/-- The isometry of a hyperbolic family is `(φ, u) ↦ Σ φ(δᵢ) eᵢ + Σ uᵢ fᵢ`. -/
theorem splitEvenFormIsometry_apply (h : IsHyperbolicFamily q e f) (x : SplitEvenSpace K n) :
    h.splitEvenFormIsometry x = ∑ i, (x.1 (Pi.single i 1) • e i + x.2 i • f i) :=
  constr_splitEvenDualBasis_apply e f x

/-- The isometry of a hyperbolic family sends the dual coordinate vector `δᵢ*` to `e i`. -/
@[simp]
theorem splitEvenFormIsometry_coord (h : IsHyperbolicFamily q e f) (i : Fin n) :
    h.splitEvenFormIsometry ((Pi.basisFun K (Fin n)).coord i, 0) = e i := by
  simp [splitEvenFormIsometry_apply, Pi.single_apply]

/-- The isometry of a hyperbolic family sends the coordinate vector `δᵢ` to `f i`. -/
@[simp]
theorem splitEvenFormIsometry_single (h : IsHyperbolicFamily q e f) (i : Fin n) :
    h.splitEvenFormIsometry (0, Pi.single i 1) = f i := by
  simp [splitEvenFormIsometry_apply, Pi.single_apply]

variable [Module.Free K W] [Module.Finite K W]

/-- The isometry of a full hyperbolic family, one of `n` pairs in a free module of rank `2n`, is
bijective. -/
theorem splitEvenFormIsometry_bijective (h : IsHyperbolicFamily q e f)
    (hn : finrank K W = 2 * n) : Function.Bijective h.splitEvenFormIsometry := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · have : Subsingleton W := Module.subsingleton K W
    have : Subsingleton (SplitEvenSpace K n) := Module.subsingleton K _
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  -- The isometry is bijective because the split form is nondegenerate.
  have hcomp : q.comp h.splitEvenFormIsometry.toLinearMap = splitEvenForm K n := by ext; simp
  have hunit : IsUnit (normalizedDiscr (q.comp h.splitEvenFormIsometry.toLinearMap)
      (splitEvenDualBasis K n)) := by
    rw [hcomp]
    exact (isDiscrNondegenerate_iff _).mp (isDiscrNondegenerate_splitEvenForm K n)
  simpa using bijective_of_isUnit_normalizedDiscr_comp q (splitEvenDualBasis K n)
    ((finBasisOfFinrankEq K W (hn.trans (two_mul n))).reindex finSumFinEquiv.symm) _ hunit

/-- **The splitting given by a full hyperbolic family.** If a free module `W` of rank `2n` carries
`n` mutually orthogonal hyperbolic pairs `(e i, f i)` for `q`, this is the isometry from `q` to the
standard split even form `TauCeti.splitEvenForm K n` sending `e i` to `δᵢ*` and `f i` to `δᵢ`. Its
inverse is `QuadraticMap.IsHyperbolicFamily.splitEvenFormIsometry`. -/
noncomputable def isometryEquivSplitEvenForm (h : IsHyperbolicFamily q e f)
    (hn : finrank K W = 2 * n) : q.IsometryEquiv (splitEvenForm K n) :=
  IsometryEquiv.symm
    { toLinearEquiv := LinearEquiv.ofBijective h.splitEvenFormIsometry.toLinearMap
        (h.splitEvenFormIsometry_bijective hn)
      map_app' := h.splitEvenFormIsometry.map_app }

/-- The inverse of the splitting given by a full hyperbolic family is the isometry of the
family. -/
@[simp]
theorem isometryEquivSplitEvenForm_symm_apply (h : IsHyperbolicFamily q e f)
    (hn : finrank K W = 2 * n) (x : SplitEvenSpace K n) :
    (h.isometryEquivSplitEvenForm hn).symm x = h.splitEvenFormIsometry x := by
  -- The splitting is defined as the inverse of the equivalence with this underlying function, and
  -- inverting an equivalence twice gives it back by definition.
  rfl

/-- The splitting given by a full hyperbolic family sends `e i` to the dual coordinate vector
`δᵢ*`. -/
@[simp]
theorem isometryEquivSplitEvenForm_apply_left (h : IsHyperbolicFamily q e f)
    (hn : finrank K W = 2 * n) (i : Fin n) :
    h.isometryEquivSplitEvenForm hn (e i) = ((Pi.basisFun K (Fin n)).coord i, 0) := by
  rw [← IsometryEquiv.eq_symm_apply, isometryEquivSplitEvenForm_symm_apply,
    splitEvenFormIsometry_coord]

/-- The splitting given by a full hyperbolic family sends `f i` to the coordinate vector `δᵢ`. -/
@[simp]
theorem isometryEquivSplitEvenForm_apply_right (h : IsHyperbolicFamily q e f)
    (hn : finrank K W = 2 * n) (i : Fin n) :
    h.isometryEquivSplitEvenForm hn (f i) = (0, Pi.single i 1) := by
  rw [← IsometryEquiv.eq_symm_apply, isometryEquivSplitEvenForm_symm_apply,
    splitEvenFormIsometry_single]

/-- **A full hyperbolic family splits a quadratic form.** If a free module `W` of rank `2n` carries
`n` mutually orthogonal hyperbolic pairs `(e i, f i)` for `q`, then `q` is isometric to the
standard split even form `TauCeti.splitEvenForm K n`. No invertibility of `2` is needed. -/
theorem equivalent_splitEvenForm (h : IsHyperbolicFamily q e f) (hn : finrank K W = 2 * n) :
    q.Equivalent (splitEvenForm K n) :=
  ⟨h.isometryEquivSplitEvenForm hn⟩

end QuadraticMap.IsHyperbolicFamily
