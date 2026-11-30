/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.PointedSection.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Presentations of the section ideal and its dual on the pointed node

Let `A` be any commutative ring, `γ δ s t : A`, and `R = TauCeti.PointedNodeRing γ δ s t` the
pointed node ring `A[Y][X] ⧸ (q(X, Y) - q(s, t))` with coordinates `u = [X]`, `v = [Y]` and
section ideal `J = (c, d)` where `c = u - ι s` and `d = v - ι t`. Here we construct Knudsen's
explicit two-generator presentations of `J` and of its `R`-linear dual `Hom_R(J, R)` over any
commutative ring `A`, with no Noetherian, domain, nontriviality, or unit-discriminant hypotheses.

Every element of `R` is uniquely `of p + u * of q` with `p, q : A[Y]` (`coordEquiv`), and
multiplication by `d = v - ι t` is injective on `R` (`isSMulRegular_coordY_sub`) because `R` is
free over `A[Y]`. Writing `b = u + ι s + ι γ * ι t` and `a = ι δ * v + ι δ * ι t + ι γ * u`,
the determinant identity `c * b + d * a = 0` yields a unique functional `dualGen : Module.Dual R J`
satisfying `d * dualGen j = b * j` for all `j : J` (sending `c ↦ -a` and `d ↦ b`). Evaluating
the `A[Y]`-coordinate of `c * x = d * y` and `d * x = b * y` at `Y = t` and dividing by `Y - t`
gives both syzygies explicitly, yielding `R`-linear equivalences
`coker Ψ ≃ₗ[R] J` (`idealCokernelEquiv`) and `coker Φ ≃ₗ[R] Module.Dual R J`
(`dualCokernelEquiv`), where `Φ = sectionMatrix` and `Ψ = Φ.adjugate`.

## Main declarations

* `TauCeti.PointedNodeRing.coordEquiv`: ordered `A[Y]`-linear normal form `R ≃ₗ[A[X]] A[X] × A[X]`.
* `TauCeti.PointedNodeRing.isSMulRegular_coordY_sub`: `v - ι t` is a nonzerodivisor on `R`.
* `TauCeti.PointedNodeRing.dualGen`: the canonical generator `ε : Module.Dual R J` with
  `d * ε j = b * j`.
* `TauCeti.PointedNodeRing.mulToDual`: the injective multiplication map `R →ₗ[R] Module.Dual R J`.
* `TauCeti.PointedNodeRing.idealPresentation`, `TauCeti.PointedNodeRing.ker_idealPresentation`,
  `TauCeti.PointedNodeRing.idealCokernelEquiv`: presentation `coker Ψ ≃ₗ[R] J`.
* `TauCeti.PointedNodeRing.dualPresentation`, `TauCeti.PointedNodeRing.ker_dualPresentation`,
  `TauCeti.PointedNodeRing.dualCokernelEquiv`: presentation `coker Φ ≃ₗ[R] Module.Dual R J`.

## References

* F. F. Knudsen, *A closer look at the stacks of stable pointed curves*, arXiv:1106.1588v2
  (2012), §3, Key Example and Proposition 3.1.
-/

public section

noncomputable section

namespace TauCeti

open Polynomial
open BinaryQuadraticForm (nodeForm eval_nodeForm)

namespace PointedNodeRing

variable {A : Type*} [CommRing A] (γ δ s t : A)

section Coordinates

private theorem coordEquiv_left_inv (r : PointedNodeRing γ δ s t) :
    AdjoinRoot.of (pointedNodePolynomial γ δ s t)
        ((AdjoinRoot.modByMonicHom (monic_pointedNodePolynomial γ δ s t) r).coeff 0) +
      coordX γ δ s t * AdjoinRoot.of (pointedNodePolynomial γ δ s t)
        ((AdjoinRoot.modByMonicHom (monic_pointedNodePolynomial γ δ s t) r).coeff 1) = r := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have : Subsingleton (PointedNodeRing γ δ s t) := Module.subsingleton A _
    exact Subsingleton.elim _ _
  · induction r using AdjoinRoot.induction_on with | ih P =>
    have hdeg : (pointedNodePolynomial γ δ s t).degree ≤ (2 : ℕ) := by
      rw [← natDegree_pointedNodePolynomial γ δ s t]
      exact degree_le_natDegree
    have hsum := sum_modByMonic_coeff (p := P) (monic_pointedNodePolynomial γ δ s t) hdeg
    rw [Fin.sum_univ_two] at hsum
    simp only [Fin.val_zero, Fin.val_one, ← C_mul_X_pow_eq_monomial, pow_zero, mul_one,
      pow_one] at hsum
    have hmk : AdjoinRoot.mk (pointedNodePolynomial γ δ s t)
        (P %ₘ pointedNodePolynomial γ δ s t) = AdjoinRoot.mk _ P := by
      rw [AdjoinRoot.mk_eq_mk, modByMonic_eq_sub_mul_div, sub_sub_cancel_left, dvd_neg]
      exact dvd_mul_right _ _
    simp only [AdjoinRoot.modByMonicHom_mk]
    conv_rhs => rw [← hmk, ← hsum]
    simp only [map_add, map_mul, AdjoinRoot.mk_C, mk_X]
    ring

private theorem coordEquiv_right_inv (p : A[X] × A[X]) :
    ((AdjoinRoot.modByMonicHom (monic_pointedNodePolynomial γ δ s t)
        (AdjoinRoot.of _ p.1 + coordX γ δ s t * AdjoinRoot.of _ p.2)).coeff 0,
      (AdjoinRoot.modByMonicHom (monic_pointedNodePolynomial γ δ s t)
        (AdjoinRoot.of _ p.1 + coordX γ δ s t * AdjoinRoot.of _ p.2)).coeff 1) = p := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  · have hF : (pointedNodePolynomial γ δ s t).degree = (2 : ℕ) := by
      rw [degree_eq_natDegree (monic_pointedNodePolynomial γ δ s t).ne_zero,
        natDegree_pointedNodePolynomial]
    have hlt : (C p.1 + X * C p.2).degree < (pointedNodePolynomial γ δ s t).degree := by
      rw [hF]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact degree_C_le.trans_lt (by decide)
      · calc
          (X * C p.2).degree ≤ X.degree + (C p.2).degree := degree_mul_le _ _
          _ ≤ (1 : ℕ) + (0 : ℕ) := add_le_add degree_X_le degree_C_le
          _ < (2 : ℕ) := by decide
    have hmod : (C p.1 + X * C p.2) %ₘ pointedNodePolynomial γ δ s t = C p.1 + X * C p.2 :=
      (modByMonic_eq_self_iff (monic_pointedNodePolynomial γ δ s t)).mpr hlt
    have heq : AdjoinRoot.mk _ (C p.1 + X * C p.2) =
        AdjoinRoot.of (pointedNodePolynomial γ δ s t) p.1 +
          coordX γ δ s t * AdjoinRoot.of _ p.2 := by
      simp only [map_add, map_mul, AdjoinRoot.mk_C, mk_X]
    rw [← heq, AdjoinRoot.modByMonicHom_mk, hmod]
    ext <;> simp [mul_comm X]

/-- The `A[Y]`-linear normal form `R ≃ A[Y] × A[Y]` sending `of p + u * of q` to `(p, q)`.
It holds over every commutative ring `A`, including the zero ring. -/
def coordEquiv : PointedNodeRing γ δ s t ≃ₗ[A[X]] A[X] × A[X] where
  toFun r :=
    ((AdjoinRoot.modByMonicHom (monic_pointedNodePolynomial γ δ s t) r).coeff 0,
      (AdjoinRoot.modByMonicHom (monic_pointedNodePolynomial γ δ s t) r).coeff 1)
  invFun p := AdjoinRoot.of _ p.1 + coordX γ δ s t * AdjoinRoot.of _ p.2
  map_add' _ _ := by simp
  map_smul' _ _ := by ext <;> simp
  left_inv := coordEquiv_left_inv γ δ s t
  right_inv := coordEquiv_right_inv γ δ s t

@[simp]
theorem coordEquiv_symm_apply (p : A[X] × A[X]) :
    (coordEquiv γ δ s t).symm p = AdjoinRoot.of _ p.1 + coordX γ δ s t * AdjoinRoot.of _ p.2 :=
  (rfl)

theorem coordEquiv_symm_apply_coordEquiv (r : PointedNodeRing γ δ s t) :
    AdjoinRoot.of _ (coordEquiv γ δ s t r).1 +
        coordX γ δ s t * AdjoinRoot.of _ (coordEquiv γ δ s t r).2 = r :=
  (coordEquiv γ δ s t).symm_apply_apply r

@[simp]
theorem coordEquiv_of (p : A[X]) :
    coordEquiv γ δ s t (AdjoinRoot.of _ p) = (p, 0) := by
  simpa using (coordEquiv γ δ s t).apply_symm_apply (p, 0)

@[simp]
theorem coordEquiv_algebraMap (a : A) :
    coordEquiv γ δ s t (algebraMap A _ a) = (C a, 0) := by
  rw [← of_C, coordEquiv_of]

@[simp]
theorem coordEquiv_coordX :
    coordEquiv γ δ s t (coordX γ δ s t) = (0, 1) := by
  simpa using (coordEquiv γ δ s t).apply_symm_apply (0, 1)

@[simp]
theorem coordEquiv_coordY :
    coordEquiv γ δ s t (coordY γ δ s t) = (X, 0) := by
  rw [← of_X_eq_coordY, coordEquiv_of]

theorem coordX_sq :
    coordX γ δ s t ^ 2 =
      algebraMap A _ ((nodeForm γ δ).eval s t) -
        AdjoinRoot.of _ (C δ * X ^ 2) - AdjoinRoot.of _ (C γ * X) * coordX γ δ s t := by
  have h := eval_coordX_coordY γ δ s t
  rw [eval_nodeForm] at h
  have hY : algebraMap A (PointedNodeRing γ δ s t) δ * coordY γ δ s t ^ 2 =
      AdjoinRoot.of _ (C δ * X ^ 2) := by
    simp [of_C, of_X_eq_coordY]
  have hX : algebraMap A (PointedNodeRing γ δ s t) γ * coordX γ δ s t * coordY γ δ s t =
      AdjoinRoot.of _ (C γ * X) * coordX γ δ s t := by
    simp only [map_mul, of_C, of_X_eq_coordY]
    ring
  linear_combination h - hY - hX

theorem coordEquiv_coordX_mul (r : PointedNodeRing γ δ s t) :
    coordEquiv γ δ s t (coordX γ δ s t * r) =
      ((C ((nodeForm γ δ).eval s t) - C δ * X ^ 2) * (coordEquiv γ δ s t r).2,
        (coordEquiv γ δ s t r).1 - C γ * X * (coordEquiv γ δ s t r).2) := by
  set p := (coordEquiv γ δ s t r).1
  set q := (coordEquiv γ δ s t r).2
  have hr : r = AdjoinRoot.of _ p + coordX γ δ s t * AdjoinRoot.of _ q :=
    (coordEquiv_symm_apply_coordEquiv γ δ s t r).symm
  have hmul : coordX γ δ s t * r =
      (coordEquiv γ δ s t).symm
        ((C ((nodeForm γ δ).eval s t) - C δ * X ^ 2) * q, p - C γ * X * q) := by
    conv_lhs => rw [hr]
    rw [coordEquiv_symm_apply, mul_add, ← mul_assoc, ← sq, coordX_sq]
    simp only [map_sub, map_mul, of_C]
    ring
  rw [hmul, (coordEquiv γ δ s t).apply_symm_apply]

theorem coordEquiv_sectionCoordX_mul_snd (r : PointedNodeRing γ δ s t) :
    (coordEquiv γ δ s t ((coordX γ δ s t - algebraMap A _ s) * r)).2 =
      (coordEquiv γ δ s t r).1 - (C s + C γ * X) * (coordEquiv γ δ s t r).2 := by
  have hsub : (coordX γ δ s t - algebraMap A _ s) * r =
      coordX γ δ s t * r - C s • r := by
    rw [sub_mul, Algebra.smul_def, AdjoinRoot.algebraMap_eq, of_C]
  rw [hsub, map_sub, map_smul, Prod.snd_sub, Prod.smul_snd, smul_eq_mul,
    coordEquiv_coordX_mul]
  ring

theorem coordEquiv_dualNumerator_mul_snd (r : PointedNodeRing γ δ s t) :
    (coordEquiv γ δ s t
        ((coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) * r)).2 =
      (coordEquiv γ δ s t r).1 + (C (s + γ * t) - C γ * X) * (coordEquiv γ δ s t r).2 := by
  have hadd : (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) * r =
      coordX γ δ s t * r + C (s + γ * t) • r := by
    simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_add, map_mul, of_C]
    ring
  rw [hadd, map_add, map_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    coordEquiv_coordX_mul]
  ring

@[simp]
theorem coordEquiv_sectionCoordX :
    coordEquiv γ δ s t (coordX γ δ s t - algebraMap A _ s) = (-C s, 1) := by
  simp

@[simp]
theorem coordEquiv_dualNumerator :
    coordEquiv γ δ s t (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) =
      (C (s + γ * t), 1) := by
  have hmul : algebraMap A (PointedNodeRing γ δ s t) γ * algebraMap A _ t =
      algebraMap A _ (γ * t) := (map_mul (algebraMap A _) γ t).symm
  rw [map_add, map_add, hmul, coordEquiv_coordX, coordEquiv_algebraMap, coordEquiv_algebraMap]
  simp

theorem smul_X_sub_C (r : PointedNodeRing γ δ s t) :
    (X - C t : A[X]) • r = (coordY γ δ s t - algebraMap A _ t) * r := by
  rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_sub, of_X_eq_coordY, of_C]

/-- Multiplication by `v - ι t` on the pointed node ring is injective over every commutative
ring `A`. -/
theorem isSMulRegular_coordY_sub :
    IsSMulRegular (PointedNodeRing γ δ s t) (coordY γ δ s t - algebraMap A _ t) := by
  intro x y h
  have h' : (X - C t : A[X]) • x = (X - C t : A[X]) • y := by
    simpa only [smul_eq_mul, smul_X_sub_C] using h
  exact (Module.IsTorsionFree.isSMulRegular (monic_X_sub_C t).isRegular) h'

end Coordinates

section DualGen

/-- Expanded determinant identity `c * b + d * a = 0` on the pointed node ring. -/
theorem sectionCoordX_mul_dualNumerator_add :
    (coordX γ δ s t - algebraMap A _ s) *
        (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) +
      (coordY γ δ s t - algebraMap A _ t) *
        (algebraMap A _ δ * coordY γ δ s t + algebraMap A _ δ * algebraMap A _ t +
          algebraMap A _ γ * coordX γ δ s t) = 0 := by
  have hdet := det_sectionMatrix γ δ s t
  rw [sectionMatrix_def, BinaryQuadraticForm.sectionMatrix_def, Matrix.det_fin_two_of] at hdet
  simp only [BinaryQuadraticForm.nodeForm_a, BinaryQuadraticForm.nodeForm_b,
    BinaryQuadraticForm.nodeForm_c] at hdet
  linear_combination hdet

/-- Every element of `sectionIdeal` satisfies `d * z = b * j` for some `z : R`. -/
theorem exists_coordY_sub_mul_eq_dualNumerator_mul (j : sectionIdeal γ δ s t) :
    ∃ z : PointedNodeRing γ δ s t,
      (coordY γ δ s t - algebraMap A _ t) * z =
        (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) * j := by
  have hj : (j : PointedNodeRing γ δ s t) ∈
      Ideal.span {coordX γ δ s t - algebraMap A _ s, coordY γ δ s t - algebraMap A _ t} := by
    simpa [sectionIdeal_def] using j.property
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp hj
  refine ⟨-(algebraMap A _ δ * coordY γ δ s t + algebraMap A _ δ * algebraMap A _ t +
      algebraMap A _ γ * coordX γ δ s t) * x +
      (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) * y, ?_⟩
  linear_combination -x * sectionCoordX_mul_dualNumerator_add γ δ s t +
    (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) * hxy

/-- The canonical generator `ε : Module.Dual R J` of the dual of the section ideal, characterized
without denominators by `(v - ι t) * ε j = (u + ι s + ι γ * ι t) * j`. -/
def dualGen : Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t) where
  toFun j := (exists_coordY_sub_mul_eq_dualNumerator_mul γ δ s t j).choose
  map_add' j k := by
    apply isSMulRegular_coordY_sub γ δ s t
    have hj := (exists_coordY_sub_mul_eq_dualNumerator_mul γ δ s t j).choose_spec
    have hk := (exists_coordY_sub_mul_eq_dualNumerator_mul γ δ s t k).choose_spec
    have hjk := (exists_coordY_sub_mul_eq_dualNumerator_mul γ δ s t (j + k)).choose_spec
    simp only [smul_eq_mul, Submodule.coe_add] at hjk ⊢
    linear_combination hjk - hj - hk
  map_smul' r j := by
    apply isSMulRegular_coordY_sub γ δ s t
    have hj := (exists_coordY_sub_mul_eq_dualNumerator_mul γ δ s t j).choose_spec
    have hrj := (exists_coordY_sub_mul_eq_dualNumerator_mul γ δ s t (r • j)).choose_spec
    simp only [smul_eq_mul, RingHom.id_apply, SetLike.val_smul] at hrj ⊢
    linear_combination hrj - r * hj

/-- The denominator-free defining relation `d * ε j = b * j` for `dualGen`. -/
theorem coordY_sub_mul_dualGen (j : sectionIdeal γ δ s t) :
    (coordY γ δ s t - algebraMap A _ t) * dualGen γ δ s t j =
      (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) * j :=
  (exists_coordY_sub_mul_eq_dualNumerator_mul γ δ s t j).choose_spec

/-- Any `R`-linear functional on `sectionIdeal` satisfying `d * h j = b * j` equals `dualGen`. -/
theorem eq_dualGen_of_mul
    {h : Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t)}
    (hh : ∀ j : sectionIdeal γ δ s t,
      (coordY γ δ s t - algebraMap A _ t) * h j =
        (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) * j) :
    h = dualGen γ δ s t := by
  ext j
  exact isSMulRegular_coordY_sub γ δ s t ((hh j).trans (coordY_sub_mul_dualGen γ δ s t j).symm)

@[simp]
theorem dualGen_coordX_sub :
    dualGen γ δ s t ⟨coordX γ δ s t - algebraMap A _ s, coordX_sub_mem_sectionIdeal γ δ s t⟩ =
      -(algebraMap A _ δ * coordY γ δ s t + algebraMap A _ δ * algebraMap A _ t +
        algebraMap A _ γ * coordX γ δ s t) := by
  apply isSMulRegular_coordY_sub γ δ s t
  simp only [smul_eq_mul, coordY_sub_mul_dualGen]
  linear_combination sectionCoordX_mul_dualNumerator_add γ δ s t

@[simp]
theorem dualGen_coordY_sub :
    dualGen γ δ s t ⟨coordY γ δ s t - algebraMap A _ t, coordY_sub_mem_sectionIdeal γ δ s t⟩ =
      coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t := by
  apply isSMulRegular_coordY_sub γ δ s t
  simp only [smul_eq_mul, coordY_sub_mul_dualGen]
  ring

/-- In `Module.Dual R J`, `(v - ι t) • ε = (u + ι s + ι γ * ι t) • J.subtype`. -/
theorem coordY_sub_smul_dualGen :
    (coordY γ δ s t - algebraMap A _ t) • dualGen γ δ s t =
      (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) •
        (sectionIdeal γ δ s t).subtype := by
  ext j
  simpa using coordY_sub_mul_dualGen γ δ s t j

/-- Any `R`-linear functional `h : Module.Dual R J` satisfies `j * h k = k * h j`. -/
theorem dual_apply_mul_comm (h : Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t))
    (j k : sectionIdeal γ δ s t) :
    (j : PointedNodeRing γ δ s t) * h k = (k : PointedNodeRing γ δ s t) * h j := by
  have hjk : (j : PointedNodeRing γ δ s t) • k = (k : PointedNodeRing γ δ s t) • j := by
    ext
    simp [mul_comm]
  have h' := congrArg h hjk
  simpa [smul_eq_mul] using h'

/-- Multiplication into the section dual: `r ↦ (j ↦ r * j)`. -/
def mulToDual :
    PointedNodeRing γ δ s t →ₗ[PointedNodeRing γ δ s t]
      Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t) :=
  (LinearMap.lsmul (PointedNodeRing γ δ s t)
    (Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t))).flip
    (sectionIdeal γ δ s t).subtype

@[simp]
theorem mulToDual_apply (r : PointedNodeRing γ δ s t) (j : sectionIdeal γ δ s t) :
    mulToDual γ δ s t r j = r * j :=
  (rfl)

theorem mulToDual_injective : Function.Injective (mulToDual γ δ s t) := by
  intro r₁ r₂ h
  apply isSMulRegular_coordY_sub γ δ s t
  have h' := LinearMap.congr_fun h ⟨_, coordY_sub_mem_sectionIdeal γ δ s t⟩
  simpa [smul_eq_mul, mul_comm] using h'

end DualGen

section Syzygies

/-- Ideal syzygy: `c * x = d * y` implies `(x, y) = Ψ (r, -ι α)` for some `r : R` and `α : A`. -/
theorem exists_eq_of_coordX_sub_mul_eq_coordY_sub_mul {x y : PointedNodeRing γ δ s t}
    (h : (coordX γ δ s t - algebraMap A _ s) * x = (coordY γ δ s t - algebraMap A _ t) * y) :
    ∃ (r : PointedNodeRing γ δ s t) (α : A),
      x = (coordY γ δ s t - algebraMap A _ t) * r +
          algebraMap A _ α *
            (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) ∧
        y = (coordX γ δ s t - algebraMap A _ s) * r -
          algebraMap A _ α *
            (algebraMap A _ δ * coordY γ δ s t + algebraMap A _ δ * algebraMap A _ t +
              algebraMap A _ γ * coordX γ δ s t) := by
  set p := (coordEquiv γ δ s t x).1
  set q := (coordEquiv γ δ s t x).2
  set α := q.eval t
  have h2 := congrArg (fun z ↦ ((coordEquiv γ δ s t z).2).eval t) h
  rw [coordEquiv_sectionCoordX_mul_snd, ← smul_X_sub_C, map_smul, Prod.smul_snd] at h2
  simp only [smul_eq_mul, eval_sub, eval_mul, eval_add, eval_C, eval_X, sub_self, zero_mul] at h2
  have hp_dvd : X - C t ∣ p - C (α * (s + γ * t)) :=
    (by linear_combination h2 : p.eval t = α * (s + γ * t)) ▸ X_sub_C_dvd_sub_C_eval
  obtain ⟨p₀, hp₀⟩ := hp_dvd
  obtain ⟨q₀, hq₀⟩ := (X_sub_C_dvd_sub_C_eval : X - C t ∣ q - C α)
  have hx : x = (coordY γ δ s t - algebraMap A _ t) * (coordEquiv γ δ s t).symm (p₀, q₀) +
      algebraMap A _ α *
        (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) := by
    have hsmul : algebraMap A (PointedNodeRing γ δ s t) α *
          (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) =
        C α • (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) := by
      rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, of_C]
    apply (coordEquiv γ δ s t).injective
    rw [map_add, ← smul_X_sub_C, map_smul, (coordEquiv γ δ s t).apply_symm_apply,
      hsmul, map_smul, coordEquiv_dualNumerator]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ← C_mul]
      linear_combination hp₀
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
      linear_combination hq₀
  refine ⟨(coordEquiv γ δ s t).symm (p₀, q₀), α, hx, ?_⟩
  apply isSMulRegular_coordY_sub γ δ s t
  simp only [smul_eq_mul]
  linear_combination -h + (coordX γ δ s t - algebraMap A _ s) * hx +
    algebraMap A _ α * sectionCoordX_mul_dualNumerator_add γ δ s t

/-- Dual syzygy: `d * x = b * y` implies `(x, y) = Φ (-ι α, r)` for some `r : R` and `α : A`. -/
theorem exists_eq_of_coordY_sub_mul_eq_dualNumerator_mul {x y : PointedNodeRing γ δ s t}
    (h : (coordY γ δ s t - algebraMap A _ t) * x =
      (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) * y) :
    ∃ (r : PointedNodeRing γ δ s t) (α : A),
      x = (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) * r -
          algebraMap A _ α *
            (algebraMap A _ δ * coordY γ δ s t + algebraMap A _ δ * algebraMap A _ t +
              algebraMap A _ γ * coordX γ δ s t) ∧
        y = (coordY γ δ s t - algebraMap A _ t) * r +
          algebraMap A _ α * (coordX γ δ s t - algebraMap A _ s) := by
  set p := (coordEquiv γ δ s t y).1
  set q := (coordEquiv γ δ s t y).2
  set α := q.eval t
  have h2 := congrArg (fun z ↦ ((coordEquiv γ δ s t z).2).eval t) h
  rw [← smul_X_sub_C, map_smul, Prod.smul_snd, coordEquiv_dualNumerator_mul_snd] at h2
  simp only [smul_eq_mul, eval_add, eval_sub, eval_mul, eval_C, eval_X, sub_self, zero_mul] at h2
  have hp_dvd : X - C t ∣ p - C (-(α * s)) :=
    (by linear_combination h2.symm : p.eval t = -(α * s)) ▸ X_sub_C_dvd_sub_C_eval
  obtain ⟨p₀, hp₀⟩ := hp_dvd
  obtain ⟨q₀, hq₀⟩ := (X_sub_C_dvd_sub_C_eval : X - C t ∣ q - C α)
  have hy : y = (coordY γ δ s t - algebraMap A _ t) * (coordEquiv γ δ s t).symm (p₀, q₀) +
      algebraMap A _ α * (coordX γ δ s t - algebraMap A _ s) := by
    have hsmul : algebraMap A (PointedNodeRing γ δ s t) α * (coordX γ δ s t - algebraMap A _ s) =
        C α • (coordX γ δ s t - algebraMap A _ s) := by
      rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, of_C]
    apply (coordEquiv γ δ s t).injective
    rw [map_add, ← smul_X_sub_C, map_smul, (coordEquiv γ δ s t).apply_symm_apply,
      hsmul, map_smul, coordEquiv_sectionCoordX]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_neg, ← C_mul, ← C_neg]
      linear_combination hp₀
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
      linear_combination hq₀
  refine ⟨(coordEquiv γ δ s t).symm (p₀, q₀), α, ?_, hy⟩
  apply isSMulRegular_coordY_sub γ δ s t
  simp only [smul_eq_mul]
  linear_combination h +
    (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) * hy +
    algebraMap A _ α * sectionCoordX_mul_dualNumerator_add γ δ s t

end Syzygies

section Presentations

/-- The ordered `R`-linear presentation `R² → J` sending `z` to `z 0 • ⟨c, _⟩ - z 1 • ⟨d, _⟩`. -/
def idealPresentation :
    (Fin 2 → PointedNodeRing γ δ s t) →ₗ[PointedNodeRing γ δ s t] sectionIdeal γ δ s t where
  toFun z :=
    z 0 • ⟨coordX γ δ s t - algebraMap A _ s, coordX_sub_mem_sectionIdeal γ δ s t⟩ -
      z 1 • ⟨coordY γ δ s t - algebraMap A _ t, coordY_sub_mem_sectionIdeal γ δ s t⟩
  map_add' z w := by
    ext
    simp only [Pi.add_apply, Submodule.coe_add, SetLike.val_smul, smul_eq_mul, Submodule.coe_sub]
    ring
  map_smul' r z := by
    ext
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul, Submodule.coe_sub]
    ring

@[simp]
theorem coe_idealPresentation_apply (z : Fin 2 → PointedNodeRing γ δ s t) :
    (idealPresentation γ δ s t z : PointedNodeRing γ δ s t) =
      (coordX γ δ s t - algebraMap A _ s) * z 0 - (coordY γ δ s t - algebraMap A _ t) * z 1 := by
  simp only [idealPresentation, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sub,
    SetLike.val_smul, smul_eq_mul]
  ring

theorem idealPresentation_surjective : Function.Surjective (idealPresentation γ δ s t) := by
  intro j
  have hj : (j : PointedNodeRing γ δ s t) ∈
      Ideal.span {coordX γ δ s t - algebraMap A _ s, coordY γ δ s t - algebraMap A _ t} := by
    simpa [sectionIdeal_def] using j.property
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp hj
  refine ⟨![x, -y], Subtype.ext ?_⟩
  simp only [coe_idealPresentation_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination hxy

theorem ker_idealPresentation :
    LinearMap.ker (idealPresentation γ δ s t) =
      LinearMap.range (sectionMatrix γ δ s t).adjugate.mulVecLin := by
  ext z
  simp only [LinearMap.mem_ker, Subtype.ext_iff, coe_idealPresentation_apply,
    ZeroMemClass.coe_zero, sub_eq_zero, LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · intro h
    obtain ⟨r, α, hx, hy⟩ := exists_eq_of_coordX_sub_mul_eq_coordY_sub_mul γ δ s t h
    refine ⟨![r, -algebraMap A _ α], funext fun i ↦ ?_⟩
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, sectionMatrix_def,
        BinaryQuadraticForm.adjugate_sectionMatrix, hx, hy] <;> ring
  · rintro ⟨w, rfl⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sectionMatrix_def,
      BinaryQuadraticForm.adjugate_sectionMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, BinaryQuadraticForm.nodeForm_a, BinaryQuadraticForm.nodeForm_b,
      BinaryQuadraticForm.nodeForm_c]
    linear_combination -w 1 * sectionCoordX_mul_dualNumerator_add γ δ s t

theorem exact_adjugate_idealPresentation :
    Function.Exact (sectionMatrix γ δ s t).adjugate.mulVecLin (idealPresentation γ δ s t) :=
  LinearMap.exact_iff.mpr (ker_idealPresentation γ δ s t)

/-- Cokernel presentation `coker Ψ ≃ₗ[R] J` of the section ideal, sending `[z]` to
`c * z 0 - d * z 1`. -/
def idealCokernelEquiv :
    ((Fin 2 → PointedNodeRing γ δ s t) ⧸
        LinearMap.range (sectionMatrix γ δ s t).adjugate.mulVecLin) ≃ₗ[PointedNodeRing γ δ s t]
      sectionIdeal γ δ s t :=
  (Submodule.quotEquivOfEq _ _ (ker_idealPresentation γ δ s t).symm).trans
    (LinearMap.quotKerEquivOfSurjective (idealPresentation γ δ s t)
      (idealPresentation_surjective γ δ s t))

@[simp]
theorem idealCokernelEquiv_mk (z : Fin 2 → PointedNodeRing γ δ s t) :
    idealCokernelEquiv γ δ s t (Submodule.Quotient.mk z) = idealPresentation γ δ s t z :=
  (rfl)

theorem coe_idealCokernelEquiv_mk (z : Fin 2 → PointedNodeRing γ δ s t) :
    (idealCokernelEquiv γ δ s t (Submodule.Quotient.mk z) : PointedNodeRing γ δ s t) =
      (coordX γ δ s t - algebraMap A _ s) * z 0 - (coordY γ δ s t - algebraMap A _ t) * z 1 := by
  simp

/-- The ordered `R`-linear presentation `R² → Hom_R(J, R)` sending `z` to
`z 0 • J.subtype - z 1 • dualGen`. -/
def dualPresentation :
    (Fin 2 → PointedNodeRing γ δ s t) →ₗ[PointedNodeRing γ δ s t]
      Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t) where
  toFun z := z 0 • (sectionIdeal γ δ s t).subtype - z 1 • dualGen γ δ s t
  map_add' z w := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' r z := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sub, RingHom.id_apply]

@[simp]
theorem dualPresentation_apply (z : Fin 2 → PointedNodeRing γ δ s t)
    (j : sectionIdeal γ δ s t) :
    dualPresentation γ δ s t z j = z 0 * j - z 1 * dualGen γ δ s t j := by
  simp [dualPresentation, smul_eq_mul]

theorem dualPresentation_def (z : Fin 2 → PointedNodeRing γ δ s t) :
    dualPresentation γ δ s t z =
      z 0 • (sectionIdeal γ δ s t).subtype - z 1 • dualGen γ δ s t :=
  (rfl)

theorem dualPresentation_eq_zero_iff (z : Fin 2 → PointedNodeRing γ δ s t) :
    dualPresentation γ δ s t z = 0 ↔
      (coordY γ δ s t - algebraMap A _ t) * z 0 =
        (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) * z 1 := by
  constructor
  · intro h
    have h' := LinearMap.congr_fun h ⟨_, coordY_sub_mem_sectionIdeal γ δ s t⟩
    simp only [dualPresentation_apply, dualGen_coordY_sub, LinearMap.zero_apply] at h'
    linear_combination h'
  · intro h
    ext j
    apply isSMulRegular_coordY_sub γ δ s t
    simp only [smul_eq_mul, dualPresentation_apply, LinearMap.zero_apply, mul_zero]
    have hε := coordY_sub_mul_dualGen γ δ s t j
    linear_combination (j : PointedNodeRing γ δ s t) * h - z 1 * hε

theorem dualPresentation_surjective : Function.Surjective (dualPresentation γ δ s t) := by
  intro h
  have hcomm : (coordX γ δ s t - algebraMap A _ s) *
        h ⟨coordY γ δ s t - algebraMap A _ t, coordY_sub_mem_sectionIdeal γ δ s t⟩ =
      (coordY γ δ s t - algebraMap A _ t) *
        h ⟨coordX γ δ s t - algebraMap A _ s, coordX_sub_mem_sectionIdeal γ δ s t⟩ :=
    dual_apply_mul_comm γ δ s t h ⟨_, coordX_sub_mem_sectionIdeal γ δ s t⟩
      ⟨_, coordY_sub_mem_sectionIdeal γ δ s t⟩
  obtain ⟨r, α, hd, _hc⟩ := exists_eq_of_coordX_sub_mul_eq_coordY_sub_mul γ δ s t hcomm
  refine ⟨![r, -algebraMap A _ α], ?_⟩
  ext j
  apply isSMulRegular_coordY_sub γ δ s t
  simp only [smul_eq_mul, dualPresentation_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_mul, sub_neg_eq_add]
  have hj := dual_apply_mul_comm γ δ s t h ⟨_, coordY_sub_mem_sectionIdeal γ δ s t⟩ j
  have hε := coordY_sub_mul_dualGen γ δ s t j
  linear_combination -hj - (j : PointedNodeRing γ δ s t) * hd + algebraMap A _ α * hε

theorem ker_dualPresentation :
    LinearMap.ker (dualPresentation γ δ s t) =
      LinearMap.range (sectionMatrix γ δ s t).mulVecLin := by
  ext z
  simp only [LinearMap.mem_ker, dualPresentation_eq_zero_iff, LinearMap.mem_range,
    Matrix.mulVecLin_apply]
  constructor
  · intro h
    obtain ⟨r, α, hz₀, hz₁⟩ := exists_eq_of_coordY_sub_mul_eq_dualNumerator_mul γ δ s t h
    refine ⟨![-algebraMap A _ α, r], funext fun i ↦ ?_⟩
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, sectionMatrix_def, BinaryQuadraticForm.sectionMatrix_def,
        hz₀, hz₁] <;> ring
  · rintro ⟨w, rfl⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sectionMatrix_def,
      BinaryQuadraticForm.sectionMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, BinaryQuadraticForm.nodeForm_a, BinaryQuadraticForm.nodeForm_b,
      BinaryQuadraticForm.nodeForm_c]
    linear_combination w 0 * sectionCoordX_mul_dualNumerator_add γ δ s t

theorem exact_sectionMatrix_dualPresentation :
    Function.Exact (sectionMatrix γ δ s t).mulVecLin (dualPresentation γ δ s t) :=
  LinearMap.exact_iff.mpr (ker_dualPresentation γ δ s t)

/-- Cokernel presentation `coker Φ ≃ₗ[R] Module.Dual R J` of the dual of the section ideal,
sending `[z]` to `z 0 • J.subtype - z 1 • dualGen`. -/
def dualCokernelEquiv :
    ((Fin 2 → PointedNodeRing γ δ s t) ⧸
        LinearMap.range (sectionMatrix γ δ s t).mulVecLin) ≃ₗ[PointedNodeRing γ δ s t]
      Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t) :=
  (Submodule.quotEquivOfEq _ _ (ker_dualPresentation γ δ s t).symm).trans
    (LinearMap.quotKerEquivOfSurjective (dualPresentation γ δ s t)
      (dualPresentation_surjective γ δ s t))

@[simp]
theorem dualCokernelEquiv_mk (z : Fin 2 → PointedNodeRing γ δ s t) :
    dualCokernelEquiv γ δ s t (Submodule.Quotient.mk z) = dualPresentation γ δ s t z :=
  (rfl)

theorem coordY_sub_mul_dualCokernelEquiv_mk (z : Fin 2 → PointedNodeRing γ δ s t)
    (j : sectionIdeal γ δ s t) :
    (coordY γ δ s t - algebraMap A _ t) *
        dualCokernelEquiv γ δ s t (Submodule.Quotient.mk z) j =
      ((coordY γ δ s t - algebraMap A _ t) * z 0 -
        (coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t) * z 1) * j := by
  simp only [dualCokernelEquiv_mk, dualPresentation_apply]
  have hε := coordY_sub_mul_dualGen γ δ s t j
  linear_combination -z 1 * hε

end Presentations

end PointedNodeRing

end TauCeti
