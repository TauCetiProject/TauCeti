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
import TauCeti.RingTheory.Ideal.Dual

/-!
# Presentations of the section ideal and its dual on the pointed node

Let `A` be any commutative ring, `γ δ s t : A`, and `R = TauCeti.PointedNodeRing γ δ s t` the
pointed node ring `A[Y][X] ⧸ (q(X, Y) - q(s, t))` with coordinates `u = [X]`, `v = [Y]` and
section ideal `J = (c, d)` where `c = u - ι s` and `d = v - ι t`. Here we construct Knudsen's
explicit two-generator presentations of `J` and of its `R`-linear dual `Hom_R(J, R)` over any
commutative ring `A`, with no Noetherian, domain, nontriviality, or unit-discriminant hypotheses.

Every element of `R` is uniquely `of p + u * of q` with `p, q : A[Y]` (`coordEquiv`), and
multiplication by `d = v - ι t` is injective on `R` (`isSMulRegular_coordY_sub`) because `R` is
free over `A[Y]`. Writing `b = dualGenNumerator = u + ι s + ι γ * ι t` and
`a = dualGenCofactor = ι δ * v + ι δ * ι t + ι γ * u`, the determinant identity `c * b + d * a = 0`
yields a unique functional `dualGen : Module.Dual R J` satisfying `d * dualGen j = b * j` for all
`j : J` (sending `c ↦ -a` and `d ↦ b`). Evaluating the `A[Y]`-coordinate of `c * x = d * y` and
`d * x = b * y` at `Y = t` and dividing by `Y - t` gives both syzygies explicitly, yielding
`R`-linear equivalences `coker Ψ ≃ₗ[R] J` (`idealCokernelEquiv`) and
`coker Φ ≃ₗ[R] Module.Dual R J` (`dualCokernelEquiv`), where `Φ = sectionMatrix` and
`Ψ = Φ.adjugate`.

## Main declarations

* `TauCeti.PointedNodeRing.coordEquiv`: ordered `A[Y]`-linear normal form `R ≃ₗ[A[X]] A[X] × A[X]`.
* `TauCeti.PointedNodeRing.dualGenNumerator`, `TauCeti.PointedNodeRing.dualGenCofactor`: the
  cofactors `u + ι s + ι γ * ι t` and `ι δ * v + ι δ * ι t + ι γ * u` in `c * b + d * a = 0`.
* `TauCeti.PointedNodeRing.isSMulRegular_coordY_sub`: `v - ι t` is a nonzerodivisor on `R`.
* `TauCeti.PointedNodeRing.dualGen`: the canonical second generator `ε : Module.Dual R J` of the
  dual of the section ideal, which together with `J.subtype` generates `Module.Dual R J`
  (`dualGeneratorsMap_surjective`), characterized by `d * ε j = b * j`.
* `TauCeti.PointedNodeRing.mulToDual`: the injective multiplication map `R →ₗ[R] Module.Dual R J`.
* `TauCeti.PointedNodeRing.idealGeneratorsMap`, `TauCeti.PointedNodeRing.ker_idealGeneratorsMap`,
  `TauCeti.PointedNodeRing.idealCokernelEquiv`: presentation `coker Ψ ≃ₗ[R] J`.
* `TauCeti.PointedNodeRing.dualGeneratorsMap`, `TauCeti.PointedNodeRing.ker_dualGeneratorsMap`,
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

private def coordEquivOfNontrivial [Nontrivial A] :
    PointedNodeRing γ δ s t ≃ₗ[A[X]] A[X] × A[X] :=
  (AdjoinRoot.powerBasisAux' (monic_pointedNodePolynomial γ δ s t)).equivFun ≪≫ₗ
    LinearEquiv.funCongrLeft A[X] A[X]
      (finCongr (natDegree_pointedNodePolynomial γ δ s t)).symm ≪≫ₗ
    LinearEquiv.finTwoArrow A[X] A[X]

/-- The `A[Y]`-linear normal form `R ≃ A[Y] × A[Y]` sending `of p + u * of q` to `(p, q)`.
It holds over every commutative ring `A`, including the zero ring. -/
def coordEquiv : PointedNodeRing γ δ s t ≃ₗ[A[X]] A[X] × A[X] :=
  letI := Classical.propDecidable (Nontrivial A)
  if h : Nontrivial A then coordEquivOfNontrivial γ δ s t
  else
    letI : Subsingleton A := not_nontrivial_iff_subsingleton.mp h
    haveI : Subsingleton (PointedNodeRing γ δ s t) := Module.subsingleton A _
    { toFun := 0
      invFun := 0
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }

@[simp]
theorem coordEquiv_symm_apply (p : A[X] × A[X]) :
    (coordEquiv γ δ s t).symm p = AdjoinRoot.of _ p.1 + coordX γ δ s t * AdjoinRoot.of _ p.2 := by
  rcases subsingleton_or_nontrivial A with _ | hA
  · have : Subsingleton (PointedNodeRing γ δ s t) := Module.subsingleton A _
    exact Subsingleton.elim _ _
  · dsimp only [coordEquiv]
    split_ifs
    simp only [coordEquivOfNontrivial, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.finTwoArrow_symm_apply, LinearEquiv.funCongrLeft_symm,
      LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.symm_symm,
      Module.Basis.equivFun_symm_apply]
    rw [← (finCongr (natDegree_pointedNodePolynomial γ δ s t)).symm.sum_comp, Fin.sum_univ_two]
    have hpow := (AdjoinRoot.powerBasis' (monic_pointedNodePolynomial γ δ s t)).basis_eq_pow
    simp only [AdjoinRoot.powerBasis'_gen, root_eq_coordX] at hpow
    change ∀ i : Fin (pointedNodePolynomial γ δ s t).natDegree,
      AdjoinRoot.powerBasisAux' (monic_pointedNodePolynomial γ δ s t) i =
        coordX γ δ s t ^ (i : ℕ) at hpow
    simp [hpow, Algebra.smul_def, AdjoinRoot.algebraMap_eq, mul_comm (coordX γ δ s t)]

theorem coordEquiv_symm_apply_coordEquiv (r : PointedNodeRing γ δ s t) :
    AdjoinRoot.of _ (coordEquiv γ δ s t r).1 +
        coordX γ δ s t * AdjoinRoot.of _ (coordEquiv γ δ s t r).2 = r := by
  rw [← coordEquiv_symm_apply, (coordEquiv γ δ s t).symm_apply_apply]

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

/-- The numerator `b = u + ι s + ι γ * ι t` of the second dual generator `dualGen`,
satisfying `(v - ι t) * dualGen j = dualGenNumerator * j`. -/
def dualGenNumerator : PointedNodeRing γ δ s t :=
  coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t

theorem dualGenNumerator_def :
    dualGenNumerator γ δ s t =
      coordX γ δ s t + algebraMap A _ s + algebraMap A _ γ * algebraMap A _ t :=
  (rfl)

/-- The cofactor `a = ι δ * v + ι δ * ι t + ι γ * u` appearing in the expanded determinant
identity `(u - ι s) * dualGenNumerator + (v - ι t) * dualGenCofactor = 0` and as
`-dualGen (u - ι s)`. -/
def dualGenCofactor : PointedNodeRing γ δ s t :=
  algebraMap A _ δ * coordY γ δ s t + algebraMap A _ δ * algebraMap A _ t +
    algebraMap A _ γ * coordX γ δ s t

theorem dualGenCofactor_def :
    dualGenCofactor γ δ s t =
      algebraMap A _ δ * coordY γ δ s t + algebraMap A _ δ * algebraMap A _ t +
        algebraMap A _ γ * coordX γ δ s t :=
  (rfl)

theorem smul_X_sub_C (r : PointedNodeRing γ δ s t) :
    (X - C t : A[X]) • r = (coordY γ δ s t - algebraMap A _ t) * r := by
  rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_sub, of_X_eq_coordY, of_C]

@[simp]
theorem C_smul_eq_algebraMap_mul (a : A) (r : PointedNodeRing γ δ s t) :
    (C a : A[X]) • r = algebraMap A _ a * r := by
  rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, of_C]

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

theorem coordEquiv_coordX_sub_mul_snd (r : PointedNodeRing γ δ s t) :
    (coordEquiv γ δ s t ((coordX γ δ s t - algebraMap A _ s) * r)).2 =
      (coordEquiv γ δ s t r).1 - (C s + C γ * X) * (coordEquiv γ δ s t r).2 := by
  have hsub : (coordX γ δ s t - algebraMap A _ s) * r =
      coordX γ δ s t * r - (C s : A[X]) • r := by
    rw [sub_mul, C_smul_eq_algebraMap_mul]
  rw [hsub, map_sub, map_smul, Prod.snd_sub, Prod.smul_snd, smul_eq_mul,
    coordEquiv_coordX_mul]
  ring

theorem coordEquiv_dualGenNumerator_mul_snd (r : PointedNodeRing γ δ s t) :
    (coordEquiv γ δ s t (dualGenNumerator γ δ s t * r)).2 =
      (coordEquiv γ δ s t r).1 + (C (s + γ * t) - C γ * X) * (coordEquiv γ δ s t r).2 := by
  have hadd : dualGenNumerator γ δ s t * r =
      coordX γ δ s t * r + (C (s + γ * t) : A[X]) • r := by
    rw [dualGenNumerator_def, C_smul_eq_algebraMap_mul, map_add, map_mul]
    ring
  rw [hadd, map_add, map_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    coordEquiv_coordX_mul]
  ring

@[simp]
theorem coordEquiv_coordX_sub :
    coordEquiv γ δ s t (coordX γ δ s t - algebraMap A _ s) = (-C s, 1) := by
  simp

@[simp]
theorem coordEquiv_dualGenNumerator :
    coordEquiv γ δ s t (dualGenNumerator γ δ s t) = (C (s + γ * t), 1) := by
  have hmul : algebraMap A (PointedNodeRing γ δ s t) γ * algebraMap A _ t =
      algebraMap A _ (γ * t) := (map_mul (algebraMap A _) γ t).symm
  rw [dualGenNumerator_def, map_add, map_add, hmul, coordEquiv_coordX, coordEquiv_algebraMap,
    coordEquiv_algebraMap]
  simp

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
theorem coordX_sub_mul_dualGenNumerator_add_eq_zero :
    (coordX γ δ s t - algebraMap A _ s) * dualGenNumerator γ δ s t +
      (coordY γ δ s t - algebraMap A _ t) * dualGenCofactor γ δ s t = 0 := by
  have hdet := det_sectionMatrix γ δ s t
  rw [sectionMatrix_def, BinaryQuadraticForm.sectionMatrix_def, Matrix.det_fin_two_of] at hdet
  simp only [BinaryQuadraticForm.nodeForm_a, BinaryQuadraticForm.nodeForm_b,
    BinaryQuadraticForm.nodeForm_c, dualGenNumerator_def, dualGenCofactor_def] at hdet ⊢
  linear_combination hdet

/-- Every element of `sectionIdeal` satisfies `d * z = b * j` for some `z : R`. -/
theorem exists_coordY_sub_mul_eq_dualGenNumerator_mul (j : sectionIdeal γ δ s t) :
    ∃ z : PointedNodeRing γ δ s t,
      (coordY γ δ s t - algebraMap A _ t) * z = dualGenNumerator γ δ s t * j := by
  obtain ⟨x, y, hxy⟩ := (mem_sectionIdeal_iff_exists γ δ s t).mp j.property
  refine ⟨-dualGenCofactor γ δ s t * x + dualGenNumerator γ δ s t * y, ?_⟩
  linear_combination -x * coordX_sub_mul_dualGenNumerator_add_eq_zero γ δ s t +
    dualGenNumerator γ δ s t * hxy

/-- The canonical second generator `ε : Module.Dual R J` of the dual of the section ideal, which
together with `J.subtype` generates `Module.Dual R J` (see `dualGeneratorsMap_surjective`),
characterized without denominators by `(v - ι t) * ε j = dualGenNumerator * j`. -/
def dualGen : Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t) where
  toFun j := (exists_coordY_sub_mul_eq_dualGenNumerator_mul γ δ s t j).choose
  map_add' j k := by
    apply isSMulRegular_coordY_sub γ δ s t
    have hj := (exists_coordY_sub_mul_eq_dualGenNumerator_mul γ δ s t j).choose_spec
    have hk := (exists_coordY_sub_mul_eq_dualGenNumerator_mul γ δ s t k).choose_spec
    have hjk := (exists_coordY_sub_mul_eq_dualGenNumerator_mul γ δ s t (j + k)).choose_spec
    simp only [smul_eq_mul, Submodule.coe_add] at hjk ⊢
    linear_combination hjk - hj - hk
  map_smul' r j := by
    apply isSMulRegular_coordY_sub γ δ s t
    have hj := (exists_coordY_sub_mul_eq_dualGenNumerator_mul γ δ s t j).choose_spec
    have hrj := (exists_coordY_sub_mul_eq_dualGenNumerator_mul γ δ s t (r • j)).choose_spec
    simp only [smul_eq_mul, RingHom.id_apply, SetLike.val_smul] at hrj ⊢
    linear_combination hrj - r * hj

/-- The denominator-free defining relation `d * ε j = b * j` for `dualGen`. -/
theorem coordY_sub_mul_dualGen (j : sectionIdeal γ δ s t) :
    (coordY γ δ s t - algebraMap A _ t) * dualGen γ δ s t j =
      dualGenNumerator γ δ s t * j :=
  (exists_coordY_sub_mul_eq_dualGenNumerator_mul γ δ s t j).choose_spec

/-- Any `R`-linear functional on `sectionIdeal` satisfying `d * h j = b * j` equals `dualGen`. -/
theorem eq_dualGen_of_mul
    {h : Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t)}
    (hh : ∀ j : sectionIdeal γ δ s t,
      (coordY γ δ s t - algebraMap A _ t) * h j = dualGenNumerator γ δ s t * j) :
    h = dualGen γ δ s t := by
  ext j
  exact isSMulRegular_coordY_sub γ δ s t ((hh j).trans (coordY_sub_mul_dualGen γ δ s t j).symm)

@[simp]
theorem dualGen_coordX_sub :
    dualGen γ δ s t ⟨coordX γ δ s t - algebraMap A _ s, coordX_sub_mem_sectionIdeal γ δ s t⟩ =
      -dualGenCofactor γ δ s t := by
  apply isSMulRegular_coordY_sub γ δ s t
  simp only [smul_eq_mul, coordY_sub_mul_dualGen]
  linear_combination coordX_sub_mul_dualGenNumerator_add_eq_zero γ δ s t

@[simp]
theorem dualGen_coordY_sub :
    dualGen γ δ s t ⟨coordY γ δ s t - algebraMap A _ t, coordY_sub_mem_sectionIdeal γ δ s t⟩ =
      dualGenNumerator γ δ s t := by
  apply isSMulRegular_coordY_sub γ δ s t
  simp only [smul_eq_mul, coordY_sub_mul_dualGen]
  ring

/-- In `Module.Dual R J`, `(v - ι t) • ε = dualGenNumerator • J.subtype`. -/
theorem coordY_sub_smul_dualGen :
    (coordY γ δ s t - algebraMap A _ t) • dualGen γ δ s t =
      dualGenNumerator γ δ s t • (sectionIdeal γ δ s t).subtype := by
  ext j
  simpa using coordY_sub_mul_dualGen γ δ s t j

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

/-- Every `z : R` decomposes modulo `v - ι t` as `(v - ι t) * z' + ι(p(t)) + u * ι(q(t))`,
where `(p, q) = coordEquiv z`. -/
theorem exists_eq_coordY_sub_mul_add (z : PointedNodeRing γ δ s t) :
    ∃ z' : PointedNodeRing γ δ s t,
      z = (coordY γ δ s t - algebraMap A _ t) * z' +
        algebraMap A _ ((coordEquiv γ δ s t z).1.eval t) +
        coordX γ δ s t * algebraMap A _ ((coordEquiv γ δ s t z).2.eval t) := by
  obtain ⟨p₀, hp₀⟩ := (X_sub_C_dvd_sub_C_eval : X - C t ∣ (coordEquiv γ δ s t z).1 - C _)
  obtain ⟨q₀, hq₀⟩ := (X_sub_C_dvd_sub_C_eval : X - C t ∣ (coordEquiv γ δ s t z).2 - C _)
  refine ⟨(coordEquiv γ δ s t).symm (p₀, q₀), (coordEquiv γ δ s t).injective ?_⟩
  rw [map_add, map_add, ← smul_X_sub_C, map_smul, (coordEquiv γ δ s t).apply_symm_apply,
    coordEquiv_algebraMap, mul_comm (coordX γ δ s t), ← C_smul_eq_algebraMap_mul, map_smul,
    coordEquiv_coordX]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
    linear_combination hp₀
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_zero, mul_one]
    linear_combination hq₀

/-- Ideal syzygy: `c * x = d * y` implies `(x, y) = Ψ (r, -ι α)` for some `r : R` and `α : A`. -/
theorem exists_eq_of_coordX_sub_mul_eq_coordY_sub_mul {x y : PointedNodeRing γ δ s t}
    (h : (coordX γ δ s t - algebraMap A _ s) * x = (coordY γ δ s t - algebraMap A _ t) * y) :
    ∃ (r : PointedNodeRing γ δ s t) (α : A),
      x = (coordY γ δ s t - algebraMap A _ t) * r +
          algebraMap A _ α * dualGenNumerator γ δ s t ∧
        y = (coordX γ δ s t - algebraMap A _ s) * r -
          algebraMap A _ α * dualGenCofactor γ δ s t := by
  have h2 := congrArg (fun z ↦ ((coordEquiv γ δ s t z).2).eval t) h
  rw [coordEquiv_coordX_sub_mul_snd, ← smul_X_sub_C, map_smul, Prod.smul_snd] at h2
  simp only [smul_eq_mul, eval_sub, eval_mul, eval_add, eval_C, eval_X, sub_self, zero_mul] at h2
  obtain ⟨r, hr⟩ := exists_eq_coordY_sub_mul_add γ δ s t x
  set α := (coordEquiv γ δ s t x).2.eval t
  have hx : x = (coordY γ δ s t - algebraMap A _ t) * r +
      algebraMap A _ α * dualGenNumerator γ δ s t := by
    have hp : (coordEquiv γ δ s t x).1.eval t = α * (s + γ * t) := by linear_combination h2
    rw [hr, hp, dualGenNumerator_def]
    simp only [map_mul, map_add]
    ring
  refine ⟨r, α, hx, ?_⟩
  apply isSMulRegular_coordY_sub γ δ s t
  simp only [smul_eq_mul]
  linear_combination -h + (coordX γ δ s t - algebraMap A _ s) * hx +
    algebraMap A _ α * coordX_sub_mul_dualGenNumerator_add_eq_zero γ δ s t

/-- Dual syzygy: `d * x = b * y` implies `(x, y) = Φ (-ι α, r)` for some `r : R` and `α : A`. -/
theorem exists_eq_of_coordY_sub_mul_eq_dualGenNumerator_mul {x y : PointedNodeRing γ δ s t}
    (h : (coordY γ δ s t - algebraMap A _ t) * x = dualGenNumerator γ δ s t * y) :
    ∃ (r : PointedNodeRing γ δ s t) (α : A),
      x = dualGenNumerator γ δ s t * r - algebraMap A _ α * dualGenCofactor γ δ s t ∧
        y = (coordY γ δ s t - algebraMap A _ t) * r +
          algebraMap A _ α * (coordX γ δ s t - algebraMap A _ s) := by
  have h2 := congrArg (fun z ↦ ((coordEquiv γ δ s t z).2).eval t) h
  rw [← smul_X_sub_C, map_smul, Prod.smul_snd, coordEquiv_dualGenNumerator_mul_snd] at h2
  simp only [smul_eq_mul, eval_add, eval_sub, eval_mul, eval_C, eval_X, sub_self, zero_mul] at h2
  obtain ⟨r, hr⟩ := exists_eq_coordY_sub_mul_add γ δ s t y
  set α := (coordEquiv γ δ s t y).2.eval t
  have hy : y = (coordY γ δ s t - algebraMap A _ t) * r +
      algebraMap A _ α * (coordX γ δ s t - algebraMap A _ s) := by
    have hp : (coordEquiv γ δ s t y).1.eval t = -(α * s) := by linear_combination h2.symm
    rw [hr, hp]
    simp only [map_neg, map_mul]
    ring
  refine ⟨r, α, ?_, hy⟩
  apply isSMulRegular_coordY_sub γ δ s t
  simp only [smul_eq_mul]
  linear_combination h + dualGenNumerator γ δ s t * hy +
    algebraMap A _ α * coordX_sub_mul_dualGenNumerator_add_eq_zero γ δ s t

end Syzygies

section Presentations

/-- The ordered `R`-linear generator map `R² → J` sending `z` to `z 0 • ⟨c, _⟩ - z 1 • ⟨d, _⟩`. -/
def idealGeneratorsMap :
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
theorem coe_idealGeneratorsMap_apply (z : Fin 2 → PointedNodeRing γ δ s t) :
    (idealGeneratorsMap γ δ s t z : PointedNodeRing γ δ s t) =
      (coordX γ δ s t - algebraMap A _ s) * z 0 - (coordY γ δ s t - algebraMap A _ t) * z 1 := by
  simp only [idealGeneratorsMap, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sub,
    SetLike.val_smul, smul_eq_mul]
  ring

theorem idealGeneratorsMap_surjective : Function.Surjective (idealGeneratorsMap γ δ s t) := by
  intro j
  obtain ⟨x, y, hxy⟩ := (mem_sectionIdeal_iff_exists γ δ s t).mp j.property
  refine ⟨![x, -y], Subtype.ext ?_⟩
  simp only [coe_idealGeneratorsMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination hxy

/-- The kernel of `idealGeneratorsMap : R² → J` is the image of `Ψ = adj Φ`, over every
commutative base ring `A`. -/
theorem ker_idealGeneratorsMap :
    LinearMap.ker (idealGeneratorsMap γ δ s t) =
      LinearMap.range (sectionMatrix γ δ s t).adjugate.mulVecLin := by
  ext z
  simp only [LinearMap.mem_ker, Subtype.ext_iff, coe_idealGeneratorsMap_apply,
    ZeroMemClass.coe_zero, sub_eq_zero, LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · intro h
    obtain ⟨r, α, hx, hy⟩ := exists_eq_of_coordX_sub_mul_eq_coordY_sub_mul γ δ s t h
    refine ⟨![r, -algebraMap A _ α], funext fun i ↦ ?_⟩
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, sectionMatrix_def,
        BinaryQuadraticForm.adjugate_sectionMatrix, dualGenNumerator_def, dualGenCofactor_def,
        hx, hy] <;> ring
  · rintro ⟨w, rfl⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sectionMatrix_def,
      BinaryQuadraticForm.adjugate_sectionMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, BinaryQuadraticForm.nodeForm_a, BinaryQuadraticForm.nodeForm_b,
      BinaryQuadraticForm.nodeForm_c]
    have hdet := coordX_sub_mul_dualGenNumerator_add_eq_zero γ δ s t
    rw [dualGenNumerator_def, dualGenCofactor_def] at hdet
    linear_combination -w 1 * hdet

theorem exact_adjugate_idealGeneratorsMap :
    Function.Exact (sectionMatrix γ δ s t).adjugate.mulVecLin (idealGeneratorsMap γ δ s t) :=
  LinearMap.exact_iff.mpr (ker_idealGeneratorsMap γ δ s t)

/-- Cokernel presentation `coker Ψ ≃ₗ[R] J` of the section ideal, sending `[z]` to
`c * z 0 - d * z 1`. -/
def idealCokernelEquiv :
    ((Fin 2 → PointedNodeRing γ δ s t) ⧸
        LinearMap.range (sectionMatrix γ δ s t).adjugate.mulVecLin) ≃ₗ[PointedNodeRing γ δ s t]
      sectionIdeal γ δ s t :=
  (Submodule.quotEquivOfEq _ _ (ker_idealGeneratorsMap γ δ s t).symm).trans
    (LinearMap.quotKerEquivOfSurjective (idealGeneratorsMap γ δ s t)
      (idealGeneratorsMap_surjective γ δ s t))

@[simp]
theorem idealCokernelEquiv_mk (z : Fin 2 → PointedNodeRing γ δ s t) :
    idealCokernelEquiv γ δ s t (Submodule.Quotient.mk z) = idealGeneratorsMap γ δ s t z :=
  (rfl)

theorem coe_idealCokernelEquiv_mk (z : Fin 2 → PointedNodeRing γ δ s t) :
    (idealCokernelEquiv γ δ s t (Submodule.Quotient.mk z) : PointedNodeRing γ δ s t) =
      (coordX γ δ s t - algebraMap A _ s) * z 0 - (coordY γ δ s t - algebraMap A _ t) * z 1 := by
  simp

/-- The ordered `R`-linear generator map `R² → Hom_R(J, R)` sending `z` to
`z 0 • J.subtype - z 1 • dualGen`. -/
def dualGeneratorsMap :
    (Fin 2 → PointedNodeRing γ δ s t) →ₗ[PointedNodeRing γ δ s t]
      Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t) where
  toFun z := z 0 • (sectionIdeal γ δ s t).subtype - z 1 • dualGen γ δ s t
  map_add' z w := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' r z := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sub, RingHom.id_apply]

@[simp]
theorem dualGeneratorsMap_apply (z : Fin 2 → PointedNodeRing γ δ s t)
    (j : sectionIdeal γ δ s t) :
    dualGeneratorsMap γ δ s t z j = z 0 * j - z 1 * dualGen γ δ s t j := by
  simp [dualGeneratorsMap, smul_eq_mul]

theorem dualGeneratorsMap_def (z : Fin 2 → PointedNodeRing γ δ s t) :
    dualGeneratorsMap γ δ s t z =
      z 0 • (sectionIdeal γ δ s t).subtype - z 1 • dualGen γ δ s t :=
  (rfl)

theorem dualGeneratorsMap_eq_zero_iff (z : Fin 2 → PointedNodeRing γ δ s t) :
    dualGeneratorsMap γ δ s t z = 0 ↔
      (coordY γ δ s t - algebraMap A _ t) * z 0 = dualGenNumerator γ δ s t * z 1 := by
  constructor
  · intro h
    have h' := LinearMap.congr_fun h ⟨_, coordY_sub_mem_sectionIdeal γ δ s t⟩
    simp only [dualGeneratorsMap_apply, dualGen_coordY_sub, LinearMap.zero_apply] at h'
    linear_combination h'
  · intro h
    ext j
    apply isSMulRegular_coordY_sub γ δ s t
    simp only [smul_eq_mul, dualGeneratorsMap_apply, LinearMap.zero_apply, mul_zero]
    have hε := coordY_sub_mul_dualGen γ δ s t j
    linear_combination (j : PointedNodeRing γ δ s t) * h - z 1 * hε

theorem dualGeneratorsMap_surjective : Function.Surjective (dualGeneratorsMap γ δ s t) := by
  intro h
  have hcomm : (coordX γ δ s t - algebraMap A _ s) *
        h ⟨coordY γ δ s t - algebraMap A _ t, coordY_sub_mem_sectionIdeal γ δ s t⟩ =
      (coordY γ δ s t - algebraMap A _ t) *
        h ⟨coordX γ δ s t - algebraMap A _ s, coordX_sub_mem_sectionIdeal γ δ s t⟩ :=
    Ideal.dual_apply_mul_comm h ⟨_, coordX_sub_mem_sectionIdeal γ δ s t⟩
      ⟨_, coordY_sub_mem_sectionIdeal γ δ s t⟩
  obtain ⟨r, α, hd, _hc⟩ := exists_eq_of_coordX_sub_mul_eq_coordY_sub_mul γ δ s t hcomm
  refine ⟨![r, -algebraMap A _ α], ?_⟩
  ext j
  apply isSMulRegular_coordY_sub γ δ s t
  simp only [smul_eq_mul, dualGeneratorsMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_mul, sub_neg_eq_add]
  have hj := Ideal.dual_apply_mul_comm h ⟨_, coordY_sub_mem_sectionIdeal γ δ s t⟩ j
  have hε := coordY_sub_mul_dualGen γ δ s t j
  linear_combination -hj - (j : PointedNodeRing γ δ s t) * hd + algebraMap A _ α * hε

/-- The kernel of `dualGeneratorsMap : R² → Hom_R(J, R)` is the image of `Φ`, over every
commutative base ring `A`. -/
theorem ker_dualGeneratorsMap :
    LinearMap.ker (dualGeneratorsMap γ δ s t) =
      LinearMap.range (sectionMatrix γ δ s t).mulVecLin := by
  ext z
  simp only [LinearMap.mem_ker, dualGeneratorsMap_eq_zero_iff, LinearMap.mem_range,
    Matrix.mulVecLin_apply]
  constructor
  · intro h
    obtain ⟨r, α, hz₀, hz₁⟩ := exists_eq_of_coordY_sub_mul_eq_dualGenNumerator_mul γ δ s t h
    refine ⟨![-algebraMap A _ α, r], funext fun i ↦ ?_⟩
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, sectionMatrix_def, BinaryQuadraticForm.sectionMatrix_def,
        dualGenNumerator_def, dualGenCofactor_def, hz₀, hz₁] <;> ring
  · rintro ⟨w, rfl⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sectionMatrix_def,
      BinaryQuadraticForm.sectionMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, BinaryQuadraticForm.nodeForm_a, BinaryQuadraticForm.nodeForm_b,
      BinaryQuadraticForm.nodeForm_c, dualGenNumerator_def]
    have hdet := coordX_sub_mul_dualGenNumerator_add_eq_zero γ δ s t
    rw [dualGenNumerator_def, dualGenCofactor_def] at hdet
    linear_combination w 0 * hdet

theorem exact_sectionMatrix_dualGeneratorsMap :
    Function.Exact (sectionMatrix γ δ s t).mulVecLin (dualGeneratorsMap γ δ s t) :=
  LinearMap.exact_iff.mpr (ker_dualGeneratorsMap γ δ s t)

/-- Cokernel presentation `coker Φ ≃ₗ[R] Module.Dual R J` of the dual of the section ideal,
sending `[z]` to `z 0 • J.subtype - z 1 • dualGen`. -/
def dualCokernelEquiv :
    ((Fin 2 → PointedNodeRing γ δ s t) ⧸
        LinearMap.range (sectionMatrix γ δ s t).mulVecLin) ≃ₗ[PointedNodeRing γ δ s t]
      Module.Dual (PointedNodeRing γ δ s t) (sectionIdeal γ δ s t) :=
  (Submodule.quotEquivOfEq _ _ (ker_dualGeneratorsMap γ δ s t).symm).trans
    (LinearMap.quotKerEquivOfSurjective (dualGeneratorsMap γ δ s t)
      (dualGeneratorsMap_surjective γ δ s t))

@[simp]
theorem dualCokernelEquiv_mk (z : Fin 2 → PointedNodeRing γ δ s t) :
    dualCokernelEquiv γ δ s t (Submodule.Quotient.mk z) = dualGeneratorsMap γ δ s t z :=
  (rfl)

theorem coordY_sub_mul_dualCokernelEquiv_mk (z : Fin 2 → PointedNodeRing γ δ s t)
    (j : sectionIdeal γ δ s t) :
    (coordY γ δ s t - algebraMap A _ t) *
        dualCokernelEquiv γ δ s t (Submodule.Quotient.mk z) j =
      ((coordY γ δ s t - algebraMap A _ t) * z 0 - dualGenNumerator γ δ s t * z 1) * j := by
  simp only [dualCokernelEquiv_mk, dualGeneratorsMap_apply]
  have hε := coordY_sub_mul_dualGen γ δ s t j
  linear_combination -z 1 * hε

end Presentations

end PointedNodeRing

end TauCeti
