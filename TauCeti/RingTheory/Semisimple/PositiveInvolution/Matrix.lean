/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.Algebra.Quaternion.Basic
import TauCeti.Algebra.Central.Quaternion

/-!
# Positive involutions on real, complex and quaternionic matrix algebras

Let `E` be a real algebra with an involution `x ↦ star x` and a real linear functional `t`
with `0 < t (x * star x)` for every nonzero `x`, and let `e : E ≃ₐ[ℝ] Matrix n n D` identify `E`
with a matrix algebra over `D = ℝ`, `ℂ` or the real quaternions `ℍ[ℝ]`. Then the involution is
the adjoint involution of a positive definite Hermitian form: there is a positive definite
Hermitian matrix `g` with `e (star x) = g * (e x)ᴴ * g⁻¹` for every `x`, that is, `e (star x)`
is the adjoint of `e x` for the form `(v, w) ↦ star v ⬝ᵥ (g⁻¹ *ᵥ w)`.

This identifies a positive involution on each simple factor of a finite-dimensional real
algebra, such as the Rosati involution on `ℝ ⊗ End⁰(A)` for a polarized abelian variety `A`.
Conjugating by a positive square root of `g` then carries the involution to the conjugate
transpose, which is the real normal form of positive involutions.

The argument runs as follows.

* `y ↦ e (star (e.symm (star y)))` is an automorphism of the matrix algebra. Over `ℝ` and `ℍ[ℝ]`
  it is `ℝ`-linear and the matrix algebra is central over `ℝ`. Over `ℂ`, positivity forces the
  involution to act on the centre by complex conjugation (if it fixed the element `c` over `i`,
  then `t (c * star c) = t (c * c) = -t 1 < 0`), so the automorphism is `ℂ`-linear. By the
  Skolem–Noether theorem (`TauCeti.exists_unit_conj_of_algEquiv`) it is inner, which gives a unit
  `u` with `e (star x) = u * (e x)ᴴ * u⁻¹`.
* Since the involution has order two, `u * (u⁻¹)ᴴ` is central, so `u = c • uᴴ` for a central
  scalar `c` with `c * star c = 1`. Over `ℂ`, a scalar multiple of `u` is Hermitian. Over `ℝ` and
  `ℍ[ℝ]` the scalar is `c = ±1`, and `c = -1` contradicts positivity: for a nonzero
  skew-Hermitian `u` the value `wᴴ u w` is purely imaginary, and replacing `w` by `w * γ` for a
  suitable quaternion `γ` changes its sign.
* For a rank-one `x = v wᴴ` one computes `e (x * star x) = v (wᴴ u w) vᴴ u⁻¹`. When `u` is
  Hermitian, `wᴴ u w` is real, so positivity forces `w ↦ wᴴ u w` to have constant sign on nonzero
  vectors, and `u` or `-u` is positive definite.

## Main results

* `AlgEquiv.exists_posDef_map_star_eq_real`: the case `D = ℝ`.
* `AlgEquiv.exists_posDef_map_star_eq_complex`: the case `D = ℂ`.
* `AlgEquiv.exists_isHermitian_map_star_eq_quaternion`: the case `D = ℍ[ℝ]`, where positive
  definiteness of a Hermitian quaternionic matrix `g` means `0 < (star v ⬝ᵥ (g *ᵥ v)).re` for
  `v ≠ 0`.

Without positivity, `Matrix.exists_forall_eq_inv_mul_transpose_mul` describes an involutive
anti-automorphism of a matrix algebra over a field as `x ↦ g⁻¹ * xᵀ * g`; the results here add
the conjugate transpose over `ℂ` and `ℍ[ℝ]` and the definiteness of the form.

## References

* J. Voight, *Quaternion algebras*, v0.9.15, §8.4 (positive involutions).
* D. Mumford, *Abelian varieties*, §21, Theorem 2 and its proof.
-/

public section

open Matrix
open scoped Quaternion ComplexOrder

namespace AlgEquiv

variable {E : Type*} [Ring E] [Algebra ℝ E] [StarRing E] [StarModule ℝ E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {D : Type*} [DivisionRing D] [StarRing D] [Algebra ℝ D] [StarModule ℝ D]

/-- The `ℝ`-algebra automorphism `y ↦ e (star (e.symm (star y)))` of the matrix algebra, the
composite of the two involutions. -/
private noncomputable def starConj (e : E ≃ₐ[ℝ] Matrix n n D) :
    Matrix n n D ≃ₐ[ℝ] Matrix n n D :=
  AlgEquiv.ofCommutes
    { toFun := fun y => e (star (e.symm (star y)))
      invFun := fun y => star (e (star (e.symm y)))
      left_inv := fun y => by simp
      right_inv := fun y => by simp
      map_mul' := fun y z => by simp [star_mul]
      map_add' := fun y z => by simp [star_add] }
    fun r => by simp [← algebraMap_star_comm]

private theorem starConj_apply (e : E ≃ₐ[ℝ] Matrix n n D) (y : Matrix n n D) :
    starConj e y = e (star (e.symm (star y))) :=
  rfl

/-- If the automorphism `starConj e` is conjugation by `u`, then `e` carries the involution of
`E` to `y ↦ u * star y * u⁻¹`. -/
private theorem map_star_eq_of_starConj {e : E ≃ₐ[ℝ] Matrix n n D} {u : (Matrix n n D)ˣ}
    (hu : ∀ y, starConj e y = u * y * (↑u⁻¹ : Matrix n n D)) (x : E) :
    e (star x) = u * star (e x) * (↑u⁻¹ : Matrix n n D) := by
  simpa [starConj_apply] using hu (star (e x))

omit [StarModule ℝ E] [StarModule ℝ D] in
/-- If `e` carries the involution of `E` to `y ↦ u * star y * u⁻¹`, then `u * star u⁻¹` is
central. -/
private theorem commute_mul_star_inv {e : E ≃ₐ[ℝ] Matrix n n D} {u : (Matrix n n D)ˣ}
    (hconj : ∀ x, e (star x) = u * star (e x) * (↑u⁻¹ : Matrix n n D)) (y : Matrix n n D) :
    y * (u * star (↑u⁻¹ : Matrix n n D)) = u * star (↑u⁻¹ : Matrix n n D) * y := by
  obtain ⟨x, rfl⟩ := e.surjective y
  have h := hconj (star x)
  rw [star_star, hconj x, star_mul, star_mul, star_star] at h
  -- `h` reads `e x = z * e x * z'` with `z = u * star u⁻¹` and `z' = star u * u⁻¹ = z⁻¹`.
  have hz : star (u : Matrix n n D) * (↑u⁻¹ : Matrix n n D) *
      (u * star (↑u⁻¹ : Matrix n n D)) = 1 := by
    rw [mul_assoc, ← mul_assoc (↑u⁻¹ : Matrix n n D), Units.inv_mul, one_mul, ← star_mul,
      Units.inv_mul, star_one]
  calc e x * (u * star (↑u⁻¹ : Matrix n n D))
      = u * star (↑u⁻¹ : Matrix n n D) * e x *
          (star (u : Matrix n n D) * (↑u⁻¹ : Matrix n n D) *
            (u * star (↑u⁻¹ : Matrix n n D))) := by
        conv_lhs => rw [h]
        simp only [mul_assoc]
    _ = u * star (↑u⁻¹ : Matrix n n D) * e x := by rw [hz, mul_one]

omit [StarModule ℝ E] [StarModule ℝ D] in
/-- Positivity of the involution on the rank-one element `v wᴴ`, when the involution is
`y ↦ u * star y * u⁻¹`. -/
private theorem pos_of_conj {e : E ≃ₐ[ℝ] Matrix n n D} {u : (Matrix n n D)ˣ} (t : E →ₗ[ℝ] ℝ)
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x))
    (hconj : ∀ x, e (star x) = u * star (e x) * (↑u⁻¹ : Matrix n n D)) {v w : n → D} (hv : v ≠ 0)
    (hw : w ≠ 0) :
    0 < t (e.symm
      (vecMulVec v ((star w ⬝ᵥ (↑u *ᵥ w)) • star v) * (↑u⁻¹ : Matrix n n D))) := by
  have hx : e.symm (vecMulVec v (star w)) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ e.symm.injective]
    exact vecMulVec_ne_zero hv (by simpa using hw)
  convert hpos _ hx using 2
  apply e.injective
  simp only [map_mul, apply_symm_apply, hconj]
  rw [star_eq_conjTranspose, conjTranspose_vecMulVec, star_star, ← mul_assoc, mul_vecMulVec,
    vecMulVec_mul_vecMulVec]

omit [StarModule ℝ E] [StarModule ℝ D] in
/-- **The Hermitian case.** If `e` carries the involution to `y ↦ u * star y * u⁻¹` for a
Hermitian unit `u`, and the self-adjoint elements of `D` are real scalars, then `u` or `-u`
has positive real values `star w ⬝ᵥ (± u *ᵥ w)` on nonzero vectors `w`. -/
private theorem exists_of_star_eq (hreal : ∀ a : D, star a = a → ∃ r : ℝ, algebraMap ℝ D r = a)
    (e : E ≃ₐ[ℝ] Matrix n n D) (t : E →ₗ[ℝ] ℝ) (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x))
    (u : (Matrix n n D)ˣ) (hu : star (u : Matrix n n D) = u)
    (hconj : ∀ x, e (star x) = u * star (e x) * (↑u⁻¹ : Matrix n n D)) :
    ∃ g : (Matrix n n D)ˣ, star (g : Matrix n n D) = g ∧
      (∀ w : n → D, w ≠ 0 → ∃ r : ℝ, 0 < r ∧ star w ⬝ᵥ (↑g *ᵥ w) = algebraMap ℝ D r) ∧
      ∀ x, e (star x) = g * star (e x) * (↑g⁻¹ : Matrix n n D) := by
  -- The quadratic form of the Hermitian matrix `u` takes real values.
  have hα (w : n → D) : ∃ r : ℝ, algebraMap ℝ D r = star w ⬝ᵥ (↑u *ᵥ w) := by
    refine hreal _ ?_
    rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec,
      ← star_eq_conjTranspose, hu]
  choose r hr using hα
  have key (v w : n → D) (hv : v ≠ 0) (hw : w ≠ 0) :
      0 < r w * t (e.symm (vecMulVec v (star v) * (↑u⁻¹ : Matrix n n D))) := by
    have h := pos_of_conj t hpos hconj hv hw
    rwa [← hr, algebraMap_smul, vecMulVec_smul, smul_mul_assoc, map_smul, map_smul,
      smul_eq_mul] at h
  cases isEmpty_or_nonempty n with
  | inl _ => exact ⟨u, hu, fun w hw => (hw (Subsingleton.elim _ _)).elim, hconj⟩
  | inr hn =>
    obtain ⟨i⟩ := hn
    have hv : (Pi.single i 1 : n → D) ≠ 0 := by simp
    rcases lt_or_ge 0
        (t (e.symm (vecMulVec (Pi.single i 1) (star (Pi.single i 1)) * (↑u⁻¹ : Matrix n n D))))
      with hβ | hβ
    · exact ⟨u, hu, fun w hw => ⟨r w, pos_of_mul_pos_left (key _ w hv hw) hβ.le, (hr w).symm⟩,
        hconj⟩
    · refine ⟨-u, by simp [hu], fun w hw => ⟨-r w, ?_, ?_⟩, fun x => by simp [hconj]⟩
      · nlinarith [key _ w hv hw]
      · simp [neg_mulVec, hr]

/-- Every skew quaternion `a` is carried to a negative multiple of itself by a congruence
`a ↦ star γ * a * γ`: for `a = b i + c j + d k` take `γ = -c i + b j`, orthogonal to `a`, or
`γ = i` when `b = c = 0`. -/
private theorem quaternion_flip (a : ℍ[ℝ]) (ha : star a = -a) :
    ∃ γ : ℍ[ℝ], γ ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ star γ * a * γ = -(s • a) := by
  have hre : a.re = 0 := by
    have := congrArg QuaternionAlgebra.re ha
    simp at this
    linarith
  by_cases h : a.imI = 0 ∧ a.imJ = 0
  · refine ⟨⟨0, 1, 0, 0⟩, fun h0 => by simpa using congrArg QuaternionAlgebra.imI h0, 1,
      one_pos, ?_⟩
    ext <;> simp [h.1, h.2, hre]
  · refine ⟨⟨0, -a.imJ, a.imI, 0⟩, fun h0 => h ?_, a.imI ^ 2 + a.imJ ^ 2, ?_, ?_⟩
    · exact ⟨by simpa using congrArg QuaternionAlgebra.imJ h0,
        by simpa using congrArg QuaternionAlgebra.imI h0⟩
    · rcases not_and_or.1 h with h | h <;> positivity
    · ext <;> simp [hre] <;> ring

omit [StarModule ℝ E] [StarModule ℝ D] in
/-- A skew-Hermitian unit `u` cannot define a positive involution `y ↦ u * star y * u⁻¹` when the
sign of every skew element `a` of `D` can be flipped by a congruence `a ↦ star γ * a * γ` up to
a positive factor: the values of `t` on `x * star x` for `x = v wᴴ` and `x = v (w γ)ᴴ` would
have opposite signs. -/
private theorem false_of_star_eq_neg [Nonempty n]
    (hflip : ∀ a : D, star a = -a →
      ∃ γ : D, γ ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ star γ * a * γ = -(s • a))
    {e : E ≃ₐ[ℝ] Matrix n n D} {u : (Matrix n n D)ˣ} (t : E →ₗ[ℝ] ℝ)
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x))
    (hconj : ∀ x, e (star x) = u * star (e x) * (↑u⁻¹ : Matrix n n D))
    (hu : star (u : Matrix n n D) = -u) : False := by
  obtain ⟨i⟩ := ‹Nonempty n›
  set v : n → D := Pi.single i 1
  have hv : v ≠ 0 := by simp [v]
  set a := star v ⬝ᵥ (↑u *ᵥ v)
  have ha : star a = -a := by
    rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec,
      ← star_eq_conjTranspose, hu, neg_mulVec, dotProduct_neg]
  obtain ⟨γ, hγ, s, hs, hγa⟩ := hflip a ha
  have hw : (fun j => v j * γ) ≠ 0 := fun h => hv (funext fun j => by
    simpa [hγ] using congrFun h j)
  have hwa : star (fun j => v j * γ) ⬝ᵥ (↑u *ᵥ fun j => v j * γ) = -(s • a) := by
    rw [← hγa]
    simp only [a, dotProduct, mulVec, Pi.star_apply, star_mul, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
  have h₁ := pos_of_conj t hpos hconj hv hv
  have h₂ := pos_of_conj t hpos hconj hv hw
  rw [hwa, neg_smul, smul_assoc, vecMulVec_neg, vecMulVec_smul, neg_mul, smul_mul_assoc,
    map_neg, map_smul, map_neg, map_smul, smul_eq_mul] at h₂
  nlinarith

/-- **Real and quaternionic case.** Over a central division algebra `D` over `ℝ` whose
self-adjoint elements are real scalars, and in which the sign of every skew element can be
flipped by a congruence `a ↦ star γ * a * γ` up to a positive factor, a positive involution on
`Matrix n n D` is the adjoint involution of a positive definite Hermitian form. -/
private theorem exists_of_isCentral [Algebra.IsCentral ℝ D] [FiniteDimensional ℝ D]
    (hreal : ∀ a : D, star a = a → ∃ r : ℝ, algebraMap ℝ D r = a)
    (hflip : ∀ a : D, star a = -a →
      ∃ γ : D, γ ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ star γ * a * γ = -(s • a))
    (e : E ≃ₐ[ℝ] Matrix n n D) (t : E →ₗ[ℝ] ℝ) (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    ∃ g : (Matrix n n D)ˣ, star (g : Matrix n n D) = g ∧
      (∀ w : n → D, w ≠ 0 → ∃ r : ℝ, 0 < r ∧ star w ⬝ᵥ (↑g *ᵥ w) = algebraMap ℝ D r) ∧
      ∀ x, e (star x) = g * star (e x) * (↑g⁻¹ : Matrix n n D) := by
  cases isEmpty_or_nonempty n with
  | inl _ =>
    exact exists_of_star_eq hreal e t hpos 1 (Subsingleton.elim _ _)
      (fun _ => Subsingleton.elim _ _)
  | inr hn =>
    -- By Skolem–Noether over `ℝ`, the involution is `y ↦ u * star y * u⁻¹`.
    obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv ℝ (starConj e)
    have hconj := map_star_eq_of_starConj hu
    -- Involutivity makes `u * star u⁻¹` a real scalar `c`, so `star u = c • u` with `c = ±1`.
    obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff ℝ).1
      (Subalgebra.mem_center_iff.2 (commute_mul_star_inv hconj))
    have hu₁ : (u : Matrix n n D) = c • star (u : Matrix n n D) := by
      rw [Algebra.smul_def, ← hc, mul_assoc, ← star_mul, Units.mul_inv, star_one, mul_one]
    have hu₂ : star (u : Matrix n n D) = c • (u : Matrix n n D) := by
      conv_lhs => rw [hu₁]
      rw [star_smul, star_star, star_trivial]
    have hc₂ : c * c = 1 := by
      by_contra h
      have h' : (c * c - 1) • (u : Matrix n n D) = 0 := by
        rw [sub_smul, one_smul, mul_smul, ← hu₂, ← hu₁, sub_self]
      exact u.ne_zero ((smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 h))
    rcases mul_self_eq_one_iff.1 hc₂ with rfl | rfl
    · exact exists_of_star_eq hreal e t hpos u (by simpa using hu₂) hconj
    · exact (false_of_star_eq_neg hflip t hpos hconj (by simpa using hu₂)).elim

omit [StarModule ℝ E] in
/-- Over `ℂ`, positivity forces the involution to act by `c ↦ -c` on the central element `c` of
`E` corresponding to the scalar `I`: since `c * c = -1`, the scalar `e (star c)` is `I` or `-I`,
and `star c = c` would give `t (c * star c) = t (c * c) = -t 1 < 0`. -/
private theorem star_symm_algebraMap_I [Nonempty n] (e : E ≃ₐ[ℝ] Matrix n n ℂ)
    (t : E →ₗ[ℝ] ℝ) (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    star (e.symm (algebraMap ℂ (Matrix n n ℂ) Complex.I)) =
      -e.symm (algebraMap ℂ (Matrix n n ℂ) Complex.I) := by
  set c := e.symm (algebraMap ℂ (Matrix n n ℂ) Complex.I)
  have hec : e c = algebraMap ℂ (Matrix n n ℂ) Complex.I := by simp [c]
  have hcc : c * c = -1 := e.injective (by
    rw [map_mul, hec, ← map_mul, Complex.I_mul_I, map_neg, map_one, map_neg, map_one])
  have hc (z : E) : c * z = z * c :=
    e.injective (by rw [map_mul, map_mul, hec, Algebra.commutes])
  -- `star c` is central, so `e (star c)` is a complex scalar `a`, with `a * a = -1`.
  have hcent (y : Matrix n n ℂ) : y * e (star c) = e (star c) * y := by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul]
    congr 1
    calc x * star c = star (c * star x) := by simp [star_mul]
      _ = star (star x * c) := by rw [hc]
      _ = star c * x := by simp [star_mul]
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff ℂ).1 (Subalgebra.mem_center_iff.2 hcent)
  have ha₂ : a * a = -1 := (algebraMap ℂ (Matrix n n ℂ)).injective (by
    rw [map_mul, ← ha, ← map_mul, ← star_mul, hcc, star_neg, star_one, map_neg, map_one, map_neg,
      map_one])
  have h : (a - Complex.I) * (a + Complex.I) = 0 := by
    linear_combination ha₂ - Complex.I_mul_I
  rcases mul_eq_zero.1 h with h | h
  · exfalso
    have hsc : star c = c := e.injective (by rw [ha, hec, sub_eq_zero.1 h])
    have hE : (1 : E) ≠ 0 := fun h1 =>
      (one_ne_zero : (1 : Matrix n n ℂ) ≠ 0) (by simpa using congrArg e h1)
    have h1 := hpos 1 hE
    have h2 := hpos c fun h0 => hE (by simpa [h0] using hcc.symm)
    rw [hsc, hcc, map_neg] at h2
    rw [star_one, mul_one] at h1
    linarith
  · exact e.injective (by rw [ha, eq_neg_of_add_eq_zero_left h, map_neg, map_neg, hec])

/-- Over `ℂ` the composite `starConj e` of the two involutions is `ℂ`-linear. -/
private theorem starConj_algebraMap_complex [Nonempty n] (e : E ≃ₐ[ℝ] Matrix n n ℂ)
    (t : E →ₗ[ℝ] ℝ) (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) (z : ℂ) :
    starConj e (algebraMap ℂ (Matrix n n ℂ) z) = algebraMap ℂ (Matrix n n ℂ) z := by
  have hI : starConj e (algebraMap ℂ (Matrix n n ℂ) Complex.I) =
      algebraMap ℂ (Matrix n n ℂ) Complex.I := by
    rw [starConj_apply, ← algebraMap_star_comm, Complex.star_def, Complex.conj_I, map_neg,
      map_neg, star_neg, star_symm_algebraMap_I e t hpos, neg_neg, apply_symm_apply]
  have hz : algebraMap ℂ (Matrix n n ℂ) z =
      algebraMap ℝ (Matrix n n ℂ) z.re +
        algebraMap ℝ (Matrix n n ℂ) z.im * algebraMap ℂ (Matrix n n ℂ) Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, IsScalarTower.algebraMap_apply ℝ ℂ (Matrix n n ℂ) z.re,
      IsScalarTower.algebraMap_apply ℝ ℂ (Matrix n n ℂ) z.im, Complex.coe_algebraMap]
  rw [hz, map_add, map_mul, hI, AlgEquiv.commutes, AlgEquiv.commutes]

omit [StarModule ℝ E] in
/-- Over `ℂ`, if `e` carries the involution to `y ↦ u * star y * u⁻¹`, then a nonzero scalar
multiple `g = μ • u` is Hermitian and defines the same involution: `star u = star c • u` for a
scalar `c` with `c * star c = 1`, and `μ = 1 + star c` (or `μ = I` when `c = -1`) satisfies
`star μ * star c = μ`. -/
private theorem exists_star_eq_of_conj_complex [Nonempty n] {e : E ≃ₐ[ℝ] Matrix n n ℂ}
    {u : (Matrix n n ℂ)ˣ} (hconj : ∀ x, e (star x) = u * star (e x) * (↑u⁻¹ : Matrix n n ℂ)) :
    ∃ g : (Matrix n n ℂ)ˣ, star (g : Matrix n n ℂ) = g ∧
      ∀ x, e (star x) = g * star (e x) * (↑g⁻¹ : Matrix n n ℂ) := by
  obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff ℂ).1
    (Subalgebra.mem_center_iff.2 (commute_mul_star_inv hconj))
  have hu₁ : (u : Matrix n n ℂ) = c • star (u : Matrix n n ℂ) := by
    rw [Algebra.smul_def, ← hc, mul_assoc, ← star_mul, Units.mul_inv, star_one, mul_one]
  have hu₂ : star (u : Matrix n n ℂ) = star c • (u : Matrix n n ℂ) := by
    conv_lhs => rw [hu₁]
    rw [star_smul, star_star]
  have hc₂ : c * star c = 1 := by
    by_contra h
    have h' : (c * star c - 1) • (u : Matrix n n ℂ) = 0 := by
      rw [sub_smul, one_smul, mul_smul, ← hu₂, ← hu₁, sub_self]
    exact u.ne_zero ((smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 h))
  set μ : ℂ := if c = -1 then Complex.I else 1 + star c
  have hμ : μ ≠ 0 := by
    by_cases h : c = -1
    · simp [μ, h]
    · simp only [μ, h, ite_false]
      intro h0
      exact h (by simpa using congrArg star (eq_neg_of_add_eq_zero_right h0))
  have hμ' : star μ * star c = μ := by
    by_cases h : c = -1
    · simp [μ, h]
    · simp only [μ, h, ite_false, star_add, star_one, star_star]
      linear_combination hc₂
  let g : (Matrix n n ℂ)ˣ := Units.mk0 μ hμ • u
  have hg : (g : Matrix n n ℂ) = μ • (u : Matrix n n ℂ) := rfl
  have hginv : (↑g⁻¹ : Matrix n n ℂ) = μ⁻¹ • (↑u⁻¹ : Matrix n n ℂ) :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [hg, smul_mul_smul_comm, mul_inv_cancel₀ hμ, Units.mul_inv, one_smul])
  refine ⟨g, by rw [hg, star_smul, hu₂, smul_smul, hμ'], fun x => ?_⟩
  rw [hconj x, hg, hginv, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ hμ, one_smul]

/-- **Complex case.** By `starConj_algebraMap_complex` the Skolem–Noether theorem applies over
`ℂ`, and a scalar multiple of the resulting unit is Hermitian. -/
private theorem exists_complex (e : E ≃ₐ[ℝ] Matrix n n ℂ) (t : E →ₗ[ℝ] ℝ)
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    ∃ g : (Matrix n n ℂ)ˣ, star (g : Matrix n n ℂ) = g ∧
      (∀ w : n → ℂ, w ≠ 0 → ∃ r : ℝ, 0 < r ∧ star w ⬝ᵥ (↑g *ᵥ w) = algebraMap ℝ ℂ r) ∧
      ∀ x, e (star x) = g * star (e x) * (↑g⁻¹ : Matrix n n ℂ) := by
  have hreal (a : ℂ) (ha : star a = a) : ∃ r : ℝ, algebraMap ℝ ℂ r = a :=
    ⟨a.re, Complex.conj_eq_iff_re.1 ha⟩
  cases isEmpty_or_nonempty n with
  | inl _ =>
    exact exists_of_star_eq hreal e t hpos 1 (Subsingleton.elim _ _)
      (fun _ => Subsingleton.elim _ _)
  | inr hn =>
    let σ : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ :=
      AlgEquiv.ofCommutes (starConj e).toRingEquiv (starConj_algebraMap_complex e t hpos)
    obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv ℂ σ
    obtain ⟨g, hg, hconj⟩ :=
      exists_star_eq_of_conj_complex (map_star_eq_of_starConj (e := e) (u := u) fun y => hu y)
    exact exists_of_star_eq hreal e t hpos g hg hconj

/-- **Positive involutions on real matrix algebras.** Let `t` be a real linear functional on a
real algebra `E` with an involution, with `0 < t (x * star x)` for `x ≠ 0`, and let
`e : E ≃ₐ[ℝ] Matrix n n ℝ`. Then there is a positive definite matrix `g` with
`e (star x) = g * (e x)ᴴ * g⁻¹` for every `x`. -/
theorem exists_posDef_map_star_eq_real (e : E ≃ₐ[ℝ] Matrix n n ℝ) (t : E →ₗ[ℝ] ℝ)
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    ∃ g : Matrix n n ℝ, g.PosDef ∧ ∀ x, e (star x) = g * (e x)ᴴ * g⁻¹ := by
  have hflip (a : ℝ) (ha : star a = -a) :
      ∃ γ : ℝ, γ ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ star γ * a * γ = -(s • a) := by
    obtain rfl : a = 0 := by rw [star_trivial] at ha; linarith
    exact ⟨1, one_ne_zero, 1, one_pos, by simp⟩
  obtain ⟨g, hg, hgpos, hconj⟩ := exists_of_isCentral (fun a _ => ⟨a, rfl⟩) hflip e t hpos
  refine ⟨g, .of_dotProduct_mulVec_pos (by rwa [IsHermitian, ← star_eq_conjTranspose])
    fun w hw => ?_, fun x => by rw [hconj, star_eq_conjTranspose, coe_units_inv]⟩
  obtain ⟨r, hr, h⟩ := hgpos w hw
  rwa [h, Algebra.algebraMap_self_apply]

/-- **Positive involutions on complex matrix algebras.** Let `t` be a real linear functional on
a real algebra `E` with an involution, with `0 < t (x * star x)` for `x ≠ 0`, and let
`e : E ≃ₐ[ℝ] Matrix n n ℂ` be an isomorphism of real algebras. Then there is a positive definite
Hermitian matrix `g` with `e (star x) = g * (e x)ᴴ * g⁻¹` for every `x`. In particular the
involution induces complex conjugation on the centre `ℂ`. -/
theorem exists_posDef_map_star_eq_complex (e : E ≃ₐ[ℝ] Matrix n n ℂ) (t : E →ₗ[ℝ] ℝ)
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    ∃ g : Matrix n n ℂ, g.PosDef ∧ ∀ x, e (star x) = g * (e x)ᴴ * g⁻¹ := by
  obtain ⟨g, hg, hgpos, hconj⟩ := exists_complex e t hpos
  refine ⟨g, .of_dotProduct_mulVec_pos (by rwa [IsHermitian, ← star_eq_conjTranspose])
    fun w hw => ?_, fun x => by rw [hconj, star_eq_conjTranspose, coe_units_inv]⟩
  obtain ⟨r, hr, h⟩ := hgpos w hw
  rw [h, Complex.coe_algebraMap]
  exact_mod_cast hr

/-- **Positive involutions on quaternionic matrix algebras.** Let `t` be a real linear functional
on a real algebra `E` with an involution, with `0 < t (x * star x)` for `x ≠ 0`, and let
`e : E ≃ₐ[ℝ] Matrix n n ℍ[ℝ]`. Then there is an invertible Hermitian quaternionic matrix `g`,
positive definite in the sense that `0 < (star v ⬝ᵥ (g *ᵥ v)).re` for `v ≠ 0`, with
`e (star x) = g * (e x)ᴴ * g⁻¹` for every `x`. -/
theorem exists_isHermitian_map_star_eq_quaternion (e : E ≃ₐ[ℝ] Matrix n n ℍ[ℝ])
    (t : E →ₗ[ℝ] ℝ) (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    ∃ g : (Matrix n n ℍ[ℝ])ˣ, (g : Matrix n n ℍ[ℝ]).IsHermitian ∧
      (∀ v : n → ℍ[ℝ], v ≠ 0 → 0 < (star v ⬝ᵥ (↑g *ᵥ v)).re) ∧
      ∀ x, e (star x) = g * (e x)ᴴ * (↑g⁻¹ : Matrix n n ℍ[ℝ]) := by
  obtain ⟨g, hg, hgpos, hconj⟩ :=
    exists_of_isCentral (fun a ha => ⟨a.re, (Quaternion.star_eq_self.1 ha).symm⟩)
      quaternion_flip e t hpos
  refine ⟨g, by rwa [IsHermitian, ← star_eq_conjTranspose], fun v hv => ?_,
    fun x => by rw [hconj, star_eq_conjTranspose]⟩
  obtain ⟨r, hr, h⟩ := hgpos v hv
  simpa [h] using hr

end AlgEquiv
