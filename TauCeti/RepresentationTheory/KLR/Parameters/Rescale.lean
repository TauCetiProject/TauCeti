/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Rescale

import Mathlib.Tactic.Ring
import TauCeti.Algebra.Group.OffDiagonal

/-!
# Rescaling quiver Hecke parameters

A change of dot coordinates by units `μ i` and of distinct-colour crossings by units
`κ i j` changes the parameter polynomial to
`Q' i j (u,v) = κ i j * κ j i * Q i j (μ i ⁻¹ * u, μ j ⁻¹ * v)`.
This module constructs the resulting Rouquier parameter family, including its leading
units and lower coefficients, over any commutative ring. Rescalings compose and are
invertible, and commute with change of coefficient ring.

The quadratic identity `Q' i j (μ i * u, μ j * v) = κ i j * κ j i * Q i j (u,v)`
supplies the quadratic-relation identity needed to change dot and crossing generators
in a quiver Hecke presentation. No homogeneity or domain hypothesis is needed.

With trivial dot scales, rescaling multiplies `Q i j` by `κ i j * κ j i`. Every family of units
`c s(i, j)` on unordered pairs has this form, so `TauCeti.KLR.Parameters.scale`, which multiplies
each `Q i j` by `c s(i, j)`, is a rescaling. An example is Brundan's primed family
`TauCeti.KLR.Parameters.primed`, with leading units `t' i j = (t j i)⁻¹` and lower coefficients
`s' i j ^ (p q) = (t i j)⁻¹ (t j i)⁻¹ s j i ^ (q p)`, whose parameter polynomials are
`Q' i j = (t i j * t j i)⁻¹ Q i j`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* J. Brundan, *On the definition of Kac–Moody 2-category*, §§1–2; the primed parameters are
  those of §2, used in Theorem 2.3.
-/

public section

namespace TauCeti.KLR.Parameters

open MvPolynomial

variable {I k k' : Type*} [CommRing k] [CommRing k']
  {A : SymmetrizableDatum I} (P : Parameters A k)

/-- Change dot coordinates by `μ` and distinct-colour crossings by `κ`.
The two ordered crossing scales enter symmetrically, so no symmetry assumption on `κ`
is needed, even at disconnected colours. -/
def rescale (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ) : Parameters A k where
  t i j h := κ i j h * κ j i h.symm * P.t i j h * (μ i)⁻¹ ^ edgeDegree A i j
  t_symm i j h hz := by
    have hz' := (A.isGeneralizedCartan.zero_comm i j).mp hz
    simp only [(edgeDegree_eq_zero_iff A h).2 hz,
      (edgeDegree_eq_zero_iff A h.symm).2 hz', pow_zero, mul_one]
    rw [P.t_symm i j h hz, mul_comm (κ i j h) (κ j i h.symm)]
  s i j h p q := (κ i j h : k) * (κ j i h.symm : k) * P.s i j h p q *
    ((μ i)⁻¹ : kˣ) ^ (p : ℕ) * ((μ j)⁻¹ : kˣ) ^ (q : ℕ)
  s_symm i j h p q := by
    rw [P.s_symm i j h p q]
    ring

@[simp]
theorem rescale_t (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ) (i j : I) (h : i ≠ j) :
    (P.rescale μ κ).t i j h =
      κ i j h * κ j i h.symm * P.t i j h * (μ i)⁻¹ ^ edgeDegree A i j := (rfl)

@[simp]
theorem rescale_s (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)
    (i j : I) (h : i ≠ j) (p q) :
    (P.rescale μ κ).s i j h p q =
      (κ i j h : k) * (κ j i h.symm : k) * P.s i j h p q *
        ((μ i)⁻¹ : kˣ) ^ (p : ℕ) * ((μ j)⁻¹ : kˣ) ^ (q : ℕ) := (rfl)

/-- Unit scales leave the parameter family unchanged. -/
@[simp]
theorem rescale_one : P.rescale (fun _ ↦ 1) (fun _ _ _ ↦ 1) = P := by
  ext <;> simp

/-- Successive changes of dot and crossing scales multiply the corresponding units. -/
theorem rescale_rescale (μ μ' : I → kˣ) (κ κ' : ∀ i j : I, i ≠ j → kˣ) :
    (P.rescale μ κ).rescale μ' κ' =
      P.rescale (fun i ↦ μ i * μ' i) (fun i j h ↦ κ i j h * κ' i j h) := by
  ext
  · simp only [rescale_t, mul_inv_rev, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow]
    ring
  · simp only [rescale_s, mul_inv_rev, Units.val_mul, mul_pow]
    ring

/-- Inverting all the scales undoes rescaling. -/
@[simp]
theorem rescale_rescale_inv (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ) :
    (P.rescale μ κ).rescale (fun i ↦ (μ i)⁻¹) (fun i j h ↦ (κ i j h)⁻¹) = P := by
  rw [rescale_rescale]
  simp

variable {P} in
/-- If `P` rescales to `P'`, then inverting all the scales rescales `P'` back to `P`. -/
theorem rescale_inv_of_rescale_eq {P' : Parameters A k} {μ : I → kˣ}
    {κ : ∀ i j : I, i ≠ j → kˣ} (h : P.rescale μ κ = P') :
    P'.rescale (fun i ↦ (μ i)⁻¹) (fun i j h ↦ (κ i j h)⁻¹) = P := by
  rw [← h, rescale_rescale_inv]

/-- Rescaling dots and crossings by units preserves homogeneity of the parameters. -/
theorem IsHomogeneous.rescale {P : Parameters A k} (hP : P.IsHomogeneous)
    (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ) : (P.rescale μ κ).IsHomogeneous := by
  rw [isHomogeneous_iff]
  intro i j h p q hw
  simp [hP.s_eq_zero i j h p q hw]

/-- Rescaling by units preserves and reflects homogeneity. -/
@[simp]
theorem isHomogeneous_rescale_iff (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ) :
    (P.rescale μ κ).IsHomogeneous ↔ P.IsHomogeneous := by
  refine ⟨fun h => ?_, fun h => h.rescale μ κ⟩
  simpa only [rescale_rescale_inv] using
    h.rescale (fun i => (μ i)⁻¹) (fun i j h => (κ i j h)⁻¹)

/-- Rescaling is an equivalence of parameter families, with inverse obtained by inverting
all dot and crossing scales. -/
def rescaleEquiv (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ) :
    Parameters A k ≃ Parameters A k where
  toFun P := P.rescale μ κ
  invFun P := P.rescale (fun i ↦ (μ i)⁻¹) (fun i j h ↦ (κ i j h)⁻¹)
  left_inv P := P.rescale_rescale_inv μ κ
  right_inv P := by
    simpa using P.rescale_rescale_inv (fun i ↦ (μ i)⁻¹) (fun i j h ↦ (κ i j h)⁻¹)

@[simp]
theorem rescaleEquiv_apply (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)
    (P : Parameters A k) : rescaleEquiv μ κ P = P.rescale μ κ := (rfl)

@[simp]
theorem rescaleEquiv_symm (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ) :
    (rescaleEquiv (A := A) μ κ).symm =
      rescaleEquiv (fun i ↦ (μ i)⁻¹) (fun i j h ↦ (κ i j h)⁻¹) := by
  ext P <;> rfl

/-- Parameter rescaling commutes with arbitrary changes of coefficient ring. -/
theorem map_rescale (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ) (f : k →+* k') :
    (P.rescale μ κ).map f = (P.map f).rescale
      (fun i ↦ Units.map f.toMonoidHom (μ i))
      (fun i j h ↦ Units.map f.toMonoidHom (κ i j h)) := by
  ext <;> simp [map_mul, map_pow]

/-- The quadratic polynomial after rescaling is a scalar multiple of the original
polynomial in the inverse dot coordinates. -/
theorem Q_rescale (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)
    {i j : I} (h : i ≠ j) :
    (P.rescale μ κ).Q i j = C ((κ i j h : k) * (κ j i h.symm : k)) *
      MvPolynomial.rescale ![(↑((μ i)⁻¹) : k), ↑((μ j)⁻¹)] (P.Q i j) := by
  classical
  by_cases hz : A.cartan i j = 0
  · simp [Q_of_cartan_eq_zero _ h hz, (edgeDegree_eq_zero_iff A h).2 hz,
      C_mul, mul_assoc]
  rw [Q_of_cartan_ne_zero _ h hz, Q_of_cartan_ne_zero _ h hz]
  have hsum :
      (∑ p : Fin (edgeDegree A i j), ∑ q : Fin (edgeDegree A j i),
        C ((P.rescale μ κ).s i j h p q) * X 0 ^ (p : ℕ) * X 1 ^ (q : ℕ)) =
      C ((κ i j h : k) * (κ j i h.symm : k)) *
        MvPolynomial.rescale ![(↑((μ i)⁻¹) : k), ↑((μ j)⁻¹)]
          (∑ p : Fin (edgeDegree A i j), ∑ q : Fin (edgeDegree A j i),
            C (P.s i j h p q) * X 0 ^ (p : ℕ) * X 1 ^ (q : ℕ)) := by
    simp only [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    simp only [rescale_s, map_mul, map_pow, algHom_C, algebraMap_eq, rescale_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    ring
  rw [hsum]
  simp only [rescale_t, Units.val_mul, Units.val_pow_eq_pow_val, map_add, map_mul,
    map_pow, algHom_C, algebraMap_eq, rescale_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  ring

/-- With trivial dot scales, rescaling multiplies each parameter polynomial of distinct colours by
the product of its two crossing scales. -/
theorem Q_rescale_one (κ : ∀ i j : I, i ≠ j → kˣ) {i j : I} (h : i ≠ j) :
    (P.rescale (fun _ ↦ 1) κ).Q i j = C ((κ i j h : k) * (κ j i h.symm : k)) * P.Q i j := by
  have hone : ![(((1 : kˣ)⁻¹ : kˣ) : k), (((1 : kˣ)⁻¹ : kˣ) : k)] = 1 := by
    ext r
    fin_cases r <;> simp
  rw [Q_rescale P _ κ h, hone, MvPolynomial.rescale_one, AlgHom.id_apply]

/-- Rescaling the new dot coordinates recovers the required multiple of `Q`.
This is the quadratic-relation identity for changing KLR generators. -/
theorem mvPolynomialRescale_Q_rescale (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)
    {i j : I} (h : i ≠ j) :
    MvPolynomial.rescale ![(μ i : k), (μ j : k)] ((P.rescale μ κ).Q i j) =
      C ((κ i j h : k) * (κ j i h.symm : k)) * P.Q i j := by
  rw [Q_rescale P μ κ h, map_mul, algHom_C]
  congr 1
  apply MvPolynomial.rescale_rescale_of_mul_eq_one
  intro r
  fin_cases r <;> simp

/-! ### Scaling by a family of units on unordered pairs -/

section Scale

variable (c : Sym2 I → kˣ)

/-- Multiply the parameter polynomial `Q i j` of each pair of distinct colours by the unit
`c s(i, j)`: the leading units and the lower coefficients of `Q i j` are all multiplied by it.
As `c` is a function of the unordered pair, `Q j i` remains the variable swap of `Q i j`; only the
values of `c` off the diagonal matter. -/
def scale : Parameters A k where
  t i j h := c s(i, j) * P.t i j h
  t_symm i j h hz := by rw [P.t_symm i j h hz, Sym2.eq_swap]
  s i j h p q := (c s(i, j) : k) * P.s i j h p q
  s_symm i j h p q := by rw [P.s_symm i j h p q, Sym2.eq_swap]

@[simp]
theorem scale_t (i j : I) (h : i ≠ j) : (P.scale c).t i j h = c s(i, j) * P.t i j h := (rfl)

@[simp]
theorem scale_s (i j : I) (h : i ≠ j) (p q) :
    (P.scale c).s i j h p q = (c s(i, j) : k) * P.s i j h p q := (rfl)

/-- Scaling by the constant unit `1` leaves the parameter family unchanged. -/
@[simp]
theorem scale_one : P.scale 1 = P := by
  ext <;> simp

/-- Successive scalings multiply the corresponding units. -/
theorem scale_scale (c' : Sym2 I → kˣ) : (P.scale c).scale c' = P.scale (c' * c) := by
  ext <;> simp [mul_assoc]

/-- A rescaling with trivial dot scales whose crossing scales satisfy
`κ i j * κ j i = c s(i, j)` is the scaling by `c`. -/
theorem rescale_eq_scale_of_mul_eq {κ : ∀ i j : I, i ≠ j → kˣ}
    (hκ : ∀ i j (h : i ≠ j), κ i j h * κ j i h.symm = c s(i, j)) :
    P.rescale (fun _ ↦ 1) κ = P.scale c := by
  ext i j h
  · simp [hκ i j h]
  · simp [← hκ i j h]

/-- **Scaling is a rescaling with trivial dot scales**: write `c s(i, j) = κ i j * κ j i`, putting
`c s(i, j)` on one orientation of each pair and `1` on the other. -/
theorem exists_rescale_eq_scale : ∃ κ, P.rescale (fun _ ↦ 1) κ = P.scale c :=
  have ⟨κ, hκ⟩ := TauCeti.exists_mul_swap_eq_of_symm (fun i j (_ : i ≠ j) ↦ c s(i, j))
    fun i j _ ↦ by rw [Sym2.eq_swap]
  ⟨κ, P.rescale_eq_scale_of_mul_eq c hκ⟩

/-- Scaling commutes with change of coefficient ring. -/
theorem map_scale (f : k →+* k') :
    (P.scale c).map f = (P.map f).scale (fun z ↦ Units.map f.toMonoidHom (c z)) := by
  ext <;> simp [map_mul]

/-- Scaling multiplies each parameter polynomial of distinct colours by its unit. -/
@[simp]
theorem Q_scale {i j : I} (h : i ≠ j) : (P.scale c).Q i j = C (c s(i, j) : k) * P.Q i j := by
  obtain ⟨κ, hκ⟩ := TauCeti.exists_mul_swap_eq_of_symm (fun i j (_ : i ≠ j) ↦ c s(i, j))
    fun i j _ ↦ by rw [Sym2.eq_swap]
  rw [← P.rescale_eq_scale_of_mul_eq c hκ, Q_rescale_one P κ h, ← Units.val_mul, hκ]

end Scale

/-! ### Brundan's primed parameters -/

/-- **Brundan's primed parameters**, with leading units `t' i j = (t j i)⁻¹` and lower coefficients
`s' i j ^ (p q) = (t i j)⁻¹ (t j i)⁻¹ s j i ^ (q p)` (`primed_s_eq_s_swap`). Their parameter
polynomials are `Q' i j = (t i j * t j i)⁻¹ Q i j` (`Q_primed`). -/
def primed : Parameters A k where
  t i j h := (P.t j i h.symm)⁻¹
  t_symm i j h hz := by rw [P.t_symm j i h.symm ((A.isGeneralizedCartan.zero_comm i j).mp hz)]
  s i j h p q := ((P.t i j h * P.t j i h.symm)⁻¹ : kˣ) * P.s i j h p q
  s_symm i j h p q := by rw [P.s_symm i j h p q, mul_comm (P.t i j h)]

@[simp]
theorem primed_t (i j : I) (h : i ≠ j) : P.primed.t i j h = (P.t j i h.symm)⁻¹ := (rfl)

@[simp]
theorem primed_s (i j : I) (h : i ≠ j) (p q) :
    P.primed.s i j h p q = ((P.t i j h * P.t j i h.symm)⁻¹ : kˣ) * P.s i j h p q := (rfl)

/-- Brundan's formula for the primed lower coefficients, with the colours and exponents
exchanged on the right. -/
theorem primed_s_eq_s_swap (i j : I) (h : i ≠ j) (p q) :
    P.primed.s i j h p q = ((P.t i j h)⁻¹ * (P.t j i h.symm)⁻¹ : kˣ) * P.s j i h.symm q p := by
  rw [primed_s, P.s_symm i j h p q, mul_inv_rev, mul_comm (P.t j i h.symm)⁻¹]

/-- Brundan's primed family is a symmetric scaling. The factor on a diagonal pair can be
chosen to be `1`, since the parameter polynomials there are zero. -/
theorem exists_scale_eq_primed : ∃ c : Sym2 I → kˣ, P.scale c = P.primed := by
  classical
  let c (i j : I) : kˣ := if h : i ≠ j then (P.t i j h * P.t j i h.symm)⁻¹ else 1
  have hc : ∀ i j, c i j = c j i := by
    intro i j
    by_cases h : i = j
    · subst j; rfl
    · simp [c, h, Ne.symm h, mul_comm]
  refine ⟨Sym2.lift ⟨c, hc⟩, ?_⟩
  ext i j h <;> simp [Sym2.lift_mk, c, h]

/-- **Brundan's primed parameters are a rescaling of `P`**, with trivial dot scales and the
crossing scales `κ i j = (t i j)⁻¹`. -/
theorem rescale_inv_t_eq_primed :
    P.rescale (fun _ ↦ 1) (fun i j h ↦ (P.t i j h)⁻¹) = P.primed := by
  ext i j h
  · simp
  · simp [mul_inv_rev, mul_comm]

/-- The primed parameter polynomials are `Q' i j = (t i j * t j i)⁻¹ Q i j`. -/
@[simp]
theorem Q_primed {i j : I} (h : i ≠ j) :
    P.primed.Q i j = C (((P.t i j h * P.t j i h.symm)⁻¹ : kˣ) : k) * P.Q i j := by
  rw [← rescale_inv_t_eq_primed, Q_rescale_one P _ h, ← Units.val_mul, ← mul_inv_rev,
    mul_comm (P.t j i h.symm)]

/-- Priming is an involution. -/
@[simp]
theorem primed_primed : P.primed.primed = P := by
  ext i j h
  · simp
  · simp [← mul_assoc, ← Units.val_mul, mul_comm (P.t i j h)]

/-- Priming commutes with change of coefficient ring. -/
theorem map_primed (f : k →+* k') : P.primed.map f = (P.map f).primed := by
  ext <;> simp

end TauCeti.KLR.Parameters
