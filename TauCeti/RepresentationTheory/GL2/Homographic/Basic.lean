/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Tactic.Module
import TauCeti.Algebra.Group.Units.Hom

/-!
# Operators that transform by homographies under `GL₂`

Let `GL₂(R)` act on functions on a space with coordinate `z` by `(g f)(z) = f(g⁻¹ z)`, and let `δ`
be multiplication by `z`. For `g = !![a, b; c, d]`, conjugating `δ` by `g` gives multiplication by
`g⁻¹ z = (d z - b) / (a - c z)`, that is

`(g δ g⁻¹) (a - c δ) = d δ - b`.

This file studies an arbitrary element `δ` of an `R`-algebra `A` that satisfies this identity for a
homomorphism `ρ : GL₂(R) →* A`. Taking for `A` the linear endomorphisms of a module makes `ρ` a
representation, and taking the continuous linear endomorphisms of a topological module makes every
inverse below continuous. The motivating example is the coordinate operator `∂` of Dospinescu and
Le Bras. It acts on the strong dual of `Π(V)^an / π`, where `Π(V)^an` are the locally analytic
vectors of the representation attached to `V` by the `p`-adic local Langlands correspondence and `π`
is a smooth representation contained in them, so no underlying space of functions is given in
advance.

Although the defining identity does not mention inverses, it forces `a - c δ` to be a unit for every
`g`: the identity at `g` gives a left inverse and the identity at `g⁻¹` a right one. In particular
`δ` has empty spectrum over `R`. The units `a - c δ` form a cocycle for the conjugation action of
`GL₂(R)`, the automorphy factor of the coordinate. In contrast with
`TauCeti.AutomorphicBundles.AutomorphyFactor`, there are no points at which to evaluate it: the
group acts on the algebra in which the factor takes its values.

## Main definitions

* `Matrix.GeneralLinearGroup.homographicDenom`: the element `a - c δ`.
* `MonoidHom.IsHomographic`: `δ` transforms by homographies under `ρ`.
* `MonoidHom.IsHomographic.homographicUnit`: the unit `a - c δ`.

## Main results

* `MonoidHom.IsHomographic.homographicUnit_mul`: the cocycle law for `a - c δ`.
* `MonoidHom.IsHomographic.conj_eq`: `g δ g⁻¹ = (d δ - b) (a - c δ)⁻¹`.
* `MonoidHom.IsHomographic.spectrum_eq_empty`: `δ` has empty spectrum.
* `MonoidHom.isHomographic_iff`: over a semilocal ring, it is enough to check the unipotent and
  diagonal matrices and the Weyl element.

## References

* G. Dospinescu and A.-C. Le Bras, *Revêtements du demi-plan de Drinfeld et correspondance de
  Langlands `p`-adique*, Ann. of Math. 186 (2017), Proposition 9.6, Théorème 9.7 and Lemme 9.8.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- For `g = !![a, b; c, d]`, the element `a - c δ` of an algebra: the denominator of the
homography `g⁻¹ δ = (d δ - b) / (a - c δ)`. -/
def homographicDenom (g : GL (Fin 2) R) (δ : A) : A :=
  algebraMap R A (g 0 0) - g 1 0 • δ

theorem homographicDenom_def (g : GL (Fin 2) R) (δ : A) :
    g.homographicDenom δ = algebraMap R A (g 0 0) - g 1 0 • δ :=
  (rfl)

/-- For an upper triangular matrix the denominator is the upper-left entry. -/
theorem homographicDenom_of_apply_one_zero_eq_zero {g : GL (Fin 2) R} (hg : g 1 0 = 0) (δ : A) :
    g.homographicDenom δ = algebraMap R A (g 0 0) := by
  simp [homographicDenom_def, hg]

@[simp]
theorem homographicDenom_one (δ : A) : (1 : GL (Fin 2) R).homographicDenom δ = 1 := by
  simp [homographicDenom_def]

@[simp]
theorem homographicDenom_scalar (a : Rˣ) (δ : A) :
    (scalar (Fin 2) a).homographicDenom δ = algebraMap R A a := by
  simp [homographicDenom_def]

@[simp]
theorem homographicDenom_gl2WeylElement (δ : A) :
    (TauCeti.GL2WeylElement R).homographicDenom δ = -δ := by
  simp [homographicDenom_def]

/-- Algebra homomorphisms carry denominators to denominators. -/
@[simp]
theorem map_homographicDenom {B F : Type*} [Ring B] [Algebra R B] [FunLike F A B]
    [AlgHomClass F R A B] (f : F) (g : GL (Fin 2) R) (δ : A) :
    f (g.homographicDenom δ) = g.homographicDenom (f δ) := by
  simp [homographicDenom_def, AlgHomClass.commutes]

/-- An element commuting with `δ` commutes with `a - c δ`. -/
theorem _root_.Commute.homographicDenom_right {x δ : A} (h : Commute x δ) (g : GL (Fin 2) R) :
    Commute x (g.homographicDenom δ) :=
  (Algebra.commute_algebraMap_right _ _).sub_right (h.smul_right _)

/-- If `[δ, u] = 1`, then the commutator of `u` with the denominator `a - c δ` is `c`. -/
theorem mul_homographicDenom {δ u : A} (h : δ * u - u * δ = 1) (g : GL (Fin 2) R) :
    u * g.homographicDenom δ = g.homographicDenom δ * u + algebraMap R A (g 1 0) := by
  rw [homographicDenom_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    sub_eq_iff_eq_add'.1 h, ← Algebra.commutes, smul_add, ← Algebra.algebraMap_eq_smul_one]
  abel

end Matrix.GeneralLinearGroup

namespace MonoidHom

section CommRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- An element `δ` of an `R`-algebra `A` **transforms by homographies** under
`ρ : GL₂(R) →* A` when `(g δ g⁻¹) (a - c δ) = d δ - b` for every `g = !![a, b; c, d]`. This is the
transformation law of multiplication by the coordinate `z` for the action
`(g f)(z) = f(g⁻¹ z)`. -/
structure IsHomographic (ρ : GL (Fin 2) R →* A) (δ : A) : Prop where
  /-- The homographic identity, with the denominator cleared. -/
  conj_mul_homographicDenom (g : GL (Fin 2) R) :
    ρ g * δ * ρ g⁻¹ * g.homographicDenom δ = g 1 1 • δ - algebraMap R A (g 0 1)

variable {ρ : GL (Fin 2) R →* A} {δ : A}

private theorem conj_homographicDenom (g g' : GL (Fin 2) R) :
    ρ g * g'.homographicDenom δ * ρ g⁻¹ = g'.homographicDenom (ρ g * δ * ρ g⁻¹) := by
  simpa [ConjAct.units_smul_def, -map_homographicDenom] using map_homographicDenom
    (MulSemiringAction.toAlgEquiv R A (ConjAct.toConjAct (ρ.toHomUnits g))) g' δ

/-- The cocycle law needs the homographic identity only at the left factor. -/
private theorem homographicDenom_mul_aux {g : GL (Fin 2) R}
    (hg : ρ g * δ * ρ g⁻¹ * g.homographicDenom δ = g 1 1 • δ - algebraMap R A (g 0 1))
    (g' : GL (Fin 2) R) :
    (g * g').homographicDenom δ =
      ρ g * g'.homographicDenom δ * ρ g⁻¹ * g.homographicDenom δ := by
  rw [conj_homographicDenom, homographicDenom_def g', sub_mul, smul_mul_assoc, hg]
  simp only [homographicDenom_def, coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  module

/-- The matrices at which the homographic identity holds are closed under multiplication. -/
private theorem conj_mul_homographicDenom_mul {g g' : GL (Fin 2) R}
    (hg : ρ g * δ * ρ g⁻¹ * g.homographicDenom δ = g 1 1 • δ - algebraMap R A (g 0 1))
    (hg' : ρ g' * δ * ρ g'⁻¹ * g'.homographicDenom δ = g' 1 1 • δ - algebraMap R A (g' 0 1)) :
    ρ (g * g') * δ * ρ (g * g')⁻¹ * (g * g').homographicDenom δ =
      (g * g') 1 1 • δ - algebraMap R A ((g * g') 0 1) := by
  have h : ρ g⁻¹ * ρ g = 1 := map_mul_eq_one ρ (inv_mul_cancel g)
  have h' : ρ g * ρ g⁻¹ = 1 := map_mul_eq_one ρ (mul_inv_cancel g)
  calc
    _ = ρ g * (ρ g' * δ * ρ g'⁻¹ * (ρ g⁻¹ * ρ g) * g'.homographicDenom δ) * ρ g⁻¹ *
        g.homographicDenom δ := by
      rw [homographicDenom_mul_aux hg]
      simp only [_root_.mul_inv_rev, map_mul, mul_assoc]
    _ = g' 1 1 • (ρ g * δ * ρ g⁻¹ * g.homographicDenom δ) -
        g' 0 1 • (ρ g * ρ g⁻¹ * g.homographicDenom δ) := by
      rw [h, mul_one, hg']
      simp only [Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        mul_one]
    _ = _ := by
      rw [hg, h']
      simp only [homographicDenom_def, coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Algebra.algebraMap_eq_smul_one, one_mul]
      module

namespace IsHomographic

/-- The homographic law is preserved by algebra homomorphisms. For the conjugation by a linear
equivalence it transports the law between isomorphic modules. -/
theorem map {B : Type*} [Ring B] [Algebra R B] (h : ρ.IsHomographic δ) (f : A →ₐ[R] B) :
    ((f : A →* B).comp ρ).IsHomographic (f δ) where
  conj_mul_homographicDenom g := by
    simpa using congrArg f (h.conj_mul_homographicDenom g)

variable (h : ρ.IsHomographic δ)
include h

/-- The cocycle law of the denominators `a - c δ`. -/
theorem homographicDenom_mul (g g' : GL (Fin 2) R) :
    (g * g').homographicDenom δ =
      ρ g * g'.homographicDenom δ * ρ g⁻¹ * g.homographicDenom δ :=
  homographicDenom_mul_aux (h.conj_mul_homographicDenom g) g'

/-- The unit `a - c δ`, for `g = !![a, b; c, d]`. Its inverse is the conjugate by `g` of the
denominator of `g⁻¹`. -/
def homographicUnit (g : GL (Fin 2) R) : Aˣ where
  val := g.homographicDenom δ
  inv := ρ g * g⁻¹.homographicDenom δ * ρ g⁻¹
  val_inv := by
    -- Conjugate the cocycle law for `g⁻¹ * g = 1` by `g`.
    have h₁ : ρ g * ρ g⁻¹ = 1 := map_mul_eq_one ρ (mul_inv_cancel g)
    have h₂ := h.homographicDenom_mul g⁻¹ g
    rw [inv_mul_cancel, homographicDenom_one, inv_inv] at h₂
    calc
      _ = ρ g * ρ g⁻¹ * (g.homographicDenom δ * (ρ g * g⁻¹.homographicDenom δ * ρ g⁻¹)) := by
        rw [h₁, one_mul]
      _ = ρ g * (ρ g⁻¹ * g.homographicDenom δ * ρ g * g⁻¹.homographicDenom δ) * ρ g⁻¹ := by
        simp only [mul_assoc]
      _ = 1 := by rw [← h₂, mul_one, h₁]
  inv_val := by rw [← h.homographicDenom_mul, mul_inv_cancel, homographicDenom_one]

@[simp]
theorem val_homographicUnit (g : GL (Fin 2) R) :
    (h.homographicUnit g : A) = g.homographicDenom δ :=
  (rfl)

theorem val_inv_homographicUnit (g : GL (Fin 2) R) :
    (↑(h.homographicUnit g)⁻¹ : A) = ρ g * g⁻¹.homographicDenom δ * ρ g⁻¹ :=
  (rfl)

/-- The element `a - c δ` is a unit for every `!![a, b; c, d]` in `GL₂(R)`. -/
theorem isUnit_homographicDenom (g : GL (Fin 2) R) : IsUnit (g.homographicDenom δ) :=
  (h.homographicUnit g).isUnit

@[simp]
theorem homographicUnit_one : h.homographicUnit 1 = 1 :=
  Units.ext (by simp)

/-- The cocycle law of the units `a - c δ` for the conjugation action of `GL₂(R)`. -/
theorem homographicUnit_mul (g g' : GL (Fin 2) R) :
    h.homographicUnit (g * g') =
      ρ.toHomUnits g * h.homographicUnit g' * (ρ.toHomUnits g)⁻¹ * h.homographicUnit g :=
  Units.ext <| by
    simpa using h.homographicDenom_mul g g'

/-- **The conjugate of `δ` is its homography**: `g δ g⁻¹ = (d δ - b) (a - c δ)⁻¹`. -/
theorem conj_eq (g : GL (Fin 2) R) :
    ρ g * δ * ρ g⁻¹ =
      (g 1 1 • δ - algebraMap R A (g 0 1)) * ↑(h.homographicUnit g)⁻¹ := by
  rw [Units.eq_mul_inv_iff_mul_eq, val_homographicUnit, h.conj_mul_homographicDenom]

/-- The conjugates of `δ` commute with `δ`. -/
theorem commute_conj (g : GL (Fin 2) R) : Commute (ρ g * δ * ρ g⁻¹) δ := by
  rw [h.conj_eq]
  refine .mul_left ((Commute.refl δ).smul_left _ |>.sub_left (Algebra.commute_algebraMap_left _ _))
    (Commute.units_inv_left ?_)
  exact ((Commute.refl δ).homographicDenom_right g).symm

/-- The homographic identity with the denominator on the left. -/
theorem homographicDenom_mul_conj (g : GL (Fin 2) R) :
    g.homographicDenom δ * (ρ g * δ * ρ g⁻¹) = g 1 1 • δ - algebraMap R A (g 0 1) := by
  rw [← h.conj_mul_homographicDenom, ((h.commute_conj g).homographicDenom_right g).eq]

/-- The two factors in the cocycle law commute. -/
theorem commute_conj_homographicUnit (g g' : GL (Fin 2) R) :
    Commute (ρ.toHomUnits g * h.homographicUnit g' * (ρ.toHomUnits g)⁻¹)
      (h.homographicUnit g) := by
  rw [← Commute.units_val_iff]
  simpa [conj_homographicDenom] using
    ((h.commute_conj g).homographicDenom_right g).symm.homographicDenom_right g' |>.symm

/-- **An element transforming by homographies has empty spectrum**: `x - δ` is the denominator of
`!![x, -1; 1, 0]`. -/
theorem spectrum_eq_empty : spectrum R δ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x ↦ ?_
  rw [spectrum.notMem_iff]
  simpa [homographicDenom_def] using
    h.isUnit_homographicDenom (GeneralLinearGroup.mk'' !![x, -1; 1, 0] (by simp))

end IsHomographic

end CommRing

section Semilocal

variable {R A : Type*} [CommRing R] [Finite (MaximalSpectrum R)] [Ring A] [Algebra R A]
  {ρ : GL (Fin 2) R →* A} {δ : A}

/-- **The homographic law can be checked on Bruhat generators.** Over a semilocal ring, `δ`
transforms by homographies as soon as `!![1, b; 0, 1]` conjugates `δ` to `δ - b`, the matrix
`!![a, 0; 0, d]` conjugates it to `a⁻¹ d δ`, and `!![0, 1; 1, 0]` conjugates it to a left inverse of
`δ`. -/
theorem isHomographic_iff :
    ρ.IsHomographic δ ↔
      (∀ b, ρ (upperRightHom b) * δ * ρ (upperRightHom b)⁻¹ = δ - algebraMap R A b) ∧
      (∀ a d : Rˣ, ρ (TauCeti.GL2Borel.mk a d 0) * δ * ρ (TauCeti.GL2Borel.mk a d 0)⁻¹ =
        ((a⁻¹ * d : Rˣ) : R) • δ) ∧
      ρ (TauCeti.GL2WeylElement R) * δ * ρ (TauCeti.GL2WeylElement R) * δ = 1 := by
  refine ⟨fun h ↦ ⟨fun b ↦ ?_, fun a d ↦ ?_, ?_⟩, fun ⟨hu, hd, hw⟩ ↦ ⟨fun g ↦ ?_⟩⟩
  · simpa [homographicDenom_def] using h.conj_mul_homographicDenom (upperRightHom b)
  · have hJ := h.conj_mul_homographicDenom (TauCeti.GL2Borel.mk a d 0)
    simp only [homographicDenom_def, TauCeti.GL2Borel.coe_mk, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, zero_smul, sub_zero, map_zero] at hJ
    rw [← Algebra.commutes, ← Algebra.smul_def] at hJ
    rw [Units.val_mul, mul_smul, ← hJ, smul_smul, Units.inv_mul, one_smul]
  · simpa using h.conj_mul_homographicDenom (TauCeti.GL2WeylElement R)
  induction g using TauCeti.GL2Borel.bruhat_induction with
  | upperRightHom b => rw [hu, homographicDenom_def]; simp
  | diagonal a d =>
    rw [hd, homographicDenom_of_apply_one_zero_eq_zero (by simp), ← Algebra.commutes,
      ← Algebra.smul_def, smul_smul]
    simp
  | weyl => simpa using hw
  | mul g g' hg hg' => exact conj_mul_homographicDenom_mul hg hg'

end Semilocal

end MonoidHom
