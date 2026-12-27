/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import TauCeti.RepresentationTheory.GL2.Homographic.Basic
import TauCeti.Algebra.Group.Units.Hom
import TauCeti.Algebra.Ring.Commutator.Bol

/-!
# Integral weight twists and the derivative of a homographic coordinate

Let `δ` transform by homographies under `ρ : GL₂(R) →* A` (`MonoidHom.IsHomographic`). For every
integer `k` the formula

`g ⋆ₖ v = (a - c δ)^(-k) (g v)`, for `g = !![a, b; c, d]`,

is again an action of `GL₂(R)`, the *twist of weight `k`*: the powers of `a - c δ` are crossed
cocycles for the conjugation action, and the twist is the homomorphism attached to one of them
(`TauCeti.CrossedCocycle.toMonoidHom`). When `δ` is multiplication by the
coordinate `z` on functions with `(g f)(z) = f(g⁻¹ z)`, this is the automorphic action of weight
`k` on functions of `z`.

An element `u` is a *homographic derivative* for `δ` when `[δ, u] = 1` and
`g u g⁻¹ = (det g)⁻¹ (a - c δ)² u`. This is the behaviour of `u = -d/dz`, the action of the
upper nilpotent of `gl₂` on functions of `z`. Bol's identity then says that `u^(n + 1)` intertwines
the twist of weight `-n` with the twist of weight `n + 2` tensored with `det^(n + 1)`. For `n = 0`
it is the equivariance of the exterior derivative from functions to differentials, on which
`g (f dz) = det g · (a - c z)^(-2) (g f) dz`.

## Main definitions

* `MonoidHom.IsHomographic.homographicCocycle`: the crossed cocycle `g ↦ (a - c δ)^k`.
* `MonoidHom.IsHomographic.weightTwist`: the twist of `ρ` of weight `k`.
* `MonoidHom.IsHomographicDeriv`: `u` transforms like the derivative `-d/dz`.

## Main results

* `MonoidHom.IsHomographic.isHomographic_weightTwist` and
  `MonoidHom.IsHomographic.weightTwist_weightTwist`: `δ` still transforms by homographies under a
  twist, and weights add.
* `MonoidHom.isHomographicDeriv_iff`: over a local ring, the law for `u` can be checked on the
  unipotent and diagonal matrices and the Weyl element.
* `MonoidHom.IsHomographicDeriv.pow_succ_mul_weightTwist`: Bol's identity.

## References

* G. Dospinescu and A.-C. Le Bras, *Revêtements du demi-plan de Drinfeld et correspondance de
  Langlands `p`-adique*, Ann. of Math. 186 (2017), Lemme 9.8 and Remarque 11.12.
* P. Colmez, *Correspondance de Langlands locale `p`-adique et changement de poids*, J. Eur. Math.
  Soc. 21 (2019), Théorème 0.8.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace MonoidHom

section CommRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {ρ : GL (Fin 2) R →* A} {δ : A}

namespace IsHomographic

/-- The powers `g ↦ (a - c δ)^k`, for `g = !![a, b; c, d]`, form a crossed cocycle for the
conjugation action of `GL₂(R)` on the units of `A`. For `k = 1` the two factors in the cocycle law
commute, so the law holds for every power, although the units of `A` need not commute. -/
def homographicCocycle (h : ρ.IsHomographic δ) (k : ℤ) :
    TauCeti.CrossedCocycle (MulAut.conj.comp ρ.toHomUnits) where
  toFun g := h.homographicUnit g ^ k
  map_mul' g g' := by
    have hc := h.commute_conj_homographicUnit g g'
    rw [h.homographicUnit_mul, hc.eq, hc.symm.mul_zpow, conj_zpow, comp_apply, MulAut.conj_apply]

@[simp]
theorem homographicCocycle_apply (h : ρ.IsHomographic δ) (k : ℤ) (g : GL (Fin 2) R) :
    h.homographicCocycle k g = h.homographicUnit g ^ k :=
  (rfl)

/-- **The twist of weight `k`** of a homomorphism `ρ : GL₂(R) →* A` under which `δ` transforms by
homographies: `g = !![a, b; c, d]` is sent to `(a - c δ)^(-k) ρ(g)`. -/
def weightTwist (h : ρ.IsHomographic δ) (k : ℤ) : GL (Fin 2) R →* A :=
  (h.homographicCocycle (-k)).toMonoidHom (Units.coeHom A) ρ fun g u ↦ by
    simp [mul_assoc, ← map_mul]

theorem weightTwist_apply (h : ρ.IsHomographic δ) (k : ℤ) (g : GL (Fin 2) R) :
    h.weightTwist k g = ↑(h.homographicUnit g ^ (-k)) * ρ g :=
  (TauCeti.CrossedCocycle.toMonoidHom_apply ..).trans <| by
    rw [homographicCocycle_apply, Units.coeHom_apply]

/-- The twist of weight zero is the original homomorphism. -/
@[simp]
theorem weightTwist_zero (h : ρ.IsHomographic δ) : h.weightTwist 0 = ρ :=
  MonoidHom.ext fun g ↦ by simp [weightTwist_apply]

/-- A scalar matrix `a` acts on the twist of weight `k` by `a^(-k)` times its original action. -/
theorem weightTwist_scalar (h : ρ.IsHomographic δ) (k : ℤ) (a : Rˣ) :
    h.weightTwist k (scalar (Fin 2) a) = (a ^ (-k)) • ρ (scalar (Fin 2) a) := by
  have ha : h.homographicUnit (scalar (Fin 2) a) = Units.map (algebraMap R A) a :=
    Units.ext (by simp)
  rw [weightTwist_apply, ha, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass, ← Algebra.smul_def,
    Units.smul_def]

private theorem weightTwist_inv (h : ρ.IsHomographic δ) (k : ℤ) (g : GL (Fin 2) R) :
    h.weightTwist k g⁻¹ = ρ g⁻¹ * ↑(h.homographicUnit g ^ k) := by
  refine left_inv_eq_right_inv (a := h.weightTwist k g) (by rw [← map_mul, inv_mul_cancel, map_one])
    ?_
  have hg : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [weightTwist_apply, mul_assoc, ← mul_assoc (ρ g), hg, one_mul, ← Units.val_mul,
    ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one]

/-- Conjugation of `δ` is the same for a twist as for the original homomorphism, so `δ` transforms
by homographies under every twist. -/
theorem isHomographic_weightTwist (h : ρ.IsHomographic δ) (k : ℤ) :
    (h.weightTwist k).IsHomographic δ where
  conj_mul_homographicDenom g := by
    have hc : Commute (ρ g * δ * ρ g⁻¹) ↑(h.homographicUnit g ^ k) :=
      .units_zpow_right (h.val_homographicUnit g ▸ (h.commute_conj g).homographicDenom_right g) k
    rw [← h.conj_mul_homographicDenom g, weightTwist_inv, weightTwist_apply]
    congr 1
    calc
      _ = ↑(h.homographicUnit g ^ (-k)) * (ρ g * δ * ρ g⁻¹ * ↑(h.homographicUnit g ^ k)) := by
        simp only [mul_assoc]
      _ = _ := by
        rw [hc.eq, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero,
          Units.val_one, one_mul]

@[simp]
theorem homographicUnit_weightTwist (h : ρ.IsHomographic δ) (k : ℤ) (g : GL (Fin 2) R) :
    (h.isHomographic_weightTwist k).homographicUnit g = h.homographicUnit g :=
  Units.ext (by simp)

/-- **Weights add**: twisting by `k` and then by `l` is twisting by `k + l`. -/
@[simp]
theorem weightTwist_weightTwist (h : ρ.IsHomographic δ) (k l : ℤ) :
    (h.isHomographic_weightTwist k).weightTwist l = h.weightTwist (k + l) :=
  MonoidHom.ext fun g ↦ by
    rw [weightTwist_apply, homographicUnit_weightTwist, weightTwist_apply, weightTwist_apply,
      ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, neg_add, add_comm (-k)]

/-- Algebra homomorphisms carry twists to twists of the same weight. -/
theorem map_weightTwist {B : Type*} [Ring B] [Algebra R B] (h : ρ.IsHomographic δ)
    (f : A →ₐ[R] B) (k : ℤ) (g : GL (Fin 2) R) :
    f (h.weightTwist k g) = (h.map f).weightTwist k g := by
  have hu : Units.map (f : A →* B) (h.homographicUnit g) = (h.map f).homographicUnit g :=
    Units.ext (by simp)
  rw [weightTwist_apply, weightTwist_apply, ← hu, ← map_zpow, map_mul, Units.coe_map,
    MonoidHom.comp_apply, MonoidHom.coe_ofClass]

end IsHomographic

/-- An element `u` is a **homographic derivative** for `δ` under `ρ : GL₂(R) →* A` when
`δ u - u δ = 1` and `g u g⁻¹ = (det g)⁻¹ (a - c δ)² u` for every `g = !![a, b; c, d]`. This is how
`u = -d/dz` transforms when `δ` is multiplication by the coordinate `z` and
`(g f)(z) = f(g⁻¹ z)`. -/
structure IsHomographicDeriv (ρ : GL (Fin 2) R →* A) (δ u : A) : Prop where
  /-- The canonical commutation relation. -/
  mul_sub_mul_eq_one : δ * u - u * δ = 1
  /-- The transformation law of a vector field in one coordinate. -/
  conj_eq (g : GL (Fin 2) R) :
    ρ g * u * ρ g⁻¹ = (det g)⁻¹ • (g.homographicDenom δ ^ 2 * u)

variable {u : A}

/-- The matrices at which the law of a homographic derivative holds are closed under
multiplication. -/
private theorem conj_eq_mul (h : ρ.IsHomographic δ) {g g' : GL (Fin 2) R}
    (hg : ρ g * u * ρ g⁻¹ = (det g)⁻¹ • (g.homographicDenom δ ^ 2 * u))
    (hg' : ρ g' * u * ρ g'⁻¹ = (det g')⁻¹ • (g'.homographicDenom δ ^ 2 * u)) :
    ρ (g * g') * u * ρ (g * g')⁻¹ =
      (det (g * g'))⁻¹ • ((g * g').homographicDenom δ ^ 2 * u) := by
  rw [conj_eq_iff_semiconjBy] at hg hg' ⊢
  set y := ρ g * g'.homographicDenom δ * ρ g⁻¹ with hy
  have hc : Commute y (g.homographicDenom δ) := by
    simpa [conj_eq_iff_semiconjBy, ← Commute.units_val_iff, ← map_inv, hy] using
      h.commute_conj_homographicUnit g g'
  have hyd : SemiconjBy (ρ g) (g'.homographicDenom δ) y := conj_eq_iff_semiconjBy.1 rfl
  rw [map_mul, map_mul, h.homographicDenom_mul, ← hy, hc.mul_pow, mul_inv, mul_comm (det g)⁻¹,
    mul_smul, mul_assoc, ← mul_smul_comm]
  refine SemiconjBy.mul_left ?_ hg'
  rw [SemiconjBy, mul_smul_comm, ((hyd.pow_right 2).mul_right hg).eq, smul_mul_assoc]

namespace IsHomographicDeriv

/-- The law of a homographic derivative is preserved by algebra homomorphisms. -/
theorem map {B : Type*} [Ring B] [Algebra R B] (hu : ρ.IsHomographicDeriv δ u) (f : A →ₐ[R] B) :
    ((f : A →* B).comp ρ).IsHomographicDeriv (f δ) (f u) where
  mul_sub_mul_eq_one := by simpa using congrArg f hu.mul_sub_mul_eq_one
  conj_eq g := by simpa [Units.smul_def] using congrArg f (hu.conj_eq g)

/-- **Bol's identity.** The power `u^(n + 1)` intertwines the twist of weight `-n` with the twist of
weight `n + 2` multiplied by `det^(n + 1)`. -/
theorem pow_succ_mul_weightTwist (hu : ρ.IsHomographicDeriv δ u) (h : ρ.IsHomographic δ) (n : ℕ)
    (g : GL (Fin 2) R) :
    u ^ (n + 1) * h.weightTwist (-n) g =
      det g ^ (n + 1) • (h.weightTwist (n + 2) g * u ^ (n + 1)) := by
  -- Move `ρ g` past `u ^ (n + 1)` by the transformation law, then apply the ring identity.
  have hpow : ρ g * u ^ (n + 1) = (det g ^ (n + 1))⁻¹ •
      (g.homographicDenom δ ^ (n + 2) * u ^ (n + 1) * g.homographicDenom δ ^ n * ρ g) := by
    have hs := conj_eq_iff_semiconjBy.1 (hu.conj_eq g)
    rw [(hs.pow_right (n + 1)).eq, smul_pow, inv_pow, smul_mul_assoc,
      TauCeti.Associative.sq_mul_pow_succ_eq_of_commutator_eq
        (mul_homographicDenom hu.mul_sub_mul_eq_one g)
        (Algebra.commute_algebraMap_right _ _) (Algebra.commute_algebraMap_right _ _)]
  have hJ : (↑(h.homographicUnit g ^ (-((n : ℤ) + 2))) : A) * g.homographicDenom δ ^ (n + 2) =
      1 := by
    rw [← h.val_homographicUnit, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← _root_.zpow_add]
    simp
  rw [IsHomographic.weightTwist_apply, IsHomographic.weightTwist_apply, mul_assoc, hpow,
    mul_smul_comm, smul_inv_smul, neg_neg, zpow_natCast, Units.val_pow_eq_pow_val,
    h.val_homographicUnit]
  simp only [← mul_assoc, hJ, one_mul]

end IsHomographicDeriv

end CommRing

section LocalRing

variable {R A : Type*} [CommRing R] [IsLocalRing R] [Ring A] [Algebra R A]
  {ρ : GL (Fin 2) R →* A} {δ u : A}

/-- **The law of a homographic derivative can be checked on Bruhat generators.** Over a local
ring, for `δ` transforming by homographies, `u` is a homographic derivative as soon as
`[δ, u] = 1`, the matrices `!![1, b; 0, 1]` commute with `u`, the matrix `!![a, 0; 0, d]`
conjugates `u` to `a d⁻¹ u`, and `!![0, 1; 1, 0]` conjugates it to `-δ² u`. -/
theorem isHomographicDeriv_iff (h : ρ.IsHomographic δ) :
    ρ.IsHomographicDeriv δ u ↔
      δ * u - u * δ = 1 ∧
      (∀ b, ρ (upperRightHom b) * u * ρ (upperRightHom b)⁻¹ = u) ∧
      (∀ a d : Rˣ, ρ (TauCeti.GL2Borel.mk a d 0) * u * ρ (TauCeti.GL2Borel.mk a d 0)⁻¹ =
        ((a * d⁻¹ : Rˣ) : R) • u) ∧
      ρ (TauCeti.GL2WeylElement R) * u * ρ (TauCeti.GL2WeylElement R) = -(δ ^ 2 * u) := by
  have hdu (b : R) : det (upperRightHom b) = 1 := Units.ext (by simp)
  have hdw : det (TauCeti.GL2WeylElement R) = -1 := Units.ext (by simp)
  have hdd (a d : Rˣ) : (det (TauCeti.GL2Borel.mk a d 0))⁻¹ •
      (algebraMap R A (TauCeti.GL2Borel.mk a d 0 0 0) ^ 2 * u) = ((a * d⁻¹ : Rˣ) : R) • u := by
    rw [TauCeti.GL2Borel.det_mk, ← map_pow, ← Algebra.smul_def, Units.smul_def, smul_smul]
    congr 1
    simp [pow_two, mul_assoc, mul_comm]
  refine ⟨fun hu ↦ ⟨hu.mul_sub_mul_eq_one, fun b ↦ ?_, fun a d ↦ ?_, ?_⟩,
    fun ⟨hδ, hu, hd, hw⟩ ↦ ⟨hδ, fun g ↦ ?_⟩⟩
  · rw [hu.conj_eq, homographicDenom_of_apply_one_zero_eq_zero (by simp), hdu]
    simp
  · rw [hu.conj_eq, homographicDenom_of_apply_one_zero_eq_zero (by simp), hdd]
  · have := hu.conj_eq (TauCeti.GL2WeylElement R)
    simpa [hdw] using this
  induction g using TauCeti.GL2Borel.bruhat_induction with
  | upperRightHom b =>
    rw [hu, homographicDenom_of_apply_one_zero_eq_zero (by simp), hdu]
    simp
  | diagonal a d =>
    rw [hd, homographicDenom_of_apply_one_zero_eq_zero (by simp), hdd]
  | weyl => simpa [hdw] using hw
  | mul g g' hg hg' => exact conj_eq_mul h hg hg'

end LocalRing

end MonoidHom
