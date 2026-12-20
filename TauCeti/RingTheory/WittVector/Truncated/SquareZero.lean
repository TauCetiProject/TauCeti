/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.RingTheory.Ideal.Quotient.PowLift
public import TauCeti.RingTheory.Pullback
public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

import Mathlib.Tactic.FinCases

/-!
# The square-zero extension of the length-two ghost image

The two ghosts of a length-two Witt vector range over the fibre product of
Frobenius modulo `p` and reduction modulo `p`. The kernel is Verschiebung of
the `p`-torsion, with scalar action through the second ghost. This isolates
the square-zero thickening needed for étale lifting even when `p` is a zero
divisor. The whole kernel of the first projection can be larger.

## References

* J. Borger, *The basic geometry of Witt vectors, I: The affine case*,
  §§8–9 (his index one corresponds to length two).
-/

public section

namespace TruncatedWittVector

open Ideal

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]

/-- The two ghosts, with codomain restricted by their congruence modulo `p`. -/
noncomputable def ghostPullback : TruncatedWittVector p 2 R →+*
    RingHom.pullback (Ideal.Quotient.powMk p (J := span {(p : R)}) (by simp))
      (Ideal.Quotient.mk (span {(p : R)})) :=
  RingHom.pullbackLift _ _ (ghostComponent 0) (ghostComponent 1) (by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.powMk_apply,
      ghostComponent_zero, ghostComponent_one, eq_comm, Ideal.Quotient.eq, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

variable {p R}

@[simp]
theorem coe_ghostPullback_apply (x : TruncatedWittVector p 2 R) :
    (ghostPullback p R x : R × R) = (ghostComponent 0 x, ghostComponent 1 x) := by
  rw [ghostPullback, RingHom.coe_pullbackLift_apply]

/-- Every pair `(a,b)` with `b ≡ a^p` modulo `p` occurs as a pair of ghost components. -/
theorem ghostPullback_surjective : Function.Surjective (ghostPullback p R) := by
  rintro ⟨⟨a, b⟩, h⟩
  have hab := RingHom.pullback_comm_sq_apply _ _ ⟨(a, b), h⟩
  dsimp only at hab
  rw [Ideal.Quotient.powMk_apply, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hab
  obtain ⟨c, hc⟩ := hab
  refine ⟨mk p (fun i => if i = 0 then a else c), Subtype.ext ?_⟩
  simp [ghostComponent_one, ← hc]

/-- Vanishing in the fibre product is simultaneous vanishing of the two ghosts. -/
theorem ghostPullback_eq_zero_iff (x : TruncatedWittVector p 2 R) :
    ghostPullback p R x = 0 ↔ ghostComponent 0 x = 0 ∧ ghostComponent 1 x = 0 := by
  rw [← Subtype.coe_inj, coe_ghostPullback_apply, Subring.coe_zero, Prod.mk.injEq,
    Prod.fst_zero, Prod.snd_zero]

/-- The kernel consists of vectors `(0,a)` with `p * a = 0`. -/
theorem mem_ker_ghostPullback_iff (x : TruncatedWittVector p 2 R) :
    x ∈ RingHom.ker (ghostPullback p R) ↔ x.coeff 0 = 0 ∧ (p : R) * x.coeff 1 = 0 := by
  rw [RingHom.mem_ker, ghostPullback_eq_zero_iff, ghostComponent_zero, ghostComponent_one]
  exact and_congr_right fun h => by simp [h, zero_pow (Fact.out : p.Prime).ne_zero]

/-- Verschiebung identifies the additive group of the `p`-torsion with the ghost kernel. -/
noncomputable def torsionByEquivKerGhostPullback :
    Submodule.torsionBy R R (p : R) ≃+ RingHom.ker (ghostPullback p R) where
  toFun a := ⟨verschiebung 1 ((oneEquiv p R).symm a.val), by
    rw [mem_ker_ghostPullback_iff]
    refine ⟨verschiebung_coeff_zero _ _, ?_⟩
    rw [← Fin.succ_zero_eq_one, verschiebung_coeff_succ, oneEquiv_symm_apply_coeff]
    exact (Submodule.mem_torsionBy_iff ..).mp a.property⟩
  invFun x := ⟨x.val.coeff 1, (Submodule.mem_torsionBy_iff ..).mpr
    ((mem_ker_ghostPullback_iff _).mp x.property).2⟩
  left_inv a := by
    apply Subtype.ext
    dsimp only
    rw [← Fin.succ_zero_eq_one, verschiebung_coeff_succ, oneEquiv_symm_apply_coeff]
  right_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i
    · exact (verschiebung_coeff_zero _ _).trans ((mem_ker_ghostPullback_iff _).mp x.property).1.symm
    · exact (verschiebung_coeff_succ 1 _ (0 : Fin 1)).trans (oneEquiv_symm_apply_coeff _)
  map_add' a b := by
    apply Subtype.ext
    simp

@[simp]
theorem coe_torsionByEquivKerGhostPullback_apply (a : Submodule.torsionBy R R (p : R)) :
    (torsionByEquivKerGhostPullback a).val = verschiebung 1 ((oneEquiv p R).symm a.val) :=
  (rfl)

@[simp]
theorem coe_torsionByEquivKerGhostPullback_symm_apply
    (x : RingHom.ker (ghostPullback p R)) :
    (torsionByEquivKerGhostPullback.symm x).val = x.val.coeff 1 :=
  (rfl)

/-- Multiplication on the ghost kernel acts on its torsion parameter via ghost component one. -/
theorem torsionByEquivKerGhostPullback_symm_smul (x : TruncatedWittVector p 2 R)
    (y : RingHom.ker (ghostPullback p R)) :
    (torsionByEquivKerGhostPullback.symm (x • y)).val =
      ghostComponent 1 x * (torsionByEquivKerGhostPullback.symm y).val := by
  have hy := ((mem_ker_ghostPullback_iff _).mp y.property).1
  simp only [coe_torsionByEquivKerGhostPullback_symm_apply, Submodule.coe_smul_of_tower,
    smul_eq_mul, mul_coeff_one, ghostComponent_one, hy, zero_pow (Fact.out : p.Prime).ne_zero,
    zero_mul, add_zero, add_mul]

/-- The two ghosts present their fibre product as a square-zero quotient. -/
theorem ker_ghostPullback_sq : RingHom.ker (ghostPullback p R) ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [RingHom.mem_ker, ghostPullback_eq_zero_iff] at hx
  have h := torsionByEquivKerGhostPullback_symm_smul x ⟨y, hy⟩
  rw [hx.2, zero_mul] at h
  have hz : x • (⟨y, hy⟩ : RingHom.ker (ghostPullback p R)) = 0 :=
    torsionByEquivKerGhostPullback.symm.injective (by rw [map_zero]; exact Subtype.ext h)
  simpa only [Submodule.coe_smul_of_tower, smul_eq_mul, Submodule.coe_zero, Ideal.mem_bot]
    using congrArg Subtype.val hz

end TruncatedWittVector
