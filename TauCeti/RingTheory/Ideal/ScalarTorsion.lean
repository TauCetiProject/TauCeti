/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.Data.Nat.Cast.Prime

/-!
# The scalar-torsion ideal of an algebra

The elements of an algebra killed by a regular scalar form an ideal. Its underlying scalar
submodule is Mathlib's torsion submodule, and its quotient is torsion-free.
This ideal is useful for constructing flat closures of affine group schemes over Dedekind domains.

Over `ℤ`, the ideal `scalarTorsionIdeal ℤ A` of a ring `A` consists of the elements of finite
additive order, and `A ⧸ scalarTorsionIdeal ℤ A` is the torsion-free quotient of `A`. It is
additively torsion-free, and it is the zero ring exactly when `A` has positive characteristic.
If every prime other than `p` is invertible in `A`, each of its elements of finite additive order
is killed by a power of `p`.

An algebra map sends scalar torsion to scalar torsion (`AlgHom.scalarTorsionIdeal_le_comap`), it
detects scalar torsion if its kernel is torsion (`AlgHom.comap_scalarTorsionIdeal_of_ker_le`), and
it kills scalar torsion if its target is torsion-free (`AlgHom.scalarTorsionIdeal_le_ker`).
The ideal is two-sided (`TauCeti.isTwoSided_scalarTorsionIdeal`).

The construction uses `Submodule.torsion` and the quotient-torsion argument from
`Mathlib.Algebra.Module.Torsion.Basic`.
-/

public section

open scoped nonZeroDivisors

namespace TauCeti

universe u v

section Semiring

variable (R : Type u) [CommSemiring R] (A : Type v) [Semiring A] [Algebra R A]

/-- The ideal of elements annihilated by a non-zero-divisor of the scalar ring. -/
def scalarTorsionIdeal : Ideal A where
  __ := (Submodule.torsion R A).toAddSubmonoid
  smul_mem' a x hx := by
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff x).mp hx
    exact (Submodule.mem_torsion_iff (a * x)).mpr ⟨r, by rw [← mul_smul_comm, hr, mul_zero]⟩

variable {R A} in
/-- Scalar-torsion ideal membership is annihilation by a regular scalar. -/
@[simp]
theorem mem_scalarTorsionIdeal {x : A} :
    x ∈ scalarTorsionIdeal R A ↔ ∃ r : R⁰, r • x = 0 :=
  Submodule.mem_torsion_iff x

/-- The scalar submodule underlying the scalar-torsion ideal is the torsion submodule. -/
@[simp]
theorem restrictScalars_scalarTorsionIdeal :
    (scalarTorsionIdeal R A).restrictScalars R = Submodule.torsion R A := by
  ext
  simp

/-- The scalar-torsion ideal is two-sided. -/
instance isTwoSided_scalarTorsionIdeal : (scalarTorsionIdeal R A).IsTwoSided where
  mul_mem_of_left b ha := by
    rw [← Submodule.restrictScalars_mem R, restrictScalars_scalarTorsionIdeal] at ha ⊢
    exact (LinearMap.mulRight R b).le_comap_torsion ha

end Semiring

section Maps

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- An algebra map sends scalar torsion to scalar torsion. -/
theorem _root_.AlgHom.scalarTorsionIdeal_le_comap (f : A →ₐ[R] B) :
    scalarTorsionIdeal R A ≤ (scalarTorsionIdeal R B).comap f := fun x hx ↦
  mem_scalarTorsionIdeal.mpr <| (Submodule.mem_torsion_iff _).mp <|
    f.toLinearMap.le_comap_torsion <|
      (Submodule.mem_torsion_iff x).mpr (mem_scalarTorsionIdeal.mp hx)

/-- If the kernel of an algebra map is torsion, then an element is torsion exactly when its image
is torsion. -/
theorem _root_.AlgHom.comap_scalarTorsionIdeal_of_ker_le (f : A →ₐ[R] B)
    (hf : RingHom.ker (f : A →+* B) ≤ scalarTorsionIdeal R A) :
    (scalarTorsionIdeal R B).comap f = scalarTorsionIdeal R A := by
  have h := f.toLinearMap.comap_torsion_of_ker_le fun x hx ↦
    (Submodule.mem_torsion_iff x).mpr <| mem_scalarTorsionIdeal.mp <|
      hf (RingHom.mem_ker.mpr (LinearMap.mem_ker.mp hx))
  ext x
  simpa using SetLike.ext_iff.mp h x

end Maps

section TorsionFree

variable {R A B : Type*} [CommRing R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- An algebra map to a torsion-free algebra kills the scalar torsion. -/
theorem _root_.AlgHom.scalarTorsionIdeal_le_ker [Module.IsTorsionFree R B] (f : A →ₐ[R] B) :
    scalarTorsionIdeal R A ≤ RingHom.ker (f : A →+* B) := fun x hx ↦
  RingHom.mem_ker.mpr <| LinearMap.mem_ker.mp <| f.toLinearMap.torsion_le_ker <|
    (Submodule.mem_torsion_iff x).mpr (mem_scalarTorsionIdeal.mp hx)

end TorsionFree

variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A]

/-- Quotienting an algebra by its scalar-torsion ideal gives a torsion-free scalar module. -/
instance isTorsionFree_quotient_scalarTorsionIdeal :
    Module.IsTorsionFree R (A ⧸ scalarTorsionIdeal R A) := by
  let e := (Submodule.Quotient.restrictScalarsEquiv R (scalarTorsionIdeal R A)).trans
    (Submodule.quotEquivOfEq _ _ (restrictScalars_scalarTorsionIdeal R A))
  -- Mathlib's instance for the quotient by the torsion submodule assumes that `R` is a domain.
  have : Module.IsTorsionFree R (A ⧸ Submodule.torsion R A) :=
    ⟨fun r hr ↦ isSMulRegular_iff_right_eq_zero_of_smul.2 fun x hx ↦
      (Submodule.mem_bot R).1 <| Submodule.QuotientTorsion.torsion_eq_bot.le <|
        (Submodule.mem_torsion_iff x).2 ⟨⟨r, hr.mem_nonZeroDivisors⟩, hx⟩⟩
  exact e.injective.moduleIsTorsionFree e e.map_smul

section Int

variable {A} in
/-- Over `ℤ`, the scalar-torsion ideal consists of the elements of finite additive order. -/
theorem mem_scalarTorsionIdeal_int_iff {x : A} :
    x ∈ scalarTorsionIdeal ℤ A ↔ IsOfFinAddOrder x := by
  simp [isOfFinAddOrder_iff_zsmul_eq_zero, mem_nonZeroDivisors_iff_ne_zero]

/-- The torsion-free quotient `A ⧸ scalarTorsionIdeal ℤ A` is additively torsion-free. -/
instance hasUniqueDiv_quotient_scalarTorsionIdeal_int :
    HasUniqueDiv (A ⧸ scalarTorsionIdeal ℤ A) :=
  .of_isTorsionFree ℤ _

/-- The torsion-free quotient `A ⧸ scalarTorsionIdeal ℤ A` is the zero ring exactly when `A` has
positive characteristic. -/
theorem scalarTorsionIdeal_int_eq_top_iff : scalarTorsionIdeal ℤ A = ⊤ ↔ ringChar A ≠ 0 := by
  -- `A` has characteristic `addOrderOf 1`, and `1` has finite order iff `addOrderOf 1 ≠ 0`.
  rw [ringChar.eq_iff.mpr (CharP.addOrderOf_one A), Ideal.eq_top_iff_one,
    mem_scalarTorsionIdeal_int_iff]
  simp

variable {A} in
/-- If every prime other than `p` is invertible in `A`, then every element of finite additive
order is killed by a power of `p`. -/
theorem exists_natCast_pow_mul_eq_zero_of_mem_scalarTorsionIdeal {p : ℕ}
    (hA : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : A)) {x : A} (hx : x ∈ scalarTorsionIdeal ℤ A) :
    ∃ d : ℕ, (p : A) ^ d * x = 0 := by
  obtain ⟨n, hn, hnx⟩ :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mp (mem_scalarTorsionIdeal_int_iff.mp hx)
  rcases eq_or_ne p 1 with rfl | hp1
  · -- Every prime is invertible, hence so is `n`, and `x = 0`.
    have hn' : IsUnit (n : A) :=
      isUnit_natCast_of_forall_prime_dvd hn.ne' fun q hq _ ↦ hA q hq hq.ne_one
    refine ⟨0, hn'.mul_left_cancel ?_⟩
    rw [pow_zero, one_mul, ← nsmul_eq_mul, hnx, mul_zero]
  -- Write `n = p ^ d * m` with `p ∤ m`; then `m` is invertible.
  obtain ⟨d, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp1
  refine ⟨d, ?_⟩
  have hm : IsUnit (m : A) := by
    have := isUnit_intCast_of_dvd_imp hA (m := m)
      (by exact_mod_cast right_ne_zero_of_mul hn.ne') fun h ↦
        (hpm (Int.natCast_dvd_natCast.mp h)).elim
    exact_mod_cast this
  refine hm.mul_left_cancel ?_
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_comm] at hnx
  rw [mul_zero, ← mul_assoc, ← Nat.cast_pow, hnx]

end Int

end TauCeti
