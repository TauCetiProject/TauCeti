/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Nat.Cast.Commute

/-!
# Unipotence and contraction

A unipotent linear map cannot send a nonzero vector to zero in the limit.
Conjugation by a unipotent element of an algebra is also unipotent.
Thus an element with unipotent image in a faithful representation
cannot contract a nontrivial group element.
-/

@[expose] public section

open Filter LinearMap
open scoped Topology

namespace Module.End

section Linear

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [T2Space V] {T : Module.End R V} {v : V}

/-- If the `n`th difference of the sequence of powers vanishes at `v`,
convergence to zero forces `v` to vanish too. -/
theorem eq_zero_of_tendsto_pow_of_pow_sub_one {k : ℕ} (hk : ((T - 1) ^ k) v = 0)
    (hv : Tendsto (fun n : ℕ ↦ (T ^ n) v) atTop (𝓝 0)) : v = 0 := by
  induction k generalizing v with
  | zero => simpa using hk
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp] at hk
    have hd : Tendsto (fun n : ℕ ↦ (T ^ n) ((T - 1) v)) atTop (𝓝 0) := by
      simpa only [LinearMap.sub_apply, one_apply_eq_self, map_sub, ← mul_apply_eq_comp,
        ← pow_succ, Function.comp_def, sub_zero] using
        (hv.comp (tendsto_add_atTop_nat 1)).sub hv
    have he : T v = v := sub_eq_zero.mp (ih hk hd)
    have hfix (n : ℕ) : (T ^ n) v = v := by
      induction n with
      | zero => simp
      | succ n ih' => rw [pow_succ, mul_apply_eq_comp, he, ih']
    simp only [hfix] at hv
    exact tendsto_nhds_unique tendsto_const_nhds hv

/-- A unipotent linear map has no nonzero contracting vectors. -/
theorem eq_zero_of_tendsto_pow_of_unipotent (hu : IsNilpotent (T - 1))
    (hv : Tendsto (fun n : ℕ ↦ (T ^ n) v) atTop (𝓝 0)) : v = 0 := by
  obtain ⟨k, hk⟩ := hu
  exact eq_zero_of_tendsto_pow_of_pow_sub_one (k := k) (by rw [hk]; rfl) hv

end Linear

end Module.End

namespace Units

variable {A : Type*} [Ring A]

section Conjugation

variable (R : Type*) [CommSemiring R] [Algebra R A]

/-- Conjugation on an algebra, as a linear representation of its group of units. -/
def conjLinear : Aˣ →* Module.End R A where
  toFun a := LinearMap.mulLeftRight R (a.val, a.inv)
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp [mul_assoc]

theorem conjLinear_apply (a : Aˣ) (v : A) : conjLinear R a v = a.val * v * a.inv := rfl

/-- Conjugation by a unipotent unit acts unipotently on the algebra. -/
theorem isNilpotent_conjLinear {a : Aˣ} (ha : IsNilpotent (a.val - 1)) :
    IsNilpotent (conjLinear R a - 1) := by
  let N := a.val - 1
  have h : Commute (LinearMap.mulLeft R N) (LinearMap.mulRight R N) := by
    ext v
    simp [mul_assoc]
  have hn := h.isNilpotent_sub ((isNilpotent_mulLeft_iff R N).mpr ha)
    ((isNilpotent_mulRight_iff R N).mpr ha)
  have he : conjLinear R a - 1 =
      LinearMap.mulRight R a.inv * (LinearMap.mulLeft R N - LinearMap.mulRight R N) := by
    ext v
    simp [conjLinear_apply, N, sub_mul, mul_sub, mul_assoc]
  rw [he]
  apply Commute.isNilpotent_mul_left _ hn
  ext v
  simp [N, mul_sub, sub_mul, mul_assoc]

end Conjugation

/-- If two is a unit, a unipotent unit of order dividing two is the identity. -/
theorem eq_one_of_unipotent_of_sq (h₂ : IsUnit (2 : A)) {a : Aˣ}
    (ha : IsNilpotent (a.val - 1))
    (hsq : a * a = 1) : a = 1 := by
  have hs : a.val * a.val = 1 := congrArg Units.val hsq
  have h : IsUnit (a.val + 1) := by
    rw [show a.val + 1 = a.val - 1 + 2 by
      rw [one_add_one_eq_two.symm, ← add_assoc, sub_add_cancel]]
    exact ha.isUnit_add_right_of_commute h₂ (Commute.ofNat_right _ _)
  apply Units.ext
  change a.val = 1
  apply sub_eq_zero.mp
  apply h.mul_left_inj.mp
  rw [zero_mul, sub_mul, mul_add, hs, mul_one, one_mul, add_comm, sub_self]

variable [TopologicalSpace A] [T2Space A] [IsTopologicalAddGroup A]
  {G : Type*} [Group G] [TopologicalSpace G]

/-- For a faithful representation continuous at the identity, an element
with unipotent image has trivial contraction group. -/
theorem eq_one_of_unipotent_of_tendsto_conj {ρ : G →* Aˣ}
    (hρ : ContinuousAt (fun g ↦ (ρ g).val) 1)
    (hi : Function.Injective ρ) {g b : G} (hu : IsNilpotent ((ρ g).val - 1))
    (hb : Tendsto (fun n : ℕ ↦ g ^ n * b * (g ^ n)⁻¹) atTop (𝓝 1)) : b = 1 := by
  apply hi
  rw [map_one]
  apply Units.ext
  change (ρ b).val = 1
  apply sub_eq_zero.mp
  apply Module.End.eq_zero_of_tendsto_pow_of_unipotent (isNilpotent_conjLinear ℤ hu)
  have hh := hρ.tendsto.comp hb
  simp only [Function.comp_def, map_one, Units.val_one, map_mul, map_inv, map_pow,
    Units.val_mul] at hh
  simpa [← map_pow, conjLinear_apply, mul_sub, sub_mul] using
    hh.sub (tendsto_const_nhds (x := (1 : A)))

end Units
