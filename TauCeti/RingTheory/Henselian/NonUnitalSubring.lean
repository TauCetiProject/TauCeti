/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.NonUnitalSubring.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.RootCriterion

/-!
# Henselian nonunital subrings

A nonunital subring `B'` of a commutative ring `B` is **henselian** (Gabber's criterion) if every
`x ∈ B'` has a quasi-inverse `y ∈ B'`, that is `(1 + x) * (1 + y) = 1`, and for every `N ≥ 1`
and all `a₀, …, a_N ∈ B'` the polynomial `T^N (T - 1) + a_N T^N + ⋯ + a₀` has a root in
`1 + B'`, the polynomial being evaluated in `B`.

The condition depends only on the nonunital ring `B'`: it holds exactly when the augmentation
ideal of the unitization `ℤ ⊕ B'`, the kernel of `Unitization.fstHom`, is henselian in the sense
of `HenselianRing`. For an ideal `I` of a commutative ring `A`, the pair `(A, I)` is henselian
exactly when `I` is a henselian nonunital subring of `A`; then the quasi-inverse clause says that
`I` lies in the Jacobson radical. Every ideal of a henselian nonunital ring is again henselian.

## Main definitions

* `TauCeti.IsHenselianNonunitalSubring`: Gabber's criterion for a nonunital subring.

## Main results

* `TauCeti.henselianRing_iff_isHenselianNonunitalSubring_of_injOn`: if a ring map `U → B` maps an
  ideal `I` of `U` injectively onto `J`, then `(U, I)` is henselian exactly when `J` satisfies
  Gabber's criterion; `TauCeti.le_jacobson_iff_forall_exists_mul_eq_one` is its first clause.
* `TauCeti.isHenselianNonunitalSubring_iff_henselianRing_unitization`: the criterion holds exactly
  when the augmentation ideal of `ℤ ⊕ B'` is henselian.
* `TauCeti.henselianRing_iff_isHenselianNonunitalSubring`: an ideal is henselian exactly when it
  is a henselian nonunital subring.
* `TauCeti.IsHenselianNonunitalSubring.of_le`: ideals of henselian nonunital rings are henselian.
* `TauCeti.isHenselianNonunitalSubring_bot`: the zero subring is henselian.

## Implementation notes

The comparison runs through `TauCeti.henselianRing_iff_forall_exists_isRoot_X_pow_mul_X_sub_one_add`
on `ℤ ⊕ B'`. The ring map `ℤ ⊕ B' → B`, `(n, b) ↦ n + b`, is injective on each fibre of the
augmentation, so an identity in `ℤ ⊕ B'` between elements with the same augmentation can be checked
in `B`.

## References

* [Stacks Project, Lemma 15.11.6](https://stacks.math.columbia.edu/tag/09XI), condition (5).
* D. Bouthier and K. Česnavičius, *Torsors on loop groups and the Hitchin fibration*, Ann. Sci.
  Éc. Norm. Supér. (4) 55 (2022), §2.1.1.
-/

public section

open Polynomial

namespace TauCeti

variable {B : Type*} [CommRing B]

/-- **Henselian nonunital subrings** (Gabber's criterion). A nonunital subring `B'` of `B` is
henselian if every `x ∈ B'` has a quasi-inverse `y ∈ B'`, `(1 + x) * (1 + y) = 1`, and for every
`N ≥ 1` and all `a₀, …, a_N ∈ B'` the polynomial `T^N (T - 1) + a_N T^N + ⋯ + a₀` has a root in
`1 + B'`. -/
def IsHenselianNonunitalSubring (B' : NonUnitalSubring B) : Prop :=
  (∀ x ∈ B', ∃ y ∈ B', (1 + x) * (1 + y) = 1) ∧
    ∀ N : ℕ, 1 ≤ N → ∀ a : Fin (N + 1) → B', ∃ r ∈ B',
      (1 + r) ^ N * ((1 + r) - 1) + ∑ i : Fin (N + 1), (a i : B) * (1 + r) ^ (i : ℕ) = 0

/-- The defining property of `TauCeti.IsHenselianNonunitalSubring`. -/
theorem isHenselianNonunitalSubring_iff {B' : NonUnitalSubring B} :
    IsHenselianNonunitalSubring B' ↔ (∀ x ∈ B', ∃ y ∈ B', (1 + x) * (1 + y) = 1) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ a : Fin (N + 1) → B', ∃ r ∈ B',
        (1 + r) ^ N * ((1 + r) - 1) + ∑ i : Fin (N + 1), (a i : B) * (1 + r) ^ (i : ℕ) = 0 :=
  Iff.rfl

/-- The zero subring is a henselian nonunital subring: `0` is its own quasi-inverse and `1` is a
root. -/
theorem isHenselianNonunitalSubring_bot : IsHenselianNonunitalSubring (⊥ : NonUnitalSubring B) :=
  ⟨fun x hx => ⟨0, zero_mem _, by rw [(NonUnitalSubring.mem_bot.1 hx), add_zero, mul_one]⟩,
    fun N _ a => ⟨0, zero_mem _, by
      simp [fun i => NonUnitalSubring.mem_bot.1 (a i).property]⟩⟩

section RingHom

variable {U : Type*} [CommRing U] (φ : U →+* B) {I : Ideal U} {J : NonUnitalSubring B}

/-- Let `φ : U → B` map the ideal `I` onto `J`, injectively on `I`. Then `I` lies in the Jacobson
radical of `U` exactly when every element of `J` has a quasi-inverse in `J`. -/
theorem le_jacobson_iff_forall_exists_mul_eq_one (hmap : ∀ z ∈ I, φ z ∈ J)
    (hsurj : ∀ x ∈ J, ∃ z ∈ I, φ z = x) (hinj : ∀ z ∈ I, φ z = 0 → z = 0) :
    I ≤ Ring.jacobson U ↔ ∀ x ∈ J, ∃ y ∈ J, (1 + x) * (1 + y) = 1 := by
  refine ⟨fun h x hx => ?_, fun h z hz => Ring.mem_jacobson_iff.2 fun w => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hsurj x hx
    obtain ⟨u, hu⟩ := (Ring.mem_jacobson_iff.1 (h hz) 1).exists_right_inv
    have hu1 : u - 1 ∈ I := by
      have : u - 1 = -u * z := by linear_combination hu
      exact this ▸ I.mul_mem_left _ hz
    refine ⟨φ (u - 1), hmap _ hu1, ?_⟩
    have : (1 + z) * (1 + (u - 1)) = 1 := by linear_combination hu
    simpa using congrArg φ this
  · have hzw : z * w ∈ I := I.mul_mem_right w hz
    obtain ⟨y, hy, hxy⟩ := h _ (hmap _ hzw)
    obtain ⟨z', hz', rfl⟩ := hsurj y hy
    refine IsUnit.of_mul_eq_one (1 + z') (sub_eq_zero.1 (hinj _ ?_ ?_))
    · have : (z * w + 1) * (1 + z') - 1 = z * w + z' + z * w * z' := by ring
      exact this ▸ I.add_mem (I.add_mem hzw hz') (I.mul_mem_right _ hzw)
    · rw [map_sub, map_mul, map_add, map_add, map_one, add_comm (φ (z * w)), hxy, sub_self]

/-- Let `φ : U → B` map the ideal `I` onto `J`, injectively on `I`. Then the pair `(U, I)` is
henselian exactly when `J` is a henselian nonunital subring of `B`. -/
theorem henselianRing_iff_isHenselianNonunitalSubring_of_injOn (hmap : ∀ z ∈ I, φ z ∈ J)
    (hsurj : ∀ x ∈ J, ∃ z ∈ I, φ z = x) (hinj : ∀ z ∈ I, φ z = 0 → z = 0) :
    HenselianRing U I ↔ IsHenselianNonunitalSubring J := by
  rw [henselianRing_iff_forall_exists_isRoot_X_pow_mul_X_sub_one_add,
    le_jacobson_iff_forall_exists_mul_eq_one φ hmap hsurj hinj, isHenselianNonunitalSubring_iff]
  refine and_congr_right fun _ => ⟨fun h N hN a => ?_, fun h n hn p hp hpI => ?_⟩
  · choose z hz hza using fun i => hsurj _ (a i).property
    obtain ⟨a₀, ha₀, ha₀I⟩ := h N hN (∑ i : Fin (N + 1), C (z i) * X ^ (i : ℕ))
      (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans
        (Nat.lt_succ_iff.1 i.isLt))
      fun m => by
        rw [finsetSum_coeff]
        exact I.sum_mem fun i _ => by
          rw [coeff_C_mul_X_pow]
          split_ifs
          exacts [hz i, I.zero_mem]
    refine ⟨φ (a₀ - 1), hmap _ ha₀I, ?_⟩
    have := congrArg φ ha₀.eq_zero
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_finsetSum, eval_C,
      map_add, map_mul, map_pow, map_sub, map_one, map_sum, hza, map_zero] at this
    rwa [map_sub, map_one, add_sub_cancel]
  · obtain ⟨r, hr, hroot⟩ := h n hn fun i => ⟨φ (p.coeff i), hmap _ (hpI i)⟩
    obtain ⟨z, hz, rfl⟩ := hsurj r hr
    refine ⟨1 + z, hinj _ ?_ ?_, by rwa [add_sub_cancel_left]⟩
    · simp only [eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_one, add_sub_cancel_left,
        p.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
      exact I.add_mem (I.mul_mem_left _ hz) (I.sum_mem fun i _ => I.mul_mem_right _ (hpI i))
    · simp only [eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_one,
        p.eval_eq_sum_range' (Nat.lt_succ_of_le hp), map_add, map_mul, map_pow, map_sub, map_one,
        map_sum, ← Fin.sum_univ_eq_sum_range (fun i => φ (p.coeff i) * (1 + φ z) ^ i)]
      exact hroot

end RingHom

/-- An ideal `I` of a commutative ring `A` is henselian exactly when it is a henselian nonunital
subring of `A`. -/
theorem henselianRing_iff_isHenselianNonunitalSubring {A : Type*} [CommRing A] (I : Ideal A) :
    HenselianRing A I ↔ IsHenselianNonunitalSubring (NonUnitalSubring.ofClass I) :=
  henselianRing_iff_isHenselianNonunitalSubring_of_injOn (RingHom.id A) (fun _ hz => hz)
    (fun x hx => ⟨x, hx, rfl⟩) fun _ _ h => h

section Unitization

variable {B' : NonUnitalSubring B}

/-- The ring map `ℤ ⊕ B' → B`, `(n, b) ↦ n + b`. -/
private def toRing (B' : NonUnitalSubring B) : Unitization ℤ B' →+* B where
  toFun x := (x.fst : B) + (x.snd : B)
  map_one' := by simp
  map_mul' x y := by
    simp only [Unitization.fst_mul, Unitization.snd_mul, Int.cast_mul]
    push_cast
    ring
  map_zero' := by simp
  map_add' x y := by
    simp only [Unitization.fst_add, Unitization.snd_add, Int.cast_add]
    push_cast
    ring

private theorem toRing_apply (x : Unitization ℤ B') :
    toRing B' x = (x.fst : B) + (x.snd : B) := rfl

private theorem toRing_inr (b : B') : toRing B' (b : Unitization ℤ B') = b := by
  simp [toRing_apply]

/-- The ring map `ℤ ⊕ B' → B` sends an ideal inside the augmentation ideal onto the nonunital
subring `J` it determines, injectively. -/
private theorem henselianRing_iff_of_le_ker {J : NonUnitalSubring B} (hJB : J ≤ B')
    {I : Ideal (Unitization ℤ B')} (hI : ∀ z ∈ I, z.fst = 0)
    (hJ : ∀ b : B', (b : Unitization ℤ B') ∈ I ↔ (b : B) ∈ J) :
    HenselianRing (Unitization ℤ B') I ↔ IsHenselianNonunitalSubring J := by
  have hinr : ∀ z ∈ I, z = ((z.snd : B') : Unitization ℤ B') := fun z hz =>
    Unitization.ext (by rw [hI z hz, Unitization.fst_inr]) (by rw [Unitization.snd_inr])
  refine henselianRing_iff_isHenselianNonunitalSubring_of_injOn (toRing B') (fun z hz => ?_)
    (fun x hx => ⟨_, (hJ ⟨x, hJB hx⟩).2 hx, toRing_inr _⟩) fun z hz h => ?_
  · rw [hinr z hz, toRing_inr]
    exact (hJ _).1 (hinr z hz ▸ hz)
  · rw [hinr z hz, toRing_inr, ZeroMemClass.coe_eq_zero] at h
    rw [hinr z hz, h, Unitization.inr_zero]

/-- **Henselian nonunital subrings and unitizations.** A nonunital subring `B'` of `B` is
henselian exactly when the augmentation ideal of its unitization `ℤ ⊕ B'` is henselian. In
particular the condition depends only on the nonunital ring `B'`, not on `B`. -/
theorem isHenselianNonunitalSubring_iff_henselianRing_unitization :
    IsHenselianNonunitalSubring B' ↔
      HenselianRing (Unitization ℤ B') (RingHom.ker (Unitization.fstHom ℤ B').toRingHom) :=
  (henselianRing_iff_of_le_ker le_rfl (fun _ hz => RingHom.mem_ker.1 hz) fun b =>
    iff_of_true (RingHom.mem_ker.2 (Unitization.fst_inr ℤ b)) b.property).symm

/-- **Ideals of henselian nonunital rings are henselian.** If `B'` is a henselian nonunital
subring and `J ⊆ B'` is a nonunital subring with `B' * J ⊆ J`, then `J` is henselian. -/
theorem IsHenselianNonunitalSubring.of_le {J : NonUnitalSubring B}
    (hB' : IsHenselianNonunitalSubring B') (hJB : J ≤ B') (hmul : ∀ x ∈ B', ∀ y ∈ J, x * y ∈ J) :
    IsHenselianNonunitalSubring J := by
  have := isHenselianNonunitalSubring_iff_henselianRing_unitization.1 hB'
  -- the elements of the augmentation ideal whose image in `B` lies in `J` form an ideal
  let I : Ideal (Unitization ℤ B') :=
    { carrier := {z | z.fst = 0 ∧ toRing B' z ∈ J}
      add_mem' := fun {_ _} hz hw => ⟨by simp [hz.1, hw.1], by
        rw [map_add]
        exact J.add_mem hz.2 hw.2⟩
      zero_mem' := ⟨Unitization.fst_zero, by rw [map_zero]; exact J.zero_mem⟩
      smul_mem' := fun c z hz => ⟨by simp [hz.1], by
        rw [smul_eq_mul, map_mul, toRing_apply c, add_mul, ← zsmul_eq_mul]
        exact J.add_mem (zsmul_mem hz.2 _) (hmul _ (c.snd).property _ hz.2)⟩ }
  have hle : I ≤ RingHom.ker (Unitization.fstHom ℤ B').toRingHom := fun z hz =>
    RingHom.mem_ker.2 hz.1
  have := Ideal.henselianRing_of_le (R := Unitization ℤ B') (I := RingHom.ker
    (Unitization.fstHom ℤ B').toRingHom) (J := I) hle
  exact (henselianRing_iff_of_le_ker hJB (I := I) (fun z hz => hz.1) fun b =>
    ⟨fun hb => toRing_inr b ▸ hb.2,
      fun hb => ⟨Unitization.fst_inr ℤ b, (toRing_inr b).symm ▸ hb⟩⟩).1 this

end Unitization

end TauCeti
