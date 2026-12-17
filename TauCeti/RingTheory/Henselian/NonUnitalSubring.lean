/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Algebra.Subalgebra.Unitization
import TauCeti.Algebra.Algebra.Unitization
import TauCeti.Algebra.Module.Submodule.Unitization
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.RootCriterion
import TauCeti.RingTheory.Jacobson.NonUnital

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

* `NonUnitalSubring.IsHenselianNonunitalSubring`: Gabber's criterion for a nonunital subring.

## Main results

* `RingHom.isHenselianNonunitalSubring_of_surjOn`: if a ring map `U → B` sends an ideal `I` of `U`
  onto `J` and `(U, I)` is henselian, then `J` satisfies Gabber's criterion.
* `RingHom.henselianRing_iff_isHenselianNonunitalSubring_of_bijOn`: if a ring map `U → B`
  restricts to a bijection from an ideal `I` of `U` onto `J`, then `(U, I)` is henselian exactly
  when `J` satisfies Gabber's criterion.
* `NonUnitalSubring.isHenselianNonunitalSubring_iff_henselianRing_unitization`: the criterion
  holds exactly when the augmentation ideal of `ℤ ⊕ B'` is henselian.
* `NonUnitalSubring.isHenselianNonunitalSubring_map_iff`: the criterion is invariant under ring
  maps of the ambient ring that are injective on `B'`.
* `Ideal.henselianRing_iff_isHenselianNonunitalSubring`: an ideal is henselian exactly when it
  is a henselian nonunital subring.
* `NonUnitalSubring.IsHenselianNonunitalSubring.of_le`: ideals of henselian nonunital rings are
  henselian.
* `NonUnitalSubring.isHenselianNonunitalSubring_bot`: the zero subring is henselian.
* `NonUnitalSubring.not_isHenselianNonunitalSubring_top`: a nonzero ring is not a henselian
  nonunital subring of itself.

## Implementation notes

The comparison applies `RingHom.henselianRing_iff_isHenselianNonunitalSubring_of_bijOn` to the
ring map `ℤ ⊕ B' → B`, `(n, b) ↦ n + b`. It is injective on each fibre of the augmentation, so it
restricts to a bijection from the augmentation ideal onto `B'`.

## References

* [Stacks Project, Lemma 15.11.6](https://stacks.math.columbia.edu/tag/09XI), condition (5).
* A. Bouthier and K. Česnavičius, *Torsors on loop groups and the Hitchin fibration*, Ann. Sci.
  Éc. Norm. Supér. (4) 55 (2022), §2.1.1.
-/

public section

open Polynomial

namespace NonUnitalSubring

variable {B : Type*} [CommRing B]

/-- **Henselian nonunital subrings** (Gabber's criterion). A nonunital subring `B'` of `B` is
henselian if every `x ∈ B'` has a quasi-inverse `y ∈ B'`, `(1 + x) * (1 + y) = 1`, and for every
`N ≥ 1` and all `a₀, …, a_N ∈ B'` the polynomial `T^N (T - 1) + a_N T^N + ⋯ + a₀` has a root in
`1 + B'`. -/
def IsHenselianNonunitalSubring (B' : NonUnitalSubring B) : Prop :=
  (∀ x ∈ B', ∃ y ∈ B', (1 + x) * (1 + y) = 1) ∧
    ∀ N : ℕ, 1 ≤ N → ∀ a : Fin (N + 1) → B', ∃ r ∈ B',
      (1 + r) ^ N * ((1 + r) - 1) + ∑ i : Fin (N + 1), (a i : B) * (1 + r) ^ (i : ℕ) = 0

/-- The defining property of `NonUnitalSubring.IsHenselianNonunitalSubring`. -/
theorem isHenselianNonunitalSubring_iff {B' : NonUnitalSubring B} :
    IsHenselianNonunitalSubring B' ↔ (∀ x ∈ B', ∃ y ∈ B', (1 + x) * (1 + y) = 1) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ a : Fin (N + 1) → B', ∃ r ∈ B',
        (1 + r) ^ N * ((1 + r) - 1) + ∑ i : Fin (N + 1), (a i : B) * (1 + r) ^ (i : ℕ) = 0 :=
  Iff.rfl

/-- The zero subring is a henselian nonunital subring: `0` is its own quasi-inverse and `1` is a
root. -/
@[simp]
theorem isHenselianNonunitalSubring_bot : IsHenselianNonunitalSubring (⊥ : NonUnitalSubring B) :=
  ⟨fun x hx => ⟨0, zero_mem _, by rw [(NonUnitalSubring.mem_bot.1 hx), add_zero, mul_one]⟩,
    fun N _ a => ⟨0, zero_mem _, by
      simp [fun i => NonUnitalSubring.mem_bot.1 (a i).property]⟩⟩

end NonUnitalSubring

namespace RingHom

variable {U B : Type*} [CommRing U] [CommRing B] (φ : U →+* B) {I : Ideal U}
  {J : NonUnitalSubring B}

/-- The image under `φ` of the value of `T ^ N * (T - 1) + a_N T ^ N + ⋯ + a₀` at `1 + z`. -/
private theorem map_eval_one_add {N : ℕ} (a : Fin (N + 1) → U) (z : U) :
    φ (eval (1 + z) (X ^ N * (X - 1) + ∑ i : Fin (N + 1), C (a i) * X ^ (i : ℕ))) =
      (1 + φ z) ^ N * ((1 + φ z) - 1) + ∑ i : Fin (N + 1), φ (a i) * (1 + φ z) ^ (i : ℕ) := by
  simp [eval_finsetSum]

/-- If a ring map `φ : U → B` sends an ideal `I` onto a nonunital subring `J` and `(U, I)` is
henselian, then `J` is a henselian nonunital subring of `B`. No injectivity is needed. -/
theorem isHenselianNonunitalSubring_of_surjOn (hmaps : Set.MapsTo φ I J)
    (hsurj : Set.SurjOn φ I J) [HenselianRing U I] : J.IsHenselianNonunitalSubring := by
  refine NonUnitalSubring.isHenselianNonunitalSubring_iff.2
    ⟨φ.forall_exists_mul_eq_one_of_le_jacobson hmaps hsurj HenselianRing.jac, fun N _ a => ?_⟩
  -- Lift the coefficients to `I`, and push a root near `1` forward.
  choose z hz hza using fun i => hsurj (a i).property
  obtain ⟨a₀, ha₀, ha₀I⟩ := TauCeti.HenselianRing.exists_isRoot_X_pow_mul_X_sub_one_add (I := I) N
    (p := ∑ i : Fin (N + 1), C (z i) * X ^ (i : ℕ)) fun m => by
      rw [finsetSum_coeff]
      exact I.sum_mem fun i _ => by
        rw [coeff_C_mul_X_pow]
        split_ifs
        exacts [hz i, I.zero_mem]
  refine ⟨φ (a₀ - 1), hmaps ha₀I, ?_⟩
  simpa only [hza, add_sub_cancel, ha₀.eq_zero, map_zero] using
    (φ.map_eval_one_add z (a₀ - 1)).symm

/-- Let `φ : U → B` restrict to a bijection from the ideal `I` onto `J`. Then the pair `(U, I)` is
henselian exactly when `J` is a henselian nonunital subring of `B`. -/
theorem henselianRing_iff_isHenselianNonunitalSubring_of_bijOn (hφ : Set.BijOn φ I J) :
    HenselianRing U I ↔ J.IsHenselianNonunitalSubring := by
  refine ⟨fun _ => φ.isHenselianNonunitalSubring_of_surjOn hφ.mapsTo hφ.surjOn, fun hJ => ?_⟩
  obtain ⟨hinv, h⟩ := NonUnitalSubring.isHenselianNonunitalSubring_iff.1 hJ
  refine TauCeti.henselianRing_of_forall_exists_isRoot_X_pow_mul_X_sub_one_add
    ((φ.le_jacobson_iff_forall_exists_mul_eq_one hφ).2 hinv) fun n hn p hp hpI => ?_
  -- Push the coefficients forward, and pull a root near `1` back.
  obtain ⟨r, hr, hroot⟩ := h n hn fun i => ⟨φ (p.coeff i), hφ.mapsTo (hpI i)⟩
  obtain ⟨z, hz, rfl⟩ := hφ.surjOn hr
  have hsum : p = ∑ i : Fin (n + 1), C (p.coeff i) * X ^ (i : ℕ) :=
    (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).trans (Finset.sum_range _)
  refine ⟨1 + z, hφ.injOn ?_ I.zero_mem ?_, by rwa [add_sub_cancel_left]⟩
  · have h1 := (RingHom.id U).map_eval_one_add (fun i : Fin (n + 1) => p.coeff i) z
    rw [← hsum, id_apply, id_apply, add_sub_cancel_left] at h1
    exact h1 ▸ I.add_mem (I.mul_mem_left _ hz) (I.sum_mem fun i _ => I.mul_mem_right _ (hpI i))
  · rw [hsum, map_eval_one_add, map_zero]
    exact hroot

end RingHom

/-- An ideal `I` of a commutative ring `A` is henselian exactly when it is a henselian nonunital
subring of `A`. -/
theorem Ideal.henselianRing_iff_isHenselianNonunitalSubring {A : Type*} [CommRing A]
    (I : Ideal A) :
    HenselianRing A I ↔ (NonUnitalSubring.ofClass I).IsHenselianNonunitalSubring :=
  (RingHom.id A).henselianRing_iff_isHenselianNonunitalSubring_of_bijOn (by
    rw [NonUnitalSubring.ofClass_carrier, RingHom.coe_id]
    exact Set.bijOn_id _)

namespace NonUnitalSubring

variable {B : Type*} [CommRing B] {B' : NonUnitalSubring B}

/-- Let `I` be an ideal of `ℤ ⊕ B'` inside the augmentation ideal, and let `J ⊆ B'` be the
nonunital subring of all `b` with `(0, b) ∈ I`. Then `I` is henselian exactly when `J` is. -/
private theorem henselianRing_iff_of_le_ker {J : NonUnitalSubring B} (hJB : J ≤ B')
    {I : Ideal (Unitization ℤ B')} (hI : ∀ z ∈ I, z.fst = 0)
    (hJ : ∀ b : B', (b : Unitization ℤ B') ∈ I ↔ (b : B) ∈ J) :
    HenselianRing (Unitization ℤ B') I ↔ IsHenselianNonunitalSubring J := by
  have hinr : ∀ z ∈ I, z = ((z.snd : B') : Unitization ℤ B') := fun z hz =>
    (Unitization.inr_snd_of_fst_eq_zero (hI z hz)).symm
  have unitization_inr (b : B') :
      (NonUnitalSubring.unitization B').toRingHom (b : Unitization ℤ B') = b := by simp
  refine (unitization B').toRingHom.henselianRing_iff_isHenselianNonunitalSubring_of_bijOn
    ⟨fun z hz => ?_, fun z hz w hw h => ?_,
      fun x hx => ⟨_, (hJ ⟨x, hJB hx⟩).2 hx, unitization_inr _⟩⟩
  · rw [hinr z hz, unitization_inr]
    exact (hJ _).1 (hinr z hz ▸ hz)
  · rw [hinr z hz, hinr w hw, unitization_inr, unitization_inr] at h
    rw [hinr z hz, hinr w hw, Subtype.ext h]

/-- **Henselian nonunital subrings and unitizations.** A nonunital subring `B'` of `B` is
henselian exactly when the augmentation ideal of its unitization `ℤ ⊕ B'` is henselian. In
particular the condition depends only on the nonunital ring `B'`, not on `B`. -/
theorem isHenselianNonunitalSubring_iff_henselianRing_unitization :
    IsHenselianNonunitalSubring B' ↔
      HenselianRing (Unitization ℤ B') (RingHom.ker (Unitization.fstHom ℤ B').toRingHom) :=
  -- The kernel of `fstHom` consists of the elements with scalar part `0` (`fstHom_apply`).
  (henselianRing_iff_of_le_ker le_rfl (fun _ hz => by simpa using RingHom.mem_ker.1 hz) fun b =>
    iff_of_true (RingHom.mem_ker.2 (by simp)) b.property).symm

/-- **Henselianity is intrinsic to the nonunital ring.** Along a ring map `f : B →+* C` that is
injective on `B'`, the image of `B'` is a henselian nonunital subring of `C` exactly when `B'` is
one of `B`. -/
theorem isHenselianNonunitalSubring_map_iff {C : Type*} [CommRing C] {f : B →+* C}
    (hf : Set.InjOn f B') :
    IsHenselianNonunitalSubring (B'.map (f : B →ₙ+* C)) ↔ IsHenselianNonunitalSubring B' := by
  rw [isHenselianNonunitalSubring_iff_henselianRing_unitization (B' := B')]
  -- The composite `ℤ ⊕ B' → B → C` maps the augmentation ideal bijectively onto `f(B')`.
  have hinr : ∀ z ∈ RingHom.ker (Unitization.fstHom ℤ B').toRingHom,
      z = ((z.snd : B') : Unitization ℤ B') := fun z hz =>
    (Unitization.inr_snd_of_fst_eq_zero (by simpa using RingHom.mem_ker.1 hz)).symm
  have hφ (b : B') :
      (f.comp (unitization B').toRingHom) (b : Unitization ℤ B') = f b := by simp
  refine ((f.comp (unitization B').toRingHom).henselianRing_iff_isHenselianNonunitalSubring_of_bijOn
    ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun x hx => ?_⟩).symm
  · rw [hinr z hz, hφ]
    exact NonUnitalSubring.mem_map.2 ⟨_, z.snd.property, rfl⟩
  · rw [hinr z hz, hinr w hw, hφ, hφ] at h
    rw [hinr z hz, hinr w hw, Subtype.ext (hf z.snd.property w.snd.property h)]
  · obtain ⟨b, hb, rfl⟩ := NonUnitalSubring.mem_map.1 hx
    exact ⟨((⟨b, hb⟩ : B') : Unitization ℤ B'), RingHom.mem_ker.2 (by simp), hφ _⟩

/-- **Ideals of henselian nonunital rings are henselian.** If `B'` is a henselian nonunital
subring and `J ⊆ B'` is a nonunital subring with `B' * J ⊆ J`, then `J` is henselian. -/
theorem IsHenselianNonunitalSubring.of_le {J : NonUnitalSubring B}
    (hB' : IsHenselianNonunitalSubring B') (hJB : J ≤ B') (hmul : ∀ x ∈ B', ∀ y ∈ J, x * y ∈ J) :
    IsHenselianNonunitalSubring J := by
  have := isHenselianNonunitalSubring_iff_henselianRing_unitization.1 hB'
  -- The ideal `0 ⊕ J` of `ℤ ⊕ B'`.
  let L : Submodule ℤ B' :=
    (J.toAddSubgroup.comap (NonUnitalSubringClass.subtype B').toAddMonoidHom).toIntSubmodule
  -- An element of `B'` lies in `L` exactly when its underlying element of `B` lies in `J`: by
  -- definition, `L` is the preimage of `J` under the inclusion `B' → B`.
  have hmemL (x : B') : x ∈ L ↔ (x : B) ∈ J := Iff.rfl
  have hL : ∀ a : B', ∀ x ∈ L, a * x ∈ L := fun a x hx => (hmemL _).2 <| by
    rw [NonUnitalSubring.val_mul]
    exact hmul a a.property x ((hmemL x).1 hx)
  have hle : L.unitizationIdeal hL ≤ RingHom.ker (Unitization.fstHom ℤ B').toRingHom :=
    fun z hz => RingHom.mem_ker.2 (by simpa using (Submodule.mem_unitizationIdeal.1 hz).1)
  have := Ideal.henselianRing_of_le (R := Unitization ℤ B')
    (I := RingHom.ker (Unitization.fstHom ℤ B').toRingHom) hle
  exact (henselianRing_iff_of_le_ker hJB (fun z hz => (Submodule.mem_unitizationIdeal.1 hz).1)
    fun b => by simp only [Submodule.mem_unitizationIdeal, Unitization.fst_inr,
      Unitization.snd_inr, true_and, hmemL]).1 this

/-- A nonzero ring is not a henselian nonunital subring of itself: `-1` has no quasi-inverse. -/
theorem not_isHenselianNonunitalSubring_top [Nontrivial B] :
    ¬ IsHenselianNonunitalSubring (⊤ : NonUnitalSubring B) := fun h => by
  obtain ⟨y, -, hy⟩ := h.1 (-1) (NonUnitalSubring.mem_top _)
  simp at hy

end NonUnitalSubring
