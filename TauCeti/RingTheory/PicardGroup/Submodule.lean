/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Ideal.Colon
import TauCeti.RingTheory.Ideal.Dual
import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# Freeness and principality of invertible submodules

A submodule whose underlying module is invertible is free exactly when it is principal.
This identifies trivial invertible-module classes with principal submodules, over any
commutative semiring. An invertible ideal is principal near each prime
(`Ideal.exists_mul_mem_span_singleton`, `Ideal.exists_isPrincipal_map_localizationAway`), and a
local generator of a faithful ideal is a nonzerodivisor near that prime
(`Ideal.algebraMap_mem_nonZeroDivisors_of_mul_mem_span_singleton`). The isomorphism `I ⊗ J ≃ I * J`
of invertible submodules of an algebra is multiplication (`Submodule.coe_tensorEquivMul_tmul`).
An invertible ideal cancels from colon ideals, `(I J : I) = J`
(`Ideal.mul_colon_eq_of_invertible`). Products and powers of invertible ideals of a commutative ring
are invertible (`Ideal.invertible_mul`, `Ideal.invertible_pow`).
-/

public section

open scoped TensorProduct

namespace Submodule

variable {R P : Type*} [CommSemiring R] [AddCommMonoid P] [Module R P]

/-- An invertible submodule is free exactly when it is principal. -/
theorem free_iff_isPrincipal (I : Submodule R P) [Module.Invertible R I] :
    Module.Free R I ↔ I.IsPrincipal := by
  rw [Module.Invertible.free_iff_linearEquiv]
  constructor
  · rintro ⟨f⟩
    exact ⟨_, Submodule.eq_span_singleton_of_surjective f.symm.surjective⟩
  · rintro ⟨x, hx⟩
    -- Multiplication by the generator maps `R` onto `I`, hence isomorphically.
    let f : R →ₗ[R] I :=
      (LinearMap.toSpanSingleton R P x).codRestrict I fun a ↦ by
        rw [hx]
        exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self x)
    have hf : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hx ▸ hy : y ∈ Submodule.span R {x})
      exact ⟨a, rfl⟩
    exact ⟨(LinearEquiv.ofBijective f (Module.Invertible.bijective_of_surjective hf)).symm⟩

/-- The isomorphism `I ⊗ J ≃ I * J` of invertible submodules of an algebra is multiplication. -/
theorem coe_tensorEquivMul_tmul {A : Type*} [Semiring A] [Algebra R A] [FaithfulSMul R A]
    (I J : (Submodule R A)ˣ) (x : (I : Submodule R A)) (y : (J : Submodule R A)) :
    (tensorEquivMul I J (x ⊗ₜ y) : A) = x * y := by
  rw [tensorEquivMul]
  exact (congrArg Subtype.val (LinearEquiv.ofBijective_apply _ _)).trans (val_mulMap'_tmul x y)

end Submodule

namespace Ideal

/-- An invertible ideal is principal near each prime: for `J` invertible and `m` prime there are
`e ∈ J` and `s ∉ m` such that `s x ∈ (e)` for every `x ∈ J`. -/
theorem exists_mul_mem_span_singleton {B : Type*} [CommSemiring B] (J : Ideal B)
    [Module.Invertible B J] (m : Ideal B) [m.IsPrime] :
    ∃ e ∈ J, ∃ s ∉ m, ∀ x ∈ J, s * x ∈ Ideal.span {e} := by
  classical
  obtain ⟨t, ht⟩ := (Module.Invertible.bijective (R := B) (M := J)).2 1
  obtain ⟨S, rfl⟩ := t.exists_finset
  have h1 : (1 : B) = ∑ i ∈ S, i.1 i.2 := by
    rw [← ht]
    simp [map_sum]
  obtain ⟨i, -, hi⟩ : ∃ i ∈ S, i.1 i.2 ∉ m := by
    by_contra! h
    exact ‹m.IsPrime›.ne_top ((Ideal.eq_top_iff_one m).mpr (h1 ▸ m.sum_mem h))
  refine ⟨i.2, i.2.property, i.1 i.2, hi, fun x hx ↦
    Ideal.mem_span_singleton'.mpr ⟨i.1 ⟨x, hx⟩, ?_⟩⟩
  have h2 : x • i.2 = (i.2 : B) • (⟨x, hx⟩ : J) := Subtype.ext (by simp [mul_comm])
  have h3 := i.1.map_smul x i.2
  rw [h2, map_smul, smul_eq_mul, smul_eq_mul] at h3
  rw [mul_comm (i.1 i.2), ← h3, mul_comm]

/-- An invertible ideal is principal near each prime: it becomes principal in `A[1/s]` for some `s`
outside the prime. -/
theorem exists_isPrincipal_map_localizationAway {A : Type*} [CommRing A] (I : Ideal A)
    [Module.Invertible A I] (m : Ideal A) [m.IsPrime] :
    ∃ s ∉ m, (I.map (algebraMap A (Localization.Away s))).IsPrincipal := by
  obtain ⟨e, he, s, hs, h⟩ := I.exists_mul_mem_span_singleton m
  refine ⟨s, hs, algebraMap A _ e, le_antisymm ?_ ?_⟩
  · refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    have hx' := Ideal.mem_map_of_mem (algebraMap A (Localization.Away s)) (h x hx)
    rw [Ideal.map_span, Set.image_singleton, map_mul] at hx'
    exact (Ideal.unit_mul_mem_iff_mem (Ideal.span {_})
      (IsLocalization.Away.algebraMap_isUnit s)).mp hx'
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ he)

/-- An invertible ideal cancels from colon ideals: `(I J : I) = J`. Writing
`1 = ∑ fᵢ(aᵢ)` with `aᵢ ∈ I` and `fᵢ : I → B`, an element `y` with `y I ⊆ I J` is
`∑ fᵢ(y aᵢ) ∈ J`. -/
@[simp]
theorem mul_colon_eq_of_invertible {B : Type*} [CommSemiring B] (I J : Ideal B)
    [Module.Invertible B I] : (I * J).colon (I : Set B) = J := by
  refine le_antisymm (fun y hy ↦ ?_) fun y hy ↦ Submodule.mem_colon.mpr fun a ha ↦ ?_
  · obtain ⟨s, hs⟩ := Module.Invertible.exists_finset_sum_apply_eq_one (R := B) (M := I)
    have hy' : y = ∑ q ∈ s, q.1 (y • q.2) := by
      simp only [map_smul, smul_eq_mul, ← Finset.mul_sum, hs, mul_one]
    rw [hy']
    exact J.sum_mem fun q _ ↦ I.apply_mem_of_mem_mul q.1
      (by simpa using Submodule.mem_colon.mp hy _ q.2.property)
  · rw [smul_eq_mul, mul_comm y a]
    exact Ideal.mul_mem_mul ha hy

/-- If `J` is a faithful ideal and `t J ⊆ (d)` for some `t ∉ m`, then `d` becomes a nonzerodivisor
in the localization at the prime `m`. This applies to a local generator `d` of an invertible ideal
(`Ideal.exists_mul_mem_span_singleton`), since invertible ideals are faithful. -/
theorem algebraMap_mem_nonZeroDivisors_of_mul_mem_span_singleton {B S : Type*} [CommRing B]
    [CommRing S] [Algebra B S] (m : Ideal B) [m.IsPrime] [IsLocalization.AtPrime S m]
    (J : Ideal B) [FaithfulSMul B J] {d t : B} (ht : t ∉ m)
    (htd : ∀ x ∈ J, t * x ∈ Ideal.span {d}) : algebraMap B S d ∈ nonZeroDivisors S := by
  refine mem_nonZeroDivisors_iff_left.mpr fun z hz => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl z
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hz
  obtain ⟨c, hc⟩ := hz
  have hcta : (c : B) * t * a = 0 := by
    refine FaithfulSMul.eq_of_smul_eq_smul (M := B) (α := J) (m₂ := 0) fun y => ?_
    obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.mp (htd y y.property)
    ext1
    simp only [Submodule.coe_smul, smul_eq_mul, zero_mul]
    linear_combination (c * a : B) * hf.symm + f * hc
  exact (IsLocalization.mk'_eq_zero_iff _ _).mpr
    ⟨⟨c * t, m.primeCompl.mul_mem c.property ht⟩, hcta⟩

section Mul

variable {R : Type*} [CommRing R] (I J : Ideal R) [Module.Invertible R I]

/-- **The product of two invertible ideals is an invertible module**: invertible ideals are flat, so
multiplication `I ⊗ J → I J` is an isomorphism. -/
instance invertible_mul [Module.Invertible R J] : Module.Invertible R ↥(I * J) :=
  .congr (Submodule.LinearDisjoint.of_left_le_one_of_flat (M := I) (N := J)
    (by rw [one_eq_top]; exact le_top)).mulMap

/-- **The powers of an invertible ideal are invertible modules.** -/
instance invertible_pow (n : ℕ) : Module.Invertible R ↥(I ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_top]
    exact .congr Submodule.topEquiv.symm
  | succ n ih =>
    rw [pow_succ]
    exact invertible_mul _ _

end Mul

end Ideal
