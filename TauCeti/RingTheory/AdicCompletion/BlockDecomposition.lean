/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Finite sums of closed blocks in an adic algebra

Let a family be indexed by pairs `(m, j)` with block number `m` and residual index `j`.
Suppose multiplication by `z m` transports block zero to block `m` up to units, and
linear maps extract these blocks. The first `n+1` closed blocks then split as a direct
sum over the first block. The splitting applies even when each block is infinite.
-/

public noncomputable section

namespace TauCeti

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] (I : Ideal A)

/-- The adically closed linear span, computed by approximation modulo every ideal power. -/
@[expose] def adicSpan (s : Set R) : Submodule A R :=
  ⨅ k : ℕ, Submodule.span A s ⊔ I ^ k • (⊤ : Submodule A R)

namespace adicSpan

variable {I} {s t : Set R} {x : R}

/-- Linear maps send a closed span into the closed span of the images. -/
theorem map_mem (f : R →ₗ[A] R) (h : ∀ y ∈ s, f y ∈ Submodule.span A t)
    (hx : x ∈ adicSpan I s) : f x ∈ adicSpan I t := by
  refine (Submodule.mem_iInf _).mpr fun k ↦ ?_
  have hle : Submodule.span A s ⊔ I ^ k • (⊤ : Submodule A R) ≤
      Submodule.comap f (Submodule.span A t ⊔ I ^ k • ⊤) :=
    sup_le (Submodule.span_le.mpr fun y hy ↦ Submodule.mem_sup_left (h y hy))
      ((Submodule.smul_top_le_comap_smul_top _ f).trans (Submodule.comap_mono le_sup_right))
  exact hle ((Submodule.mem_iInf _).mp hx k)

/-- On the closed span, a linear map to a separated module is determined on generators. -/
theorem eqOn [IsHausdorff I R] (f g : R →ₗ[A] R) (h : ∀ y ∈ s, f y = g y)
    (hx : x ∈ adicSpan I s) : f x = g x := by
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun k ↦ SModEq.sub_mem.mpr ?_
  have hle : Submodule.span A s ⊔ I ^ k • (⊤ : Submodule A R) ≤
      Submodule.comap (f - g) (I ^ k • ⊤) := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.smul_top_le_comap_smul_top _ _)
    intro y hy
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, h y hy,
      sub_self, zero_mem]
  exact hle ((Submodule.mem_iInf _).mp hx k)

end adicSpan

namespace AdicBlock

variable {ι : Type*} (v : ℕ → ι → R)

/-- The first `n+1` blocks, with no finiteness restriction inside each block. -/
@[expose] def step (n : ℕ) : Submodule A R :=
  adicSpan I {x | ∃ m ≤ n, ∃ j, v m j = x}

variable {I v} {P : ℕ → R →ₗ[A] R} {z : ℕ → R} {u : ℕ → ι → Aˣ}
  (hmul : ∀ m j, v 0 j * z m = (u m j : A) • v m j)
  (hP : ∀ k m j, P k (v m j) = if k = m then ((u m j)⁻¹ : Aˣ).val • v 0 j else 0)

include hP in
/-- Extracting a block lands in the first closed span. -/
theorem extract_mem {n : ℕ} {x : R} (hx : x ∈ step I v n) (k : ℕ) :
    P k x ∈ step I v 0 := by
  refine adicSpan.map_mem _ ?_ hx
  rintro _ ⟨m, -, j, rfl⟩
  rw [hP]
  split
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, le_rfl, j, rfl⟩)
  · exact zero_mem _

include hmul in
/-- Multiplication transports the closed first block into any higher step. -/
theorem mul_mem {n : ℕ} {x : R} (hx : x ∈ step I v 0) {k : ℕ} (hk : k ≤ n) :
    x * z k ∈ step I v n := by
  refine adicSpan.map_mem (LinearMap.mulRight A (z k)) ?_ hx
  rintro _ ⟨m, hm, j, rfl⟩
  obtain rfl := Nat.eq_zero_of_le_zero hm
  change v 0 j * z k ∈ _
  rw [hmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, j, rfl⟩)

variable [IsHausdorff I R]

include hmul hP in
/-- Extraction after translation is the identity on the matching block and zero elsewhere. -/
theorem extract_mul {x : R} (hx : x ∈ step I v 0) (k m : ℕ) :
    P k (x * z m) = if k = m then x else 0 := by
  let f := (P k).comp (LinearMap.mulRight A (z m))
  suffices f x = (if k = m then LinearMap.id else (0 : R →ₗ[A] R)) x by
    by_cases h : k = m
    · rw [ite_eq_left h] at this ⊢
      exact this
    · rw [ite_eq_right h] at this ⊢
      exact this
  refine adicSpan.eqOn _ _ ?_ hx
  rintro _ ⟨l, hl, j, rfl⟩
  obtain rfl := Nat.eq_zero_of_le_zero hl
  change P k (v 0 j * z m) = _
  rw [hmul, map_smul, hP]
  split <;> simp [smul_smul]

include hmul hP in
/-- The first `n+1` projections reconstruct a vector in step `n`. -/
theorem sum_extract_mul {n : ℕ} {x : R} (hx : x ∈ step I v n) :
    ∑ k : Fin (n + 1), P k x * z k = x := by
  let f := ∑ k : Fin (n + 1), (LinearMap.mulRight A (z k)).comp (P k)
  suffices f x = (LinearMap.id : R →ₗ[A] R) x by
    simpa only [f, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.id_apply] using this
  refine adicSpan.eqOn _ _ ?_ hx
  rintro _ ⟨m, hm, j, rfl⟩
  simp only [f, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    hP, LinearMap.id_apply]
  rw [Finset.sum_eq_single (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (n + 1))]
  · simp only [↓reduceIte, smul_mul_assoc, hmul, smul_smul, Units.inv_mul, one_smul]
  · intro k _ hk
    rw [ite_eq_right (show k.val ≠ m from fun h ↦ hk (Fin.ext h)), zero_mul]
  · simp

variable {S : Type*} [CommRing S] {ρ : S →+* R} (hinj : Function.Injective ρ)
  (hr : Set.range ρ = ↑(step I v 0))

include hmul hP hr in
/-- The projection extracts the actual coefficient, including its image in the algebra. -/
theorem extract_sum {n : ℕ} (a : Fin (n + 1) → S) (k : Fin (n + 1)) :
    P k (∑ m, ρ (a m) * z m) = ρ (a k) := by
  have h (m) : ρ (a m) ∈ step I v 0 := by
    rw [← SetLike.mem_coe, ← hr]
    exact Set.mem_range_self _
  rw [map_sum, Finset.sum_eq_single k]
  · rw [extract_mul hmul hP (h k), ite_eq_left rfl]
  · intro m _ hm
    rw [extract_mul hmul hP (h m), ite_eq_right (fun he ↦ hm (Fin.ext he.symm))]
  · simp

include hmul hP hr hinj in
/-- Every element of the first `n+1` blocks has a unique expression in the translates
of block zero, with coefficients in the ring parametrizing the bottom block. -/
theorem existsUnique_expansion {n : ℕ} {x : R} (hx : x ∈ step I v n) :
    ∃! a : Fin (n + 1) → S, ∑ k, ρ (a k) * z k = x := by
  have h (k : Fin (n + 1)) : ∃ a, ρ a = P k x := by
    change P k x ∈ Set.range ρ
    rw [hr]
    exact extract_mem hP hx k
  choose a ha using h
  refine ⟨a, ?_, fun b hb ↦ funext fun k ↦ hinj ?_⟩
  · simp only [ha]
    exact sum_extract_mul hmul hP hx
  · rw [ha, ← hb, extract_sum hmul hP hr]

end AdicBlock

end TauCeti
