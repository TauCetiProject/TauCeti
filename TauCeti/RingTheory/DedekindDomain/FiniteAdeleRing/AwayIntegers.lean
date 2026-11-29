/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

/-!
# Integers in the finite adeles away from a set of places

The integral subring consists of the adeles integral at every retained place. In the splitting
along a finite set of places, it can be tested by extending the coordinates by zero at the
omitted places. In particular it is open, so its indicator can be used as a Fourier test function.
-/

public section

open IsDedekindDomain

namespace IsDedekindDomain.FiniteAdeleRing.Away

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {S : Set (HeightOneSpectrum R)}

/-- The subring of finite adeles away from `S` integral at every place outside `S`. -/
def integers : Subring (Away R K S) where
  carrier := {x | ∀ v : (Sᶜ : Set (HeightOneSpectrum R)), x v ∈ v.val.adicCompletionIntegers K}
  zero_mem' := fun _ ↦ by simp
  one_mem' := fun _ ↦ by simp
  add_mem' hx hy v := by simpa only [add_apply] using add_mem (hx v) (hy v)
  mul_mem' hx hy v := by simpa only [mul_apply] using mul_mem (hx v) (hy v)
  neg_mem' hx v := by simpa only [neg_apply] using neg_mem (hx v)

/-- Integrality in the away ring means integrality in each of its local coordinates. -/
@[simp] theorem mem_integers {x : Away R K S} :
    x ∈ integers ↔ ∀ v : (Sᶜ : Set (HeightOneSpectrum R)), x v ∈ v.val.adicCompletionIntegers K :=
  Iff.rfl

/-- Extending by zero at the omitted places preserves and reflects integrality. -/
theorem awayEquiv_symm_zero_mem_integralAdeles_iff (hS : S.Finite) (x : Away R K S) :
    (awayEquiv R K hS).symm (0, x) ∈ integralAdeles R K ↔ x ∈ integers := by
  rw [mem_integralAdeles, mem_integers]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · rcases v with ⟨v, hv⟩
    simpa only [awayEquiv_symm_apply_of_notMem _ _ hS _ _ hv] using h v
  · by_cases hv : v ∈ S
    · simp [hv]
    · simpa only [awayEquiv_symm_apply_of_notMem _ _ hS _ _ hv] using h ⟨v, hv⟩

/-- Integers in the away ring form an open subring. -/
theorem isOpen_integers (hS : S.Finite) :
    IsOpen (↑(integers : Subring (Away R K S)) : Set (Away R K S)) := by
  have h := (isOpen_integralAdeles R K).preimage
    ((awayEquiv R K hS).symm.continuous.comp
      ((continuous_const (y := (0 : ∀ v : S, v.val.adicCompletion K))).prodMk continuous_id))
  convert h using 1
  ext x
  exact (awayEquiv_symm_zero_mem_integralAdeles_iff hS x).symm

end IsDedekindDomain.FiniteAdeleRing.Away
