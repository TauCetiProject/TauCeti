/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Semisimple.Trace.Reduced
import TauCeti.Algebra.Algebra.Bilinear
import TauCeti.RingTheory.Semisimple.Trace.Form
import TauCeti.RingTheory.Trace.Regular.Opposite
import TauCeti.RingTheory.TwoSidedIdeal.Pi

/-!
# Functoriality of the reduced trace of a semisimple algebra

The reduced trace `Trd_{B/F}` of a finite-dimensional semisimple algebra over a field `F`
(`TauCeti.Algebra.semisimpleReducedTrace`) is defined through the isotypic components of `B` as a
left module over itself, which are the simple factors of `B`. This file shows that it depends only
on the algebra `B`: it is preserved by isomorphisms of algebras, and on a finite product of algebras
it is the sum of the reduced traces of the factors. If `F` has characteristic zero, it is also
preserved by passage to the opposite algebra and by `F`-linear involutions.

All four statements compare the simple factors of two algebras. The isotypic components of the
regular module of a semisimple ring are its minimal nonzero two-sided ideals
(`TauCeti.asIdeal_mem_isotypicComponents_iff`), a description which is symmetric in left and right
and preserved by isomorphisms. On a simple factor `c`, the reduced trace is the regular trace
divided by the degree of `c`, which is computed from the dimensions of `c` and of its centre.

## Main results

* `TauCeti.Algebra.semisimpleReducedTrace_algEquiv`: invariance under isomorphisms of algebras.
* `TauCeti.Algebra.semisimpleReducedTrace_op`: `Trd(bᵒᵖ) = Trd(b)` in characteristic zero.
* `TauCeti.Algebra.semisimpleReducedTrace_star`: `Trd(b*) = Trd(b)` for an `F`-linear involution, in
  characteristic zero.
* `TauCeti.Algebra.semisimpleReducedTrace_pi`: on a finite product the reduced trace is the sum of
  the reduced traces of the components.
-/

public section

open Module MulOpposite

namespace TauCeti

namespace Algebra

variable {F B B' : Type*} [Field F] [Ring B] [Algebra F B] [Ring B'] [Algebra F B']

variable [FiniteDimensional F B] [IsSemisimpleRing B]

/-- The reduced trace on a simple factor `I` is determined by the dimensions of `I` and of its
centre and by the regular trace. So it is preserved by a linear injection which identifies `I` with
a simple factor `I'` of another algebra and preserves central elements and regular traces. -/
private theorem semisimpleReducedTrace_eq_of_isAtom [FiniteDimensional F B'] [IsSemisimpleRing B']
    {e : B →ₗ[F] B'} (he : Function.Injective e) {I : TwoSidedIdeal B} {I' : TwoSidedIdeal B'}
    (hI : IsAtom I) (hI' : IsAtom I')
    (hmap : ∀ y, y ∈ I' ↔ ∃ x ∈ I, e x = y)
    (hcenter : ∀ x ∈ I, e x ∈ Subalgebra.center F B' ↔ x ∈ Subalgebra.center F B)
    (htrace : ∀ x ∈ I, LinearMap.trace F B' (Algebra.lmul F B' (e x)) =
      LinearMap.trace F B (Algebra.lmul F B x)) {x : B} (hx : x ∈ I) :
    semisimpleReducedTrace F B' (e x) = semisimpleReducedTrace F B x := by
  have hmap' : I'.asIdeal.restrictScalars F = (I.asIdeal.restrictScalars F).map e := by
    ext y
    simp [hmap, TwoSidedIdeal.mem_asIdeal]
  have hinf : I'.asIdeal.restrictScalars F ⊓ Subalgebra.toSubmodule (Subalgebra.center F B') =
      (I.asIdeal.restrictScalars F ⊓ Subalgebra.toSubmodule (Subalgebra.center F B)).map e := by
    ext y
    simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.restrictScalars_mem,
      Subalgebra.mem_toSubmodule, TwoSidedIdeal.mem_asIdeal, hmap]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact ⟨z, ⟨hz, (hcenter z hz).mp hy⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzc⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (hcenter z hz).mpr hzc⟩
  have hdeg : idealDeg F I'.asIdeal = idealDeg F I.asIdeal := by
    rw [idealDeg_def, idealDeg_def, hinf, hmap',
      ← (Submodule.equivMapOfInjective e he _).finrank_eq,
      ← (Submodule.equivMapOfInjective e he _).finrank_eq]
  rw [semisimpleReducedTrace_eq_inv_idealDeg_mul_trace_of_mem
      (asIdeal_mem_isotypicComponents_iff.mpr hI')
      (TwoSidedIdeal.mem_asIdeal.mpr ((hmap _).mpr ⟨x, hx, rfl⟩)),
    semisimpleReducedTrace_eq_inv_idealDeg_mul_trace_of_mem
      (asIdeal_mem_isotypicComponents_iff.mpr hI) (TwoSidedIdeal.mem_asIdeal.mpr hx), hdeg,
    ← lsmul_eq_mulLeft, ← lsmul_eq_mulLeft, ← lmul_eq_lsmul, ← lmul_eq_lsmul, htrace x hx]

/-- **The reduced trace is invariant under isomorphisms of algebras.** -/
@[simp]
theorem semisimpleReducedTrace_algEquiv (e : B ≃ₐ[F] B') (b : B) :
    semisimpleReducedTrace F B' (e b) = semisimpleReducedTrace F B b := by
  have := Module.Finite.equiv e.toLinearEquiv
  have := e.toRingEquiv.isSemisimpleRing
  refine LinearMap.congr_fun (f := (semisimpleReducedTrace F B').comp e.toLinearMap)
    (addMonoidHom_ext_of_isAtom fun I hI x hx ↦ ?_) b
  refine semisimpleReducedTrace_eq_of_isAtom (e := e.toLinearMap) e.injective hI
    ((e.toRingEquiv.mapTwoSidedIdeal.isAtom_iff I).mpr hI) (fun y ↦ ?_) (fun y _ ↦ ?_)
    (fun y _ ↦ ?_) hx
  · rw [RingEquiv.mapTwoSidedIdeal_apply, TwoSidedIdeal.mem_comap]
    exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩, by
      rintro ⟨z, hz, rfl⟩
      simpa using hz⟩
  · simp only [Subalgebra.mem_center_iff, AlgEquiv.toLinearMap_apply]
    exact ⟨fun H z ↦ e.injective (by simpa using H (e z)), fun H z ↦ by
      simpa using congrArg e (H (e.symm z))⟩
  · rw [← LinearMap.trace_conj' _ e.toLinearEquiv]
    congr 1
    ext z
    simp [LinearEquiv.conj_apply]

/-- **The reduced trace of the opposite algebra** is that of the algebra. -/
@[simp]
theorem semisimpleReducedTrace_op [CharZero F] (b : B) :
    semisimpleReducedTrace F Bᵐᵒᵖ (op b) = semisimpleReducedTrace F B b := by
  refine LinearMap.congr_fun
    (f := (semisimpleReducedTrace F Bᵐᵒᵖ).comp (opLinearEquiv F : B ≃ₗ[F] Bᵐᵒᵖ).toLinearMap)
    (addMonoidHom_ext_of_isAtom fun I hI x hx ↦ ?_) b
  refine semisimpleReducedTrace_eq_of_isAtom
    (e := (opLinearEquiv F : B ≃ₗ[F] Bᵐᵒᵖ).toLinearMap) (opLinearEquiv F).injective hI
    ((TwoSidedIdeal.opOrderIso.isAtom_iff I).mpr hI) (fun y ↦ ?_) (fun y _ ↦ ?_)
    (fun y _ ↦ ?_) hx
  · simp only [TwoSidedIdeal.opOrderIso_apply, TwoSidedIdeal.mem_op_iff,
      LinearEquiv.coe_toLinearMap, coe_opLinearEquiv]
    exact ⟨fun hy ↦ ⟨unop y, hy, op_unop y⟩, by rintro ⟨z, hz, rfl⟩; rwa [unop_op]⟩
  · simp only [Subalgebra.mem_center_iff, LinearEquiv.coe_toLinearMap, coe_opLinearEquiv,
      op_surjective.forall, ← op_mul, op_inj]
    exact forall_congr' fun _ ↦ eq_comm
  · rw [LinearEquiv.coe_toLinearMap, coe_opLinearEquiv]
    exact Algebra.trace_lmul_op nondegenerate_regularTraceForm y

/-- **The reduced trace is invariant under involutions** which are linear over the base field. -/
@[simp]
theorem semisimpleReducedTrace_star [CharZero F] [StarRing F] [TrivialStar F] [StarRing B]
    [StarModule F B] (b : B) :
    semisimpleReducedTrace F B (star b) = semisimpleReducedTrace F B b := by
  -- The involution is an isomorphism of `F`-algebras `B ≃ₐ[F] Bᵐᵒᵖ`.
  let f : B ≃ₐ[F] Bᵐᵒᵖ := { starRingEquiv with map_smul' := fun c x ↦ by simp [star_smul] }
  have hf : f b = op (star b) := starRingEquiv_apply b
  rw [← semisimpleReducedTrace_op, ← hf, semisimpleReducedTrace_algEquiv]

section Pi

variable {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]
  [∀ i, FiniteDimensional F (A i)] [∀ i, IsSemisimpleRing (A i)]

/-- The reduced trace of an element of one factor of a finite product of algebras. -/
@[simp]
theorem semisimpleReducedTrace_pi_single [DecidableEq ι] (i : ι) (a : A i) :
    semisimpleReducedTrace F (∀ i, A i) (Pi.single i a) = semisimpleReducedTrace F (A i) a := by
  have := Fintype.ofFinite ι
  refine LinearMap.congr_fun
    (f := (semisimpleReducedTrace F (∀ i, A i)).comp (LinearMap.single F A i))
    (addMonoidHom_ext_of_isAtom fun I hI x hx ↦ ?_) a
  refine semisimpleReducedTrace_eq_of_isAtom (e := LinearMap.single F A i)
    (Pi.single_injective i) hI hI.piSingle (fun _ ↦ TwoSidedIdeal.mem_piSingle) ?_ ?_ hx
  · intro y _
    simp only [Subalgebra.mem_center_iff, LinearMap.single_apply]
    refine ⟨fun H z ↦ ?_, fun H z ↦ ?_⟩
    · simpa using congrFun (H (Pi.single i z)) i
    · rw [← Pi.single_mul_left, ← Pi.single_mul_right, H]
  · intro y _
    have := Algebra.regularTraceForm_pi_apply (R := F) (A := A) (Pi.single i y) 1
    simp only [Algebra.regularTraceForm_apply, mul_one, Pi.one_apply] at this
    rw [LinearMap.single_apply, this, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp

/-- **The reduced trace of a finite product of algebras** is the sum of the reduced traces of the
components. -/
theorem semisimpleReducedTrace_pi [Fintype ι] (a : ∀ i, A i) :
    semisimpleReducedTrace F (∀ i, A i) a = ∑ i, semisimpleReducedTrace F (A i) (a i) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single a, map_sum]
  simp

end Pi

end Algebra

end TauCeti
