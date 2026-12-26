/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Semisimple.Trace.Reduced
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.Algebra.Algebra.Bilinear
import TauCeti.Algebra.Star.Opposite
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.RingTheory.Semisimple.Trace.Form
import TauCeti.RingTheory.Trace.Regular.AlgHom
import TauCeti.RingTheory.TwoSidedIdeal.Pi

/-!
# Functoriality of the reduced trace of a semisimple algebra

The reduced trace `Trd_{B/F}` of a finite-dimensional semisimple algebra over a field `F`
(`TauCeti.Algebra.semisimpleReducedTrace`) is defined through the isotypic components of `B` as a
left module over itself, which are the simple factors of `B`. This file shows that it depends only
on the algebra `B`: it is preserved by isomorphisms of algebras, and on a finite product of algebras
it is the sum of the reduced traces of the factors. It is also preserved by passage to the opposite
algebra and by `F`-linear involutions.

The first two statements compare the simple factors of two algebras. The isotypic components of the
regular module of a semisimple ring are its minimal nonzero two-sided ideals
(`TauCeti.asIdeal_mem_isotypicComponents_iff`), a description which is symmetric in left and right
and preserved by isomorphisms. On a simple factor `c`, the reduced trace is the regular trace
divided by the degree of `c`, which is computed from the dimensions of `c` and of its centre.

The statement for opposite algebras follows from these two and the Wedderburn-Artin theorem, by
comparison with the reduced trace of a central simple algebra (`TauCeti.Algebra.reducedTrace`) on
each simple factor. An `F`-linear involution is an isomorphism with the opposite algebra.

## Main results

* `TauCeti.Algebra.semisimpleReducedTrace_algEquiv`: invariance under isomorphisms of algebras.
* `TauCeti.Algebra.semisimpleReducedTrace_op`: `Trd(bᵒᵖ) = Trd(b)`.
* `TauCeti.Algebra.semisimpleReducedTrace_star`: `Trd(b*) = Trd(b)` for an `F`-linear involution.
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
  · rw [AlgEquiv.toLinearMap_apply, ← SetLike.mem_coe, ← SetLike.mem_coe, Subalgebra.coe_center,
      Subalgebra.coe_center]
    exact MulEquivClass.apply_mem_center_iff e
  · simpa [Algebra.regularTraceForm_apply] using Algebra.regularTraceForm_algHom_apply e.toAlgHom
      e.injective e.toLinearEquiv.finrank_eq y 1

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

omit [FiniteDimensional F B] [IsSemisimpleRing B] in
/-- The simple case of `semisimpleReducedTrace_op`: over the centre, the reduced trace is the
regular trace divided by the degree, and the regular trace is computed by `reducedTrace`. -/
private theorem semisimpleReducedTrace_op_of_isCentral (Z : Type*) [Field Z] [Algebra F Z]
    [Algebra Z B] [IsScalarTower F Z B] [Algebra.IsCentral Z B] [IsSimpleRing B]
    [FiniteDimensional F Z] [FiniteDimensional Z B] (b : B) :
    semisimpleReducedTrace F Bᵐᵒᵖ (op b) = semisimpleReducedTrace F B b := by
  have hdeg : deg Z Bᵐᵒᵖ = deg Z B :=
    deg_eq_of_finrank_eq (opLinearEquiv Z : B ≃ₗ[Z] Bᵐᵒᵖ).symm.finrank_eq
  rw [semisimpleReducedTrace_eq_inv_deg_mul_trace_of_isScalarTower Z,
    semisimpleReducedTrace_eq_inv_deg_mul_trace_of_isScalarTower Z,
    trace_mulLeft_eq_deg_mul_trace_reducedTrace Z, trace_mulLeft_eq_deg_mul_trace_reducedTrace Z,
    hdeg, reducedTrace_op]

/-- **The reduced trace of the opposite algebra** is that of the algebra. -/
@[simp]
theorem semisimpleReducedTrace_op (b : B) :
    semisimpleReducedTrace F Bᵐᵒᵖ (op b) = semisimpleReducedTrace F B b := by
  -- By the Wedderburn-Artin theorem it suffices to treat matrix algebras over division algebras.
  obtain ⟨n, D, d, _, _, _, _, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F B
  rw [← semisimpleReducedTrace_algEquiv ((AlgEquiv.op e).trans (AlgEquiv.piMulOpposite F _)),
    semisimpleReducedTrace_pi, ← semisimpleReducedTrace_algEquiv e, semisimpleReducedTrace_pi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := Subalgebra.finite_centerAlgebra_of_finite (R := F) (A := D i)
  exact semisimpleReducedTrace_op_of_isCentral (Subalgebra.center F (D i)) (e b i)

/-- **The reduced trace is invariant under involutions** which are linear over the base field. -/
@[simp]
theorem semisimpleReducedTrace_star [StarRing F] [TrivialStar F] [StarRing B] [StarModule F B]
    (b : B) : semisimpleReducedTrace F B (star b) = semisimpleReducedTrace F B b := by
  rw [← semisimpleReducedTrace_op, ← starOpAlgEquiv_apply F, semisimpleReducedTrace_algEquiv]

end Algebra

end TauCeti
