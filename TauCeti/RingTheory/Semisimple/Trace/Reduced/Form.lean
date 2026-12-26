/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.RingTheory.Discriminant
public import TauCeti.Algebra.CentralSimple.TraceForm
public import TauCeti.LinearAlgebra.BilinearMap.Gram.Determinant
public import TauCeti.RingTheory.Discriminant.Regular
public import TauCeti.RingTheory.Semisimple.Trace.Reduced
import TauCeti.RingTheory.Semisimple.Trace.Form
import TauCeti.RingTheory.Semisimple.Trace.Reduced.Functorial

/-!
# The reduced trace form and reduced trace discriminants

Let `B` be a finite-dimensional semisimple algebra over a field `F` of characteristic zero. The
**reduced trace form** of `B` is the symmetric bilinear form `(x, y) ↦ Trd_{B/F}(x y)`. It is
nondegenerate: on a simple factor `c` of `B` the regular trace form is `d_c` times the reduced trace
form, where the degree `d_c` is nonzero in `F`, and the regular trace form is nondegenerate. The
determinant `det (Trd(vᵢ vⱼ))` of a finite family `v` is its **reduced trace
discriminant**. It is nonzero on a basis. It is the Gram determinant of the reduced trace form, so
the change of family and change of basis formulas are those of `LinearMap.BilinForm.gramDet`: a
change of family with matrix `P` multiplies it by `det P ^ 2`
(`LinearMap.BilinForm.gramDet_sum_smul`).

For the trace of left multiplication the corresponding notions are `Algebra.regularTraceForm` and
`Algebra.regularDiscr`. They differ from the reduced ones by powers of the degrees of the simple
factors: on `M₂(ℚ)` the regular trace form is twice the reduced trace form.

## Main definitions

* `TauCeti.Algebra.semisimpleReducedTraceForm F B`: the bilinear form `(x, y) ↦ Trd_{B/F}(x y)`.
* `TauCeti.Algebra.semisimpleReducedTraceFormIsometryEquiv e`: an isomorphism `e` of algebras as an
  isometry of their reduced trace forms.
* `TauCeti.Algebra.semisimpleReducedTraceDiscr F v`: the determinant of the matrix
  `Trd_{B/F}(vᵢ vⱼ)`.

## Main results

* `TauCeti.Algebra.semisimpleReducedTraceForm_eq_reducedTraceForm`: for a central simple algebra
  whose degree is nonzero in `F` it is the form `TauCeti.Algebra.reducedTraceForm`.
* `TauCeti.Algebra.nondegenerate_semisimpleReducedTraceForm`: the reduced trace form of a
  finite-dimensional semisimple algebra in characteristic zero is nondegenerate.
* `TauCeti.Algebra.semisimpleReducedTraceDiscr_ne_zero`: the reduced trace discriminant of a basis
  is nonzero.
* `TauCeti.Algebra.semisimpleReducedTraceDiscr_eq_discr`: for a field extension it is Mathlib's
  `Algebra.discr`.
* `TauCeti.Algebra.regularDiscr_eq_deg_pow_mul_semisimpleReducedTraceDiscr`: for a central simple
  algebra `B`, the regular discriminant of a family of `m` elements is `(deg B) ^ m` times the
  reduced one.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti

namespace Algebra

section Form

variable (F B : Type*) [Field F] [Ring B] [Algebra F B]

/-- The **reduced trace form** `(x, y) ↦ Trd_{B/F}(x y)` of an algebra `B` over a field `F`, where
`Trd_{B/F}` is `TauCeti.Algebra.semisimpleReducedTrace F B`.

This is the classical reduced trace form if `B` is finite-dimensional and semisimple and the degrees
of its simple factors are nonzero in `F`, for instance in characteristic zero. On a simple factor
whose degree is zero in `F`, `semisimpleReducedTrace` vanishes and need not be the reduced trace. -/
noncomputable def semisimpleReducedTraceForm : LinearMap.BilinForm F B :=
  (LinearMap.mul F B).compr₂ (semisimpleReducedTrace F B)

variable {F B}

@[simp]
theorem semisimpleReducedTraceForm_apply (x y : B) :
    semisimpleReducedTraceForm F B x y = semisimpleReducedTrace F B (x * y) :=
  (rfl)

variable (F B) in
/-- The reduced trace form is symmetric. -/
theorem isSymm_semisimpleReducedTraceForm : (semisimpleReducedTraceForm F B).IsSymm :=
  ⟨fun x y ↦ semisimpleReducedTrace_mul_comm x y⟩

variable (F) in
/-- The reduced trace form of a field extension is the trace form. -/
theorem semisimpleReducedTraceForm_eq_traceForm (E : Type*) [Field E] [Algebra F E] :
    semisimpleReducedTraceForm F E = Algebra.traceForm F E := by
  ext x y
  simp

/-- On a central simple algebra whose degree is nonzero in `F`, for instance in characteristic zero,
the reduced trace form of the underlying semisimple algebra is the reduced trace form of the central
simple algebra. -/
theorem semisimpleReducedTraceForm_eq_reducedTraceForm [Algebra.IsCentral F B] [IsSimpleRing B]
    [FiniteDimensional F B] (hdeg : (deg F B : F) ≠ 0) :
    semisimpleReducedTraceForm F B = reducedTraceForm F B := by
  ext x y
  simp [semisimpleReducedTrace_eq_reducedTrace_of_ne_zero hdeg]

/-- **The reduced trace form is nondegenerate** on a finite-dimensional semisimple algebra over a
field of characteristic zero. -/
theorem nondegenerate_semisimpleReducedTraceForm [CharZero F] [FiniteDimensional F B]
    [IsSemisimpleRing B] : (semisimpleReducedTraceForm F B).Nondegenerate := by
  refine (isSymm_semisimpleReducedTraceForm F B).isRefl.nondegenerate_iff_separatingLeft.mpr
    fun x hx ↦ ?_
  refine (nondegenerate_regularTraceForm (K := F) (A := B)).1 x fun y ↦ ?_
  -- On a simple factor the regular trace is a multiple of the reduced trace.
  obtain ⟨μ, hμ, rfl⟩ := exists_sum_eq_of_isotypicComponents y
  rw [map_sum]
  refine Finset.sum_eq_zero fun (c : Ideal B) hc ↦ ?_
  have h := trace_mulLeft_eq_idealDeg_mul_semisimpleReducedTrace (F := F)
    ((Set.Finite.mem_toFinset _).mp hc) (c.mul_mem_left x (hμ c))
  rw [← semisimpleReducedTraceForm_apply, hx, mul_zero] at h
  rw [Algebra.regularTraceForm_apply_eq_trace_mulLeft, h]

/-- An isomorphism of algebras is an isometry of the reduced trace forms. -/
noncomputable def semisimpleReducedTraceFormIsometryEquiv [FiniteDimensional F B]
    [IsSemisimpleRing B] {B' : Type*} [Ring B'] [Algebra F B'] (e : B ≃ₐ[F] B') :
    (semisimpleReducedTraceForm F B).IsometryEquiv (semisimpleReducedTraceForm F B') :=
  { e.toLinearEquiv with
    map_app' x y := by
      simp [← map_mul] }

@[simp]
theorem semisimpleReducedTraceFormIsometryEquiv_toLinearEquiv [FiniteDimensional F B]
    [IsSemisimpleRing B] {B' : Type*} [Ring B'] [Algebra F B'] (e : B ≃ₐ[F] B') :
    (semisimpleReducedTraceFormIsometryEquiv e).toLinearEquiv = e.toLinearEquiv :=
  (rfl)

@[simp]
theorem semisimpleReducedTraceFormIsometryEquiv_apply [FiniteDimensional F B]
    [IsSemisimpleRing B] {B' : Type*} [Ring B'] [Algebra F B'] (e : B ≃ₐ[F] B') (x : B) :
    semisimpleReducedTraceFormIsometryEquiv e x = e x :=
  (rfl)

end Form

section Discr

variable (F : Type*) {B ι : Type*} [Field F] [Ring B] [Algebra F B] [Fintype ι] [DecidableEq ι]

/-- The **reduced trace discriminant** of a finite family `v` in an algebra `B` over a field `F`:
the determinant of the matrix `Trd_{B/F}(vᵢ vⱼ)`, where `Trd_{B/F}` is
`TauCeti.Algebra.semisimpleReducedTrace F B`.

This is the classical discriminant for the reduced trace if `B` is finite-dimensional and semisimple
and the degrees of its simple factors are nonzero in `F`, for instance in characteristic zero.
On a simple factor whose degree is zero in `F`, `semisimpleReducedTrace` vanishes and need not be
the reduced trace. -/
noncomputable def semisimpleReducedTraceDiscr (v : ι → B) : F :=
  (semisimpleReducedTraceForm F B).gramDet v

/-- The reduced trace discriminant is the Gram determinant of the reduced trace form. -/
theorem semisimpleReducedTraceDiscr_eq_gramDet (v : ι → B) :
    semisimpleReducedTraceDiscr F v = (semisimpleReducedTraceForm F B).gramDet v :=
  (rfl)

theorem semisimpleReducedTraceDiscr_def (v : ι → B) :
    semisimpleReducedTraceDiscr F v =
      (Matrix.of fun i j ↦ semisimpleReducedTrace F B (v i * v j)).det := by
  simp only [semisimpleReducedTraceDiscr_eq_gramDet, LinearMap.BilinForm.gramDet_def,
    semisimpleReducedTraceForm_apply]

/-- The reduced trace discriminant of a family in a field extension is its discriminant. -/
theorem semisimpleReducedTraceDiscr_eq_discr {E : Type*} [Field E] [Algebra F E] (v : ι → E) :
    semisimpleReducedTraceDiscr F v = Algebra.discr F v := by
  rw [semisimpleReducedTraceDiscr_eq_gramDet, semisimpleReducedTraceForm_eq_traceForm,
    Algebra.discr_eq_gramDet]

variable {F}

/-- Isomorphisms of algebras preserve reduced trace discriminants. -/
@[simp]
theorem semisimpleReducedTraceDiscr_algEquiv_comp [FiniteDimensional F B] [IsSemisimpleRing B]
    {B' : Type*} [Ring B'] [Algebra F B'] (e : B ≃ₐ[F] B') (v : ι → B) :
    semisimpleReducedTraceDiscr F (e ∘ v) = semisimpleReducedTraceDiscr F v := by
  simpa only [semisimpleReducedTraceDiscr_eq_gramDet, Function.comp_def,
    semisimpleReducedTraceFormIsometryEquiv_apply] using
    LinearMap.BilinForm.gramDet_comp_isometryEquiv (semisimpleReducedTraceFormIsometryEquiv e) v

/-- **Regular and reduced trace discriminants of a central simple algebra.** The discriminant of a
family of `m` elements for the trace of left multiplication is `(deg B) ^ m` times its reduced trace
discriminant. -/
theorem regularDiscr_eq_deg_pow_mul_semisimpleReducedTraceDiscr [Algebra.IsCentral F B]
    [IsSimpleRing B] [FiniteDimensional F B] (v : ι → B) :
    Algebra.regularDiscr F v =
      (deg F B : F) ^ Fintype.card ι * semisimpleReducedTraceDiscr F v := by
  have hform : Algebra.regularTraceForm F B = (deg F B : F) • semisimpleReducedTraceForm F B := by
    refine LinearMap.ext₂ fun x y ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, semisimpleReducedTraceForm_apply, smul_eq_mul,
      Algebra.regularTraceForm_apply_eq_trace_mulLeft, trace_mulLeft_eq_deg_mul_reducedTrace]
    by_cases hdeg : (deg F B : F) = 0
    · rw [hdeg, zero_mul, zero_mul]
    · rw [semisimpleReducedTrace_eq_reducedTrace_of_ne_zero hdeg]
  rw [Algebra.regularDiscr_eq_gramDet, semisimpleReducedTraceDiscr_eq_gramDet, hform,
    LinearMap.BilinForm.gramDet_smul_left]

/-- **The reduced trace discriminant of a basis is nonzero**, for a semisimple algebra over a field
of characteristic zero. -/
theorem semisimpleReducedTraceDiscr_ne_zero [CharZero F] [IsSemisimpleRing B] (b : Basis ι F B) :
    semisimpleReducedTraceDiscr F b ≠ 0 := by
  have := Module.Finite.of_basis b
  rw [semisimpleReducedTraceDiscr_eq_gramDet, LinearMap.BilinForm.gramDet_eq_det_toMatrix]
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
    nondegenerate_semisimpleReducedTraceForm

end Discr

end Algebra

end TauCeti
