/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.RingTheory.Discriminant
public import TauCeti.Algebra.CentralSimple.TraceForm
public import TauCeti.RingTheory.Discriminant.Regular
public import TauCeti.RingTheory.Semisimple.Trace.Reduced
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.CentralSimple.ReducedTrace.Integral
import TauCeti.RingTheory.Semisimple.Trace.Form
import TauCeti.RingTheory.Semisimple.Trace.Reduced.Functorial

/-!
# The reduced trace form and reduced trace discriminants

Let `B` be a finite-dimensional semisimple algebra over a field `F` of characteristic zero. The
**reduced trace form** of `B` is the symmetric bilinear form `(x, y) ↦ Trd_{B/F}(x y)`. It is
nondegenerate: on a simple factor `c` of `B` the regular trace form is `d_c` times the reduced trace
form, where the degree `d_c` is nonzero in `F`, and the regular trace form is nondegenerate. The
determinant `det (Trd(vᵢ vⱼ))` of a finite family `v` is its **reduced trace
discriminant**. It is nonzero on a basis, and a change of family with matrix `P` multiplies it
by `det P ^ 2`.

The reduced trace of an element integral over a subring `R` of `F` is integral over `R`. On a
central simple algebra it becomes the trace of an integral matrix over a splitting field, and the
general case follows by the Wedderburn-Artin theorem. So the reduced trace discriminant of a family
in an order over an integrally closed domain lies in that domain.

For the trace of left multiplication the corresponding notions are `Algebra.regularTraceForm` and
`Algebra.regularDiscr`. They differ from the reduced ones by powers of the degrees of the simple
factors: on `M₂(ℚ)` the regular trace form is twice the reduced trace form.

## Main definitions

* `TauCeti.Algebra.semisimpleReducedTraceForm F B`: the bilinear form `(x, y) ↦ Trd_{B/F}(x y)`.
* `TauCeti.Algebra.reducedTraceDiscr F v`: the determinant of the matrix `Trd_{B/F}(vᵢ vⱼ)`.

## Main results

* `TauCeti.Algebra.semisimpleReducedTraceForm_eq_reducedTraceForm`: for a central simple algebra it
  is the form `TauCeti.Algebra.reducedTraceForm`.
* `TauCeti.Algebra.nondegenerate_semisimpleReducedTraceForm`: the reduced trace form of a
  finite-dimensional semisimple algebra in characteristic zero is nondegenerate.
* `TauCeti.Algebra.isIntegral_semisimpleReducedTrace`: the reduced trace of an integral element is
  integral.
* `TauCeti.Algebra.reducedTraceDiscr_eq_det_toMatrix_sq_mul`: the change of basis formula.
* `TauCeti.Algebra.reducedTraceDiscr_ne_zero`: the reduced trace discriminant of a basis is nonzero.
* `TauCeti.Algebra.reducedTraceDiscr_eq_discr`: for a field extension it is Mathlib's
  `Algebra.discr`.
* `TauCeti.Algebra.regularDiscr_eq_deg_pow_mul_reducedTraceDiscr`: for a central simple algebra `B`,
  the regular discriminant of a family of `m` elements is `(deg B) ^ m` times the reduced one.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti

namespace Algebra

section Form

variable (F B : Type*) [Field F] [Ring B] [Algebra F B]

/-- The **reduced trace form** `(x, y) ↦ Trd_{B/F}(x y)` of an algebra `B` over a field `F`. -/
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

/-- On a central simple algebra in characteristic zero, the reduced trace form of the underlying
semisimple algebra is the reduced trace form of the central simple algebra. -/
theorem semisimpleReducedTraceForm_eq_reducedTraceForm [CharZero F] [Algebra.IsCentral F B]
    [IsSimpleRing B] [FiniteDimensional F B] :
    semisimpleReducedTraceForm F B = reducedTraceForm F B := by
  ext x y
  simp [semisimpleReducedTrace_eq_reducedTrace]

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
  rw [Algebra.regularTraceForm_apply]
  -- `Algebra.lmul F B x` is by definition `LinearMap.mulLeft F x`.
  exact h

end Form

section Integral

variable {R F B : Type*} [CommRing R] [Field F] [Algebra R F] [Ring B] [Algebra F B] [Algebra R B]
  [IsScalarTower R F B] [FiniteDimensional F B] [CharZero F]

/-- The simple case of `isIntegral_semisimpleReducedTrace`, by passing to the centre. -/
private theorem isIntegral_semisimpleReducedTrace_of_isSimpleRing [IsSimpleRing B] {b : B}
    (hb : IsIntegral R b) : IsIntegral R (semisimpleReducedTrace F B b) := by
  let Z := Subring.center B
  let : Field Z := (IsSimpleRing.isField_center B).toField
  let : Algebra F Z := ((algebraMap F B).codRestrict (Subring.center B) fun x ↦
    Subring.mem_center_iff.mpr fun y ↦ (Algebra.commutes x y).symm).toAlgebra
  have : IsScalarTower F Z B := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra R Z := Algebra.compHom Z (algebraMap R F)
  have : IsScalarTower R F Z := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R Z B := .of_algebraMap_eq fun r ↦ IsScalarTower.algebraMap_apply R F B r
  have : Algebra.IsCentral Z B := ⟨fun x hx ↦ Algebra.mem_bot.mpr
    ⟨⟨x, Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hx)⟩, rfl⟩⟩
  have : FiniteDimensional F Z :=
    .of_injective (IsScalarTower.toAlgHom F Z B).toLinearMap Subtype.val_injective
  have : FiniteDimensional Z B := Module.Finite.of_restrictScalars_finite F Z B
  rw [semisimpleReducedTrace_eq_trace_reducedTrace Z]
  exact Algebra.isIntegral_trace (isIntegral_reducedTrace hb)

/-- **Reduced traces of integral elements are integral.** Let `F` be a field of characteristic zero
which is an algebra over `R`, and `B` a finite-dimensional semisimple `F`-algebra. The reduced trace
of an element of `B` integral over `R` is integral over `R`. -/
theorem isIntegral_semisimpleReducedTrace [IsSemisimpleRing B] {b : B} (hb : IsIntegral R b) :
    IsIntegral R (semisimpleReducedTrace F B b) := by
  classical
  obtain ⟨n, D, d, _, _, _, _, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F B
  let (i : Fin n) : Algebra R (D i) := Algebra.compHom (D i) (algebraMap R F)
  have (i : Fin n) : IsScalarTower R F (D i) := .of_algebraMap_eq fun _ ↦ rfl
  rw [← semisimpleReducedTrace_algEquiv e, semisimpleReducedTrace_pi]
  refine IsIntegral.sum _ fun i _ ↦ isIntegral_semisimpleReducedTrace_of_isSimpleRing ?_
  exact hb.map ((Pi.evalAlgHom R (fun i ↦ Matrix (Fin (d i)) (Fin (d i)) (D i)) i).comp
    (e.restrictScalars R).toAlgHom)

end Integral

section Discr

variable (F : Type*) {B ι : Type*} [Field F] [Ring B] [Algebra F B] [Fintype ι] [DecidableEq ι]

/-- The **reduced trace discriminant** of a finite family `v` in an algebra `B` over a field `F`:
the determinant of the matrix `Trd_{B/F}(vᵢ vⱼ)`. -/
noncomputable def reducedTraceDiscr (v : ι → B) : F :=
  (Matrix.of fun i j ↦ semisimpleReducedTrace F B (v i * v j)).det

theorem reducedTraceDiscr_def (v : ι → B) :
    reducedTraceDiscr F v = (Matrix.of fun i j ↦ semisimpleReducedTrace F B (v i * v j)).det :=
  (rfl)

/-- The reduced trace discriminant of a basis is the determinant of the reduced trace form in it. -/
theorem reducedTraceDiscr_eq_det_toMatrix (b : Basis ι F B) :
    reducedTraceDiscr F b =
      (LinearMap.BilinForm.toMatrix b (semisimpleReducedTraceForm F B)).det := by
  rw [reducedTraceDiscr_def]
  congr 1
  ext i j
  simp [LinearMap.BilinForm.toMatrix_apply]

/-- The reduced trace discriminant of a family in a field extension is its discriminant. -/
theorem reducedTraceDiscr_eq_discr {E : Type*} [Field E] [Algebra F E] (v : ι → E) :
    reducedTraceDiscr F v = Algebra.discr F v := by
  rw [reducedTraceDiscr_def, Algebra.discr_def]
  congr 1
  ext i j
  simp [Algebra.traceMatrix_apply]

variable {F}

/-- Reindexing a family does not change its reduced trace discriminant. -/
@[simp]
theorem reducedTraceDiscr_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (v : ι → B)
    (e : κ ≃ ι) :
    reducedTraceDiscr F (v ∘ e) = reducedTraceDiscr F v :=
  Matrix.det_submatrix_equiv_self e (Matrix.of fun i j ↦ semisimpleReducedTrace F B (v i * v j))

/-- Isomorphisms of algebras preserve reduced trace discriminants. -/
@[simp]
theorem reducedTraceDiscr_algEquiv_comp [FiniteDimensional F B] [IsSemisimpleRing B] {B' : Type*}
    [Ring B'] [Algebra F B'] [FiniteDimensional F B'] [IsSemisimpleRing B'] (e : B ≃ₐ[F] B')
    (v : ι → B) : reducedTraceDiscr F (e ∘ v) = reducedTraceDiscr F v := by
  simp only [reducedTraceDiscr_def, Function.comp_apply, ← map_mul, semisimpleReducedTrace_algEquiv]

/-- **Regular and reduced trace discriminants of a central simple algebra.** The discriminant of a
family of `m` elements for the trace of left multiplication is `(deg B) ^ m` times its reduced trace
discriminant. -/
theorem regularDiscr_eq_deg_pow_mul_reducedTraceDiscr [CharZero F] [Algebra.IsCentral F B]
    [IsSimpleRing B] [FiniteDimensional F B] (v : ι → B) :
    Algebra.regularDiscr F v = (deg F B : F) ^ Fintype.card ι * reducedTraceDiscr F v := by
  rw [Algebra.regularDiscr_def, reducedTraceDiscr_def, ← Matrix.det_smul]
  congr 1
  ext i j
  rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, Algebra.regularTraceForm_apply,
    semisimpleReducedTrace_eq_reducedTrace, smul_eq_mul]
  -- `Algebra.lmul F B x` is by definition `LinearMap.mulLeft F x`.
  exact trace_mulLeft_eq_deg_mul_reducedTrace _

/-- If `wⱼ = ∑ᵢ Pᵢⱼ vᵢ`, then the reduced trace discriminant of `w` is `det P ^ 2` times
that of `v`. -/
theorem reducedTraceDiscr_eq_det_sq_mul {v w : ι → B} {P : Matrix ι ι F}
    (h : ∀ j, w j = ∑ i, P i j • v i) :
      reducedTraceDiscr F w = P.det ^ 2 * reducedTraceDiscr F v := by
  have hmat : (Matrix.of fun i j ↦ semisimpleReducedTrace F B (w i * w j)) =
      P.transpose * (Matrix.of fun i j ↦ semisimpleReducedTrace F B (v i * v j)) * P := by
    ext i j
    simp only [Matrix.of_apply, h, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [reducedTraceDiscr_def, reducedTraceDiscr_def, hmat, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  ring

/-- **Change of basis for the reduced trace discriminant.** The reduced trace discriminant of a
family `v` is the square of the determinant of its coordinates in a basis `b` times that of `b`. -/
theorem reducedTraceDiscr_eq_det_toMatrix_sq_mul (b : Basis ι F B) (v : ι → B) :
    reducedTraceDiscr F v = (b.toMatrix v).det ^ 2 * reducedTraceDiscr F b :=
  reducedTraceDiscr_eq_det_sq_mul fun j ↦ (b.sum_toMatrix_smul_self v j).symm

/-- **The reduced trace discriminant of a basis is nonzero**, for a semisimple algebra over a field
of characteristic zero. -/
theorem reducedTraceDiscr_ne_zero [CharZero F] [IsSemisimpleRing B] (b : Basis ι F B) :
    reducedTraceDiscr F b ≠ 0 := by
  have := Module.Finite.of_basis b
  rw [reducedTraceDiscr_eq_det_toMatrix]
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
    nondegenerate_semisimpleReducedTraceForm

end Discr

end Algebra

end TauCeti
