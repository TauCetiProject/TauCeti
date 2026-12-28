/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.LinearAlgebra.Matrix.Trace.IsIntegral
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Trace.Pi
import TauCeti.RingTheory.NormTrace.Prod

/-!
# The regular trace form of a possibly noncommutative algebra

Mathlib's `Algebra.trace` and `Algebra.traceForm` are stated for commutative algebras. For an
arbitrary `R`-algebra `S`, finite free over `R`, the regular trace of `x` is still the trace of left
multiplication by `x`, and the regular trace form pairs `x` and `y` to the regular trace of `x * y`.
This is the pairing used to bound orders in finite-dimensional algebras, such as group algebras and
matrix algebras, by a dual lattice.

## Main definitions

* `Algebra.regularTraceForm R S`: the bilinear form `(x, y) ↦ Tr_R (z ↦ x * y * z)`.

## Main results

* `Algebra.regularTraceForm_apply_eq_trace_mulLeft`: the form as a trace of `LinearMap.mulLeft`.
* `Algebra.regularTraceForm_eq_traceForm`: for commutative `S` it is `Algebra.traceForm R S`.
* `Algebra.regularTraceForm_isSymm`: the regular trace form is symmetric, by cyclicity of the
  trace.
* `Algebra.regularTraceForm_eq_zero_of_mul_eq_zero`: the regular trace form vanishes on `x = p x q`
  and `y = q' y p'` when `q q' = 0` or `p' p = 0`, as for orthogonal Peirce pieces.
* `Algebra.regularTraceForm_baseChange`: for `S` finite free over `R`, the regular trace form of
  `A ⊗[R] S` over a commutative `R`-algebra `A` is the base change of that of `S`.
* `Algebra.regularTraceForm_prod_apply`, `Algebra.regularTraceForm_pi_apply`: the regular trace form
  of a finite product of algebras is the sum of those of the factors.
* `Algebra.isIntegral_trace_lmul`: over a field `K` which is an `R`-algebra, the regular trace of an
  element integral over `R` is integral over `R`.
-/

public section

open scoped TensorProduct

namespace Algebra

open LinearMap

variable (R S : Type*) [CommRing R] [Ring S] [Algebra R S]

/-- The regular trace form of an `R`-algebra `S`, which need not be commutative: it pairs `x` and
`y` to the trace over `R` of left multiplication by `x * y`. For commutative `S` this is
`Algebra.traceForm R S` (`Algebra.regularTraceForm_eq_traceForm`). -/
noncomputable def regularTraceForm : LinearMap.BilinForm R S :=
  (lmul R S).toLinearMap.compr₂ ((LinearMap.trace R S).comp (lmul R S).toLinearMap)

variable {S} in
@[simp]
theorem regularTraceForm_apply (x y : S) :
    regularTraceForm R S x y = LinearMap.trace R S (lmul R S (x * y)) :=
  (rfl)

variable {S} in
/-- The regular trace form in terms of `LinearMap.mulLeft`. The `simp` normal form is
`Algebra.regularTraceForm_apply`, in terms of `Algebra.lmul`. -/
theorem regularTraceForm_apply_eq_trace_mulLeft (x y : S) :
    regularTraceForm R S x y = LinearMap.trace R S (LinearMap.mulLeft R (x * y)) :=
  (regularTraceForm_apply R x y).trans <|
    congrArg (LinearMap.trace R S) (LinearMap.ext fun z ↦ by simp [mul_assoc])

/-- For a commutative algebra the regular trace form is Mathlib's trace form. -/
theorem regularTraceForm_eq_traceForm (S : Type*) [CommRing S] [Algebra R S] :
    regularTraceForm R S = traceForm R S := by
  ext x y
  rw [regularTraceForm_apply, traceForm_apply, trace_apply]

/-- The regular trace form is symmetric: `tr(L_{xy}) = tr(L_x L_y) = tr(L_y L_x) = tr(L_{yx})`. -/
theorem regularTraceForm_isSymm : (regularTraceForm R S).IsSymm :=
  ⟨fun x y => by
    simp only [regularTraceForm_apply, map_mul]
    exact trace_mul_comm R _ _⟩

variable {S} in
/-- If `x = p x q` and `y = q' y p'`, then the regular trace of `x y` equals that of
`x q q' y p' p`, by cyclicity; so it vanishes if `q q' = 0` or `p' p = 0`. For instance, the regular
trace pairs two Peirce pieces `e S f` and `e S f` of orthogonal elements `e` and `f` to zero. -/
theorem regularTraceForm_eq_zero_of_mul_eq_zero {p q q' p' x y : S} (hx : p * x * q = x)
    (hy : q' * y * p' = y) (h : q * q' = 0 ∨ p' * p = 0) : regularTraceForm R S x y = 0 := by
  have hxy : x * y = p * (x * q * q' * y * p') := by
    conv_lhs => rw [← hx, ← hy]
    simp only [mul_assoc]
  rw [regularTraceForm_apply, hxy, map_mul, trace_mul_comm, ← map_mul]
  rcases h with h | h <;> simp [mul_assoc, h]

/-- **The regular trace form commutes with base change.** For an `R`-algebra `S`, finite free over
`R`, and a commutative `R`-algebra `A`, the regular trace form of `A ⊗[R] S` over `A` is the base
change of the regular trace form of `S`. -/
@[simp]
theorem regularTraceForm_baseChange [Module.Free R S] [Module.Finite R S] (A : Type*) [CommRing A]
    [Algebra R A] : regularTraceForm A (A ⊗[R] S) = (regularTraceForm R S).baseChange A := by
  ext x y
  simp [← Algebra.baseChange_lmul, Algebra.algebraMap_eq_smul_one]

/-- **The regular trace of an integral element is integral.** Let `K` be a field which is an
`R`-algebra and `E` a finite-dimensional `K`-algebra, not necessarily commutative. If `x : E` is
integral over `R`, then so is the trace over `K` of left multiplication by `x`. -/
theorem isIntegral_trace_lmul {R K E : Type*} [CommRing R] [Field K] [Ring E] [Algebra K E]
    [Algebra R K] [Algebra R E] [IsScalarTower R K E] [FiniteDimensional K E] {x : E}
    (hx : IsIntegral R x) : IsIntegral R (LinearMap.trace K E (lmul K E x)) := by
  classical
  let b := Module.finBasis K E
  rw [LinearMap.trace_eq_matrix_trace K b, ← leftMulMatrix_apply]
  exact Matrix.isIntegral_trace (hx.map ((leftMulMatrix b).restrictScalars R))

section Product

/-- The regular trace form of a product of two algebras is the sum of the regular trace forms of
the factors. -/
theorem regularTraceForm_prod_apply {A B : Type*} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [Module.Free R A] [Module.Finite R A] [Module.Free R B] [Module.Finite R B] (x y : A × B) :
    regularTraceForm R (A × B) x y =
      regularTraceForm R A x.1 y.1 + regularTraceForm R B x.2 y.2 := by
  simp only [regularTraceForm_apply, Prod.fst_mul, Prod.snd_mul, TauCeti.Algebra.lmul_prod,
    trace_prodMap']

/-- The regular trace form of a finite product of algebras is the sum of the regular trace forms
of the factors. -/
theorem regularTraceForm_pi_apply {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, Algebra R (A i)] [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)]
    (x y : ∀ i, A i) :
    regularTraceForm R (∀ i, A i) x y = ∑ i, regularTraceForm R (A i) (x i) (y i) := by
  simp only [regularTraceForm_apply, Algebra.lmul_pi, trace_piMap, Pi.mul_apply]

end Product

end Algebra
