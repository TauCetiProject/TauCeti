/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.ExtDeriv
import TauCeti.LinearAlgebra.ExteriorAlgebra.BaseChange
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Extending a derivation with values in a scalar extension to the exterior algebra

Let `S` be a commutative `R`-algebra, `Q` an `R`-module and `D : S → S ⊗[R] Q` an `R`-derivation.
The exterior algebra `⋀_S (S ⊗[R] Q)`, which Mathlib's `ExteriorAlgebra.baseChangeEquiv`
identifies with `S ⊗[R] ⋀_R Q`, carries a unique `R`-linear endomorphism `D.liftExterior`
which is `D` on functions, kills the *constant* one-forms `ι (1 ⊗ₜ q)`, and satisfies the graded
Leibniz rule

`D.liftExterior (x * y) = D.liftExterior x * y + involute x * D.liftExterior y`.

On one-forms it is `ι (a ⊗ₜ q) ↦ ι (D a) ∧ ι (1 ⊗ₜ q)`. It raises the exterior degree by one,
and it squares to zero as soon as it kills the exact one-forms `ι (D a)`
(`Derivation.isExtDeriv_liftExterior`). By `Derivation.liftExterior_ι_apply_mul` that condition is
itself a derivation in `a`, so it suffices to check it on generators of `S`.

The divided-power forms on a simplex are of this kind: there `S` is a divided power algebra and
`D` is a divided-power derivation (`TauCeti.DividedPowerForms`).

## Main definitions

* `Derivation.liftExterior D`: the extension of `D` to `⋀_S (S ⊗[R] Q)`.

## Main results

* `Derivation.liftExterior_algebraMap`, `Derivation.liftExterior_ι_tmul`,
  `Derivation.liftExterior_ι_one_tmul`: its values on functions and one-forms.
* `Derivation.liftExterior_mul`: the graded Leibniz rule.
* `Derivation.liftExterior_mem_exteriorPower`: it raises the exterior degree by one.
* `Derivation.liftExterior_ι_apply_mul`: `a ↦ D.liftExterior (ι (D a))` is a derivation.
* `Derivation.liftExterior_liftExterior`, `Derivation.isExtDeriv_liftExterior`: if
  `D.liftExterior` kills the one-forms `ι (D a)`, then it squares to zero and is an exterior
  derivative extending `D`.
* `Derivation.liftExterior_unique`: the properties above determine `D.liftExterior`.

## Implementation notes

The extension is built with `ExteriorAlgebra.liftTwistedDerivation`, twisted by the grade
involution, exactly as the algebraic exterior derivative `TauCeti.KaehlerDeRham.extDeriv`.
-/

public section

noncomputable section

open CliffordAlgebra TensorProduct

namespace Derivation

variable {R S Q : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup Q] [Module R Q]
  (D : Derivation R S (S ⊗[R] Q))

/-- The degree-zero part of the extension: `D` followed by the inclusion of one-forms. -/
private def liftExteriorZero : Derivation R S (ExteriorAlgebra S (S ⊗[R] Q)) :=
  (ExteriorAlgebra.ι S).compDer D

private theorem liftExteriorZero_apply (a : S) :
    liftExteriorZero D a = ExteriorAlgebra.ι S (D a) :=
  rfl

/-- The degree-one part of the extension, `a ⊗ₜ q ↦ ι (D a) * ι (1 ⊗ₜ q)`. -/
private def liftExteriorOne : S ⊗[R] Q →ₗ[R] ExteriorAlgebra S (S ⊗[R] Q) :=
  TensorProduct.lift <|
    ((LinearMap.mul R (ExteriorAlgebra S (S ⊗[R] Q))).compl₂
      (((ExteriorAlgebra.ι S).restrictScalars R).comp (TensorProduct.mk R S Q 1))).comp
      (liftExteriorZero D).toLinearMap

private theorem liftExteriorOne_tmul (a : S) (q : Q) :
    liftExteriorOne D (a ⊗ₜ q) = ExteriorAlgebra.ι S (D a) * ExteriorAlgebra.ι S (1 ⊗ₜ[R] q) :=
  rfl

private theorem liftExteriorOne_smul (s : S) (x : S ⊗[R] Q) :
    liftExteriorOne D (s • x) =
      liftExteriorZero D s * ExteriorAlgebra.ι S x + s • liftExteriorOne D x := by
  induction x using TensorProduct.inductionOn with
  | tmul a q =>
    -- The scalar `a` moves past the one-form `ι (D s)`.
    have h : ExteriorAlgebra.ι S (D s) * ExteriorAlgebra.ι S (a ⊗ₜ[R] q) =
        a • (ExteriorAlgebra.ι S (D s) * ExteriorAlgebra.ι S (1 ⊗ₜ[R] q)) := by
      rw [ExteriorAlgebra.ι_tmul_eq_algebraMap_mul, ← Algebra.smul_def, mul_smul_comm]
    simp only [smul_tmul', smul_eq_mul, liftExteriorOne_tmul, liftExteriorZero_apply, leibniz,
      map_add, LinearMap.map_smul, add_mul, smul_mul_assoc, h]
    exact add_comm _ _
  | add x y hx hy => simp only [smul_add, map_add, hx, hy, mul_add]; abel

private theorem liftExteriorOne_mem_exteriorPower_two (x : S ⊗[R] Q) :
    liftExteriorOne D x ∈ ⋀[S]^2 (S ⊗[R] Q) := by
  induction x using TensorProduct.inductionOn with
  | tmul a q =>
    rw [liftExteriorOne_tmul]
    exact SetLike.mul_mem_graded (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
      (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The extension of a derivation `D : S → S ⊗[R] Q` to the exterior algebra `⋀_S (S ⊗[R] Q)`:
the `R`-linear endomorphism which is `D` on functions, sends `ι (a ⊗ₜ q)` to
`ι (D a) * ι (1 ⊗ₜ q)`, and satisfies the graded Leibniz rule
`D.liftExterior (x * y) = D.liftExterior x * y + involute x * D.liftExterior y`. -/
def liftExterior : ExteriorAlgebra S (S ⊗[R] Q) →ₗ[R] ExteriorAlgebra S (S ⊗[R] Q) :=
  ExteriorAlgebra.liftTwistedDerivation (involute (Q := (0 : QuadraticForm S (S ⊗[R] Q))))
    (liftExteriorZero D)
    (fun s x ↦ by
      simpa [liftExteriorZero_apply] using
        ExteriorAlgebra.ι_mul_eq_involute_mul (D s) (ExteriorAlgebra.ι S x))
    (liftExteriorOne D) (liftExteriorOne_smul D)
    (fun x ↦ ExteriorAlgebra.mul_ι_add_involute_ι_mul_of_mem_exteriorPower even_two
      (liftExteriorOne_mem_exteriorPower_two D x) x)

/-- On functions the extension is `D`. -/
@[simp]
theorem liftExterior_algebraMap (a : S) :
    D.liftExterior (algebraMap S _ a) = ExteriorAlgebra.ι S (D a) := by
  simp [liftExterior, liftExteriorZero_apply]

/-- On one-forms the extension is `ι (a ⊗ₜ q) ↦ ι (D a) * ι (1 ⊗ₜ q)`. -/
@[simp]
theorem liftExterior_ι_tmul (a : S) (q : Q) :
    D.liftExterior (ExteriorAlgebra.ι S (a ⊗ₜ[R] q)) =
      ExteriorAlgebra.ι S (D a) * ExteriorAlgebra.ι S (1 ⊗ₜ[R] q) := by
  simp [liftExterior, liftExteriorOne_tmul]

/-- The extension kills the constant one-forms `ι (1 ⊗ₜ q)`. -/
theorem liftExterior_ι_one_tmul (q : Q) :
    D.liftExterior (ExteriorAlgebra.ι S (1 ⊗ₜ[R] q)) = 0 := by
  simp

@[simp]
theorem liftExterior_one : D.liftExterior 1 = 0 := by
  simp [liftExterior]

/-- **The graded Leibniz rule** for the extension, with the sign `(-1) ^ |x|` given by the grade
involution. -/
theorem liftExterior_mul (x y : ExteriorAlgebra S (S ⊗[R] Q)) :
    D.liftExterior (x * y) =
      D.liftExterior x * y +
        involute (Q := (0 : QuadraticForm S (S ⊗[R] Q))) x * D.liftExterior y :=
  ExteriorAlgebra.liftTwistedDerivation_mul _ _ _ _ _ _ x y

/-- The Leibniz rule for multiplication by a function. -/
@[simp]
theorem liftExterior_smul (a : S) (x : ExteriorAlgebra S (S ⊗[R] Q)) :
    D.liftExterior (a • x) = ExteriorAlgebra.ι S (D a) * x + a • D.liftExterior x := by
  simp [liftExterior, liftExteriorZero_apply]

/-- The extension raises the exterior degree by one. -/
theorem liftExterior_mem_exteriorPower {n : ℕ} {x : ExteriorAlgebra S (S ⊗[R] Q)}
    (hx : x ∈ ⋀[S]^n (S ⊗[R] Q)) : D.liftExterior x ∈ ⋀[S]^(n + 1) (S ⊗[R] Q) :=
  ExteriorAlgebra.liftTwistedDerivation_mem_exteriorPower _ _ _ _ _ _ (r := 1)
    (fun x ↦ by rw [involute_ι]; exact neg_mem (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one x))
    (fun _ ↦ TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
    (liftExteriorOne_mem_exteriorPower_two D) hx

/-- The extension anticommutes with the grade involution. -/
theorem liftExterior_involute (x : ExteriorAlgebra S (S ⊗[R] Q)) :
    D.liftExterior (involute (Q := (0 : QuadraticForm S (S ⊗[R] Q))) x) =
      -involute (Q := (0 : QuadraticForm S (S ⊗[R] Q))) (D.liftExterior x) := by
  simpa using ExteriorAlgebra.map_involute_of_map_mem_integerGrading D.liftExterior 1
    (fun hx ↦ by
      simpa using TauCeti.ExteriorAlgebra.map_mem_integerGrading_of_map_mem_exteriorPower
        D.liftExterior 1 (D.liftExterior_mem_exteriorPower) hx) x

/-- The obstruction `a ↦ D.liftExterior (ι (D a))` to `D.liftExterior` squaring to zero satisfies
the Leibniz rule, so it is a derivation. -/
theorem liftExterior_ι_apply_mul (a b : S) :
    D.liftExterior (ExteriorAlgebra.ι S (D (a * b))) =
      algebraMap S _ a * D.liftExterior (ExteriorAlgebra.ι S (D b)) +
        algebraMap S _ b * D.liftExterior (ExteriorAlgebra.ι S (D a)) := by
  -- The cross terms `ι (D a) * ι (D b)` and `ι (D b) * ι (D a)` cancel by `ι_add_mul_swap`.
  rw [leibniz, map_add, LinearMap.map_smul, LinearMap.map_smul, map_add, liftExterior_smul,
    liftExterior_smul, add_add_add_comm, ExteriorAlgebra.ι_add_mul_swap, zero_add,
    Algebra.smul_def, Algebra.smul_def]

/-- If the extension kills the exact one-forms `ι (D a)`, then it squares to zero. -/
theorem liftExterior_liftExterior
    (h : ∀ a, D.liftExterior (ExteriorAlgebra.ι S (D a)) = 0)
    (x : ExteriorAlgebra S (S ⊗[R] Q)) : D.liftExterior (D.liftExterior x) = 0 := by
  induction x using ExteriorAlgebra.induction_of_span_eq_top
    (TauCeti.span_one_tmul_eq_top (R := R) (A := S) (X := (id : Q → Q)) (by simp)) with
  | algebraMap a => rw [liftExterior_algebraMap, h]
  | ι q => rw [liftExterior_ι_one_tmul, map_zero]
  | mul x y hx hy =>
    simp only [liftExterior_mul, map_add, liftExterior_involute, involute_involute, hx, hy,
      zero_mul, mul_zero, neg_mul]
    abel
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- **The extension is an exterior derivative** extending `D` as soon as it kills the exact
one-forms `ι (D a)`: it makes `⋀_S (S ⊗[R] Q)`, graded by exterior degree, a differential graded
`R`-algebra. -/
theorem isExtDeriv_liftExterior (h : ∀ a, D.liftExterior (ExteriorAlgebra.ι S (D a)) = 0) :
    D.IsExtDeriv D.liftExterior where
  toIsDGAlgebra := TauCeti.ExteriorAlgebra.isDGAlgebra_restrictScalarsIntegerGrading
    D.liftExterior_mem_exteriorPower (D.liftExterior_liftExterior h) D.liftExterior_mul
  map_algebraMap_eq_ι := D.liftExterior_algebraMap

/-- **Uniqueness of the extension**: an `R`-linear endomorphism of `⋀_S (S ⊗[R] Q)` which is `D`
on functions, kills the constant one-forms `ι (1 ⊗ₜ q)` and satisfies the graded Leibniz rule is
`D.liftExterior`. -/
theorem liftExterior_unique {L : ExteriorAlgebra S (S ⊗[R] Q) →ₗ[R] ExteriorAlgebra S (S ⊗[R] Q)}
    (halg : ∀ a, L (algebraMap S _ a) = ExteriorAlgebra.ι S (D a))
    (hone : ∀ q, L (ExteriorAlgebra.ι S (1 ⊗ₜ[R] q)) = 0)
    (hmul : ∀ x y,
      L (x * y) = L x * y + involute (Q := (0 : QuadraticForm S (S ⊗[R] Q))) x * L y) :
    L = D.liftExterior := by
  -- On one-forms, the Leibniz rule reduces to the constant one-forms `ι (1 ⊗ₜ q)`.
  have hι : L ∘ₗ (ExteriorAlgebra.ι S).restrictScalars R = liftExteriorOne D :=
    TensorProduct.ext' fun a q ↦ by
      rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        ExteriorAlgebra.ι_tmul_eq_algebraMap_mul, hmul, halg, hone, mul_zero, add_zero,
        liftExteriorOne_tmul]
  exact ExteriorAlgebra.liftTwistedDerivation_unique _ _ _ _ _ _ halg (LinearMap.congr_fun hι) hmul

end Derivation
