/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Exterior derivatives extending a derivation

Let `d : A → Ω` be a derivation of a commutative `R`-algebra `A` into an `A`-module `Ω`. An
*exterior derivative* extending `d` is an `R`-linear endomorphism `D` of the exterior algebra
`⋀Ω = ExteriorAlgebra A Ω` which is `d` on functions, satisfies the graded Leibniz rule
`D (x ∧ y) = D x ∧ y + (-1) ^ |x| x ∧ D y`, written with the grade involution, raises the exterior
degree by one, and squares to zero (`Derivation.IsExtDeriv`). It makes `⋀Ω` a de Rham complex.
The algebraic exterior derivative on the Kähler forms of a commutative algebra and the exterior
derivative on the universally finite differential forms of a dagger algebra are both of this kind.

Stating results for any exterior derivative rather than for one construction lets a single
argument serve both the algebraic de Rham complex of a smooth algebra and the overconvergent de
Rham complex of its weak completion, for instance the de Rham complex of a module with integrable
connection.

## Main definitions

* `Derivation.IsExtDeriv d D`: `D` is an exterior derivative on `⋀Ω` extending `d`.

## Main results

* `Derivation.IsExtDeriv.map_one`, `Derivation.IsExtDeriv.map_ι_apply`: `D` kills `1` and the
  exact `1`-forms `d a`.
* `Derivation.IsExtDeriv.map_smul`: the Leibniz rule `D (a • x) = da ∧ x + a • D x` for a
  function `a`.
-/

public section

open CliffordAlgebra

namespace Derivation

variable {R A Ω : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω]

/-- `D` is an *exterior derivative* on `⋀Ω` extending the derivation `d : A → Ω`: it is `d` on
functions, satisfies the graded Leibniz rule `D (x * y) = D x * y + involute x * D y`, maps
`⋀ⁿ Ω` into `⋀ⁿ⁺¹ Ω`, and squares to zero. -/
structure IsExtDeriv (d : Derivation R A Ω)
    (D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω) : Prop where
  /-- On functions the exterior derivative is `d`. -/
  map_algebraMap (a : A) : D (algebraMap A (ExteriorAlgebra A Ω) a) = ExteriorAlgebra.ι A (d a)
  /-- The graded Leibniz rule, with the sign `(-1) ^ |x|` given by the grade involution. -/
  map_mul (x y : ExteriorAlgebra A Ω) :
    D (x * y) = D x * y + involute (Q := (0 : QuadraticForm A Ω)) x * D y
  /-- The exterior derivative raises the exterior degree by one. -/
  map_mem_exteriorPower {n : ℕ} {x : ExteriorAlgebra A Ω} (hx : x ∈ ⋀[A]^n Ω) :
    D x ∈ ⋀[A]^(n + 1) Ω
  /-- The exterior derivative squares to zero. -/
  map_map (x : ExteriorAlgebra A Ω) : D (D x) = 0

namespace IsExtDeriv

variable {d : Derivation R A Ω} {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}

/-- An exterior derivative kills `1`. -/
theorem map_one (hD : d.IsExtDeriv D) : D 1 = 0 := by
  simpa using hD.map_algebraMap 1

/-- An exterior derivative kills the exact `1`-forms `d a`. -/
theorem map_ι_apply (hD : d.IsExtDeriv D) (a : A) : D (ExteriorAlgebra.ι A (d a)) = 0 := by
  rw [← hD.map_algebraMap, hD.map_map]

/-- The Leibniz rule for multiplication by a function: `D (a • x) = da ∧ x + a • D x`. -/
theorem map_smul (hD : d.IsExtDeriv D) (a : A) (x : ExteriorAlgebra A Ω) :
    D (a • x) = ExteriorAlgebra.ι A (d a) * x + a • D x := by
  rw [Algebra.smul_def, hD.map_mul, hD.map_algebraMap, AlgHom.commutes, ← Algebra.smul_def]

end IsExtDeriv

end Derivation
