/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Defs
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading

/-!
# Exterior derivatives extending a derivation

Let `d : A → Ω` be a derivation of a commutative `R`-algebra `A` into an `A`-module `Ω`. An
*exterior derivative* extending `d` is an `R`-linear endomorphism `D` of the exterior algebra
`⋀Ω = ExteriorAlgebra A Ω` which is `d` on functions, satisfies the graded Leibniz rule
`D (x ∧ y) = D x ∧ y + (-1) ^ |x| x ∧ D y`, raises the exterior degree by one, and squares to zero
(`Derivation.IsExtDeriv`). That is, `D` makes `⋀Ω`, graded by exterior degree, a differential graded
`R`-algebra (`TauCeti.IsDGAlgebra`), and it is `d` in degree zero.
The algebraic exterior derivative on the Kähler forms of a commutative algebra and the exterior
derivative on the universally finite differential forms of a dagger algebra are both of this kind.

Stating results for any exterior derivative rather than for one construction lets a single
argument serve both the algebraic de Rham complex of a smooth algebra and the overconvergent de
Rham complex of its weak completion, for instance the de Rham complex of a module with integrable
connection.

## Main definitions

* `Derivation.IsExtDeriv d D`: `D` is an exterior derivative on `⋀Ω` extending `d`.

## Main results

* `TauCeti.ExteriorAlgebra.isDGAlgebra_restrictScalarsIntegerGrading`: an endomorphism of `⋀Ω`
  raising the exterior degree by one, squaring to zero and satisfying the graded Leibniz rule
  written with the grade involution makes `⋀Ω` a differential graded algebra.
* `Derivation.IsExtDeriv.leibniz_involute`: the graded Leibniz rule
  `D (x * y) = D x * y + involute x * D y` for all `x`, not only homogeneous ones.
* `Derivation.IsExtDeriv.map_mem_exteriorPower`: `D` maps `⋀ⁿΩ` into `⋀ⁿ⁺¹Ω`.
* `Derivation.IsExtDeriv.map_one`, `Derivation.IsExtDeriv.map_ι_apply`: `D` kills `1` and the
  exact `1`-forms `d a`.
* `Derivation.IsExtDeriv.leibniz_smul`: the Leibniz rule `D (a • x) = da ∧ x + a • D x` for a
  function `a`.
-/

public section

open CliffordAlgebra TauCeti.ExteriorAlgebra

variable {R A Ω : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω]

namespace TauCeti.ExteriorAlgebra

/-- An `R`-linear endomorphism of `⋀Ω` which raises the exterior degree by one, squares to zero
and satisfies the graded Leibniz rule `D (x * y) = D x * y + involute x * D y` makes `⋀Ω` a
differential graded `R`-algebra. -/
theorem isDGAlgebra_restrictScalarsIntegerGrading
    {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}
    (map_mem : ∀ {n : ℕ} {x : ExteriorAlgebra A Ω}, x ∈ ⋀[A]^n Ω → D x ∈ ⋀[A]^(n + 1) Ω)
    (sq_zero : ∀ x, D (D x) = 0)
    (leibniz : ∀ x y, D (x * y) = D x * y + involute (Q := (0 : QuadraticForm A Ω)) x * D y) :
    TauCeti.IsDGAlgebra (restrictScalarsIntegerGrading R A Ω) D where
  map_mem {p x} hx := by
    rw [mem_restrictScalarsIntegerGrading_iff] at hx ⊢
    rcases lt_or_ge p 0 with hp | hp
    · rw [integerGrading_of_neg hp, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact zero_mem _
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    rw [integerGrading_natCast] at hx
    rw [← Nat.cast_succ, integerGrading_natCast]
    exact map_mem hx
  sq_zero := sq_zero
  leibniz hx y := by
    rw [leibniz, involute_of_mem_integerGrading (mem_restrictScalarsIntegerGrading_iff.mp hx),
      smul_mul_assoc]

end TauCeti.ExteriorAlgebra

namespace Derivation

/-- `D` is an *exterior derivative* on `⋀Ω` extending the derivation `d : A → Ω`: it makes `⋀Ω`,
graded by exterior degree, a differential graded `R`-algebra, so it raises the degree by one,
squares to zero and satisfies the graded Leibniz rule, and it is `d` on functions. -/
structure IsExtDeriv (d : Derivation R A Ω)
    (D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω) : Prop
    extends TauCeti.IsDGAlgebra (restrictScalarsIntegerGrading R A Ω) D where
  /-- On functions the exterior derivative is `d`. -/
  map_algebraMap (a : A) : D (algebraMap A (ExteriorAlgebra A Ω) a) = ExteriorAlgebra.ι A (d a)

namespace IsExtDeriv

variable {d : Derivation R A Ω} {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}

/-- **The graded Leibniz rule** `D (x * y) = D x * y + involute x * D y`, with the sign
`(-1) ^ |x|` given by the grade involution, for every `x`. -/
theorem leibniz_involute (hD : d.IsExtDeriv D) (x y : ExteriorAlgebra A Ω) :
    D (x * y) = D x * y + involute (Q := (0 : QuadraticForm A Ω)) x * D y := by
  induction x using DirectSum.Decomposition.inductionOn (restrictScalarsIntegerGrading R A Ω) with
  | zero => simp
  | homogeneous x =>
    rw [hD.leibniz x.property,
      involute_of_mem_integerGrading (mem_restrictScalarsIntegerGrading_iff.mp x.property),
      smul_mul_assoc]
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; abel

/-- An exterior derivative raises the exterior degree by one. -/
theorem map_mem_exteriorPower (hD : d.IsExtDeriv D) {n : ℕ} {x : ExteriorAlgebra A Ω}
    (hx : x ∈ ⋀[A]^n Ω) : D x ∈ ⋀[A]^(n + 1) Ω := by
  have h := hD.map_mem (p := n) (by rwa [mem_restrictScalarsIntegerGrading_iff,
    integerGrading_natCast])
  rwa [mem_restrictScalarsIntegerGrading_iff, ← Nat.cast_succ, integerGrading_natCast] at h

/-- An exterior derivative kills `1`. -/
theorem map_one (hD : d.IsExtDeriv D) : D 1 = 0 :=
  hD.map_one_eq_zero

/-- An exterior derivative kills the exact `1`-forms `d a`. -/
theorem map_ι_apply (hD : d.IsExtDeriv D) (a : A) : D (ExteriorAlgebra.ι A (d a)) = 0 := by
  rw [← hD.map_algebraMap, hD.sq_zero]

/-- The Leibniz rule for multiplication by a function: `D (a • x) = da ∧ x + a • D x`. -/
theorem leibniz_smul (hD : d.IsExtDeriv D) (a : A) (x : ExteriorAlgebra A Ω) :
    D (a • x) = ExteriorAlgebra.ι A (d a) * x + a • D x := by
  rw [Algebra.smul_def, hD.leibniz_involute, hD.map_algebraMap, AlgHom.commutes,
    ← Algebra.smul_def]

end IsExtDeriv

end Derivation
