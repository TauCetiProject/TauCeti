/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.RingTheory.Congruence.Basic

/-!
# A congruence as a subsemiring of the square

A congruence `c` on a semiring `R` is a subsemiring `c.subsemiring` of `R × R`: the set of pairs
`(x, y)` with `c x y`. This is the ring analogue of Mathlib's `Con.submonoid`. For the kernel
congruence `RingCon.ker f` of a semiring map `f`, it carries the kernel pair of `f`, the pullback
of `f` along itself. For a congruence `c` on an `R`-algebra `A`, `c.subsemiring` contains the
image of `R` in the diagonal, so it is an `R`-subalgebra `c.subalgebra R` of `A × A`. For `A = R`,
its underlying `R`-submodule of `R × R` is what `Submodule.localized'` localizes in
`RingCon.toSubmodule_subalgebra_localization`.
-/

public section

namespace RingCon

variable {R : Type*} [NonAssocSemiring R]

/-- The subsemiring of `R × R` of pairs related by the congruence `c`. -/
protected def subsemiring (c : RingCon R) : Subsemiring (R × R) where
  carrier := {x | c x.1 x.2}
  one_mem' := c.refl 1
  mul_mem' := c.mul
  zero_mem' := c.refl 0
  add_mem' := c.add

/-- A pair belongs to `c.subsemiring` exactly when its components are related by `c`. -/
@[simp]
theorem mem_subsemiring {c : RingCon R} {x : R × R} : x ∈ c.subsemiring ↔ c x.1 x.2 :=
  Iff.rfl

/-- A congruence is determined by its subsemiring of related pairs. -/
theorem subsemiring_injective : Function.Injective (RingCon.subsemiring (R := R)) :=
  fun c d h ↦ RingCon.ext fun x y ↦ by
    simpa using SetLike.ext_iff.mp h (x, y)

/-- Comparing congruences is comparing their subsemirings of related pairs. -/
theorem subsemiring_le_subsemiring {c d : RingCon R} : c.subsemiring ≤ d.subsemiring ↔ c ≤ d :=
  ⟨fun h x y hc ↦ mem_subsemiring.mp (h (x := (x, y)) hc), fun h _ hx ↦ h hx⟩

end RingCon

namespace RingCon

variable (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- For an `R`-algebra `A`, the subsemiring of `A × A` of pairs related by a congruence `c` is an
`R`-subalgebra, since it contains the diagonal. -/
protected def subalgebra (c : RingCon A) : Subalgebra R (A × A) where
  toSubsemiring := c.subsemiring
  algebraMap_mem' _ := c.refl _

variable {R}

/-- A pair belongs to `c.subalgebra R` exactly when its components are related by `c`. -/
@[simp]
theorem mem_subalgebra {c : RingCon A} {x : A × A} : x ∈ c.subalgebra R ↔ c x.1 x.2 :=
  Iff.rfl

/-- The subsemiring underlying `c.subalgebra R` is `c.subsemiring`. -/
@[simp]
theorem toSubsemiring_subalgebra (c : RingCon A) : (c.subalgebra R).toSubsemiring = c.subsemiring :=
  (rfl)

end RingCon
