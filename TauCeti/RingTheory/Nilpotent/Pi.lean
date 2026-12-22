/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Pi
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Nilpotent elements of a finite product

An element of a product `∀ i, R i` of monoids with zero over a finite index type is nilpotent
exactly when each of its components is: a power of `x` vanishes at every index once its exponent
is the largest of the exponents killing the components. Consequently the nilpotent elements of the
product are the product of the nilpotent elements of the factors, and over finite factors their
number is the product of the numbers of nilpotent elements of the factors.

This is what lets a count of nilpotents be computed blockwise on a product of matrix rings, as in
the semisimple quotient `∏ᵢ Mat_{nᵢ}(𝔽_{qᵢ})` of a finite ring.

## Main results

* `Pi.isNilpotent_iff`: `x` is nilpotent iff every `x i` is.
* `Prod.isNilpotent_iff`: the same for a product of two monoids with zero.
* `Pi.natCard_isNilpotent`: the number of nilpotent elements of `∀ i, R i` is the product of the
  numbers of nilpotent elements of the `R i`.
-/

public section

namespace Pi

variable {ι : Type*} {R : ι → Type*} [∀ i, MonoidWithZero (R i)]

/-- In a product of monoids with zero over a finite index type, an element is nilpotent exactly
when each of its components is. -/
theorem isNilpotent_iff [Finite ι] {x : ∀ i, R i} : IsNilpotent x ↔ ∀ i, IsNilpotent (x i) := by
  refine ⟨fun ⟨n, hn⟩ i ↦ ⟨n, by simpa using congr_fun hn i⟩, fun h ↦ ?_⟩
  choose n hn using h
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup n, funext fun i ↦ ?_⟩
  rw [Pi.pow_apply, Pi.zero_apply]
  exact pow_eq_zero_of_le (Finset.le_sup (Finset.mem_univ i)) (hn i)

/-- The number of nilpotent elements of a finite product of monoids with zero is the product of
the numbers of nilpotent elements of the factors. -/
theorem natCard_isNilpotent [Fintype ι] :
    Nat.card {x : ∀ i, R i // IsNilpotent x} = ∏ i, Nat.card {r : R i // IsNilpotent r} := by
  rw [← Nat.card_pi]
  exact Nat.card_congr <|
    (Equiv.subtypeEquivRight fun _ ↦ isNilpotent_iff).trans (Equiv.subtypePiEquivPi)

end Pi

namespace Prod

variable {R S : Type*} [MonoidWithZero R] [MonoidWithZero S]

/-- In a product of two monoids with zero, an element is nilpotent exactly when both of its
components are. -/
theorem isNilpotent_iff {x : R × S} : IsNilpotent x ↔ IsNilpotent x.1 ∧ IsNilpotent x.2 := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨⟨n, by simpa using congrArg Prod.fst hn⟩,
    ⟨n, by simpa using congrArg Prod.snd hn⟩⟩, fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨m + n, ?_⟩⟩
  ext <;> simp [pow_add, hm, hn]

end Prod
