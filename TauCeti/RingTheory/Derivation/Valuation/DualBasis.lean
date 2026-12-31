/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Integers
public import TauCeti.RingTheory.Kaehler.DualDerivation
public import TauCeti.RingTheory.Valuation.Discrete.Order
import TauCeti.RingTheory.Derivation.Valuation.Integers

/-!
# Logarithmic derivations dual to a basis of differentials of a discrete valuation ring

Let `O` be the ring of integers of a discrete valuation `v` on a field `F`, and suppose that
`Ω[O⁄A]` has a basis of exact differentials `db j`, one of the `b j` being a uniformizer. They also
form a basis of `Ω[F⁄A]`, with dual derivations `∂_j` of `F`. This file shows that the `b j ∂_j` are
logarithmic: they do not increase `v`.

## Main results

* `Module.Basis.valuation_mul_dualDerivation_le`: `v (b j ∂_j x) ≤ v x` for all `x ∈ F`.
-/

public section

open KaehlerDifferential

open scoped WithZero

namespace Module.Basis

/-- **Logarithmic coordinate derivations.** Let `O` be the ring of integers of a discrete valuation
`v` of a field `F`. Let `db j` be a basis `B` of `Ω[O⁄A]`, one of the `b j` being a uniformizer, and
let `B'` be the corresponding basis of `Ω[F⁄A]`. Then the derivations `b j ∂_j` of `F` do not
increase the valuation. -/
theorem valuation_mul_dualDerivation_le {A O F κ : Type*} [CommRing A] [CommRing O] [Field F]
    [Algebra O F] [Algebra A O] [Algebra A F] [IsScalarTower A O F] {v : Valuation F ℤᵐ⁰}
    (hv : v.Integers O)
    {b : κ → O} {B : Basis κ O Ω[O⁄A]} (hB : ∀ j, B j = D A O (b j))
    {B' : Basis κ F Ω[F⁄A]}
    (hB' : ∀ ω j, B'.repr (map A A O F ω) j = algebraMap O F (B.repr ω j))
    {j₀ : κ} (hj₀ : v.ord (algebraMap O F (b j₀)) = 1) (j : κ) (x : F) :
    v (algebraMap O F (b j) * B'.dualDerivation j x) ≤ v x := by
  classical
  have hD (y : O) :
      B'.dualDerivation j (algebraMap O F y) = algebraMap O F (B.repr (D A O y) j) := by
    rw [Basis.dualDerivation_apply, ← hB', map_D]
  refine ((algebraMap O F (b j)) • B'.dualDerivation j).valuation_apply_le_of_ord_eq_one
    (fun y hy ↦ ?_) hj₀ ?_ x
  · obtain ⟨y, rfl⟩ := hv.exists_of_le_one hy
    rw [_root_.smul_apply, hD, smul_eq_mul, ← map_mul]
    exact hv.map_le_one _
  · rw [_root_.smul_apply, hD, smul_eq_mul, ← hB, B.repr_self, Finsupp.single_apply]
    split_ifs with h
    · simp [h]
    · simp

end Module.Basis
