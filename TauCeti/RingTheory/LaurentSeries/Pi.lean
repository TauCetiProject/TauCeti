/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.HahnSeries.Map

/-!
# Laurent series over a product of rings

For a family of semirings `A i`, not necessarily associative, a Laurent series over the product
`∀ i, A i` has a projection to `(A i)⸨X⸩` for every `i`. If the family is finite, then all families
of Laurent series over the `A i` come from a series over the product; for associative `A i` this is
part of the isomorphism `HahnSeries.piAlgEquiv`. This file shows that finiteness cannot be dropped:
for an infinite family of nontrivial semirings the series `X⁻ⁿ`, one for each member of a sequence
of distinct indices, have no common bound on their poles, so they do not come from a Laurent series
over the product.

## Main results

* `TauCeti.LaurentSeries.surjective_mapRingHom_evalRingHom_iff`: for nontrivial `A i`, every family
  of Laurent series over the `A i` comes from a Laurent series over `∀ i, A i` exactly when the
  index type is finite.
-/

public section

open LaurentSeries

namespace TauCeti.LaurentSeries

/-- **Laurent series commute only with finite products.** For a family of nontrivial semirings
`A i`, not necessarily associative, the map `(∀ i, A i)⸨X⸩ → ∀ i, (A i)⸨X⸩` of coefficientwise
projections is surjective exactly when the family is finite. -/
theorem surjective_mapRingHom_evalRingHom_iff {ι : Type*} {A : ι → Type*}
    [∀ i, NonAssocSemiring (A i)] [∀ i, Nontrivial (A i)] :
    Function.Surjective (fun (x : (∀ i, A i)⸨X⸩) (i : ι) ↦
      HahnSeries.mapRingHom (Pi.evalRingHom A i) x) ↔ Finite ι := by
  constructor
  · intro h
    by_contra hι
    rw [not_finite_iff_infinite] at hι
    let e := Infinite.natEmbedding ι
    obtain ⟨x, hx⟩ := h fun i ↦ HahnSeries.single (-((Function.invFun e i : ℕ) : ℤ)) 1
    have hcoeff (n : ℕ) : x.coeff (-(n : ℤ)) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun y ↦ (y (e n)).coeff (-(n : ℤ))) hx
      simp [Function.leftInverse_invFun e.injective n, h0] at h1
    have h2 := HahnSeries.order_le_of_coeff_ne_zero (hcoeff (x.order.natAbs + 1))
    omega
  · intro _ y
    classical
    have := Fintype.ofFinite ι
    -- The sum of the series `y i`, each placed in its own factor of the product.
    refine ⟨∑ i, (y i).map (AddMonoidHom.single A i), funext fun j ↦ HahnSeries.ext <|
      funext fun n ↦ ?_⟩
    simp [HahnSeries.mapRingHom_apply, HahnSeries.coeff_sum]

end TauCeti.LaurentSeries
