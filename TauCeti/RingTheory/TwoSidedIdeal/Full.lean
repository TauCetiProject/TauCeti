/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Algebra.BigOperators.Pi
import TauCeti.Algebra.Ring.Pi

/-!
# Sets generating the unit two-sided ideal

A subset `s` of an associative ring generates the unit two-sided ideal,
`TwoSidedIdeal.span s = ⊤`, exactly when `1` is a finite sum of products `a * x * b` with `x ∈ s`.
For a single idempotent `e` this is the condition that `e` is **full**, the hypothesis under which
the corner ring `eRe` is Morita equivalent to `R`.

This file records how the condition behaves under the operations used to build full idempotents:
it is carried forward along any unital ring homomorphism, and in a finite product of rings it
holds exactly when it holds in every factor. These permanence results also hold for
nonassociative rings. Both rest on `TwoSidedIdeal.apply_mem_span_image_of_mem_span` from
`TauCeti.RingTheory.TwoSidedIdeal.Operations`: a homomorphism of nonunital rings maps the
two-sided ideal spanned by `s` into the one spanned by the image of `s`. For the inclusion
`Pi.single i` of a factor, which is not unital, this places `Pi.single i 1` in the span.

## Main results

* `TwoSidedIdeal.span_image_eq_top`: the image of a generating set under a ring homomorphism
  generates.
* `TwoSidedIdeal.span_eq_top_iff_forall_span_image_eval_eq_top`: a subset of a finite product
  generates exactly when its image in every factor does.
-/

public section

namespace TwoSidedIdeal

/-- **Generation of the unit two-sided ideal is carried along ring homomorphisms.** If `s` generates
`R` as a two-sided ideal, then so does `f '' s` in `S`. -/
theorem span_image_eq_top {R S F : Type*} [NonAssocRing R] [NonAssocRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) {s : Set R} (hs : span s = ⊤) : span (f '' s) = ⊤ :=
  eq_top _ (map_one f ▸ apply_mem_span_image_of_mem_span f (x := 1) (hs ▸ mem_top R))

/-- A subset of a finite product of nonassociative rings generates the unit two-sided ideal
exactly when its image in every factor does. -/
theorem span_eq_top_iff_forall_span_image_eval_eq_top {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, NonAssocRing (A i)] {s : Set (∀ i, A i)} :
    span s = ⊤ ↔ ∀ i, span (Function.eval i '' s) = ⊤ := by
  classical
  refine ⟨fun hs i ↦ span_image_eq_top (Pi.evalRingHom A i) hs, fun h ↦ ?_⟩
  have := Fintype.ofFinite ι
  -- Extension by zero is a nonunital ring homomorphism, so it maps `1` into the span of the
  -- extended coordinate image of `s`. That span lies in `span s`, since multiplying by
  -- `Pi.single i 1` isolates a coordinate.
  have hsingle (i : ι) : Pi.single i 1 ∈ span s := by
    have hle : span (NonUnitalRingHom.single A i '' (Function.eval i '' s)) ≤ span s := by
      refine span_le.mpr ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa only [SetLike.mem_coe, NonUnitalRingHom.coe_single, Function.eval,
        ← Pi.single_mul_left, one_mul] using
        (span s).mul_mem_left (Pi.single i 1) x (subset_span hx)
    simpa only [NonUnitalRingHom.coe_single] using
      hle (apply_mem_span_image_of_mem_span _ ((h i).symm ▸ mem_top (A i) (x := 1)))
  apply eq_top
  rw [← Finset.univ_sum_single (1 : ∀ i, A i)]
  exact sum_mem fun i _ ↦ hsingle i

end TwoSidedIdeal
