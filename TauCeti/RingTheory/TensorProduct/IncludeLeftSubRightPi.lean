/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import TauCeti.LinearAlgebra.TensorProduct.Pi.TensorPi
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Operations.LinearEquiv

/-!
# The Amitsur difference of a finite product of algebras

The coordinate projections identify the tensor square of a finite product `∏ i, B i` of
`A`-algebras with the product of the `B i ⊗[A] B j`. Under this identification the Amitsur
difference `b ⊗ 1 - 1 ⊗ b` of a family `b` has the components `b i ⊗ 1 - 1 ⊗ b j`, so that it
vanishes modulo an ideal of `A` exactly when all these components do.

## Main results

* `Ideal.includeLeftSubRight_pi_mem_smul_iff`: the criterion for a finite family.
-/

public section

open scoped TensorProduct

open Algebra.TensorProduct

namespace Ideal

/-- For a finite, possibly empty, family of `A`-algebras `B i`, the Amitsur difference of
`b : ∀ i, B i` vanishes modulo the ideal `K` of `A` exactly when `b i ⊗ 1` and `1 ⊗ b j` agree
modulo `K` in `B i ⊗[A] B j` for all `i` and `j`. -/
theorem includeLeftSubRight_pi_mem_smul_iff {A ι : Type*} [CommSemiring A] [Finite ι]
    (K : Ideal A) {B : ι → Type*} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] (b : ∀ i, B i) :
    includeLeftSubRight A (∀ i, B i) b ∈ (K • ⊤ : Submodule A _) ↔
      ∀ i j, b i ⊗ₜ[A] (1 : B j) - (1 : B i) ⊗ₜ[A] b j ∈
        (K • ⊤ : Submodule A (B i ⊗[A] B j)) := by
  classical
  let e := TauCeti.piTensorPi A B B (l := Prod.fst) (r := Prod.snd) Function.bijective_id
  rw [← e.apply_mem_smul_top_iff, mem_smul_top_pi_iff, Prod.forall]
  simp only [e, includeLeftSubRight_apply, map_sub, Pi.sub_apply, TauCeti.piTensorPi_tmul,
    Pi.one_apply]

end Ideal
