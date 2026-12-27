/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Basic

/-!
# Connections from connecting maps on representatives

In the Katz–Oda construction, take `Z` to consist of lifts of cocycles, `q` to send a
lift to its cohomology class, and `δ` to take the class of its differential under the
projection formula. The two conditions below isolate independence of the lift and the
product rule before passage to cohomology.
-/

public section

open scoped TensorProduct
open TauCeti

namespace LinearMap

/-- An additive assignment on representatives gives a unique connection exactly when it
is constant on fibers and satisfies the Leibniz rule relative to the class map. -/
theorem existsUnique_connection_iff_factorsThrough {R A Ω Z M : Type*}
    [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid Ω] [Module R Ω] [Module A Ω]
    [AddCommMonoid Z] [Module A Z] [AddCommMonoid M] [Module A M]
    (q : Z →ₗ[A] M) (hq : Function.Surjective q)
    (d : Derivation R A Ω) (δ : Z →+ M ⊗[A] Ω) :
    (∃! c : ModuleConnection d M, ∀ z, c (q z) = δ z) ↔
      Function.FactorsThrough δ q ∧ ∀ a z, δ (a • z) = a • δ z + q z ⊗ₜ[A] d a := by
  constructor
  · rintro ⟨c, hc, -⟩
    exact ⟨fun x y h ↦ by rw [← hc, ← hc, h],
      fun a z ↦ by rw [← hc, map_smul, c.leibniz, hc]⟩
  · rintro ⟨hf, hl⟩
    obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).mp hf
    have he (z) : g (q z) = δ z := (congrFun hg z).symm
    let f : M →+ M ⊗[A] Ω :=
      { toFun := g
        map_zero' := by rw [← q.map_zero, he, map_zero]
        map_add' := hq.forall.mpr fun x ↦ hq.forall.mpr fun y ↦ by
          rw [← map_add, he, he, he, map_add] }
    have fe (z) : f (q z) = δ z := he z
    have h (a : A) (m : M) : f (a • m) = a • f m + m ⊗ₜ[A] d a := by
      obtain ⟨z, rfl⟩ := hq m
      rw [← map_smul, fe, fe, hl]
    refine ⟨⟨f, h⟩, fe, fun c hc ↦ ModuleConnection.ext ?_⟩
    exact hq.forall.mpr fun z ↦ (hc z).trans (fe z).symm

end LinearMap
