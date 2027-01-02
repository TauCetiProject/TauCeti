/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.Topology.FiberBundle.Subsingleton

/-!
# Fibrewise comparison of bundles with zero fibres

When two fibre bundles over the same base have point model fibres, every fibre is a point, so
for modules over any semiring `R` the corresponding fibres are related by a unique continuous
linear equivalence `TauCeti.rankZeroFiberEquiv`. These fibre equivalences induce the comparison
homeomorphism `TauCeti.rankZeroHomeomorph` of total spaces (`TauCeti.rankZeroHomeomorph_mk`).

## References

* Husemoller, *Fibre Bundles*, third edition, Chapter 3, Section 2, pp. 26–27.
* May, *A Concise Course in Algebraic Topology*, Chapter 18, pp. 137–138.
-/

public section
noncomputable section

open Bundle

namespace TauCeti

variable (R : Type*) [Semiring R] {B : Type*} [TopologicalSpace B]
  (F : Type*) [TopologicalSpace F] [Subsingleton F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module R (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (F' : Type*) [TopologicalSpace F'] [Subsingleton F']
  (E' : B → Type*) [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module R (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E']

/-- The unique continuous linear equivalence between corresponding fibres of two bundles whose
model fibres are points. -/
def rankZeroFiberEquiv (b : B) : E b ≃L[R] E' b :=
  haveI := subsingleton_fiber_of_subsingleton F E b
  haveI := subsingleton_fiber_of_subsingleton F' E' b
  { toLinearEquiv := LinearEquiv.ofSubsingleton (E b) (E' b)
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }

/-- The fibre equivalence sends each vector to zero. -/
@[simp]
theorem rankZeroFiberEquiv_apply (b : B) (v : E b) : rankZeroFiberEquiv R F E F' E' b v = 0 :=
  (rfl)

/-- The inverse fibre equivalence also sends each vector to zero. -/
@[simp]
theorem rankZeroFiberEquiv_symm_apply (b : B) (v : E' b) :
    (rankZeroFiberEquiv R F E F' E' b).symm v = 0 :=
  (rfl)

/-- The comparison of total spaces is induced by the fibre equivalences. -/
theorem rankZeroHomeomorph_mk (b : B) (v : E b) :
    rankZeroHomeomorph F E F' E' (TotalSpace.mk' F b v) =
      TotalSpace.mk' F' b (rankZeroFiberEquiv R F E F' E' b v) := by
  rw [rankZeroHomeomorph_apply, rankZeroFiberEquiv_apply]
  exact TotalSpace.ext (zeroSection_proj F' E' b) (heq_of_eq (zeroSection_snd F' E' b))

end TauCeti
