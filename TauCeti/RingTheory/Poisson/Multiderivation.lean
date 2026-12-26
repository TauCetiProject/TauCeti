/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Multiderivation
public import TauCeti.RingTheory.Poisson.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Poisson brackets as alternating biderivations

A Poisson bracket `π` on a commutative `R`-algebra `A` is an alternating `R`-bilinear map that is a
derivation in each argument. Read on pairs, it is the alternating map
`TauCeti.PoissonBracket.toAlternatingMap π : A [⋀^Fin 2]→ₗ[R] A`, `v ↦ {v 0, v 1}`, an alternating
biderivation of `A` (`TauCeti.PoissonBracket.toAlternatingMap_mem_multiderivations`). On a
manifold, this is how a Poisson bracket on the smooth functions defines a bivector field.

## Main definitions

* `TauCeti.PoissonBracket.toAlternatingMap`: a Poisson bracket as an alternating map in two
  arguments.
-/

public section

namespace TauCeti.PoissonBracket

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (π : PoissonBracket R A)

/-- A Poisson bracket `π` as an alternating map in two arguments, `v ↦ {v 0, v 1}`. -/
noncomputable def toAlternatingMap : A [⋀^Fin 2]→ₗ[R] A :=
  LinearMap.IsAlt.toAlternatingMap
    (ω := .mk₂ R (fun a b ↦ π a b) (by simp) (by simp) (by simp) (by simp)) fun a ↦ by simp

/-- The alternating map of a Poisson bracket `π` sends `v` to `{v 0, v 1}`. -/
@[simp]
theorem toAlternatingMap_apply (v : Fin 2 → A) : π.toAlternatingMap v = π (v 0) (v 1) :=
  (LinearMap.IsAlt.toAlternatingMap_apply _ v).trans (LinearMap.mk₂_apply ..)

/-- **A Poisson bracket is an alternating biderivation.** Its alternating map satisfies the Leibniz
rule in each argument. -/
theorem toAlternatingMap_mem_multiderivations :
    π.toAlternatingMap ∈ AlternatingMap.multiderivations R A A (Fin 2) :=
  AlternatingMap.mem_multiderivations_of_leibniz 1 fun v a b ↦ by simp

end TauCeti.PoissonBracket
