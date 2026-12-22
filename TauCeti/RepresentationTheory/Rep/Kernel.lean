/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Kernels of morphisms of representations

This file records two facts about the underlying module of the kernel of a morphism
`f : M ⟶ A` in `Rep k G`. They follow from the injectivity of `kernel.ι f`.

## Main results

* `Rep.finite_kernel`: over a Noetherian ring, the kernel of a morphism out of a finitely generated
  representation is finitely generated.
* `Rep.free_kernel`: over a principal ideal ring without zero divisors, the kernel of a morphism
  out of a representation that is projective as a module is free.
-/

public section

open CategoryTheory Limits

universe u v w

namespace Rep

variable {k : Type u} {G : Type v} [Ring k] [Monoid G]

/-- Over a Noetherian ring, the kernel of a morphism out of a finitely generated representation is
finitely generated. -/
theorem finite_kernel [IsNoetherianRing k] {M A : Rep.{w} k G} [Module.Finite k M] (f : M ⟶ A) :
    Module.Finite k (kernel f : Rep k G) :=
  Module.Finite.of_injective (kernel.ι f).hom.toLinearMap
    ((Rep.mono_iff_injective (kernel.ι f)).1 inferInstance)

/-- Over a principal ideal ring without zero divisors, the kernel of a morphism out of a
representation that is projective as a module is free. -/
theorem free_kernel [NoZeroDivisors k] [IsPrincipalIdealRing k] {M A : Rep.{w} k G}
    [Module.Projective k M] (f : M ⟶ A) : Module.Free k (kernel f : Rep k G) :=
  Module.Free.of_injective_of_projective_of_isPrincipalIdealRing (kernel.ι f).hom.toLinearMap
    ((Rep.mono_iff_injective (kernel.ι f)).1 inferInstance)

end Rep
