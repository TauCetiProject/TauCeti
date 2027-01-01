/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Faithful flatness of integral algebras

An injective integral flat algebra is faithfully flat by lying over.
-/

public section

/-- An injective integral flat algebra is faithfully flat. -/
theorem Module.FaithfullyFlat.of_isIntegral_of_injective
    (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Module.Flat A B]
    (hinj : Function.Injective (algebraMap A B)) : Module.FaithfullyFlat A B := by
  have : FaithfulSMul A B := ⟨fun h ↦ hinj (by simpa [Algebra.smul_def] using h (1 : B))⟩
  exact Module.FaithfullyFlat.of_comap_surjective (Algebra.IsIntegral.comap_surjective A B)
