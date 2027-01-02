/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Flat.Fiber.QuasiFinite
import TauCeti.RingTheory.Henselian.QuasiFinite

/-!
# Finite free refinements of faithfully flat algebras over a Henselian local ring

Let `A` be a Henselian local ring and `B` a faithfully flat `A`-algebra of finite presentation.
Then `B` maps to a nonzero finite free `A`-algebra `C`. Geometrically, the fppf covering
`Spec B → Spec A` is refined by the finite locally free covering `Spec C → Spec A`. Over a general
base, Stacks, Lemma 37.48.1 (0DET) gives such a refinement after an étale covering of the base. Over
a Henselian local ring no change of the base is needed.

The algebra `C` is the finite part, at a point of the closed fibre, of a quasi-finite slice of `B`.

## Main results

* `TauCeti.HenselianLocalRing.exists_algHom_finite_free`: the finite free algebra `C` and the map
  `B → C`.

## References

* [Stacks Project, Lemma 10.153.3](https://stacks.math.columbia.edu/tag/04GG)
* [Stacks Project, Lemma 37.23.6](https://stacks.math.columbia.edu/tag/0571)
* [Stacks Project, Lemma 37.48.1](https://stacks.math.columbia.edu/tag/0DET)
-/

public section

open IsLocalRing

universe u v

namespace TauCeti

/-- **Finite free refinement of a faithfully flat algebra over a Henselian local ring.** Let `B` be
a faithfully flat algebra of finite presentation over a Henselian local ring `A`. Then there are a
nonzero `A`-algebra `C`, finite and free as an `A`-module, and an `A`-algebra map `B → C`. In
particular `C` is faithfully flat over `A`. -/
theorem HenselianLocalRing.exists_algHom_finite_free (A : Type u) (B : Type v) [CommRing A]
    [HenselianLocalRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    [Algebra.FinitePresentation A B] :
    ∃ (C : Type v) (_ : CommRing C) (_ : Algebra A C) (_ : B →ₐ[A] C),
      Module.Finite A C ∧ Module.Free A C ∧ Nontrivial C := by
  obtain ⟨q, _, hq⟩ := (maximalIdeal A).exists_isPrime_liesOver_of_faithfullyFlat (B := B)
  -- A flat slice `D` of `B` is quasi-finite at a prime `Q` over the maximal ideal.
  obtain ⟨D, _, _, φ, Q, _, hQ, _, _, _⟩ := q.exists_algHom_quasiFiniteAt_under_eq (A := A)
  have : Q.LiesOver (maximalIdeal A) := ⟨hq.over.trans hQ.symm⟩
  -- Its finite part `D[1/e]` at `Q` is flat over `A`, hence free.
  obtain ⟨e, -, he, _⟩ := Q.exists_isIdempotentElem_notMem_finite_away (A := A)
  refine ⟨Localization.Away e, _, _, (IsScalarTower.toAlgHom A D _).comp φ, inferInstance,
    Module.free_of_flat_of_isLocalRing, not_subsingleton_iff_nontrivial.mp fun h ↦ he ?_⟩
  obtain ⟨n, hn : e ^ n = 0⟩ := (IsLocalization.subsingleton_iff (M := .powers e)).mp h
  exact ‹Q.IsPrime›.mem_of_pow_mem n (hn ▸ Q.zero_mem)

end TauCeti
