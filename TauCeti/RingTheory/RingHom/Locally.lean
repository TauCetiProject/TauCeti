/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Locally
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-!
# Properties of ring homomorphisms that hold locally on the target

Let `P` be a property of ring homomorphisms. A homomorphism `f : R →+* S` satisfies `P` locally
(`RingHom.Locally P f`) if `Spec S` is covered by basic opens `D(t)` such that `R → S[1/t]`
satisfies `P`. This file chooses such a basic open meeting the closed subset of a given proper ideal
of `S`, and applies this to algebras that are locally standard smooth of relative dimension `n`.

## Main results

* `RingHom.Locally.exists_disjoint_powers`: a basic open `D(t)` on which `P` holds and which meets
  the closed subset `V(I)` of a proper ideal `I`.
* `RingHom.Locally.exists_isStandardSmoothOfRelativeDimension_away`: a standard smooth basic open
  around a prime.
* `RingHom.Locally.smooth_of_isStandardSmoothOfRelativeDimension`: a homomorphism that is locally
  standard smooth of relative dimension `n` is smooth.
-/

public section

universe u

namespace RingHom.Locally

/-- If `f : R →+* S` satisfies `P` locally, then for every proper ideal `I` of `S` there is some
`t` whose powers avoid `I` such that `R → S[1/t]` satisfies `P`. -/
theorem exists_disjoint_powers
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop} {R S : Type u} [CommRing R]
    [CommRing S] {f : R →+* S} (h : Locally P f) (I : Ideal S) (hI : I ≠ ⊤) :
    ∃ t : S, Disjoint (I : Set S) (Submonoid.powers t) ∧
      P ((algebraMap S (Localization.Away t)).comp f) := by
  obtain ⟨s, hs, H⟩ := h
  obtain ⟨t, ht, hdisj⟩ := Ideal.exists_disjoint_powers_of_span_eq_top s hs I hI
  exact ⟨t, hdisj, H t ht⟩

variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}

/-- A ring homomorphism that is locally standard smooth of relative dimension `n` is smooth. -/
theorem smooth_of_isStandardSmoothOfRelativeDimension {f : R →+* S}
    (h : Locally (IsStandardSmoothOfRelativeDimension n) f) : f.Smooth :=
  smooth_iff_locally_isStandardSmooth.2 (locally_of_locally (fun h ↦ h.isStandardSmooth) h)

/-- If `S` is locally standard smooth of relative dimension `n` over `R`, then around every prime
`p` of `S` there is a basic open `D(t)` on which it is standard smooth of relative dimension
`n`. -/
theorem exists_isStandardSmoothOfRelativeDimension_away [Algebra R S]
    (h : Locally (IsStandardSmoothOfRelativeDimension n) (algebraMap R S)) (p : Ideal S)
    [p.IsPrime] :
    ∃ t ∉ p, Algebra.IsStandardSmoothOfRelativeDimension n R (Localization.Away t) := by
  obtain ⟨t, hdisj, ht⟩ := h.exists_disjoint_powers p (Ideal.IsPrime.ne_top ‹_›)
  refine ⟨t, fun htp ↦ Set.disjoint_left.1 hdisj htp (Submonoid.mem_powers t), ?_⟩
  rwa [← isStandardSmoothOfRelativeDimension_algebraMap,
    IsScalarTower.algebraMap_eq R S (Localization.Away t)]

end RingHom.Locally
