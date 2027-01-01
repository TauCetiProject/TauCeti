/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Character

/-!
# Twists of admissible representations by characters trivial on compact open subgroups

Let `ρ` be a representation of a topological group `G` over a commutative ring `A`, and let
`χ : G →* Aˣ` be a smooth character that is trivial on every compact open subgroup, such as the
modulus character of a parabolic subgroup. The representation `ρ` and its twist `χ ⊗ ρ` then have
the same invariants under every compact open subgroup, so one is admissible exactly when the other
is. This holds over every commutative ring. For other characters the invariants of the twist are
isotypic parts of `ρ` instead, which need not be finitely generated if `A` is not noetherian.

## Main results

* `TauCeti.IsSmoothCharacter.isAdmissible_charTwist_iff`: admissibility of the twist.
-/

public section

open Representation

namespace TauCeti.IsSmoothCharacter

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] {χ : G →* Aˣ}

/-- The twist of an admissible representation by a smooth character that is trivial on every compact
open subgroup is admissible. -/
theorem isAdmissible_charTwist (hχ : IsSmoothCharacter χ)
    (h : ∀ U : OpenSubgroup G, IsCompact (U : Set G) → (U : Subgroup G) ≤ χ.ker)
    (ρ : Representation A G V) [IsAdmissible ρ] : IsAdmissible (charTwist χ ρ) where
  __ := hχ.isSmooth_charTwist ρ
  finite_invariants U hU := by
    have hρ : (charTwist χ ρ).comp (U : Subgroup G).subtype = ρ.comp (U : Subgroup G).subtype :=
      MonoidHom.ext fun u ↦ LinearMap.ext fun v ↦ by
        have hu : χ u = 1 := MonoidHom.mem_ker.1 (h U hU u.property)
        simp [hu]
    rw [hρ]
    exact IsAdmissible.finite_invariants U hU

/-- **Twists and admissibility.** Twisting by a smooth character that is trivial on every compact
open subgroup preserves and reflects admissibility. -/
theorem isAdmissible_charTwist_iff (hχ : IsSmoothCharacter χ)
    (h : ∀ U : OpenSubgroup G, IsCompact (U : Set G) → (U : Subgroup G) ≤ χ.ker)
    (ρ : Representation A G V) : IsAdmissible (charTwist χ ρ) ↔ IsAdmissible ρ := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ hχ.isAdmissible_charTwist h ρ⟩
  have := hχ.inv.isAdmissible_charTwist (fun U hU ↦ by simpa using h U hU) (charTwist χ ρ)
  rwa [charTwist_inv_charTwist] at this

end TauCeti.IsSmoothCharacter
