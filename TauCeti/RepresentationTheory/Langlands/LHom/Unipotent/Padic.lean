/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Unipotent.Padic
public import TauCeti.RepresentationTheory.Langlands.LHom.Admissible

/-!
# A `p`-adic L-homomorphism that is not admissible

L-homomorphisms over a profinite group with complex coefficients are admissible, by
`TauCeti.Langlands.LHom.isAdmissible_of_compactSpace`. This file shows that the statement is false
over `ℚ_p`, for the absolute Galois group of `ℚ_p` and its trivial action on `GL₂`. The
counterexample is the L-homomorphism of a continuous crossed cocycle that has a value which is not
semisimple in the L-group.

## Main results

* `TauCeti.Langlands.LHom.exists_not_isAdmissible_padic`: an L-homomorphism over the absolute Galois
  group of `ℚ_p` with coefficients in `ℚ_p` that is not admissible.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

/-- **L-homomorphisms over a Galois group with `p`-adic coefficients need not be admissible.** Let
the absolute Galois group of `ℚ_p` act trivially on `GL₂`. For every source there is an
L-homomorphism to the L-group of `GL₂` with coefficients in `ℚ_p` that is not admissible. -/
theorem exists_not_isAdmissible_padic (p : ℕ) [Fact p.Prime] {A : _root_.CommHopfAlgCat ℚ_[p]}
    (σ : Field.absoluteGaloisGroup ℚ_[p] →* Aut A)
    {τ : Field.absoluteGaloisGroup ℚ_[p] →* Aut (GeneralLinear.coordinateHopfAlgebra ℚ_[p] 2)}
    [Finite τ.range] (hτ : τ = 1) : ∃ φ : LHom σ τ, ¬ φ.IsAdmissible := by
  obtain ⟨a, ha, w, hw⟩ := LGroup.exists_continuous_not_isSemisimple_padic p hτ
  refine ⟨ofCocycle σ a ha, fun h ↦ hw ?_⟩
  simpa only [pointHom_inr, ofCocycle_cocycle] using h.isSemisimple_pointHom_inr w

end TauCeti.Langlands.LHom
