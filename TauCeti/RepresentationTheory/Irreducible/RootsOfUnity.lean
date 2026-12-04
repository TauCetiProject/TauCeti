/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.RepresentationTheory.Irreducible.PairwiseCommute
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Commutative groups over fields with enough roots of unity

Let `k` be a field containing a primitive `m`-th root of unity and `G` a commutative group in which
the order of every element divides `m`. Every finite-dimensional irreducible representation of `G`
over `k` is a line (`Representation.IsIrreducible.finrank_eq_one_of_pow_eq_one`): each `ρ g`
satisfies `ρ g ^ m = 1`, so it is diagonalizable over `k`, and the operators commute
(`Representation.IsIrreducible.finrank_eq_one_of_pairwise_commute`). A line has only scalar
endomorphisms (`FDRep.finrank_end_eq_one_of_finrank_eq_one`), so `k` splits `G` in the scalar-Schur
form of `TauCeti.finrank_end_eq_one_of_scalarSchur`
(`TauCeti.scalarSchur_of_hasEnoughRootsOfUnity`). The field need not be finite or algebraically
closed; for instance `𝔽₄(T)` splits the cyclic group of order `3` (ModularCharactersAndBlocks
§2.3).

## Main results

* `Representation.IsIrreducible.finrank_eq_one_of_pow_eq_one`: an irreducible representation of a
  commutative group of exponent dividing `m` over a field with a primitive `m`-th root of unity is
  a line.
* `TauCeti.scalarSchur_of_hasEnoughRootsOfUnity`: such a field splits such a group.
-/

public section

open Module CategoryTheory

namespace Representation

variable {k G V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- **Irreducible representations of commutative groups with enough roots of unity are lines.**
If `k` contains a primitive `m`-th root of unity and the order of every element of the commutative
group `G` divides `m`, every finite-dimensional irreducible representation of `G` over `k` is
one-dimensional. -/
theorem IsIrreducible.finrank_eq_one_of_pow_eq_one [CommGroup G] [FiniteDimensional k V]
    {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity k m] (hm : ∀ g : G, g ^ m = 1)
    {ρ : Representation k G V} (h : ρ.IsIrreducible) : finrank k V = 1 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k m
  refine h.finrank_eq_one_of_pairwise_commute
    (fun g g' _ ↦ by
      change ρ g * ρ g' = ρ g' * ρ g
      rw [← map_mul, ← map_mul, mul_comm]) fun g ↦ ?_
  refine eq_top_iff.2 ((Module.End.iSup_eigenspace_eq_top_of_pow_eq_one hζ
    (by rw [← map_pow, hm, map_one])).symm.le.trans
    (iSup_mono fun μ ↦ Module.End.eigenspace_le_maxGenEigenspace))

end Representation

namespace TauCeti

/-- **Fields with enough roots of unity split commutative groups.** If `k` contains a primitive
`m`-th root of unity and the order of every element of the commutative group `G` divides `m`, then
every simple finite-dimensional representation of `G` over `k` has a one-dimensional endomorphism
space. -/
theorem scalarSchur_of_hasEnoughRootsOfUnity {k G : Type*} [Field k] [CommGroup G] {m : ℕ}
    [NeZero m] [HasEnoughRootsOfUnity k m] (hm : ∀ g : G, g ^ m = 1) (V : FDRep k G) [Simple V] :
    finrank k (V ⟶ V) = 1 :=
  V.finrank_end_eq_one_of_finrank_eq_one
    (((FDRep.simple_iff_isIrreducible V).1 inferInstance).finrank_eq_one_of_pow_eq_one hm)

end TauCeti
