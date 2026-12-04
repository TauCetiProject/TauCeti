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
endomorphisms, so `k` splits `G` in the scalar-Schur form of
`TauCeti.finrank_end_eq_one_of_scalarSchur` (`TauCeti.scalarSchur_of_hasEnoughRootsOfUnity`). The
field need not be finite or algebraically closed; for instance `𝔽₄(T)` splits the cyclic group of
order `3` (ModularCharactersAndBlocks §2.3).

## Main results

* `Representation.finrank_intertwiningMap_self_eq_one_of_finrank_eq_one`: a representation on a
  line has a one-dimensional space of endomorphisms.
* `Representation.IsIrreducible.finrank_eq_one_of_pow_eq_one`: an irreducible representation of a
  commutative group of exponent dividing `m` over a field with a primitive `m`-th root of unity is
  a line.
* `TauCeti.scalarSchur_of_hasEnoughRootsOfUnity`: such a field splits such a group.
-/

public section

open Module CategoryTheory

namespace Representation

variable {k G V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- **A line has only scalar endomorphisms**: a representation on a one-dimensional space has a
one-dimensional space of intertwining endomorphisms. -/
theorem finrank_intertwiningMap_self_eq_one_of_finrank_eq_one [Monoid G]
    {ρ : Representation k G V} (h : finrank k V = 1) :
    finrank k (IntertwiningMap ρ ρ) = 1 := by
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ h
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h
  let l : IntertwiningMap ρ ρ →ₗ[k] Module.End k V :=
    { toFun f := f.toLinearMap
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hl : Function.Injective l := IntertwiningMap.toLinearMap_injective ρ ρ
  have : FiniteDimensional k (IntertwiningMap ρ ρ) := Module.Finite.of_injective l hl
  refine le_antisymm ?_ ?_
  · calc finrank k (IntertwiningMap ρ ρ) ≤ finrank k (Module.End k V) :=
          LinearMap.finrank_le_finrank_of_injective hl
      _ = 1 := by rw [Module.finrank_linearMap, h]
  · refine Nat.one_le_iff_ne_zero.2 fun h0 ↦ ?_
    have := Module.finrank_zero_iff.1 h0
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (congrArg (fun f : IntertwiningMap ρ ρ ↦ f v)
      (Subsingleton.elim (IntertwiningMap.id ρ) 0))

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
    finrank k (V ⟶ V) = 1 := by
  have hirr : Representation.IsIrreducible V.ρ := (FDRep.simple_iff_isIrreducible V).1 inferInstance
  rw [FDRep.finrank_end_eq_finrank_moduleEnd,
    ← (Representation.IntertwiningMap.equivAlgEnd V.ρ).toLinearEquiv.finrank_eq]
  exact Representation.finrank_intertwiningMap_self_eq_one_of_finrank_eq_one
    (hirr.finrank_eq_one_of_pow_eq_one hm)

end TauCeti
