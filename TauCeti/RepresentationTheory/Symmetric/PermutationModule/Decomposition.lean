/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
public import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# The Specht decomposition of Young permutation modules

Over any field `K` of characteristic zero, the Young permutation module `M^μ` is equivalent to
a direct sum of Specht modules `S^λ` over `K`. The sum is indexed by pairs `(λ, j)` with
`j : Fin (kostkaNumber λ μ)`, so zero multiplicities contribute no summands.

The character identity `char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar` holds over
any commutative ring. By `spechtChar_cast`, its integer characters cast to the characters of
the Specht modules over `K`. Additivity on finite direct sums and character determination in
characteristic zero give Young's rule both as a representation equivalence and as an
isomorphism in `FDRep`.

## References

* G. D. James, *The Representation Theory of the Symmetric Groups* (1978), Chapter 14.
* B. E. Sagan, *The Symmetric Group*, 2nd ed. (2001), Section 2.11.
-/

public section

namespace TauCeti

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

/-- Young's rule over a field of characteristic zero: the Young permutation module is equivalent
to the finite direct sum of the Specht representations with their Kostka multiplicities. -/
theorem nonempty_equiv_permutationModule_directSum_spechtModule (μ : n.Partition) :
    Nonempty ((permutationModule (R := K) μ).ρ.Equiv
      (Representation.directSum fun i : Σ lam : n.Partition, Fin (kostkaNumber lam μ) ↦
        (spechtModule (R := K) i.1).ρ)) := by
  classical
  apply Representation.nonempty_equiv_of_character_eq
  funext g
  rw [Representation.char_directSum, Fintype.sum_sigma,
    char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [spechtChar_cast]
  simpa only [nsmul_eq_mul] using
    (Fin.sum_const (kostkaNumber lam μ)
      (Representation.character (spechtModule (R := K) lam).ρ g)).symm

/-- Young's rule in `FDRep` over a field of characteristic zero: `M^μ` is isomorphic to the
finite direct sum of `K_{λμ}` copies of each Specht module `S^λ`. -/
theorem nonempty_iso_permutationModuleFDRep_directSum_spechtModule (μ : n.Partition) :
    Nonempty (permutationModuleFDRep (R := K) μ ≅
      FDRep.of (Representation.directSum fun i : Σ lam : n.Partition, Fin (kostkaNumber lam μ) ↦
        (spechtModule (R := K) i.1).ρ)) :=
  nonempty_fdRepIso_iff.mpr (nonempty_equiv_permutationModule_directSum_spechtModule μ)

end TauCeti
