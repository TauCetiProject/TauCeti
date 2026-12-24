/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.WreathProduct.Normalizer
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Basic
import TauCeti.Logic.Equiv.Fin.Basic

/-!
# The Young subgroup of a rectangular partition and its normalizer

Mathlib's `finProdFinEquiv` numbers `Fin m × Fin k` by sending `(i, b)` to `k * i + b`, so the block
`{i} × Fin k` becomes the `i`-th of the `m` consecutive intervals of length `k` in `Fin (m * k)`.
These intervals are the blocks of the partition of `m * k` into `m` parts equal to `k`. Along this
numbering, the permutations preserving every block `{i} × Fin k` become the Young subgroup
`Sₖ × ⋯ × Sₖ` of that partition, and the imprimitive wreath product `Sₖ ≀ Sₘ` becomes the normalizer
of this Young subgroup in `Equiv.Perm (Fin (m * k))`.

The partition is specified by its parts, so that the results apply to it however it is constructed.

## Main results

* `TauCeti.map_permCongrHom_finProdFinEquiv_fiberSubgroup_fst`: the group of the
  permutations preserving every block is carried to the Young subgroup.
* `TauCeti.map_permCongrHom_finProdFinEquiv_range_imprimitiveToPerm`: the image of
  `Sₖ ≀ Sₘ` is carried to the normalizer of the Young subgroup.

## References

* G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, Encyclopedia of
  Mathematics and its Applications 16, Addison–Wesley, 1981, Chapter 4.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999, Chapter 7,
  Appendix 2, p. 449.
* AxiomMath, *EnumerativeCombinatorics*,
  `EnumerativeCombinatorics/SymmetricGroupCharacter/WreathNormalizer.lean` at commit `21382f1`
  (Apache 2.0), for another formalization of these results.
-/

public section

namespace TauCeti

variable {m k : ℕ} {μ : (m * k).Partition}

/-- Let `μ` be the partition of `m * k` into `m` parts equal to `k`. The numbering
`(i, b) ↦ k * i + b` of `Fin m × Fin k` carries the group of the permutations preserving every block
`{i} × Fin k` to the Young subgroup of `μ`. -/
theorem map_permCongrHom_finProdFinEquiv_fiberSubgroup_fst (hμ : μ.parts = Multiset.replicate m k) :
    (fiberSubgroup (Prod.fst : Fin m × Fin k → Fin m)).map
        finProdFinEquiv.permCongrHom.toMonoidHom = youngSubgroup μ := by
  rw [youngSubgroup_eq_fiberSubgroup]
  refine fiberSubgroup_map_permCongrHom _ fun a b ↦ ?_
  have hblock (c : Fin m × Fin k) : (youngBlock μ (finProdFinEquiv c) : ℕ) = c.1 := by
    rw [youngBlock_eq_div_of_parts_eq_replicate hμ, ← Fin.coe_divNat, Fin.divNat_finProdFinEquiv]
  rw [← Fin.val_inj, ← Fin.val_inj, hblock, hblock]

/-- Let `μ` be the partition of `m * k` into `m` parts equal to `k`. The numbering
`(i, b) ↦ k * i + b` of `Fin m × Fin k` carries the image of the imprimitive action of `Sₖ ≀ Sₘ` to
the normalizer of the Young subgroup of `μ`. -/
theorem map_permCongrHom_finProdFinEquiv_range_imprimitiveToPerm
    (hμ : μ.parts = Multiset.replicate m k) :
    (WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin k)) (Fin m) (Fin k)).range.map
        finProdFinEquiv.permCongrHom.toMonoidHom =
      Subgroup.normalizer (youngSubgroup μ : Set (Equiv.Perm (Fin (m * k)))) := by
  rw [WreathProduct.range_imprimitiveToPerm_eq_normalizer, Subgroup.map_equiv_normalizer_eq,
    map_permCongrHom_finProdFinEquiv_fiberSubgroup_fst hμ]

end TauCeti
