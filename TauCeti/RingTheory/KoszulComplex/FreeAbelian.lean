/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.RingTheory.KoszulComplex.Basic
import TauCeti.Algebra.MonoidAlgebra.RegularSequence
import TauCeti.RingTheory.KoszulComplex.Regular

/-!
# The Koszul complex of the group algebra of a free abelian group

Let `G` be a commutative group, written multiplicatively, with a `ℤ`-basis `γ`. In the group
algebra `k[G]` over a commutative ring `k`, the differences `γ i - 1` form a weakly regular
sequence, in any order (`Module.Basis.isWeaklyRegular_map_single_sub_one`). For finitely many
`γ i`, the Koszul complex of the family `γ i - 1` is therefore exact in positive degrees. It is the
Koszul resolution of the trivial module `k`, from which the cohomology of `G` is computed.

## Main results

* `Module.Basis.exact_koszulDifferential_single_sub_one`: for a finite basis, the Koszul complex of
  the family `γ i - 1` is exact in positive degrees.

## References

* [The Stacks Project, Tag 062F](https://stacks.math.columbia.edu/tag/062F), for the acyclicity
  of the Koszul complex of a regular sequence.
* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128
  (2018), arXiv:1602.03148, Section 7.
-/

public section

open MonoidAlgebra TauCeti

namespace Module.Basis

variable (k : Type*) {G ι : Type*} [CommRing k] [CommGroup G] (b : Module.Basis ι ℤ (Additive G))

/-- **The Koszul complex of a free abelian group is exact in positive degrees.** For a finite
`ℤ`-basis `b` of a commutative group `G`, the Koszul differentials of the family `b i - 1` in the
group algebra `k[G]` are exact at every positive exterior power. -/
theorem exact_koszulDifferential_single_sub_one [Fintype ι] (n : ℕ) :
    letI φ := Fintype.linearCombination (MonoidAlgebra k G)
      fun i ↦ single (b i).toMul (1 : k) - 1
    Function.Exact (koszulDifferential φ (n + 1)) (koszulDifferential φ n) := by
  classical
  refine (Pi.basisFun (MonoidAlgebra k G) ι)
    |>.exact_koszulDifferential_of_forall_exists_isWeaklyRegular
      (fun _ ↦ ⟨Finset.univ.toList, fun i _ ↦ by simp, ?_⟩) n
  convert b.isWeaklyRegular_map_single_sub_one k Finset.univ.nodup_toList using 2
  ext1 i
  simp [Fintype.linearCombination_apply_single]

end Module.Basis
