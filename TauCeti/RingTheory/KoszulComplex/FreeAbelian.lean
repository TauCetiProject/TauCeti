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
sequence on every finite list of distinct indices
(`Module.Basis.isWeaklyRegular_map_single_sub_one`).
The Koszul complex of the family `γ i - 1` is therefore exact in positive degrees, even for an
infinite basis. For a finite basis this gives the Koszul resolution used to compute the cohomology
of `G`.

## Main results

* `Module.Basis.exact_koszulDifferential_single_sub_one`: the Koszul complex of the family
  `γ i - 1` is exact in positive degrees for any basis.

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

/-- **The Koszul complex of a free abelian group is exact in positive degrees.** Suppose
`φ` takes the value `b i - 1` on the basis vector `β i`. The Koszul differentials of `φ`
are exact at every positive exterior power. -/
theorem exact_koszulDifferential_single_sub_one {M : Type*}
    [AddCommGroup M] [Module (MonoidAlgebra k G) M]
    (β : Module.Basis ι (MonoidAlgebra k G) M) (φ : Module.Dual (MonoidAlgebra k G) M)
    (hφ : ∀ i, φ (β i) = single (b i).toMul (1 : k) - 1) (n : ℕ) :
    Function.Exact (koszulDifferential φ (n + 1)) (koszulDifferential φ n) := by
  classical
  refine β.exact_koszulDifferential_of_forall_exists_isWeaklyRegular
    (fun s ↦ ⟨s.toList, fun _ hi ↦ Finset.mem_toList.mpr hi, ?_⟩) n
  have he : φ ∘ β = fun i ↦ single (b i).toMul (1 : k) - 1 := funext hφ
  rw [he]
  exact b.isWeaklyRegular_map_single_sub_one k s.nodup_toList

end Module.Basis
