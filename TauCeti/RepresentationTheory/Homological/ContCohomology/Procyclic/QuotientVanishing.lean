/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.Quotient
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Procyclic.Basic

/-!
# Vanishing of procyclic H¹ via an equivariant quotient

For a topologically cyclic group and a surjective equivariant map of coefficient groups,
first continuous cohomology vanishes if the generator difference is surjective on the quotient
and its image on the full coefficients contains the kernel.

In `TauCeti.Algebra.Group.Action.Quotient`, `TauCeti.bijective_smul_sub_of_quotient` establishes
bijectivity of the generator difference from bijectivity on the kernel and quotient.
In `TauCeti.Algebra.Group.Action.ScalarAction`, `TauCeti.bijective_smul_sub_of_smul_eq` gives
quotient bijectivity when the generator acts by a scalar whose difference with one is a unit.
For degree zero, the injective quotient criterion can be combined with
`TauCeti.ContCohomology.H0_eq_bot_of_injective_smul_sub` in
`TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree`.

The H¹ criterion applies to the nontrivial-twist case of the split normalized-trace reduction
in Tate's cyclotomic Banach calculation. It also applies to equivariant quotient maps without
a chosen equivariant section.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.3.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.3.
-/

public section

namespace Dense

open TauCeti TauCeti.ContCohomology

variable {G M N : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T1Space M]
  [DistribMulAction G M] [ContinuousSMul G M]
  [AddCommGroup N] [DistribMulAction G N]

/-- If the difference of a topological generator with the identity is surjective on the
quotient of a surjective equivariant map and its image contains the kernel, first continuous
cohomology vanishes. -/
theorem subsingleton_H1_of_surjective_smul_sub_of_quotient {g : G}
    (hg : Dense (Subgroup.zpowers g : Set G)) (f : M →+[G] N)
    (hf : Function.Surjective f)
    (hker : (f.toAddMonoidHom.ker : Set M) ⊆ Set.range (fun m : M ↦ g • m - m))
    (hN : Function.Surjective fun n : N ↦ g • n - n) :
    Subsingleton (H1 G M) :=
  subsingleton_H1_of_dense_zpowers_of_surjective hg
    (surjective_smul_sub_of_quotient g f hf hker hN)

end Dense
