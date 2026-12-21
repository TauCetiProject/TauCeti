/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.Quotient
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Procyclic.Basic

/-!
# Procyclic cohomology with a nontrivial scalar quotient

For a surjective equivariant quotient of two coefficient groups, invertibility of a
generator-minus-identity on the kernel and quotient implies invertibility on the full
coefficient group. For a scalar on the quotient whose difference with one is a unit, the existing
`TauCeti.bijective_smul_sub_of_smul_eq` gives the quotient invertibility. In a topologically
cyclic group, surjectivity of the difference on the full coefficients gives vanishing of first
continuous cohomology. For degree zero, the injective quotient criterion can instead be used
with `TauCeti.ContCohomology.H0_eq_bot_of_injective_smul_sub`.

This is the nontrivial-twist half of the split normalized-trace reduction in Tate's cyclotomic
Banach calculation. The statements also apply to equivariant quotient maps without a chosen
equivariant section.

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
kernel and quotient of a surjective equivariant map, first continuous cohomology vanishes. -/
theorem subsingleton_H1_of_surjective_smul_sub_of_quotient {g : G}
    (hg : Dense (Subgroup.zpowers g : Set G)) (f : M →+[G] N)
    (hf : Function.Surjective f)
    (hker : Set.SurjOn (fun m : M ↦ g • m - m)
      (f.toAddMonoidHom.ker : Set M) (f.toAddMonoidHom.ker : Set M))
    (hN : Function.Surjective fun n : N ↦ g • n - n) :
    Subsingleton (H1 G M) :=
  subsingleton_H1_of_dense_zpowers_of_surjective hg
    (surjective_smul_sub_of_quotient g f hf hker hN)

end Dense
