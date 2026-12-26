/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.Invariant.Etale

/-!
# Derivations over the invariants of a finite group

Suppose a finite group `G` acts on a commutative ring `C` with invariant ring `R`, and a subgroup
`H` fixes an intermediate ring `S` pointwise. At a prime `Q` of `C`, if every element outside
`H` moves some element of `S` modulo `Q`, then an `R`-derivation of `S` along a map to a domain
with kernel contained in `Q ∩ S` vanishes. This is the infinitesimal form of étaleness of the
intermediate ring at `Q ∩ S`. It applies to maps to residue fields when testing the rank of the
Jacobian of a family of invariant generators.

The étale-locus argument uses the interpolation construction in
`TauCeti.Algebra.IsInvariant.exists_etale_away`.
-/

public section

namespace Derivation

variable {R S C L G : Type*} [CommRing R] [CommRing S] [CommRing C] [CommRing L] [IsDomain L]
  [Algebra R S] [Algebra S C] [Algebra R C] [IsScalarTower R S C]
  [Algebra S L] [Algebra R L] [IsScalarTower R S L]
  [Group G] [Finite G] [MulSemiringAction G C] [SMulCommClass G R C]
  [Algebra.IsInvariant R C G] [FaithfulSMul R C] [FaithfulSMul S C]

/-- Let `R` be the invariant ring of a finite group `G` acting on `C`, and let a subgroup `H`
fix an intermediate ring `S` pointwise. If every `g ∉ H` displaces some element of `S` modulo a
prime `Q` of `C`, then every `R`-derivation of `S` along a map to a domain with kernel contained
in `Q ∩ S` is zero. -/
theorem eq_zero_of_smul_sub_notMem (D : Derivation R S L) (H : Subgroup G) [SMulCommClass H S C]
    (Q : Ideal C) [Q.IsPrime] (hker : RingHom.ker (algebraMap S L) ≤ Q.under S)
    (hsep : ∀ g : G, g ∉ H → ∃ s : S, g • algebraMap S C s - algebraMap S C s ∉ Q) :
    D = 0 := by
  have : Algebra.IsEtaleAt R (Q.under S) := Q.isEtaleAt_under_of_smul_sub_notMem (H := H) hsep
  refine D.eq_zero_of_isUnramifiedAt (Q.under S) fun s hs ↦ ?_
  have hs' : algebraMap S L s ≠ 0 := fun h ↦ hs (hker (RingHom.mem_ker.mpr h))
  simpa only [Algebra.smul_def] using mul_right_injective₀ hs'

end Derivation
