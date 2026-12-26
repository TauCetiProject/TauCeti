/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Pointwise
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Invariant.Etale

/-!
# Derivations vanish over the invariants away from the inertia

Let a finite group `G` act on a commutative ring `B`, let `S` be a subring of `B` that contains the
invariant elements and is fixed elementwise by a subgroup `I` of `G`, and let `φ : S → L` be a ring
map to a domain whose kernel lies in a prime `Q` of `B`. If every `g ∉ I` moves some element of `S`
off itself modulo `Q`, then every derivation `δ : S → L` that vanishes on the invariant elements is
zero (`Derivation.eq_zero_of_forall_exists_smul_sub_notMem`). The derivation may be taken over any
base ring, and no hypothesis on the residue fields or on the characteristic is needed. The ring `S`
is given as an algebra with injective structure map `S → B`.

For `S = B` and `I = 1` the hypothesis says that `Q` has trivial inertia group
(`Derivation.eq_zero_of_inertia_eq_bot`). For `L` the residue field of `Q` this is the vanishing of
the derivations of `B` over its invariants into the residue field at `Q`, the infinitesimal form of
the unramifiedness of `B` at `Q` over the invariants.

The proof reads the result off from étaleness. The ring `S` is étale over the ring `R'` of invariant
elements at the prime `Q ∩ S`
(`Ideal.isEtaleAt_under_of_forall_exists_smul_algebraMap_sub_notMem`). Elements of `S` outside
`Q ∩ S` are not zero in `L`, so the fraction field of `L` is an algebra over the localization of `S`
at `Q ∩ S`, and `δ` extends to a derivation of this localization
(`Derivation.extendOfFormallyEtale`). The extension vanishes on `R'`, over which the localization is
formally unramified, so it is zero (`Derivation.eq_of_formallyUnramified`).

## Main results

* `Derivation.eq_zero_of_forall_exists_smul_sub_notMem`: a derivation into a domain, defined on a
  ring between the invariants of `G` and the elements fixed by a subgroup `I`, and vanishing on the
  invariants, is zero when every `g ∉ I` acts nontrivially modulo `Q`.
* `Derivation.eq_zero_of_inertia_eq_bot`: a derivation into a domain, vanishing on the invariant
  elements, is zero when the kernel of `B → L` lies in an ideal with trivial inertia group.

## References

* D. J. Benson, *Polynomial Invariants of Finite Groups*, Cambridge University Press (1993),
  § 5.4 and the second proof of Theorem 7.2.1, where the triviality of the inertia groups at the
  primes of height one makes the different trivial. Here derivations take the place of the
  different.
* For a prior formalization see B. Braams, `lean-POLY` (Apache-2.0),
  <https://github.com/bjbraams/lean-POLY>, revision `460a073`,
  `POLY/Invariants/ShephardToddDerivation.lean`,
  `POLY.Leibniz.eq_zero_of_forall_exists_smul_sub_notMem`. It is stated for additive maps that
  satisfy the Leibniz rule along a ring map; here the statement is for Mathlib's `Derivation`. The
  proof there differentiates an orbit polynomial over `S[t]`; the proof here uses the étaleness of
  `S` over the invariants.
-/

public section

namespace Derivation

variable {R S B L G : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing B] [Algebra S B]
  [CommRing L] [Algebra S L] [Module R L] [Group G] [MulSemiringAction G B]

/-- **Derivations vanish over the invariants away from the inertia.** Let a finite group `G` act on
`B`, and let `S ⊆ B` be a ring containing the invariant elements of `B` and fixed elementwise by a
subgroup `I` of `G`. Let `Q` be a prime of `B` such that every `g ∉ I` moves some element of `S` off
itself modulo `Q`, and let `S → L` be a ring map to a domain whose kernel lies in `Q`. Then every
derivation `δ : S → L`, over any base, that vanishes on the invariant elements is zero. The subgroup
`I` need not be normal. -/
theorem eq_zero_of_forall_exists_smul_sub_notMem [Finite G] [IsDomain L] [FaithfulSMul S B]
    (hS : ∀ b : B, (∀ g : G, g • b = b) → b ∈ (algebraMap S B).range) (I : Subgroup G)
    (hI : ∀ g ∈ I, ∀ s : S, g • algebraMap S B s = algebraMap S B s) (Q : Ideal B) [Q.IsPrime]
    (hQ : ∀ g ∉ I, ∃ s : S, g • algebraMap S B s - algebraMap S B s ∉ Q)
    (hL : ∀ s : S, algebraMap S L s = 0 → algebraMap S B s ∈ Q) (δ : Derivation R S L)
    (hδ : ∀ s : S, (∀ g : G, g • algebraMap S B s = algebraMap S B s) → δ s = 0) : δ = 0 := by
  -- `S` is étale at `Q ∩ S` over its subring `R'` of invariant elements.
  let R' : Subring S := (FixedPoints.subring B G).comap (algebraMap S B)
  have hR' {s : S} : s ∈ R' ↔ ∀ g : G, g • algebraMap S B s = algebraMap S B s :=
    Subring.mem_comap.trans FixedPoints.mem_subring
  have hB (r : R') : algebraMap R' B r = algebraMap S B r := by
    rw [IsScalarTower.algebraMap_apply R' S B, Algebra.algebraMap_ofSubsemiring_apply]
  have : Algebra.IsInvariant R' B G := ⟨fun b hb ↦ by
    obtain ⟨s, rfl⟩ := hS b hb
    exact ⟨⟨s, hR'.mpr hb⟩, hB _⟩⟩
  have : SMulCommClass G R' B := ⟨fun g r b ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', hB, hR'.mp r.property]⟩
  have : SMulCommClass I S B := ⟨fun g s b ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congr($(hI g g.property s) * g • b)⟩
  have : Algebra.IsEtaleAt R' (Q.under S) :=
    Ideal.isEtaleAt_under_of_forall_exists_smul_algebraMap_sub_notMem I Q hQ
  -- Elements outside `Q ∩ S` are nonzero in `L`, so the localization at `Q ∩ S` maps to `Frac L`.
  let : Algebra (Localization.AtPrime (Q.under S)) (FractionRing L) :=
    (IsLocalization.lift (M := (Q.under S).primeCompl) (g := algebraMap S (FractionRing L))
      fun s ↦ IsUnit.mk0 _ fun h ↦ s.property <| Ideal.mem_comap.mpr <| hL s <|
        (IsFractionRing.to_map_eq_zero_iff (K := FractionRing L)).mp <| by
          rwa [← IsScalarTower.algebraMap_apply S L]).toAlgebra
  have : IsScalarTower S (Localization.AtPrime (Q.under S)) (FractionRing L) :=
    .of_algebraMap_eq fun s ↦ (IsLocalization.lift_eq _ s).symm
  -- The extension of `δ` to the localization vanishes on `R'`, so it is zero.
  let D : Derivation ℤ S (FractionRing L) :=
    ((Algebra.linearMap L (FractionRing L)).restrictScalars S).compDer (δ.restrictScalars ℤ)
  have hD (s : S) : D s = algebraMap L (FractionRing L) (δ s) := rfl
  have h0 : D.extendOfFormallyEtale (Localization.AtPrime (Q.under S)) = 0 :=
    eq_of_formallyUnramified (S := R') fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R' S, extendOfFormallyEtale_algebraMap, hD,
        Algebra.algebraMap_ofSubsemiring_apply, hδ _ (hR'.mp r.property), map_zero,
        Derivation.zero_apply]
  ext s
  refine IsFractionRing.injective L (FractionRing L) ?_
  rw [← hD, ← extendOfFormallyEtale_algebraMap (T := Localization.AtPrime (Q.under S)) D, h0,
    Derivation.zero_apply, Derivation.zero_apply, map_zero]

/-- **Derivations over the invariants vanish at an ideal with trivial inertia.** Let a finite group
`G` act on `B`, let `B → L` be a ring map to a domain whose kernel lies in an ideal `Q` with trivial
inertia group, and let `δ : B → L` be a derivation, over any base, vanishing on the invariant
elements of `B`. Then `δ = 0`. No hypothesis on the residue fields is needed. -/
theorem eq_zero_of_inertia_eq_bot [Algebra R B] [Algebra B L] [IsDomain L] [Finite G] (Q : Ideal B)
    (hQ : Q.inertia G = ⊥) (hL : ∀ x, algebraMap B L x = 0 → x ∈ Q) (δ : Derivation R B L)
    (hδ : ∀ b : B, (∀ g : G, g • b = b) → δ b = 0) : δ = 0 := by
  -- The kernel of `B → L` is a prime with trivial inertia.
  have := RingHom.ker_isPrime (algebraMap B L)
  refine eq_zero_of_forall_exists_smul_sub_notMem (fun b _ ↦ ⟨b, rfl⟩) (⊥ : Subgroup G)
    (fun g hg s ↦ by rw [Subgroup.mem_bot.1 hg, one_smul]) (RingHom.ker (algebraMap B L))
    (fun g hg ↦ ?_) (fun _ h ↦ h) δ hδ
  by_contra! h
  exact hg (hQ ▸ Ideal.mem_inertia.2 fun x ↦ hL _ (h x))

end Derivation
