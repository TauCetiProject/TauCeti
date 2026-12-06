/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
import TauCeti.RepresentationTheory.HeckeAlgebra.CharacterCovariance

/-!
# Character compression of a double coset

For two finite subgroups of a group, compress a group element between the two character
idempotents. Moving the element within its double coset scales the compression by the two
characters. Consequently the compression vanishes at a double coset whose characters disagree
on its stabilizer. This is the character cancellation used for bi-equivariant Bessel amplitudes.

The Bessel application follows the character agreement condition in `New.Filling.Agrees` and
`New.Filling.amplitudeSum_eq_zero_of_not_agrees` in [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding
-/

public section

namespace TauCeti

open MonoidAlgebra

variable {k G : Type*} [CommRing k] [Group G] {H K : Subgroup G} [Fintype H] [Fintype K]

/-- The two character idempotents act on a translated group element by the left and right
character values. The character values on the right are inverted for right *inverse*
translation. -/
theorem charIdempotent_mul_of_mul_charIdempotent_translate (χ : H →* kˣ) (ψ : K →* kˣ)
    (s : G) (u : H) (v : K) :
    let p := mapDomainAlgHom k k H.subtype (charIdempotent χ)
    let q := mapDomainAlgHom k k K.subtype (charIdempotent ψ)
    p * of k G ((u : G) * s * (v : G)⁻¹) * q =
      ((χ u : k) * ((ψ v)⁻¹ : kˣ)) • (p * of k G s * q) := by
  dsimp only
  have hu := congrArg (mapDomainAlgHom k k H.subtype) (charIdempotent_mul_single χ u)
  have hv := congrArg (mapDomainAlgHom k k K.subtype) (single_mul_charIdempotent ψ v⁻¹)
  simp only [map_mul, map_smul, mapDomainAlgHom_apply, mapDomain_single,
    Subgroup.subtype_apply, map_inv] at hu hv
  simp only [map_mul, of_apply, ← mul_assoc, mapDomainAlgHom_apply, hu, smul_mul_assoc]
  rw [mul_assoc (_ * single s 1), hv, mul_smul_comm, smul_smul]

/-- If the left and right characters disagree on a stabilizing pair, the compressed operator
vanishes. This works over an integral domain, with no restriction on the subgroup orders. -/
theorem charIdempotent_mul_of_mul_charIdempotent_eq_zero_of_ne [IsDomain k]
    (χ : H →* kˣ) (ψ : K →* kˣ) {s : G} {u : H} {v : K}
    (hfix : (u : G) * s = s * (v : G)) (hne : χ u ≠ ψ v) :
    mapDomainAlgHom k k H.subtype (charIdempotent χ) * of k G s *
      mapDomainAlgHom k k K.subtype (charIdempotent ψ) = 0 := by
  exact eq_zero_of_ne_characters_of_mul_eq_mul χ ψ
    (fun t ↦ mapDomainAlgHom k k H.subtype (charIdempotent χ) * of k G t *
      mapDomainAlgHom k k K.subtype (charIdempotent ψ))
    (charIdempotent_mul_of_mul_charIdempotent_translate χ ψ) hfix hne

/-- The representative coefficient of a compatible compression counts the stabilizing pairs,
with the two character-idempotent normalizations. In particular it is nonzero when both
subgroup orders are units and the coefficient ring is nontrivial. -/
theorem coeff_charIdempotent_mul_of_mul_charIdempotent_of_agree
    (χ : H →* kˣ) (ψ : K →* kˣ) (s : G)
    (hagree : ∀ u : H, ∀ v : K, (u : G) * s = s * (v : G) → χ u = ψ v) :
    (mapDomainAlgHom k k H.subtype (charIdempotent χ) * of k G s *
      mapDomainAlgHom k k K.subtype (charIdempotent ψ)).coeff s =
      Ring.inverse (Nat.card H : k) * Ring.inverse (Nat.card K : k) *
        (Nat.card {p : H × K // (p.1 : G) * s = s * (p.2 : G)} : k) := by
  classical
  let P := (Finset.univ : Finset (H × K)).filter fun p ↦ (p.1 : G) * s = s * (p.2 : G)
  have hcard : P.card = Nat.card {p : H × K // (p.1 : G) * s = s * (p.2 : G)} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [charIdempotent_eq_sum, map_smul, map_sum, of_apply, mapDomainAlgHom_apply,
    mapDomain_single, Subgroup.subtype_apply, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [coeff_smul_apply, smul_eq_mul, mul_comm (Ring.inverse (Nat.card K : k))]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum, coeff_sum, smul_mul_assoc, mul_smul_comm,
    single_mul_single, mul_one, coeff_smul_apply, Finsupp.finsetSum_apply, coeff_single,
    Finsupp.single_apply, Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  refine Eq.trans (Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl H) (Equiv.inv K)) _
    (fun p ↦ if p ∈ P then (1 : k) else 0) ?_) ?_
  · intro p
    by_cases hp : (p.1 : G) * s = s * (p.2 : G)⁻¹
    · simp [P, hp, hagree p.1 p.2⁻¹ (by simpa using hp)]
    · have hp' : (p.1 : G) * s * (p.2 : G) ≠ s := fun h ↦ hp (eq_mul_inv_of_mul_eq h)
      simp [P, hp, hp']
  · rw [← Finset.sum_filter, ← hcard]
    simp

/-- When both subgroup orders are invertible, a group element has nonzero character
compression exactly when all its stabilizing pairs have matching character values. -/
theorem charIdempotent_mul_of_mul_charIdempotent_ne_zero_iff [IsDomain k]
    (χ : H →* kˣ) (ψ : K →* kˣ) (s : G)
    (hH : IsUnit (Nat.card H : k)) (hK : IsUnit (Nat.card K : k)) :
    mapDomainAlgHom k k H.subtype (charIdempotent χ) * of k G s *
      mapDomainAlgHom k k K.subtype (charIdempotent ψ) ≠ 0 ↔
      ∀ u : H, ∀ v : K, (u : G) * s = s * (v : G) → χ u = ψ v := by
  constructor
  · intro hn u v hfix
    by_contra hne
    exact hn (charIdempotent_mul_of_mul_charIdempotent_eq_zero_of_ne χ ψ hfix hne)
  · intro hagree hz
    let f := H.subtype.comp (MonoidHom.fst H K)
    let g := (MulAut.conj s).toMonoidHom.comp (K.subtype.comp (MonoidHom.snd H K))
    let J := f.eqLocus g
    have heq : ∀ p : H × K, p ∈ J ↔ (p.1 : G) * s = s * (p.2 : G) := by
      intro p
      -- The equalizer's carrier is the equality of the two homomorphisms.
      change f p = g p ↔ _
      simpa [f, g, MonoidHom.fst, MonoidHom.snd, MulAut.conj_apply] using
        (eq_mul_inv_iff_mul_eq (a := (p.1 : G)) (b := s * (p.2 : G)) (c := s))
    have hdvd : Nat.card {p : H × K // (p.1 : G) * s = s * (p.2 : G)} ∣ Nat.card (H × K) := by
      rw [← Nat.card_congr (Equiv.subtypeEquivRight heq)]
      exact Subgroup.card_subgroup_dvd_card J
    have hunit := isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd :
      (Nat.card {p : H × K // (p.1 : G) * s = s * (p.2 : G)} : k) ∣ (Nat.card (H × K) : k))
      (by simpa only [Nat.card_prod, Nat.cast_mul] using hH.mul hK)
    have hc := coeff_charIdempotent_mul_of_mul_charIdempotent_of_agree χ ψ s hagree
    rw [hz, coeff_zero, Finsupp.zero_apply] at hc
    exact (mul_ne_zero (mul_ne_zero (Ring.isUnit_iff_inverse_ne_zero.mp hH)
      (Ring.isUnit_iff_inverse_ne_zero.mp hK)) hunit.ne_zero) hc.symm

end TauCeti
