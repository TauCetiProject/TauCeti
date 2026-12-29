/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.InvariantAxis
public import TauCeti.GroupTheory.GroupAction.Orbit.TwoFixedPoints
public import TauCeti.RepresentationTheory.SU2.OddOrder

/-!
# Binary dihedral groups and the exceptional pole orbits

For a finite subgroup of `SU(2)`, an orbit of two poles of its rotation image determines
the binary dihedral parameter exactly. It is the order of the stabilizer of either pole
in the rotation group. This includes the quaternion group, where all three orbits work.

`Subgroup.SU2_pole_orbit_cases` reduces the remaining conjugacy problem to three exceptional
configurations. It retains the actual orbit indexing and stabilizer orders, since the order
of the subgroup alone cannot distinguish an exceptional group from a binary dihedral one.

## References

* T. A. Springer, *Invariant Theory*, Lecture Notes in Mathematics 585, 1977, §4.4.
* M. Artin, *Algebra*, second edition, 2011, §6.12.
-/

public section

open MulAction TauCeti TauCeti.SU2 TauCeti.Matrix.SpecialOrthogonalGroup
open scoped Pointwise

namespace Subgroup

/-- A two-point orbit of poles forces the binary dihedral model, with the stabilizer order
as parameter. In particular the cyclic order-four degeneration cannot occur. -/
theorem exists_conj_smul_eq_SU2_binaryDihedralSubgroup_of_natCard_orbit_eq_two
    (H : Subgroup SU2) [Finite H] {p : poles (H.map toSO3)}
    (hp : Nat.card (orbit (H.map toSO3) p) = 2) :
    ∃ (n : ℕ) (_ : NeZero n), n = Nat.card (stabilizer (H.map toSO3) p) ∧ 2 ≤ n ∧
      Nat.card H = 4 * n ∧ ∃ u : SU2, MulAut.conj u • H = binaryDihedralSubgroup n := by
  let K := H.map toSO3
  have : Finite K := Finite.of_surjective _ (toSO3.subgroupMap_surjective H)
  have hn : 1 < Nat.card (stabilizer K p) := Finite.one_lt_card
  have hK : Nat.card K = 2 * Nat.card (stabilizer K p) := by
    rw [← (stabilizer K p).index_mul_card, index_stabilizer, ← Nat.card_coe_set_eq, hp]
  have heven : Even (Nat.card H) :=
    even_iff_two_dvd.mpr (dvd_trans (dvd_of_mul_right_eq _ hK.symm) (H.card_map_dvd toSO3))
  have hH := H.natCard_eq_two_mul_natCard_map_toSO3 heven
  rw [hK, ← mul_assoc] at hH
  rcases H.exists_conj_smul_eq_SU2_cyclicSubgroup_or_binaryDihedralSubgroup_of_natCard_orbit_le_two
      hp.le with ⟨u, hu⟩ | ⟨m, _, hm, u, hu⟩
  · have : IsCyclic H := (equivSMul (MulAut.conj u) H).isCyclic.mpr (by rw [hu]; infer_instance)
    have : IsCyclic K := isCyclic_of_surjective _ (toSO3.subgroupMap_surjective H)
    have hs : (orbit K p).Subsingleton :=
      subsingleton_orbit_iff_mem_fixedPoints.mpr
        (mem_fixedPoints.mpr fun k ↦ poles.smul_eq_self_of_isCyclic k p)
    have hle := Set.ncard_le_one_iff_subsingleton.mpr hs
    rw [Nat.card_coe_set_eq] at hp
    exact absurd hp (ne_of_lt (lt_of_le_of_lt hle (by decide)))
  · have heq : m = Nat.card (stabilizer K p) := by omega
    exact ⟨m, inferInstance, heq, heq.symm ▸ hn, hm, u, hu⟩

/-- **Reduction to the exceptional pole configurations.** Every finite subgroup of `SU(2)`
is conjugate to the cyclic model of its order, conjugate to a binary dihedral model with
parameter at least two, or has one of the three exceptional triples of pole stabilizer
orders. The latter alternatives specify the order upstairs as well as a labelling of the
actual orbits downstairs. -/
theorem SU2_pole_orbit_cases (H : Subgroup SU2) [Finite H] :
    (∃ u : SU2, MulAut.conj u • H = cyclicSubgroup (Nat.card H)) ∨
    (∃ (n : ℕ) (_ : NeZero n), 2 ≤ n ∧ Nat.card H = 4 * n ∧
      ∃ u : SU2, MulAut.conj u • H = binaryDihedralSubgroup n) ∨
    ∃ e : Fin 3 ≃ orbitRel.Quotient (H.map toSO3) (poles (H.map toSO3)),
      cardStabilizerOnOrbit (e 0) = 2 ∧ cardStabilizerOnOrbit (e 1) = 3 ∧
      ((cardStabilizerOnOrbit (e 2) = 3 ∧ Nat.card H = 24) ∨
       (cardStabilizerOnOrbit (e 2) = 4 ∧ Nat.card H = 48) ∨
       (cardStabilizerOnOrbit (e 2) = 5 ∧ Nat.card H = 120)) := by
  let K := H.map toSO3
  have : Finite K := Finite.of_surjective _ (toSO3.subgroupMap_surjective H)
  rcases subsingleton_or_nontrivial K with hK | hK
  · have hc : H ≤ center SU2 := by
      rw [← ker_toSO3, ← map_eq_bot_iff]
      exact K.eq_bot_of_subsingleton
    have ht : H ≤ torus := hc.trans (centralizer_torus ▸ center_le_centralizer (torus : Set SU2))
    exact Or.inl ⟨1, by simpa using H.eq_SU2_cyclicSubgroup_of_le_torus ht⟩
  have hfix : ∀ g : K, g ≠ 1 → Nat.card (fixedBy (poles K) g) = 2 := fun _ ↦ card_fixedBy_poles
  obtain h | h := natCard_orbitRel_quotient_eq_two_or_three K (poles K) hfix
    poles.exists_ne_one_smul_eq
  · exact Or.inl (H.exists_conj_smul_eq_SU2_cyclicSubgroup_of_card_orbitRel_quotient_poles_eq_two h)
  right
  have heven := even_natCard_of_natCard_orbitRel_quotient_eq_three K (poles K) hfix
    poles.exists_ne_one_smul_eq h
  have hH := H.natCard_eq_two_mul_natCard_map_toSO3
    (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp heven).trans (H.card_map_dvd toSO3)))
  obtain ⟨e, hd | ht | ho | hi⟩ :=
    exists_equiv_cardStabilizerOnOrbit_of_natCard_orbitRel_quotient_eq_three K (poles K)
      hfix poles.exists_ne_one_smul_eq h
  · -- The index of the last stabilizer is two, including when all three orders are two.
    have hlast := hd.2.2
    obtain ⟨p, hp⟩ := Quotient.exists_rep (e 2)
    rw [← hp, ← Quotient.mk''_eq_mk, cardStabilizerOnOrbit_mk] at hlast
    have htwo : Nat.card (orbit K p) = 2 := by
      rw [Nat.card_coe_set_eq, ← index_stabilizer]
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos ((stabilizer K p).index_mul_card.trans hlast)
    obtain ⟨n, hn, -, hn', hcard, hu⟩ :=
      H.exists_conj_smul_eq_SU2_binaryDihedralSubgroup_of_natCard_orbit_eq_two htwo
    exact Or.inl ⟨n, hn, hn', hcard, hu⟩
  · exact Or.inr ⟨e, ht.1, ht.2.1, Or.inl ⟨ht.2.2.1, by rw [hH, ht.2.2.2]⟩⟩
  · exact Or.inr ⟨e, ho.1, ho.2.1, Or.inr (Or.inl ⟨ho.2.2.1, by rw [hH, ho.2.2.2]⟩)⟩
  · exact Or.inr ⟨e, hi.1, hi.2.1, Or.inr (Or.inr ⟨hi.2.2.1, by rw [hH, hi.2.2.2]⟩)⟩

end Subgroup
