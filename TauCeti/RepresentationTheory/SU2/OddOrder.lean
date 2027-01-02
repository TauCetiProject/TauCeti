/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.Cyclic
import TauCeti.GroupTheory.Index.Comap
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.GroupTheory.GroupAction.Orbit.TwoFixedPoints
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Pole
import TauCeti.RepresentationTheory.SU2.InvariantAxis

/-!
# Finite subgroups of `SU(2)` of odd order

The only element of order two in `SU(2)` is `-1` (`TauCeti.SU2.sq_eq_one_iff_mem_center`). By
Cauchy's theorem a finite subgroup `H` of `SU(2)` therefore has even order exactly when it
contains the center `{1, -1}` (`Subgroup.even_natCard_iff_SU2_center_le`). This file shows that
each finite subgroup of odd order, that is, each finite subgroup not containing `-1`, is conjugate
in `SU(2)` to the concrete cyclic model `TauCeti.SU2.cyclicSubgroup n` of its order `n`.

The argument passes through the rotation group. The image `p(H)` of `H` under the double cover
`p : SU(2) → SO(3)` is a finite group of rotations of odd order, and such a group fixes each
of its poles (`TauCeti.stabilizer_eq_top_of_odd_natCard`), so all of
`p(H)` fixes one axis. A finite subgroup of `SU(2)` whose rotations fix an axis is conjugate to
the cyclic model of its order
(`Subgroup.exists_conj_smul_eq_SU2_cyclicSubgroup_of_forall_toSO3_mulVec_eq_self`).

The rotation image of `H` must not be replaced by its full preimage here: for the cyclic model of
order three, `p⁻¹(p(H))` is cyclic of order six.

## Main results

* `Subgroup.even_natCard_iff_SU2_center_le`: a finite subgroup of `SU(2)` has even order exactly
  when it contains `-1`.
* `Subgroup.comap_map_toSO3_of_even_natCard`, `Subgroup.natCard_eq_two_mul_natCard_map_toSO3`:
  an even-order subgroup is the full preimage of its rotation group and has twice its order.
* `Subgroup.exists_conj_smul_eq_SU2_cyclicSubgroup_of_odd_natCard`: a subgroup of `SU(2)` of odd
  order is conjugate in `SU(2)` to the cyclic model of its order.
* `Subgroup.isCyclic_of_SU2_of_odd_natCard`: in particular it is cyclic.

## References

* T. A. Springer, *Invariant Theory*, Lecture Notes in Mathematics 585, Springer, 1977, §4.4.
* M. Artin, *Algebra*, second edition, Pearson, 2011, Section 6.12.
-/

public section

open Matrix MulAction TauCeti.Matrix.SpecialOrthogonalGroup
open scoped Pointwise

namespace Subgroup

open TauCeti TauCeti.SU2

/-- A subgroup of `SU(2)` containing `-1` contains the whole center `{1, -1}`. -/
private theorem SU2_center_le_of_coe_eq_neg_one {H : Subgroup SU2} {g : SU2} (hgH : g ∈ H)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = -1) : center SU2 ≤ H := fun z hz ↦ by
  rcases SU2.mem_center_iff.mp hz with hz | hz
  · rw [show z = 1 from Subtype.ext hz]
    exact H.one_mem
  · rwa [show z = g from Subtype.ext (hz.trans hg.symm)]

/-- **Parity of a finite subgroup of `SU(2)`.** A finite subgroup of `SU(2)` has even order exactly
when it contains the center `{1, -1}`. -/
theorem even_natCard_iff_SU2_center_le (H : Subgroup SU2) [Finite H] :
    Even (Nat.card H) ↔ center SU2 ≤ H := by
  rw [even_iff_two_dvd]
  constructor
  · intro h
    -- By Cauchy's theorem `H` has an element of order two, which can only be `-1`.
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h
    have hx1 : (x : SU2) ≠ 1 := fun h1 ↦ by
      rw [show x = 1 from Subtype.ext h1, orderOf_one] at hx
      omega
    have hxc : (x : SU2) ∈ center SU2 := by
      have hx2 := congrArg Subtype.val (pow_orderOf_eq_one x)
      rwa [hx, coe_pow, coe_one, sq_eq_one_iff_mem_center] at hx2
    exact SU2_center_le_of_coe_eq_neg_one x.property
      ((SU2.mem_center_iff.mp hxc).resolve_left fun h ↦ hx1 (Subtype.ext h))
  · intro h
    -- The center contains `-1 = diag (-1, -1)`, an element of order two.
    have hneg : torusHom (-1) ∈ center SU2 :=
      SU2.mem_center_iff.mpr (Or.inr coe_torusHom_neg_one)
    have hdvd := H.orderOf_dvd_natCard (h hneg)
    rwa [orderOf_torusHom_neg_one] at hdvd

/-- An even-order subgroup of `SU(2)` is the full inverse image of its rotation group. -/
theorem comap_map_toSO3_of_even_natCard (H : Subgroup SU2) [Finite H] (h : Even (Nat.card H)) :
    (H.map toSO3).comap toSO3 = H :=
  comap_map_eq_self (by rw [ker_toSO3]; exact (H.even_natCard_iff_SU2_center_le).mp h)

/-- The double cover halves the order of an even-order subgroup of `SU(2)`. -/
theorem natCard_eq_two_mul_natCard_map_toSO3 (H : Subgroup SU2) (h : Even (Nat.card H)) :
    Nat.card H = 2 * Nat.card (H.map toSO3) := by
  have hc := (H.map toSO3).natCard_comap_of_le_range toSO3 (H.map_le_range toSO3)
  rw [ker_toSO3, SU2.natCard_center] at hc
  refine Eq.trans ?_ hc
  rcases finite_or_infinite H with hH | hH
  · rw [H.comap_map_toSO3_of_even_natCard h]
  · have : Infinite ((H.map toSO3).comap toSO3) :=
      Infinite.of_injective (inclusion (le_comap_map toSO3 H)) (inclusion_injective _)
    simp only [Nat.card_eq_zero_of_infinite]

/-- **Finite subgroups of `SU(2)` of odd order.** A finite subgroup `H` of `SU(2)` of odd order,
equivalently one not containing `-1` (`Subgroup.even_natCard_iff_SU2_center_le`), is conjugate in
`SU(2)` to the concrete cyclic model of its order: `u H u⁻¹ = cyclicSubgroup (Nat.card H)` for some
`u ∈ SU(2)`. -/
theorem exists_conj_smul_eq_SU2_cyclicSubgroup_of_odd_natCard (H : Subgroup SU2) [Finite H]
    (hH : Odd (Nat.card H)) : ∃ u : SU2, MulAut.conj u • H = cyclicSubgroup (Nat.card H) := by
  set K := H.map toSO3
  -- The rotations of `H` all fix one nonzero vector.
  obtain ⟨v, hv, hfix⟩ : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
      ∀ h ∈ H, (toSO3 h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v = v := by
    rcases subsingleton_or_nontrivial K with hK | hK
    · -- `H` lies in the kernel `{1, -1}` of the double cover, so every vector is fixed.
      refine ⟨Pi.single 2 1, by simp, fun h hh ↦ ?_⟩
      have h1 : toSO3 h = 1 :=
        congrArg Subtype.val (Subsingleton.elim (⟨toSO3 h, H.mem_map_of_mem _ hh⟩ : K) 1)
      rw [h1, OneMemClass.coe_one, one_mulVec]
    -- The rotation group `K` has odd order, so it fixes each of its poles `p`.
    have hKodd : Odd (Nat.card K) := Odd.of_dvd_nat hH (H.card_map_dvd toSO3)
    obtain ⟨p⟩ := nonempty_poles_iff.mpr hK
    refine ⟨p, poles.coe_ne_zero p, fun h hh ↦ ?_⟩
    have hk : (⟨toSO3 h, H.mem_map_of_mem _ hh⟩ : K) ∈ stabilizer K p := by
      rw [TauCeti.stabilizer_eq_top_of_odd_natCard (fun _ ↦ card_fixedBy_poles)
        poles.exists_ne_one_smul_eq hKodd p]
      exact mem_top _
    exact (poles.coe_smul_eq_mulVec _ p).symm.trans
      (congrArg Subtype.val (mem_stabilizer_iff.mp hk))
  exact exists_conj_smul_eq_SU2_cyclicSubgroup_of_forall_toSO3_mulVec_eq_self H hv hfix

/-- **Subgroups of `SU(2)` of odd order are cyclic.** -/
theorem isCyclic_of_SU2_of_odd_natCard (H : Subgroup SU2) (hH : Odd (Nat.card H)) :
    IsCyclic H := by
  have : Finite H := Nat.finite_of_card_ne_zero hH.pos.ne'
  obtain ⟨u, hu⟩ := exists_conj_smul_eq_SU2_cyclicSubgroup_of_odd_natCard H hH
  refine (equivSMul (MulAut.conj u) H).isCyclic.mpr ?_
  rw [hu]
  infer_instance

end Subgroup
