/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Pole
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.WeightedSumSquares

/-!
# Finite subgroups of `SU(2)` of odd order

The only element of order two in `SU(2)` is `-1` (`TauCeti.SU2.sq_eq_one_iff_mem_center`). By
Cauchy's theorem a finite subgroup `H` of `SU(2)` therefore has even order exactly when it
contains the center `{1, -1}` (`Subgroup.even_natCard_iff_SU2_center_le`). This file shows that
each finite subgroup of odd order, that is, each finite subgroup not containing `-1`, is conjugate
in `SU(2)` to the concrete cyclic model `TauCeti.SU2.cyclicSubgroup n` of its order `n`.

The argument passes through the rotation group. The image `p(H)` of `H` under the double cover
`p : SU(2) → SO(3)` is a finite group of rotations of odd order, and such a group fixes each
of its poles (`TauCeti.Matrix.SpecialOrthogonalGroup.stabilizer_eq_top_of_odd_card`), so all of
`p(H)` fixes one axis. Choosing `u ∈ SU(2)` whose rotation carries that axis to the axis `e₃`, the
conjugate `u H u⁻¹` consists of elements whose rotations fix `e₃`; these are the elements of the
diagonal torus (`TauCeti.SU2.toSO3_mulVec_single_two_eq_self_iff`). A finite subgroup of the
diagonal torus is the cyclic model of its order (`Subgroup.eq_SU2_cyclicSubgroup_of_le_torus`).

The rotation image of `H` must not be replaced by its full preimage here: for the cyclic model of
order three, `p⁻¹(p(H))` is cyclic of order six.

## Main results

* `Subgroup.even_natCard_iff_SU2_center_le`: a finite subgroup of `SU(2)` has even order exactly
  when it contains `-1`.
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
    have hcoe : (torusHom (-1) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
      rw [coe_torusHom, torusMatrix_neg, torusMatrix_one]
    have hneg : torusHom (-1) ∈ center SU2 := SU2.mem_center_iff.mpr (Or.inr hcoe)
    have hne : torusHom (-1) ≠ 1 := fun h1 ↦ by
      have h00 := congrFun (congrFun hcoe 0) 0
      rw [h1] at h00
      norm_num at h00
    have hord : orderOf (⟨torusHom (-1), h hneg⟩ : H) = 2 := by
      refine orderOf_eq_prime (Subtype.ext ?_) fun h1 ↦ hne (congrArg Subtype.val h1)
      rw [coe_pow, coe_one, sq_eq_one_iff_mem_center]
      exact hneg
    have hdvd := _root_.orderOf_dvd_natCard (⟨torusHom (-1), h hneg⟩ : H)
    rwa [hord] at hdvd

/-- A finite subgroup of `SU(2)` of odd order is conjugate into the diagonal torus. -/
private theorem exists_conj_smul_le_SU2_torus_of_odd_natCard {H : Subgroup SU2}
    (hH : Odd (Nat.card H)) : ∃ u : SU2, MulAut.conj u • H ≤ torus := by
  have : Finite H := Nat.finite_of_card_ne_zero hH.pos.ne'
  set K := H.map toSO3
  rcases subsingleton_or_nontrivial K with hK | hK
  · -- `H` lies in the kernel `{1, -1}` of the double cover, which lies in the torus.
    refine ⟨1, fun g hg ↦ ?_⟩
    rw [map_one, one_smul] at hg
    have hgc : g ∈ center SU2 := by
      rw [← ker_toSO3, MonoidHom.mem_ker]
      simpa using
        congrArg Subtype.val (Subsingleton.elim (⟨toSO3 g, H.mem_map_of_mem _ hg⟩ : K) 1)
    rcases SU2.mem_center_iff.mp hgc with h | h <;> exact mem_torus_iff.mpr (by simp [h])
  -- The rotation group `K` has odd order, so it fixes each of its poles `p`.
  have hKodd : Odd (Nat.card K) := Odd.of_dvd_nat hH (H.card_map_dvd toSO3)
  obtain ⟨p⟩ := nonempty_poles_iff.mpr hK
  have hfix (k : K) : (k : specialOrthogonalGroup (Fin 3) ℝ) • (p : Fin 3 → ℝ) = p := by
    have hk : k ∈ stabilizer K p := by
      rw [stabilizer_eq_top_of_odd_card hKodd p]
      exact mem_top k
    simpa [SubMulAction.val_smul, Subgroup.smul_def] using
      congrArg Subtype.val (mem_stabilizer_iff.mp hk)
  -- Rotate the axis through `p` to the axis `e₃`, and lift the rotation to `u ∈ SU(2)`.
  obtain ⟨B, hB, hbp⟩ := Matrix.exists_mem_specialOrthogonalGroup_mulVec_eq
    (by simp : 2 ≤ Fintype.card (Fin 3)) (x := (p : Fin 3 → ℝ)) (y := Pi.single 2 1) (by simp)
  set b : specialOrthogonalGroup (Fin 3) ℝ := ⟨B, hB⟩
  have hbp' : b • (p : Fin 3 → ℝ) = Pi.single 2 1 := by
    simpa [b, Submonoid.smul_def, smul_eq_mulVec] using hbp
  obtain ⟨u, hu⟩ := toSO3_surjective b
  refine ⟨u, fun g hg ↦ ?_⟩
  obtain ⟨h, hh, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hg
  -- The rotation of `u h u⁻¹` is `b r b⁻¹`, where `r` fixes `p`, so it fixes `e₃ = b p`.
  have he₃ : toSO3 (u * h * u⁻¹) • (Pi.single 2 1 : Fin 3 → ℝ) = Pi.single 2 1 := by
    simp only [map_mul, map_inv, hu]
    rw [← hbp', mul_smul, mul_smul, inv_smul_smul, hfix ⟨toSO3 h, H.mem_map_of_mem _ hh⟩]
  rw [MulAut.smul_def, MulAut.conj_apply, ← toSO3_mulVec_single_two_eq_self_iff]
  simpa only [Submonoid.smul_def, smul_eq_mulVec] using he₃

/-- **Finite subgroups of `SU(2)` of odd order.** A finite subgroup `H` of `SU(2)` of odd order,
equivalently one not containing `-1` (`Subgroup.even_natCard_iff_SU2_center_le`), is conjugate in
`SU(2)` to the concrete cyclic model of its order: `u H u⁻¹ = cyclicSubgroup (Nat.card H)` for some
`u ∈ SU(2)`. -/
theorem exists_conj_smul_eq_SU2_cyclicSubgroup_of_odd_natCard (H : Subgroup SU2) [Finite H]
    (hH : Odd (Nat.card H)) : ∃ u : SU2, MulAut.conj u • H = cyclicSubgroup (Nat.card H) := by
  obtain ⟨u, hu⟩ := exists_conj_smul_le_SU2_torus_of_odd_natCard hH
  refine ⟨u, ?_⟩
  have e := equivSMul (MulAut.conj u) H
  have : Finite (MulAut.conj u • H : Subgroup SU2) := Finite.of_equiv _ e.toEquiv
  have hcard : Nat.card (MulAut.conj u • H : Subgroup SU2) = Nat.card H :=
    (Nat.card_congr e.toEquiv).symm
  have h := eq_SU2_cyclicSubgroup_of_le_torus _ hu
  simpa only [hcard] using h

/-- **Subgroups of `SU(2)` of odd order are cyclic.** -/
theorem isCyclic_of_SU2_of_odd_natCard (H : Subgroup SU2) (hH : Odd (Nat.card H)) :
    IsCyclic H := by
  have : Finite H := Nat.finite_of_card_ne_zero hH.pos.ne'
  obtain ⟨u, hu⟩ := exists_conj_smul_eq_SU2_cyclicSubgroup_of_odd_natCard H hH
  refine (equivSMul (MulAut.conj u) H).isCyclic.mpr ?_
  rw [hu, cyclicSubgroup_eq_zpowers]
  infer_instance

end Subgroup
