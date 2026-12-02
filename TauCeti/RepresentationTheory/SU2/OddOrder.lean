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
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Reflection

/-!
# Finite subgroups of `SU(2)` of odd order

The only element of order two in `SU(2)` is `-1` (`TauCeti.SU2.sq_eq_one_iff_mem_center`). By
Cauchy's theorem a finite subgroup `H` of `SU(2)` therefore has even order exactly when it
contains the center `{1, -1}` (`TauCeti.SU2.even_natCard_iff_center_le`). This file shows that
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

* `TauCeti.SU2.even_natCard_iff_center_le`: a finite subgroup of `SU(2)` has even order exactly
  when it contains `-1`.
* `TauCeti.SU2.exists_conj_smul_eq_cyclicSubgroup_of_odd_natCard`: a finite subgroup of `SU(2)` of
  odd order is conjugate in `SU(2)` to the cyclic model of its order.
* `TauCeti.SU2.isCyclic_of_odd_natCard`: in particular it is cyclic.

## References

* T. A. Springer, *Invariant Theory*, Lecture Notes in Mathematics 585, Springer, 1977, §4.4.
* M. Artin, *Algebra*, second edition, Pearson, 2011, Section 6.12.
-/

public section

open Matrix MulAction TauCeti.Matrix.SpecialOrthogonalGroup
open scoped Pointwise

namespace TauCeti.SU2

/-- A subgroup of `SU(2)` containing `-1` contains the whole center `{1, -1}`. -/
private theorem center_le_of_coe_eq_neg_one {H : Subgroup SU2} {g : SU2} (hgH : g ∈ H)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = -1) : Subgroup.center SU2 ≤ H := fun z hz ↦ by
  rcases mem_center_iff.mp hz with hz | hz
  · rw [show z = 1 from Subtype.ext hz]
    exact H.one_mem
  · rwa [show z = g from Subtype.ext (hz.trans hg.symm)]

/-- **Parity of a finite subgroup of `SU(2)`.** A finite subgroup of `SU(2)` has even order exactly
when it contains the center `{1, -1}`: by Cauchy's theorem it then has an element of order two,
and the only such element of `SU(2)` is `-1`. -/
theorem even_natCard_iff_center_le (H : Subgroup SU2) [Finite H] :
    Even (Nat.card H) ↔ Subgroup.center SU2 ≤ H := by
  rw [even_iff_two_dvd]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h
    have hx1 : (x : SU2) ≠ 1 := fun h1 ↦ by
      rw [show x = 1 from Subtype.ext h1, orderOf_one] at hx
      omega
    have hxc : (x : SU2) ∈ Subgroup.center SU2 := by
      have hx2 := congrArg Subtype.val (pow_orderOf_eq_one x)
      rwa [hx, Subgroup.coe_pow, Subgroup.coe_one, sq_eq_one_iff_mem_center] at hx2
    exact center_le_of_coe_eq_neg_one x.property
      ((mem_center_iff.mp hxc).resolve_left fun h ↦ hx1 (Subtype.ext h))
  · intro h
    -- The center contains `-1 = diag (-1, -1)`, an element of order two.
    have hcoe : (torusHom (-1) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
      rw [coe_torusHom, torusMatrix_neg, torusMatrix_one]
    have hneg : torusHom (-1) ∈ Subgroup.center SU2 := mem_center_iff.mpr (Or.inr hcoe)
    have hne : torusHom (-1) ≠ 1 := fun h1 ↦ by
      have h00 := congrFun (congrFun hcoe 0) 0
      rw [h1] at h00
      norm_num at h00
    have hord : orderOf (⟨torusHom (-1), h hneg⟩ : H) = 2 := by
      refine orderOf_eq_prime (Subtype.ext ?_) fun h1 ↦ hne (congrArg Subtype.val h1)
      rw [Subgroup.coe_pow, Subgroup.coe_one, sq_eq_one_iff_mem_center]
      exact hneg
    have hdvd := orderOf_dvd_natCard (⟨torusHom (-1), h hneg⟩ : H)
    rwa [hord] at hdvd

/-- A finite subgroup of `SU(2)` of odd order is conjugate into the diagonal torus. -/
private theorem exists_conj_smul_le_torus_of_odd_natCard {H : Subgroup SU2}
    (hH : Odd (Nat.card H)) : ∃ u : SU2, MulAut.conj u • H ≤ torus := by
  have : Finite H := Nat.finite_of_card_ne_zero hH.pos.ne'
  set K := H.map toSO3
  rcases subsingleton_or_nontrivial K with hK | hK
  · -- `H` lies in the kernel `{1, -1}` of the double cover, which lies in the torus.
    refine ⟨1, fun g hg ↦ ?_⟩
    rw [map_one, one_smul] at hg
    have hgc : g ∈ Subgroup.center SU2 := by
      rw [← ker_toSO3, MonoidHom.mem_ker]
      exact congrArg Subtype.val (Subsingleton.elim (⟨toSO3 g, H.mem_map_of_mem _ hg⟩ : K) 1)
    rcases mem_center_iff.mp hgc with h | h <;> exact mem_torus_iff.mpr (by simp [h])
  -- The rotation group `K` has odd order, so it fixes each of its poles `p`.
  have hKodd : Odd (Nat.card K) := Odd.of_dvd_nat hH (H.card_map_dvd toSO3)
  obtain ⟨p⟩ := nonempty_poles_iff.mpr hK
  have hfix (k : K) : ((k : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      (p : Fin 3 → ℝ) = p := by
    have hk : k ∈ stabilizer K p := by
      rw [stabilizer_eq_top_of_odd_card hKodd p]
      exact Subgroup.mem_top k
    simpa [Subgroup.smul_def, Submonoid.smul_def] using
      congrArg Subtype.val (mem_stabilizer_iff.mp hk)
  -- Rotate the axis through `p` to the axis `e₃`, and lift the rotation to `u ∈ SU(2)`.
  obtain ⟨B, hB, hBp⟩ := exists_mem_specialOrthogonalGroup_mulVec_eq_smul_single
    (c := (p : Fin 3 → ℝ)) (s := 1) (by simp) 2
  set b : specialOrthogonalGroup (Fin 3) ℝ := ⟨B, hB⟩
  have hbp : (b : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (p : Fin 3 → ℝ) = Pi.single 2 1 := by
    rw [hBp, one_smul]
  obtain ⟨u, hu⟩ := toSO3_surjective b
  refine ⟨u, fun g hg ↦ ?_⟩
  obtain ⟨h, hh, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp hg
  have hhp := hfix ⟨toSO3 h, H.mem_map_of_mem _ hh⟩
  -- The rotation of `u h u⁻¹` is `b r b⁻¹`, where `r` fixes `p`, so it fixes `e₃ = b p`.
  have hinv : ((b⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * b = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
  rw [MulAut.smul_def, MulAut.conj_apply, ← toSO3_mulVec_single_two_eq_self_iff, map_mul,
    map_mul, map_inv, hu, ← hbp, Submonoid.coe_mul, Submonoid.coe_mul, mulVec_mulVec, mul_assoc,
    hinv, mul_one, ← mulVec_mulVec]
  exact congrArg _ hhp

/-- **Finite subgroups of `SU(2)` of odd order.** A finite subgroup `H` of `SU(2)` of odd order,
equivalently one not containing `-1` (`TauCeti.SU2.even_natCard_iff_center_le`), is conjugate in
`SU(2)` to the concrete cyclic model of its order: `u H u⁻¹ = cyclicSubgroup (Nat.card H)` for some
`u ∈ SU(2)`. -/
theorem exists_conj_smul_eq_cyclicSubgroup_of_odd_natCard (H : Subgroup SU2) [Finite H]
    (hH : Odd (Nat.card H)) : ∃ u : SU2, MulAut.conj u • H = cyclicSubgroup (Nat.card H) := by
  obtain ⟨u, hu⟩ := exists_conj_smul_le_torus_of_odd_natCard hH
  refine ⟨u, ?_⟩
  have e := Subgroup.equivSMul (MulAut.conj u) H
  have : Finite (MulAut.conj u • H : Subgroup SU2) := Finite.of_equiv _ e.toEquiv
  have hcard : Nat.card (MulAut.conj u • H : Subgroup SU2) = Nat.card H :=
    (Nat.card_congr e.toEquiv).symm
  have h := Subgroup.eq_SU2_cyclicSubgroup_of_le_torus _ hu
  simpa only [hcard] using h

/-- **Finite subgroups of `SU(2)` of odd order are cyclic.** -/
theorem isCyclic_of_odd_natCard (H : Subgroup SU2) (hH : Odd (Nat.card H)) : IsCyclic H := by
  have : Finite H := Nat.finite_of_card_ne_zero hH.pos.ne'
  obtain ⟨u, hu⟩ := exists_conj_smul_eq_cyclicSubgroup_of_odd_natCard H hH
  refine (Subgroup.equivSMul (MulAut.conj u) H).isCyclic.mpr ?_
  rw [hu, cyclicSubgroup_eq_zpowers]
  infer_instance

end TauCeti.SU2
