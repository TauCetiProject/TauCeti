/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.WeilDeligne.Basic
import Mathlib.Data.Int.Interval
import TauCeti.LinearAlgebra.GeneralLinearGroup.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.RelativeMaschke
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import TauCeti.RepresentationTheory.WeilDeligne.FiniteInertia

/-!
# Frobenius semisimple parameters are semisimple representations

Let `(r, N)` be a finite-dimensional Weil–Deligne parameter over a field of characteristic zero
whose inertia image is finite. If `r(Φ)` is semisimple for the elements `Φ` of nonzero degree, then
`r` is a semisimple representation of the Weil group.

Indeed a nonzero power of `r(Φ)`, for `Φ` whose degree generates the degree image, commutes with
the action. The elements that act through the powers of this semisimple operator form a subgroup of
finite index, and the relative Maschke theorem applies.

## Main results

* `TauCeti.WeilDeligneParameter.IsFrobeniusSemisimple.isSemisimpleRepresentation_r`: in
  characteristic zero, the representation of a Frobenius semisimple parameter with finite inertia
  image is semisimple.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.
-/

public section

namespace TauCeti.WeilDeligneParameter

variable {E W V : Type*} [Field E] [Group W] [TopologicalSpace W] [AddCommGroup V] [Module E V]
  {deg : W →* Multiplicative ℤ} {q : ℕ}

/-- The elements that act through the powers of `r(Φ ^ d)`. -/
private theorem mem_comap_zpowers_iff (D : WeilDeligneParameter E W V deg q) (Φ : W) (d : ℤ)
    {w : W} : w ∈ (Subgroup.zpowers (D.r.toHomUnits (Φ ^ d))).comap D.r.toHomUnits ↔
      ∃ n : ℤ, D.r w = D.r ((Φ ^ d) ^ n) := by
  simp only [Subgroup.mem_comap, Subgroup.mem_zpowers_iff, ← map_zpow, Units.ext_iff,
    MonoidHom.coe_toHomUnits, eq_comm]

/-- Let `deg Φ` generate the degree image, and let `d ≠ 0` be such that `r(Φ ^ d)` is central. If
the inertia image is finite, then the elements that act through the powers of `r(Φ ^ d)` form a
subgroup of finite index. -/
private theorem finite_quotient_comap_zpowers (D : WeilDeligneParameter E W V deg q)
    (hI : (D.r '' (deg.ker : Set W)).Finite) {Φ : W}
    (hx : Subgroup.zpowers (deg Φ) = deg.range) {d : ℤ} (hd : d ≠ 0)
    (hcomm : ∀ w, Commute (D.r (Φ ^ d)) (D.r w)) :
    Finite (W ⧸ (Subgroup.zpowers (D.r.toHomUnits (Φ ^ d))).comap D.r.toHomUnits) := by
  have := hI.to_subtype
  have := (Set.finite_Ico 0 |d|).to_subtype
  refine Finite.of_surjective (fun x : Set.Ico 0 |d| × (D.r '' (deg.ker : Set W)) ↦
    ((Φ ^ x.1.val * x.2.property.choose : W) : W ⧸ _)) fun y ↦ ?_
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨k, hk⟩ : deg w ∈ Subgroup.zpowers (deg Φ) := hx ▸ ⟨w, rfl⟩
  have hi : (Φ ^ k)⁻¹ * w ∈ (deg.ker : Set W) := by
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, map_zpow]
    rw [← hk, inv_mul_cancel]
  have hri : D.r ((Φ ^ k)⁻¹ * w) ∈ D.r '' (deg.ker : Set W) := ⟨_, hi, rfl⟩
  refine ⟨(⟨k % d, Int.emod_nonneg k hd, Int.emod_lt_abs k hd⟩, ⟨_, hri⟩), ?_⟩
  have hj := hri.choose_spec.2
  set j := hri.choose
  refine QuotientGroup.eq.2 ((mem_comap_zpowers_iff D Φ d).2 ⟨k / d, ?_⟩)
  have hw : (Φ ^ (k % d) * j)⁻¹ * w = j⁻¹ * (Φ ^ d) ^ (k / d) * ((Φ ^ k)⁻¹ * w) := by
    have hk' : Φ ^ k = Φ ^ (k % d) * (Φ ^ d) ^ (k / d) := by
      rw [← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]
    rw [hk']
    group
  have hc : Commute (D.r ((Φ ^ d) ^ (k / d))) (D.r j) := by
    have h := (hcomm j).units_zpow_left (u := D.r.toHomUnits (Φ ^ d)) (k / d)
    rwa [← map_zpow, MonoidHom.coe_toHomUnits] at h
  rw [hw]
  calc D.r (j⁻¹ * (Φ ^ d) ^ (k / d) * ((Φ ^ k)⁻¹ * w))
      = D.r j⁻¹ * (D.r ((Φ ^ d) ^ (k / d)) * D.r j) := by rw [map_mul, map_mul, ← hj, mul_assoc]
    _ = D.r j⁻¹ * D.r j * D.r ((Φ ^ d) ^ (k / d)) := by rw [hc.eq, mul_assoc]
    _ = D.r ((Φ ^ d) ^ (k / d)) := by rw [← map_mul, inv_mul_cancel, map_one, one_mul]

/-- **Frobenius semisimplicity implies semisimplicity.** In characteristic zero, the representation
of the Weil group underlying a finite-dimensional Frobenius semisimple parameter with finite inertia
image is semisimple. -/
theorem IsFrobeniusSemisimple.isSemisimpleRepresentation_r [CharZero E]
    [FiniteDimensional E V] {D : WeilDeligneParameter E W V deg q}
    (hD : D.IsFrobeniusSemisimple) (hI : (D.r '' (deg.ker : Set W)).Finite) :
    D.r.IsSemisimpleRepresentation := by
  obtain ⟨_, hx⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq deg.range).1 inferInstance
  obtain ⟨Φ, rfl⟩ : _ ∈ deg.range := hx ▸ Subgroup.mem_zpowers _
  obtain ⟨d, hd, hcomm⟩ := D.exists_zpow_commute_r_of_range_eq_zpowers hI hx.symm
  -- The elements that act through the powers of the central operator `r(Φ ^ d)`.
  let C : Subgroup W := (Subgroup.zpowers (D.r.toHomUnits (Φ ^ d))).comap D.r.toHomUnits
  have hC {w : W} : w ∈ C ↔ _ := mem_comap_zpowers_iff D Φ d
  have hfin : Finite (W ⧸ C) := D.finite_quotient_comap_zpowers hI hx hd hcomm
  have : NeZero (C.index : E) := by
    have := Subgroup.finiteIndex_of_finite_quotient (H := C)
    exact ⟨Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero⟩
  have : Representation.IsSemisimpleRepresentation (D.r.comp C.subtype) := by
    have hz : Φ ^ d ∈ C := hC.2 ⟨1, by rw [zpow_one]⟩
    refine Representation.isSemisimpleRepresentation_of_forall_exists_eq_zpow (g₀ := ⟨_, hz⟩) ?_
      fun w ↦ hC.1 w.property
    have hs : LinearMap.GeneralLinearGroup.IsSemisimple (D.r.toHomUnits Φ) := by
      rw [LinearMap.GeneralLinearGroup.isSemisimple_def, MonoidHom.coe_toHomUnits]
      refine (D.isFrobeniusSemisimple_iff_isSemisimple_r hI fun h ↦ ?_).1 hD
      rwa [h, Subgroup.zpowers_one_eq_bot, eq_comm, MonoidHom.range_eq_bot_iff] at hx
    have hs' := hs.zpow d
    rwa [← map_zpow, LinearMap.GeneralLinearGroup.isSemisimple_def, MonoidHom.coe_toHomUnits]
      at hs'
  exact D.r.isSemisimpleRepresentation_of_comp_subtype C

end TauCeti.WeilDeligneParameter
