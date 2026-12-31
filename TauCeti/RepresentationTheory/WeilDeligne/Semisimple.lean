/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.WeilDeligne.Basic
import TauCeti.GroupTheory.Index.Map
import TauCeti.RepresentationTheory.Subrepresentation.RelativeMaschke
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Frobenius semisimple parameters are semisimple representations

Let `(r, N)` be a Weil–Deligne parameter over a field of characteristic zero whose inertia image is
finite. The representation space may have infinite dimension. If `r(Φ)` is semisimple for the
elements `Φ` of nonzero degree, then `r` is a semisimple representation of the Weil group.

Indeed let `Φ` be an element whose degree generates the degree image. The elements that act through
the powers of the semisimple operator `r(Φ)` form a subgroup of finite index, because the inertia
image is finite, and the relative Maschke theorem applies.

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

/-- Let `deg Φ` generate the degree image. If the inertia image is finite, then the elements that
act through the powers of `r(Φ)` form a subgroup of finite index. -/
private theorem index_comap_zpowers_ne_zero (D : WeilDeligneParameter E W V deg q)
    (hI : (D.r '' (deg.ker : Set W)).Finite) {Φ : W}
    (hΦ : Subgroup.zpowers (deg Φ) = deg.range) :
    ((Subgroup.zpowers (D.r.toHomUnits Φ)).comap D.r.toHomUnits).index ≠ 0 := by
  set C := (Subgroup.zpowers (D.r.toHomUnits Φ)).comap D.r.toHomUnits
  rw [← C.index_map_mul_relIndex_ker deg.rangeRestrict deg.rangeRestrict_surjective,
    MonoidHom.ker_rangeRestrict]
  refine mul_ne_zero ?_ ?_
  · -- The powers of `Φ` lie in `C` and have all degrees.
    have hΦC : Φ ∈ C := Subgroup.mem_comap.2 (Subgroup.mem_zpowers _)
    have hC : C.map deg.rangeRestrict = ⊤ := by
      refine eq_top_iff.2 ?_
      rintro ⟨_, hy⟩ -
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hΦ ▸ hy)
      exact ⟨Φ ^ n, C.zpow_mem hΦC n, Subtype.ext (map_zpow _ _ _)⟩
    rw [hC, Subgroup.index_top]
    exact one_ne_zero
  · -- `C` contains the kernel of `r`, whose index in the inertia group is the order of its image.
    have hfin : Finite (deg.ker.map D.r.toHomUnits) :=
      Set.Finite.to_subtype <| Set.Finite.of_finite_image
        (by simpa only [Subgroup.coe_map, Set.image_image, MonoidHom.coe_toHomUnits] using hI)
        Units.val_injective.injOn
    refine ne_zero_of_dvd_ne_zero ?_
      (Subgroup.relIndex_dvd_of_le_left _ (Subgroup.ker_le_comap D.r.toHomUnits _))
    rw [Subgroup.relIndex_ker]
    exact Nat.card_pos.ne'

/-- **Frobenius semisimplicity implies semisimplicity.** In characteristic zero, the representation
of the Weil group underlying a Frobenius semisimple parameter with finite inertia image is
semisimple. -/
theorem IsFrobeniusSemisimple.isSemisimpleRepresentation_r [CharZero E]
    {D : WeilDeligneParameter E W V deg q} (hD : D.IsFrobeniusSemisimple)
    (hI : (D.r '' (deg.ker : Set W)).Finite) :
    D.r.IsSemisimpleRepresentation := by
  -- If all degrees are zero, then `Φ = 1` generates the degree image and acts semisimply.
  obtain ⟨Φ, hΦ, hs⟩ : ∃ Φ, Subgroup.zpowers (deg Φ) = deg.range ∧
      Module.End.IsSemisimple (D.r Φ) := by
    obtain ⟨_, hx⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq deg.range).1 inferInstance
    obtain ⟨Φ, rfl⟩ : _ ∈ deg.range := hx ▸ Subgroup.mem_zpowers _
    by_cases h : deg Φ = 1
    · exact ⟨1, by rwa [map_one, ← h], by rw [map_one]; exact Module.End.isSemisimple_id⟩
    · exact ⟨Φ, hx, hD.isSemisimple (toAdd_eq_zero.not.2 h)⟩
  -- The elements that act through the powers of the semisimple operator `r(Φ)`.
  let C : Subgroup W := (Subgroup.zpowers (D.r.toHomUnits Φ)).comap D.r.toHomUnits
  have : NeZero (C.index : E) := ⟨Nat.cast_ne_zero.2 (D.index_comap_zpowers_ne_zero hI hΦ)⟩
  have : Representation.IsSemisimpleRepresentation (D.r.comp C.subtype) := by
    refine Representation.isSemisimpleRepresentation_of_forall_exists_eq_zpow
      (g₀ := ⟨Φ, Subgroup.mem_comap.2 (Subgroup.mem_zpowers _)⟩) hs fun w ↦ ?_
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_comap.1 w.property)
    exact ⟨n, by simpa [Units.ext_iff, ← map_zpow] using hn.symm⟩
  exact D.r.isSemisimpleRepresentation_of_comp_subtype C

end TauCeti.WeilDeligneParameter
