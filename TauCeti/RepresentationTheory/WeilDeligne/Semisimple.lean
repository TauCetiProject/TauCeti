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

Let `(r, N)` be a Weil–Deligne parameter over a field whose inertia image is finite, of order
invertible in the field. In characteristic zero the second condition always holds. The
representation space may have infinite dimension. If `r(Φ)` is semisimple for the elements `Φ` of
nonzero degree, then `r` is a semisimple representation of the Weil group.

Indeed let `Φ` be an element whose degree generates the degree image. The elements that act through
the powers of the semisimple operator `r(Φ)` form a subgroup whose index divides the order of the
inertia image, and the relative Maschke theorem applies.

## Main results

* `IsFrobeniusSemisimple.isSemisimpleRepresentation_r_of_ncard_ne_zero`, in the namespace
  `TauCeti.WeilDeligneParameter`: the representation of a Frobenius semisimple parameter is
  semisimple if the order of the inertia image is nonzero in the coefficient field.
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

/-- Let `deg Φ` generate the degree image. The index of the subgroup of elements that act through
the powers of `r(Φ)` divides the order of the inertia image. -/
private theorem index_comap_zpowers_dvd_ncard (D : WeilDeligneParameter E W V deg q) {Φ : W}
    (hΦ : Subgroup.zpowers (deg Φ) = deg.range) :
    ((Subgroup.zpowers (D.r.toHomUnits Φ)).comap D.r.toHomUnits).index ∣
      (D.r '' (deg.ker : Set W)).ncard := by
  set C := (Subgroup.zpowers (D.r.toHomUnits Φ)).comap D.r.toHomUnits
  -- The powers of `Φ` lie in `C` and have all degrees.
  have hΦC : Φ ∈ C := Subgroup.mem_comap.2 (Subgroup.mem_zpowers _)
  have hC : C.map deg.rangeRestrict = ⊤ := by
    refine eq_top_iff.2 ?_
    rintro ⟨_, hy⟩ -
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hΦ ▸ hy)
    exact ⟨Φ ^ n, C.zpow_mem hΦC n, Subtype.ext (map_zpow _ _ _)⟩
  -- `C` contains the kernel of `r`, whose index in the inertia group is the order of its image.
  have hcard : D.r.toHomUnits.ker.relIndex deg.ker = (D.r '' (deg.ker : Set W)).ncard := by
    rw [Subgroup.relIndex_ker, ← SetLike.coe_sort_coe, Nat.card_coe_set_eq,
      ← Set.ncard_image_of_injective _ Units.val_injective, Subgroup.coe_map, Set.image_image]
    simp only [MonoidHom.coe_toHomUnits]
  rw [← C.index_map_mul_relIndex_ker deg.rangeRestrict deg.rangeRestrict_surjective,
    MonoidHom.ker_rangeRestrict, hC, Subgroup.index_top, one_mul, ← hcard]
  exact Subgroup.relIndex_dvd_of_le_left _ (Subgroup.ker_le_comap D.r.toHomUnits _)

/-- **Frobenius semisimplicity implies semisimplicity.** The representation of the Weil group
underlying a Frobenius semisimple parameter is semisimple if the order of the inertia image is
nonzero in the coefficient field. In particular the inertia image is finite, because the cardinality
`Set.ncard` of an infinite set is `0`. -/
theorem IsFrobeniusSemisimple.isSemisimpleRepresentation_r_of_ncard_ne_zero
    {D : WeilDeligneParameter E W V deg q} (hD : D.IsFrobeniusSemisimple)
    (hI : ((D.r '' (deg.ker : Set W)).ncard : E) ≠ 0) :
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
  have : NeZero (C.index : E) := ⟨ne_zero_of_dvd_ne_zero hI
    (Nat.cast_dvd_cast (D.index_comap_zpowers_dvd_ncard hΦ))⟩
  have : Representation.IsSemisimpleRepresentation (D.r.comp C.subtype) := by
    refine Representation.isSemisimpleRepresentation_of_forall_exists_eq_zpow
      (g₀ := ⟨Φ, Subgroup.mem_comap.2 (Subgroup.mem_zpowers _)⟩) hs fun w ↦ ?_
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_comap.1 w.property)
    exact ⟨n, by simpa [Units.ext_iff, ← map_zpow] using hn.symm⟩
  exact D.r.isSemisimpleRepresentation_of_comp_subtype C

/-- **Frobenius semisimplicity implies semisimplicity in characteristic zero.** The representation
of the Weil group underlying a Frobenius semisimple parameter with finite inertia image is
semisimple. -/
theorem IsFrobeniusSemisimple.isSemisimpleRepresentation_r [CharZero E]
    {D : WeilDeligneParameter E W V deg q} (hD : D.IsFrobeniusSemisimple)
    (hI : (D.r '' (deg.ker : Set W)).Finite) :
    D.r.IsSemisimpleRepresentation :=
  hD.isSemisimpleRepresentation_r_of_ncard_ne_zero <| Nat.cast_ne_zero.2 <|
    Set.ncard_ne_zero_of_mem (Set.mem_image_of_mem D.r (one_mem deg.ker)) hI

end TauCeti.WeilDeligneParameter
