/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselian.Basic
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Group.Even

/-!
# Unit square classes in a Henselian local ring

When two is invertible, a unit of a Henselian local ring is a square exactly when its residue
is a square. With finite residue field, any nonsquare unit represents the only nontrivial unit
square class, so a product of two units is a square exactly when both or neither of them is,
and a finite product of units is a square exactly when an even number of its factors are not.
These are the square tests used to select the two unimodular bilinear forms of each positive
rank. Under the same hypotheses, a nontrivial character killing squares sends a unit to
one exactly when its residue is a square.

The root lifting uses `TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq`; the finite
field calculation uses Mathlib's `FiniteField.isSquare_iff` and `FiniteField.pow_dichotomy`.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter II, §2.
-/

public section

namespace TauCeti.HenselianLocalRing

open IsLocalRing

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

/-- Away from residue characteristic two, a unit is a square exactly when its residue is. -/
theorem isSquare_iff_residue_isSquare (h2 : IsUnit (2 : R)) {a : R} (ha : IsUnit a) :
    IsSquare a ↔ IsSquare (residue R a) := by
  refine ⟨fun h ↦ h.map (residue R), ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨x₀, rfl⟩ := residue_surjective x
  have hx₀ : IsUnit x₀ := (residue_ne_zero_iff_isUnit x₀).mp fun h0 ↦
    (ha.map (residue R)).ne_zero (by simpa [h0] using hx)
  obtain ⟨y, hy, -⟩ := exists_pow_eq_of_residue_pow_eq (n := 2)
    (by exact_mod_cast h2) hx₀ (by simpa [pow_two] using hx.symm)
  exact ⟨y, by simpa [pow_two] using hy.symm⟩

/-- With finite residue field of odd characteristic, multiplication by a fixed nonsquare unit
interchanges the two unit square classes. -/
theorem isSquare_mul_iff_of_not_isSquare [Finite (ResidueField R)]
    (h2 : IsUnit (2 : R)) {a u : R} (ha : IsUnit a) (hu : IsUnit u) (husq : ¬IsSquare u) :
    IsSquare (a * u) ↔ ¬IsSquare a := by
  classical
  let _ := Fintype.ofFinite (ResidueField R)
  have hchar : ringChar (ResidueField R) ≠ 2 := by
    intro h
    have hne := (h2.map (residue R)).ne_zero
    rw [map_ofNat] at hne
    exact hne (by exact_mod_cast h ▸ ringChar.Nat.cast_ringChar)
  have ha0 := (ha.map (residue R)).ne_zero
  have hu0 := (hu.map (residue R)).ne_zero
  have hun : ¬IsSquare (residue R u) :=
    (isSquare_iff_residue_isSquare h2 hu).not.mp husq
  have hup : residue R u ^ (Fintype.card (ResidueField R) / 2) = -1 :=
    (FiniteField.pow_dichotomy hchar hu0).resolve_left
      (fun h ↦ hun ((FiniteField.isSquare_iff hchar hu0).mpr h))
  rw [isSquare_iff_residue_isSquare h2 (ha.mul hu), map_mul,
    FiniteField.isSquare_iff hchar (mul_ne_zero ha0 hu0), mul_pow, hup,
    isSquare_iff_residue_isSquare h2 ha, FiniteField.isSquare_iff hchar ha0]
  rcases FiniteField.pow_dichotomy hchar ha0 with h | h <;>
    simp [h, Ring.neg_one_ne_one_of_char_ne_two hchar]

/-- With finite residue field of odd characteristic, the unit square classes form a group of order
two: a product of two units is a square exactly when both or neither of them is a square. -/
theorem isSquare_mul_iff [Finite (ResidueField R)] (h2 : IsUnit (2 : R)) {a b : R}
    (ha : IsUnit a) (hb : IsUnit b) : IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  by_cases hbsq : IsSquare b
  · simp [hb.isSquare_mul_iff_right hbsq, hbsq]
  · rw [isSquare_mul_iff_of_not_isSquare h2 ha hb hbsq]
    tauto

/-- In a Henselian local ring with finite residue field and invertible two, a nontrivial
character killing squares sends a unit to one exactly when its residue is a square. -/
theorem _root_.MonoidHom.eq_one_iff_isSquare_residue_of_map_ne_one [Finite (ResidueField R)]
    {G : Type*} [MulOneClass G] (χ : Rˣ →* G) (hχ : ∀ {x}, IsSquare x → χ x = 1)
    (h2 : IsUnit (2 : R)) {u : Rˣ} (hu : χ u ≠ 1) (a : Rˣ) :
    χ a = 1 ↔ IsSquare (residue R a) := by
  rw [← isSquare_iff_residue_isSquare h2 a.isUnit]
  refine ⟨fun ha ↦ ?_, fun h ↦ hχ (Units.isSquare_coe_iff.mp h)⟩
  by_contra h
  have hu' : ¬ IsSquare (u : R) := fun h ↦ hu (hχ (Units.isSquare_coe_iff.mp h))
  have hau : IsSquare (↑(a * u) : R) := by
    rw [Units.val_mul]
    exact (isSquare_mul_iff_of_not_isSquare h2 a.isUnit u.isUnit hu').mpr h
  have he := hχ (Units.isSquare_coe_iff.mp hau)
  rw [map_mul, ha, one_mul] at he
  exact hu he

open Finset in
/-- With finite residue field of odd characteristic, a finite product of units is a square exactly
when an even number of the factors are not squares. -/
theorem isSquare_prod_iff [Finite (ResidueField R)] (h2 : IsUnit (2 : R)) {ι : Type*}
    {s : Finset ι} {c : ι → R} [DecidablePred fun i ↦ IsSquare (c i)]
    (hc : ∀ i ∈ s, IsUnit (c i)) :
    IsSquare (∏ i ∈ s, c i) ↔ Even #{i ∈ s | ¬IsSquare (c i)} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, IsUnit (c i) := fun i hi ↦ hc i (mem_insert_of_mem hi)
    rw [prod_insert ha, isSquare_mul_iff h2 (hc a (mem_insert_self a s)) (IsUnit.prod_iff.mpr hs),
      ih hs, filter_insert]
    by_cases hca : IsSquare (c a)
    · simp [hca]
    · simp only [hca, not_false_eq_true, ↓reduceIte, false_iff]
      rw [card_insert_of_notMem (by simp [ha]), Nat.even_add_one]

end TauCeti.HenselianLocalRing
