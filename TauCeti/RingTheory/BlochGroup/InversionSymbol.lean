/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Card

/-!
# Inversion symbols and the universal torsion class of the pre-Bloch group

Let `A` be a commutative ring. The *inversion symbol* of `x ∈ A` is the class
`⟨x⟩ = [x] + [x⁻¹]` in the pre-Bloch group `P(A)` (`TauCeti.preBlochInvSymbol`). Adding the
five-term relations at an admissible pair `(x, y)` and at `(x⁻¹, y⁻¹)` gives
`⟨y/x⟩ = ⟨y⟩ - ⟨x⟩`, and comparing this with the same identity for `(y, x)` gives
`2 • ⟨y/x⟩ = 0`.

Over a field `F` with at least four elements every `t ∈ Fˣ` other than `1` is such a quotient
`y/x`, so `2 • ⟨t⟩ = 0`, and `u ↦ ⟨u⟩` is a homomorphism `Additive Fˣ →+ P(F)` whose image is
killed by two and which vanishes on squares (`TauCeti.preBlochInvSymbolHom`).

Over every field the class `[x] + [1 - x]` does not depend on `x ∈ F ∖ {0, 1}`: two distinct
such elements form an admissible pair, and the reflected five-term relations give the equality.
This common value is the *universal torsion class* `c = TauCeti.blochC F`; it lies in the Bloch
group. Summing it over the three points `x`, `x⁻¹`, `(1 - x)⁻¹` of the orbit of `x` under the
anharmonic group gives `3 • c = ⟨x (1 - x) (1 - x⁻¹)⟩ = ⟨-(1 - x)²⟩`, so for `|F| ≥ 4`
`3 • c = ⟨-1⟩` and `6 • c = 0`. If `-1` is a square in `F`, for instance in characteristic two,
then `3 • c = 0`. If `F` contains a root `ζ` of `t² - t + 1`, then `1 - ζ = ζ⁻¹`, so `c = ⟨ζ⟩`,
and `2 • c = 0` when `|F| ≥ 4`.

The cardinality hypothesis cannot be dropped: over `𝔽₃` the pre-Bloch group is infinite cyclic on
`[-1]`, and `⟨-1⟩ = 2 • [-1]` is not killed by two (see the examples at the end of the file).

## Main definitions

* `TauCeti.preBlochInvSymbol x`: the inversion symbol `⟨x⟩ = [x] + [x⁻¹]`.
* `TauCeti.preBlochInvSymbolHom`: for `|F| ≥ 4`, the homomorphism `Additive Fˣ →+ P(F)`,
  `u ↦ ⟨u⟩`.
* `TauCeti.blochC F`: the universal torsion class `c = [x] + [1 - x]` of a field.

## Main results

* `TauCeti.preBlochInvSymbol_mul_ringInverse`: `⟨y/x⟩ = ⟨y⟩ - ⟨x⟩` for an admissible pair.
* `TauCeti.two_nsmul_preBlochInvSymbol`, `TauCeti.preBlochInvSymbol_mul`: for `|F| ≥ 4`,
  `2 • ⟨x⟩ = 0` and `⟨x y⟩ = ⟨x⟩ + ⟨y⟩`.
* `TauCeti.preBlochInvSymbol_neg_one_mem_blochGroup`: `⟨-1⟩ ∈ B(A)` for every commutative ring.
* `TauCeti.preBlochInvSymbol_mem_blochGroup_iff`: `⟨u⟩ ∈ B(F)` exactly when `u ∧ (-u) = 0`.
* `TauCeti.blochC_eq`: `c = [x] + [1 - x]` for every `x ∉ {0, 1}`.
* `TauCeti.blochC_mem_blochGroup`, `TauCeti.preBloch.map_blochC`: `c ∈ B(F)`, and field
  homomorphisms preserve `c` when the source has at least three elements.
* `TauCeti.three_nsmul_blochC` and `TauCeti.six_nsmul_blochC`: for `|F| ≥ 4`, `3 • c = ⟨-1⟩`
  and `6 • c = 0`.
* `TauCeti.three_nsmul_blochC_of_sq_eq_neg_one`: `3 • c = 0` when `-1` is a square.
* `TauCeti.blochC_eq_preBlochInvSymbol`: `c = ⟨ζ⟩` for a root `ζ` of `t² - t + 1`.
* `TauCeti.two_nsmul_blochC_of_sq_sub_add_one`: for `|F| ≥ 4`, `2 • c = 0` when `t² - t + 1`
  has a root.

## References

* A. A. Suslin, *K₃ of a field and the Bloch group*, Proc. Steklov Inst. Math. **183** (1991),
  §1.
* C. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics **145**, AMS, 2013, Chapter VI, Lemma 5.4 and its proof.
-/

public section

open Additive
open scoped Ring

namespace TauCeti

/-! ### Inversion symbols over a commutative ring -/

section CommRing

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The *inversion symbol* `⟨x⟩ = [x] + [x⁻¹]` in the pre-Bloch group of a commutative ring. It
vanishes off the exceptional units. Over a field with at least four elements it is additive in
`x` (`TauCeti.preBlochInvSymbol_mul`) and killed by two
(`TauCeti.two_nsmul_preBlochInvSymbol`). -/
noncomputable def preBlochInvSymbol (x : A) : preBloch A :=
  preBlochSymbol x + preBlochSymbol x⁻¹ʳ

theorem preBlochInvSymbol_def (x : A) :
    preBlochInvSymbol x = preBlochSymbol x + preBlochSymbol x⁻¹ʳ :=
  (rfl)

@[simp]
theorem preBlochInvSymbol_zero : preBlochInvSymbol (0 : A) = 0 := by
  simp [preBlochInvSymbol]

@[simp]
theorem preBlochInvSymbol_one : preBlochInvSymbol (1 : A) = 0 := by
  simp [preBlochInvSymbol]

/-- The inversion symbol vanishes off the exceptional units. -/
theorem preBlochInvSymbol_eq_zero_of_notMem_exceptionalUnits {x : A}
    (hx : x ∉ exceptionalUnits A) : preBlochInvSymbol x = 0 := by
  by_cases hu : IsUnit x
  · -- `1 - x = -((1 - x⁻¹) x)`, so `x⁻¹` is not exceptional either.
    have hx' : x⁻¹ʳ ∉ exceptionalUnits A := by
      intro h
      refine hx (mem_exceptionalUnits.2 ⟨hu, ?_⟩)
      have : 1 - x = -((1 - x⁻¹ʳ) * x) := by
        rw [sub_mul, one_mul, Ring.inverse_mul_cancel x hu, neg_sub]
      rw [this]
      exact (((mem_exceptionalUnits.1 h).2).mul hu).neg
    rw [preBlochInvSymbol, preBlochSymbol_eq_zero_of_notMem_exceptionalUnits hx,
      preBlochSymbol_eq_zero_of_notMem_exceptionalUnits hx', add_zero]
  · rw [preBlochInvSymbol, Ring.inverse_non_unit x hu, preBlochSymbol_zero, add_zero,
      preBlochSymbol_eq_zero_of_notMem_exceptionalUnits hx]

/-- The inversion symbol of a non-unit vanishes. -/
theorem preBlochInvSymbol_of_not_isUnit {x : A} (hx : ¬IsUnit x) : preBlochInvSymbol x = 0 :=
  preBlochInvSymbol_eq_zero_of_notMem_exceptionalUnits fun h => hx (mem_exceptionalUnits.1 h).1

/-- The inversion symbol is invariant under inversion: `⟨x⁻¹⟩ = ⟨x⟩`. -/
@[simp]
theorem preBlochInvSymbol_ringInverse (x : A) : preBlochInvSymbol x⁻¹ʳ = preBlochInvSymbol x := by
  by_cases hx : IsUnit x
  · rw [preBlochInvSymbol, Ring.inverse_inverse hx, preBlochInvSymbol, add_comm]
  · rw [Ring.inverse_non_unit x hx, preBlochInvSymbol_zero, preBlochInvSymbol_of_not_isUnit hx]

/-- `⟨-1⟩ = 2 • [-1]`, since `-1` is its own inverse. -/
theorem preBlochInvSymbol_neg_one :
    preBlochInvSymbol (-1 : A) = 2 • preBlochSymbol (-1 : A) := by
  have h : (-1 : A)⁻¹ʳ = -1 := by simpa using Ring.inverse_unit (-1 : Aˣ)
  rw [preBlochInvSymbol, h, two_nsmul]

/-- For an admissible pair `(x, y)`, `⟨y/x⟩ = ⟨y⟩ - ⟨x⟩`. -/
theorem preBlochInvSymbol_mul_ringInverse {x y : A} (h : IsFiveTermAdmissible x y) :
    preBlochInvSymbol (y * x⁻¹ʳ) = preBlochInvSymbol y - preBlochInvSymbol x := by
  -- Add the five-term relations at `(x, y)` and at `(x⁻¹, y⁻¹)`; the fourth and fifth arguments
  -- cancel.
  have hx := (mem_exceptionalUnits.1 h.left_mem).1
  have hy := (mem_exceptionalUnits.1 h.right_mem).1
  have h₁ := preBlochSymbol_fiveTerm h
  have h₂ := preBlochSymbol_fiveTerm h.ringInverse
  rw [Ring.inverse_inverse hx, Ring.inverse_inverse hy, mul_comm y⁻¹ʳ x] at h₂
  rw [preBlochInvSymbol, preBlochInvSymbol, preBlochInvSymbol, Ring.mul_inverse_rev,
    Ring.inverse_inverse hx]
  linear_combination (norm := abel) h₁ + h₂

/-- For an admissible pair `(x, y)`, the inversion symbol `⟨y/x⟩` is killed by two. -/
theorem two_nsmul_preBlochInvSymbol_mul_ringInverse {x y : A} (h : IsFiveTermAdmissible x y) :
    2 • preBlochInvSymbol (y * x⁻¹ʳ) = 0 := by
  -- By `TauCeti.preBlochInvSymbol_mul_ringInverse` at `(x, y)` and at `(y, x)`, `⟨y/x⟩` and
  -- `⟨x/y⟩ = ⟨y/x⟩` are opposite.
  have e : preBlochInvSymbol (y * x⁻¹ʳ) = preBlochInvSymbol (x * y⁻¹ʳ) := by
    rw [← preBlochInvSymbol_ringInverse (y * x⁻¹ʳ), Ring.mul_inverse_rev,
      Ring.inverse_inverse (mem_exceptionalUnits.1 h.left_mem).1]
  rw [two_nsmul]
  nth_rw 2 [e]
  rw [preBlochInvSymbol_mul_ringInverse h, preBlochInvSymbol_mul_ringInverse h.symm]
  abel

/-- A local homomorphism, for instance a homomorphism of fields, maps every inversion symbol `⟨x⟩`
to `⟨f x⟩`. -/
@[simp]
theorem preBloch.map_preBlochInvSymbol (f : A →+* B) [IsLocalHom f] (x : A) :
    preBloch.map f (preBlochInvSymbol x) = preBlochInvSymbol (f x) := by
  rw [preBlochInvSymbol, map_add, preBloch.map_preBlochSymbol_of_isLocalHom,
    preBloch.map_preBlochSymbol_of_isLocalHom, map_ringInverse, preBlochInvSymbol]

/-- The inversion symbol `⟨-1⟩` lies in the Bloch group. -/
theorem preBlochInvSymbol_neg_one_mem_blochGroup :
    preBlochInvSymbol (-1 : A) ∈ blochGroup A := by
  rw [preBlochInvSymbol_neg_one]
  -- When `2` is a unit the boundary is `2 • ((-1) ∧ 2) = ((-1)²) ∧ 2 = 0`; otherwise `[-1] = 0`.
  by_cases h : IsUnit (1 - (-1 : A))
  · obtain ⟨v, hv⟩ := h
    have huv : ((-1 : Aˣ) : A) + v = 1 := by rw [hv]; simp
    have hb := preBloch.boundary_preBlochSymbol_coe huv
    push_cast at hb
    rw [mem_blochGroup, map_nsmul, hb, ← LinearMap.smul_apply, ← map_nsmul, ← ofMul_pow]
    simp
  · rw [preBlochSymbol_eq_zero_of_notMem_exceptionalUnits
      fun hx => h (mem_exceptionalUnits.1 hx).2, smul_zero]
    exact zero_mem _

end CommRing

/-! ### Inversion symbols over a field -/

section Field

variable {F K : Type*} [Field F] [Field K]

/-- Over a field, `⟨x⟩ = [x] + [x⁻¹]` with the field inverse. -/
theorem preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv (x : F) :
    preBlochInvSymbol x = preBlochSymbol x + preBlochSymbol x⁻¹ := by
  rw [preBlochInvSymbol, Ring.inverse_eq_inv]

@[simp]
theorem preBlochInvSymbol_inv (x : F) : preBlochInvSymbol x⁻¹ = preBlochInvSymbol x := by
  rw [← Ring.inverse_eq_inv, preBlochInvSymbol_ringInverse]

/-- Over a field, the boundary of `⟨u⟩` is `u ∧ (-u)`. -/
theorem preBloch.boundary_preBlochInvSymbol (u : Fˣ) :
    preBloch.boundary F (preBlochInvSymbol (u : F)) =
      antisymSquare.mk ℤ _ (ofMul u) (ofMul (-u)) := by
  rw [preBlochInvSymbol, Ring.inverse_unit, boundary_preBlochSymbol_add_preBlochSymbol_inv]

/-- Over a field, `⟨u⟩` lies in the Bloch group exactly when `u ∧ (-u) = 0`. -/
theorem preBlochInvSymbol_mem_blochGroup_iff (u : Fˣ) :
    preBlochInvSymbol (u : F) ∈ blochGroup F ↔
      antisymSquare.mk ℤ (Additive Fˣ) (ofMul u) (ofMul (-u)) = 0 := by
  rw [mem_blochGroup, preBloch.boundary_preBlochInvSymbol]

/-- Over a field with at least four elements, every inversion symbol is killed by two. -/
theorem two_nsmul_preBlochInvSymbol (hF : 4 ≤ ENat.card F) (t : F) :
    2 • preBlochInvSymbol t = 0 := by
  classical
  -- A unit `t ≠ 1` is the quotient `y/x` of the admissible pair `(x, t x)` for any
  -- `x ∉ {0, 1, t⁻¹}`.
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rcases eq_or_ne t 1 with rfl | ht1
  · simp
  obtain ⟨x, hx⟩ := Finset.exists_notMem_of_card_lt_enatCard (s := {0, 1, t⁻¹})
    ((Nat.cast_le.2 Finset.card_le_three).trans_lt (by norm_num) |>.trans_le hF)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨hx0, hx1, hxt⟩ := hx
  have h : IsFiveTermAdmissible x (t * x) := by
    refine isFiveTermAdmissible_iff_ne.2 ⟨hx0, hx1, mul_ne_zero ht0 hx0,
      fun h => hxt (eq_inv_of_mul_eq_one_right h), ?_⟩
    intro h
    exact ht1 (mul_right_cancel₀ hx0 (h.symm.trans (one_mul x).symm))
  simpa [Ring.inverse_eq_inv, mul_assoc, hx0] using two_nsmul_preBlochInvSymbol_mul_ringInverse h

/-- Over a field with at least four elements, the inversion symbol is additive on units:
`⟨x y⟩ = ⟨x⟩ + ⟨y⟩`. -/
theorem preBlochInvSymbol_mul (hF : 4 ≤ ENat.card F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    preBlochInvSymbol (x * y) = preBlochInvSymbol x + preBlochInvSymbol y := by
  rcases eq_or_ne x 1 with rfl | hx1
  · simp
  rcases eq_or_ne y 1 with rfl | hy1
  · simp
  rcases eq_or_ne (x * y) 1 with hxy | hxy
  · rw [hxy, preBlochInvSymbol_one, eq_inv_of_mul_eq_one_right hxy, preBlochInvSymbol_inv,
      ← two_nsmul, two_nsmul_preBlochInvSymbol hF]
  have h : IsFiveTermAdmissible x (x * y) :=
    isFiveTermAdmissible_iff_ne.2 ⟨hx, hx1, mul_ne_zero hx hy, hxy, fun h => hy1
      (mul_left_cancel₀ hx (h.symm.trans (mul_one x).symm))⟩
  have := preBlochInvSymbol_mul_ringInverse h
  rw [Ring.inverse_eq_inv, mul_comm x y, mul_assoc, mul_inv_cancel₀ hx, mul_one] at this
  rw [mul_comm x y, this, mul_comm y x]
  abel

/-- Over a field with at least four elements, the inversion symbol vanishes on squares. -/
theorem preBlochInvSymbol_sq (hF : 4 ≤ ENat.card F) (x : F) : preBlochInvSymbol (x ^ 2) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [sq, preBlochInvSymbol_mul hF hx hx, ← two_nsmul, two_nsmul_preBlochInvSymbol hF]

variable (F) in
/-- Over a field `F` with at least four elements, the homomorphism `Additive Fˣ →+ P(F)` sending
a unit `u` to its inversion symbol `⟨u⟩ = [u] + [u⁻¹]`. Its image is killed by two
(`TauCeti.two_nsmul_preBlochInvSymbol`) and it vanishes on squares
(`TauCeti.preBlochInvSymbol_sq`). -/
noncomputable def preBlochInvSymbolHom (hF : 4 ≤ ENat.card F) : Additive Fˣ →+ preBloch F :=
  AddMonoidHom.mk' (fun u => preBlochInvSymbol (u.toMul : F)) fun u v => by
    rw [toMul_add, Units.val_mul, preBlochInvSymbol_mul hF u.toMul.ne_zero v.toMul.ne_zero]

@[simp]
theorem preBlochInvSymbolHom_apply (hF : 4 ≤ ENat.card F) (u : Additive Fˣ) :
    preBlochInvSymbolHom F hF u = preBlochInvSymbol (u.toMul : F) :=
  (rfl)

/-! ### The universal torsion class -/

/-- A field with an admissible pair `(x, y)` has the four distinct elements `0, 1, x, y`. -/
private theorem IsFiveTermAdmissible.four_le_enatCard {x y : F} (h : IsFiveTermAdmissible x y) :
    4 ≤ ENat.card F := by
  classical
  obtain ⟨hx0, hx1, hy0, hy1, hxy⟩ := isFiveTermAdmissible_iff_ne.1 h
  have : ({0, 1, x, y} : Finset F).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hx0.symm, hy0.symm]),
      Finset.card_insert_of_notMem (by simp [hx1.symm, hy1.symm]), Finset.card_pair hxy]
  exact_mod_cast this ▸ Finset.card_le_enatCard ({0, 1, x, y} : Finset F)

/-- A field with a square root of `-1` and an element outside `{0, 1}` has at least four
elements. -/
private theorem four_le_enatCard_of_sq_eq_neg_one {i x : F} (hi : i ^ 2 = -1) (hx0 : x ≠ 0)
    (hx1 : x ≠ 1) : 4 ≤ ENat.card F := by
  rcases eq_or_ne (-1 : F) 1 with h | h
  · -- In characteristic two, `(x, x + 1)` is an admissible pair.
    refine IsFiveTermAdmissible.four_le_enatCard (y := x + 1) (isFiveTermAdmissible_iff_ne.2
      ⟨hx0, hx1, fun h' => hx1 ?_, fun h' => hx0 (by simpa using h'),
        fun h' => one_ne_zero (α := F) ?_⟩)
    · linear_combination h' + h
    · linear_combination h'.symm
  · -- Otherwise `(-1, i)` is an admissible pair.
    refine IsFiveTermAdmissible.four_le_enatCard (x := -1) (y := i)
      (isFiveTermAdmissible_iff_ne.2
        ⟨neg_ne_zero.2 one_ne_zero, h, fun h' => ?_, fun h' => h ?_, fun h' => h ?_⟩)
    · simp [h'] at hi
    · simpa [h'] using hi.symm
    · simpa [← h'] using hi.symm

variable (F) in
/-- The *universal torsion class* `c ∈ P(F)` of a field: the common value of `[x] + [1 - x]` over
`x ∈ F ∖ {0, 1}` (`TauCeti.blochC_eq`), and zero for `𝔽₂`, where there is no such `x`. It lies in
the Bloch group (`TauCeti.blochC_mem_blochGroup`), and `6 • c = 0` when `F` has at least four
elements (`TauCeti.six_nsmul_blochC`). -/
noncomputable def blochC : preBloch F := by
  classical
  exact if h : ∃ x : F, x ≠ 0 ∧ x ≠ 1 then
    preBlochSymbol h.choose + preBlochSymbol (1 - h.choose) else 0

/-- The universal torsion class is `[x] + [1 - x]` for every `x ∈ F ∖ {0, 1}`. -/
theorem blochC_eq {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    blochC F = preBlochSymbol x + preBlochSymbol (1 - x) := by
  have h : ∃ x : F, x ≠ 0 ∧ x ≠ 1 := ⟨x, hx0, hx1⟩
  rw [blochC, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨hz0, hz1⟩ := h.choose_spec
  rcases eq_or_ne h.choose x with hzx | hzx
  · rw [hzx]
  · exact preBlochSymbol_add_preBlochSymbol_one_sub
      (isFiveTermAdmissible_iff_ne.2 ⟨hz0, hz1, hx0, hx1, hzx⟩)

/-- The universal torsion class lies in the Bloch group: `∂c = x ∧ (1 - x) + (1 - x) ∧ x = 0`. -/
theorem blochC_mem_blochGroup : blochC F ∈ blochGroup F := by
  rw [blochC]
  split_ifs
  · exact preBlochSymbol_add_preBlochSymbol_one_sub_mem_blochGroup _
  · exact zero_mem _

/-- A homomorphism of fields maps the universal torsion class to the universal torsion class,
provided the source has an element outside `{0, 1}`. -/
theorem preBloch.map_blochC (f : F →+* K) (hF : 3 ≤ ENat.card F) :
    preBloch.map f (blochC F) = blochC K := by
  obtain ⟨x, hx⟩ := ENat.exists_ne_ne_of_three_le hF 0 1
  have hfx1 : f x ≠ 1 := fun h => hx.2 (f.injective (h.trans (map_one f).symm))
  rw [blochC_eq hx.1 hx.2, map_add, preBloch.map_preBlochSymbol_of_isLocalHom,
    preBloch.map_preBlochSymbol_of_isLocalHom, map_sub, map_one,
    blochC_eq ((map_ne_zero f).2 hx.1) hfx1]

/-- Over a field with at least four elements, `3 • c = ⟨-1⟩`. -/
theorem three_nsmul_blochC (hF : 4 ≤ ENat.card F) :
    3 • blochC F = preBlochInvSymbol (-1 : F) := by
  -- Summing `c = [z] + [1 - z]` over `z = x, x⁻¹, (1 - x)⁻¹` gives
  -- `⟨x⟩ + ⟨1 - x⟩ + ⟨1 - x⁻¹⟩ = ⟨-(1 - x)²⟩ = ⟨-1⟩`.
  obtain ⟨x, hx0, hx1⟩ := ENat.exists_ne_ne_of_three_le
    ((ENat.natCast_le_natCast.2 (by norm_num : 3 ≤ 4)).trans hF) 0 1
  have hx1' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have h₁ := blochC_eq hx0 hx1
  have h₂ := blochC_eq (inv_ne_zero hx0) (inv_ne_one.2 hx1)
  have h₃ := blochC_eq (inv_ne_zero hx1') (inv_ne_one.2 fun h => hx0 (by linear_combination -h))
  -- `1 - (1 - x)⁻¹` is the inverse of `1 - x⁻¹`, and `x (1 - x) (1 - x⁻¹) = -(1 - x)²`.
  have hinv : 1 - (1 - x)⁻¹ = (1 - x⁻¹)⁻¹ := by
    simpa only [Ring.inverse_eq_inv] using
      one_sub_ringInverse_one_sub (mem_exceptionalUnits_iff_ne.2 ⟨hx0, hx1⟩)
  have hprod : x * (1 - x) * (1 - x⁻¹) = -1 * (1 - x) ^ 2 := by
    field_simp
    ring
  have hne : 1 - x⁻¹ ≠ 0 := sub_ne_zero.2 (Ne.symm (inv_ne_one.2 hx1))
  have hsum : preBlochInvSymbol (x * (1 - x) * (1 - x⁻¹)) =
      preBlochInvSymbol x + preBlochInvSymbol (1 - x) + preBlochInvSymbol (1 - x⁻¹) := by
    rw [preBlochInvSymbol_mul hF (mul_ne_zero hx0 hx1') hne, preBlochInvSymbol_mul hF hx0 hx1']
  rw [hprod, preBlochInvSymbol_mul hF (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 hx1'),
    preBlochInvSymbol_sq hF, add_zero] at hsum
  rw [hsum, preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv,
    preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv,
    preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv, ← hinv]
  linear_combination (norm := abel) h₁ + h₂ + h₃

/-- Over a field with at least four elements, the universal torsion class is killed by six. -/
theorem six_nsmul_blochC (hF : 4 ≤ ENat.card F) : 6 • blochC F = 0 := by
  rw [show (6 : ℕ) = 3 * 2 by norm_num, mul_nsmul, three_nsmul_blochC hF,
    two_nsmul_preBlochInvSymbol hF]

/-- Over a field in which `-1` is a square, `3 • c = 0`. -/
theorem three_nsmul_blochC_of_sq_eq_neg_one {i : F} (hi : i ^ 2 = -1) : 3 • blochC F = 0 := by
  by_cases h : ∃ x : F, x ≠ 0 ∧ x ≠ 1
  · obtain ⟨x, hx0, hx1⟩ := h
    have hF := four_le_enatCard_of_sq_eq_neg_one hi hx0 hx1
    rw [three_nsmul_blochC hF, ← hi, preBlochInvSymbol_sq hF]
  · rw [blochC, dite_eq_right_of_eq_false (eq_false h), smul_zero]

/-- Over a field of characteristic two, `3 • c = 0`. -/
theorem three_nsmul_blochC_of_charTwo [CharP F 2] : 3 • blochC F = 0 :=
  three_nsmul_blochC_of_sq_eq_neg_one (i := 1) (by rw [one_pow, CharTwo.neg_eq])

/-- If `ζ` is a root of `t² - t + 1`, then `1 - ζ = ζ⁻¹`, so the universal torsion class is the
inversion symbol `c = ⟨ζ⟩`. -/
theorem blochC_eq_preBlochInvSymbol {ζ : F} (hζ : ζ ^ 2 - ζ + 1 = 0) :
    blochC F = preBlochInvSymbol ζ := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    simp at hζ
  have hζ1 : ζ ≠ 1 := by
    rintro rfl
    simp at hζ
  have hinv : ζ⁻¹ = 1 - ζ := inv_eq_of_mul_eq_one_right (by linear_combination -hζ)
  rw [blochC_eq hζ0 hζ1, preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv, hinv]

/-- Over a field with at least four elements containing a root of `t² - t + 1`, the universal
torsion class is killed by two. -/
theorem two_nsmul_blochC_of_sq_sub_add_one (hF : 4 ≤ ENat.card F) {ζ : F}
    (hζ : ζ ^ 2 - ζ + 1 = 0) : 2 • blochC F = 0 := by
  rw [blochC_eq_preBlochInvSymbol hζ, two_nsmul_preBlochInvSymbol hF]

/-- Over a field containing both a square root of `-1` and a root of `t² - t + 1`, the universal
torsion class vanishes. -/
theorem blochC_eq_zero {i ζ : F} (hi : i ^ 2 = -1) (hζ : ζ ^ 2 - ζ + 1 = 0) : blochC F = 0 := by
  -- `c` is killed by both two and three.
  obtain ⟨hζ0, hζ1⟩ : ζ ≠ 0 ∧ ζ ≠ 1 := by constructor <;> rintro rfl <;> simp at hζ
  have hF := four_le_enatCard_of_sq_eq_neg_one hi hζ0 hζ1
  have h₃ := three_nsmul_blochC_of_sq_eq_neg_one hi
  have h₂ := two_nsmul_blochC_of_sq_sub_add_one hF hζ
  rw [show blochC F = 3 • blochC F - 2 • blochC F by abel, h₃, h₂, sub_zero]

end Field

/-! ### Examples -/

/-- Over `ℚ` the universal torsion class is `[2] + [-1]`. -/
example : blochC ℚ = preBlochSymbol 2 + preBlochSymbol (-1) := by
  rw [blochC_eq (x := 2) (by norm_num) (by norm_num)]
  norm_num

/-- The cardinality hypothesis of `TauCeti.two_nsmul_preBlochInvSymbol` cannot be dropped: over
`𝔽₃`, which has no admissible pair, the pre-Bloch group is free abelian on `[-1]`, and
`2 • ⟨-1⟩ = 4 • [-1]` is nonzero. -/
example : 2 • preBlochInvSymbol (-1 : ZMod 3) ≠ 0 := by
  have hA : ∀ x y : ZMod 3, ¬IsFiveTermAdmissible x y := by
    have : ∀ x y : ZMod 3, ¬(x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y) := by decide
    simpa only [isFiveTermAdmissible_iff_ne] using this
  have hW : (-1 : ZMod 3) ∈ exceptionalUnits (ZMod 3) :=
    mem_exceptionalUnits_iff_ne.2 (by decide : (-1 : ZMod 3) ≠ 0 ∧ (-1 : ZMod 3) ≠ 1)
  intro h
  have h' := congrArg (preBlochEquivFreeAddCommGroup hA) h
  rw [preBlochInvSymbol_neg_one, smul_smul, map_nsmul,
    preBlochEquivFreeAddCommGroup_preBlochSymbol, preBlochReducedRawSymbol_of_mem hW,
    map_zero] at h'
  -- Counting coefficients, `(2 * 2) • [-1] = 0` would give `4 = 0` in `ℤ`.
  simpa using congrArg (FreeAddCommGroup.lift fun _ => (1 : ℤ)) h'

end TauCeti
