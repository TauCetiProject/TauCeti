/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.InversionSymbol
public import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.Group.ZMultiples
import TauCeti.Algebra.Ring.Card
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.FieldTheory.Finite.Four
import TauCeti.GroupTheory.OrderOfElement.ZMod
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Pre-Bloch and Bloch groups of small finite fields

This file computes the pre-Bloch group `P(F)` and the Bloch group `B(F)` of the fields with two,
three, four, five, seven and eleven elements directly from the presentation of `P(F)`. These are the
cases that the general results for fields with at least four elements leave open or that serve as
test cases for them.

* `𝔽₂` has no exceptional unit, so `P(𝔽₂) = B(𝔽₂) = 0`.
* Over `𝔽₃` there is no admissible pair, so `P(𝔽₃)` is infinite cyclic on `[-1]`. Its boundary is
  the diagonal class `(-1) ∧ (-1)`, which generates `antisymSquare ℤ (Additive 𝔽₃ˣ) ≅ ℤ/2`, so
  `B(𝔽₃) = 2 P(𝔽₃)` is infinite cyclic on `c = 2 • [-1] = ⟨-1⟩`. Here `2 • ⟨-1⟩ ≠ 0` and
  `3 • c ≠ ⟨-1⟩`, so the hypothesis `4 ≤ ENat.card F` of `TauCeti.two_nsmul_preBlochInvSymbol` and
  of `TauCeti.three_nsmul_blochC` cannot be dropped.
* For a field `F` with four elements and either `ω ∉ {0, 1}`, `P(F)` is cyclic of order five on
  `[ω]`, with `[ω²] = -[ω]`, and `B(F) = P(F)`.
* `P(𝔽₅)` is cyclic of order six on `[3]`, with `[2] = 2 • [3]` and `[4] = [-1] = 0`, and `B(𝔽₅)`
  is cyclic of order three on `c = [2]`. In particular `[3] ∉ B(𝔽₅)`.
* `P(𝔽₇)` is cyclic of order eight on `[3]`, with `[-1] = 2 • [3]`, and `B(𝔽₇)` is cyclic of order
  four on `[-1]`, with `c = 2 • [-1] = 2 • [4]`.
* `P(𝔽₁₁)` is cyclic of order twelve on `[2]`, and `B(𝔽₁₁)` is cyclic of order six on
  `c = -(2 • [2])`.

In each case the upper bound comes from finitely many five-term relations, in the form
`TauCeti.preBlochSymbol_fiveTerm_of_mul_eq`. Their arguments are checked by `decide` over `𝔽₅`,
`𝔽₇` and `𝔽₁₁`, and with `linear_combination` from `2 = 0` and `ω³ = 1` over a field with four
elements. The lower bound comes from a table of values in `ℤ`, `ℤ/5`, `ℤ/6`, `ℤ/8` or `ℤ/12` that
satisfies every five-term relation (`TauCeti.addOrderOf_eq_of_map_eq_one`). Over `𝔽_p` the
inverses in the relation can be computed as `(p - 2)`-th powers, so this is again a finite check
(`TauCeti.preBloch.exists_addMonoidHom_apply_preBlochSymbol_eq`). Over a field with four elements
the only pairs to check are `(ω, ω²)` and `(ω², ω)`. The Bloch group is the kernel of the
boundary (`TauCeti.blochGroup_eq_zmultiples_nsmul`). Over `𝔽₃`, `𝔽₅`, `𝔽₇` and `𝔽₁₁` the boundary of
the generator is a diagonal class `u ∧ u` with `u` not a square, which is killed by two and is
nonzero by `TauCeti.antisymSquare.diag_eq_zero_iff`. Over a field with four elements it is killed
by both three and five, so it is zero.

The generation and order statements give isomorphisms from `ℤ` or `ℤ/n` sending `1` to the
generator, through Mathlib's `zmodAddEquivOfGenerator` and through `TauCeti.intEquivZMultiples` and
`TauCeti.zmodEquivZMultiples` for the Bloch subgroups. That `P(𝔽₃)` is infinite cyclic is also an
example at the end of `TauCeti.RingTheory.BlochGroup.PreBloch`, read off from its presentation as a
free abelian group.

## Main definitions

* `TauCeti.preBlochZModThreeEquiv`, `TauCeti.blochGroupZModThreeEquiv`: `ℤ ≃+ P(𝔽₃)` on `[-1]` and
  `ℤ ≃+ B(𝔽₃)` on `c`.
* `TauCeti.antisymSquareZModThreeEquiv`: `ℤ/2 ≃+ antisymSquare ℤ (Additive 𝔽₃ˣ)`, sending `1` to
  the boundary of `[-1]`.
* `TauCeti.preBlochEquivOfCardEqFour`, `TauCeti.blochGroupEquivOfCardEqFour`: `ℤ/5 ≃+ P(F)` and
  `ℤ/5 ≃+ B(F)` on `[ω]`, for a field `F` with four elements.
* `TauCeti.preBlochZModFiveEquiv`, `TauCeti.blochGroupZModFiveEquiv`: `ℤ/6 ≃+ P(𝔽₅)` on `[3]` and
  `ℤ/3 ≃+ B(𝔽₅)` on `c`.
* `TauCeti.preBlochZModSevenEquiv`, `TauCeti.blochGroupZModSevenEquiv`: `ℤ/8 ≃+ P(𝔽₇)` on `[3]`
  and `ℤ/4 ≃+ B(𝔽₇)` on `[-1]`.
* `TauCeti.preBlochZModElevenEquiv`, `TauCeti.blochGroupZModElevenEquiv`: `ℤ/12 ≃+ P(𝔽₁₁)` on
  `[2]` and `ℤ/6 ≃+ B(𝔽₁₁)` on `c`.

## Main results

* The `Subsingleton (preBloch (ZMod 2))` instance and `TauCeti.blochGroup_zmod_two`:
  `P(𝔽₂) = B(𝔽₂) = 0`.
* `TauCeti.blochGroup_zmod_three`, `TauCeti.addOrderOf_blochC_zmod_three`: `B(𝔽₃)` is infinite
  cyclic on `c`.
* `TauCeti.two_nsmul_preBlochInvSymbol_neg_one_zmod_three_ne_zero`,
  `TauCeti.three_nsmul_blochC_ne_preBlochInvSymbol_zmod_three`: `2 • ⟨-1⟩ ≠ 0` and `3 • c ≠ ⟨-1⟩`
  in `P(𝔽₃)`.
* `TauCeti.zmultiples_preBlochSymbol_of_card_eq_four`,
  `TauCeti.addOrderOf_preBlochSymbol_of_card_eq_four`, `TauCeti.card_preBloch_of_card_eq_four`:
  over a field with four elements, `P(F)` is cyclic of order five on `[ω]` for `ω ∉ {0, 1}`.
* `TauCeti.blochGroup_eq_top_of_card_eq_four`: over a field with four elements, `B(F) = P(F)`.
* `TauCeti.zmultiples_preBlochSymbol_three_zmod_five`,
  `TauCeti.addOrderOf_preBlochSymbol_three_zmod_five`: `P(𝔽₅)` is cyclic of order six on `[3]`.
* `TauCeti.blochGroup_zmod_five`, `TauCeti.addOrderOf_blochC_zmod_five`: `B(𝔽₅)` is cyclic of
  order three on `c = [2]`.
* `TauCeti.preBlochSymbol_three_notMem_blochGroup_zmod_five`: `[3] ∉ B(𝔽₅)`.
* `TauCeti.zmultiples_preBlochSymbol_three_zmod_seven`,
  `TauCeti.addOrderOf_preBlochSymbol_three_zmod_seven`: `P(𝔽₇)` is cyclic of order eight on `[3]`.
* `TauCeti.blochGroup_zmod_seven`, `TauCeti.addOrderOf_preBlochSymbol_neg_one_zmod_seven`: `B(𝔽₇)`
  is cyclic of order four on `[-1]`.
* `TauCeti.blochC_zmod_seven`, `TauCeti.blochC_zmod_seven_eq_two_nsmul_preBlochSymbol_four`:
  `c = 2 • [-1] = 2 • [4]` in `P(𝔽₇)`, of order two (`TauCeti.addOrderOf_blochC_zmod_seven`).
* `TauCeti.preBlochInvSymbol_neg_one_zmod_seven`: `⟨-1⟩ = c` in `P(𝔽₇)`. The inversion symbol `⟨-1⟩`
  is nonzero over `𝔽₇` and `𝔽₁₁` (`TauCeti.preBlochInvSymbol_neg_one_zmod_seven_ne_zero`,
  `TauCeti.preBlochInvSymbol_neg_one_zmod_eleven_ne_zero`).
* `TauCeti.zmultiples_preBlochSymbol_two_zmod_eleven`,
  `TauCeti.addOrderOf_preBlochSymbol_two_zmod_eleven`: `P(𝔽₁₁)` is cyclic of order twelve on `[2]`.
* `TauCeti.blochGroup_zmod_eleven`, `TauCeti.addOrderOf_blochC_zmod_eleven`: `B(𝔽₁₁)` is cyclic of
  order six on `c = -(2 • [2])`.

## References

* C. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics **145**, AMS, 2013, Chapter VI, Example 5.1.1 and Exercise 5.3.
-/

public section

open AddSubgroup Additive
open scoped Ring

namespace TauCeti

/-! ### The field with two elements -/

/-- `P(𝔽₂) = 0`: the only unit of `𝔽₂` is `1`, which is not exceptional. -/
instance : Subsingleton (preBloch (ZMod 2)) := by
  refine subsingleton_preBloch (Set.eq_empty_of_forall_notMem fun x ↦ ?_)
  have : ∀ x : ZMod 2, ¬(x ≠ 0 ∧ x ≠ 1) := by decide
  simpa only [mem_exceptionalUnits_iff_ne] using this x

/-- `B(𝔽₂) = 0`, since `P(𝔽₂) = 0`. -/
@[simp]
theorem blochGroup_zmod_two : blochGroup (ZMod 2) = ⊥ :=
  AddSubgroup.eq_bot_of_subsingleton _

/-! ### The field with three elements -/

section ZModThree

/-- `P(𝔽₃)` is generated by `[-1]`, the symbol of its only exceptional unit. -/
theorem zmultiples_preBlochSymbol_neg_one_zmod_three :
    zmultiples (preBlochSymbol (-1 : ZMod 3)) = ⊤ := by
  refine eq_top_of_forall_preBlochSymbol_mem fun x hx ↦ ?_
  obtain rfl : x = -1 := (by decide : ∀ x : ZMod 3, x ≠ 0 ∧ x ≠ 1 → x = -1) x
    (mem_exceptionalUnits_iff_ne.1 hx)
  exact mem_zmultiples _

/-- `[-1]` has infinite order in `P(𝔽₃)`: there is no admissible pair, so `[-1] ↦ 1` defines a
homomorphism `P(𝔽₃) →+ ℤ`. -/
@[simp]
theorem addOrderOf_preBlochSymbol_neg_one_zmod_three :
    addOrderOf (preBlochSymbol (-1 : ZMod 3)) = 0 := by
  obtain ⟨φ, hφ⟩ := preBloch.exists_addMonoidHom_apply_preBlochSymbol_eq
    (fun x : ZMod 3 ↦ (![0, 0, 1] : Fin 3 → ℤ) ⟨x.val, x.val_lt⟩) id (by decide) rfl rfl
    (by decide)
  have h1 : φ (preBlochSymbol (-1 : ZMod 3)) = 1 := hφ (-1)
  have h := addOrderOf_map_dvd φ (preBlochSymbol (-1 : ZMod 3))
  rw [h1, addOrderOf_eq_zero_iff'.2 fun n hn ↦ by simpa using hn.ne'] at h
  exact Nat.eq_zero_of_zero_dvd h

/-- `ℤ ≃+ P(𝔽₃)`, sending `1` to `[-1]`. -/
noncomputable def preBlochZModThreeEquiv : ℤ ≃+ preBloch (ZMod 3) :=
  (intEquivZMultiples (addOrderOf_eq_zero_iff.1 addOrderOf_preBlochSymbol_neg_one_zmod_three)).trans
    ((AddEquiv.addSubgroupCongr zmultiples_preBlochSymbol_neg_one_zmod_three).trans
      AddSubgroup.topEquiv)

@[simp]
theorem preBlochZModThreeEquiv_apply_one :
    preBlochZModThreeEquiv 1 = preBlochSymbol (-1 : ZMod 3) := by
  simp [preBlochZModThreeEquiv]

/-- The boundary of `[-1]` in `P(𝔽₃)` is the diagonal class `(-1) ∧ (-1)`, since `1 - (-1) = -1`. -/
private theorem boundary_preBlochSymbol_neg_one_zmod_three :
    preBloch.boundary (ZMod 3) (preBlochSymbol (-1)) =
      antisymSquare.mk ℤ (Additive (ZMod 3)ˣ) (ofMul (-1)) (ofMul (-1)) := by
  have h := preBloch.boundary_preBlochSymbol_coe (u := (-1 : (ZMod 3)ˣ)) (v := -1) (by decide)
  rwa [Units.val_neg, Units.val_one] at h

/-- The boundary `(-1) ∧ (-1)` of `[-1]` has order two: it is killed by two, and it is nonzero
because `-1` is not a square in `𝔽₃`. -/
private theorem addOrderOf_boundary_preBlochSymbol_neg_one_zmod_three :
    addOrderOf (preBloch.boundary (ZMod 3) (preBlochSymbol (-1))) = 2 := by
  rw [boundary_preBlochSymbol_neg_one_zmod_three]
  refine addOrderOf_eq_prime (antisymSquare.two_nsmul_mk_self _) ?_
  rw [← antisymSquare.diag_apply, ne_eq, antisymSquare.diag_eq_zero_iff,
    ← even_iff_exists_two_nsmul, even_ofMul_iff, ← Units.isSquare_coe_iff, Units.val_neg,
    Units.val_one]
  decide

/-- The boundary `(-1) ∧ (-1)` of `[-1]` generates `antisymSquare ℤ (Additive 𝔽₃ˣ)`, because `-1`
generates `𝔽₃ˣ`. -/
private theorem mem_zmultiples_boundary_preBlochSymbol_neg_one_zmod_three
    (x : antisymSquare ℤ (Additive (ZMod 3)ˣ)) :
    x ∈ zmultiples (preBloch.boundary (ZMod 3) (preBlochSymbol (-1))) := by
  have hg : Submodule.span ℤ {ofMul (-1 : (ZMod 3)ˣ)} = ⊤ := by
    refine eq_top_iff.2 fun a _ ↦ ?_
    obtain ⟨v, rfl⟩ : ∃ v, ofMul v = a := ⟨a.toMul, ofMul_toMul a⟩
    obtain rfl | rfl := (by decide : ∀ v : (ZMod 3)ˣ, v = 1 ∨ v = -1) v
    · rw [ofMul_one]
      exact zero_mem _
    · exact Submodule.mem_span_singleton_self _
  have hx : x ∈ Submodule.span ℤ
      {antisymSquare.mk ℤ (Additive (ZMod 3)ˣ) (ofMul (-1)) (ofMul (-1))} := by
    rw [antisymSquare.span_singleton_mk_self_eq_top hg]
    exact Submodule.mem_top
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hx
  rw [boundary_preBlochSymbol_neg_one_zmod_three]
  exact mem_zmultiples_iff.2 ⟨k, hk⟩

/-- `ℤ/2 ≃+ antisymSquare ℤ (Additive 𝔽₃ˣ)`, sending `1` to the boundary `(-1) ∧ (-1)` of `[-1]`.
Since `-1` generates `𝔽₃ˣ`, the diagonal class `(-1) ∧ (-1)` generates the antisymmetric square
(`TauCeti.antisymSquare.span_singleton_mk_self_eq_top`), and it has order two. -/
noncomputable def antisymSquareZModThreeEquiv :
    ZMod 2 ≃+ antisymSquare ℤ (Additive (ZMod 3)ˣ) :=
  zmodAddEquivOfGenerator mem_zmultiples_boundary_preBlochSymbol_neg_one_zmod_three <| by
    rw [← addOrderOf_eq_card_of_forall_mem_zmultiples
      mem_zmultiples_boundary_preBlochSymbol_neg_one_zmod_three,
      addOrderOf_boundary_preBlochSymbol_neg_one_zmod_three]

@[simp]
theorem antisymSquareZModThreeEquiv_apply_one :
    antisymSquareZModThreeEquiv 1 = preBloch.boundary (ZMod 3) (preBlochSymbol (-1)) := by
  rw [antisymSquareZModThreeEquiv, zmodAddEquivOfGenerator_apply_one]

/-- `c = 2 • [-1]` in `P(𝔽₃)`: `c = [-1] + [1 - (-1)]` and `1 - (-1) = -1`. -/
theorem blochC_zmod_three : blochC (ZMod 3) = 2 • preBlochSymbol (-1 : ZMod 3) := by
  rw [blochC_eq (x := -1) (by decide) (by decide), (by decide : (1 - -1 : ZMod 3) = -1),
    two_nsmul]

/-- `B(𝔽₃) = 2 P(𝔽₃)` is generated by `c = 2 • [-1]`: the boundary of `[-1]` is the diagonal class
`(-1) ∧ (-1)`, since `1 - (-1) = -1`. It is nonzero because `-1` is not a square in `𝔽₃`, and it
is killed by two. -/
theorem blochGroup_zmod_three : blochGroup (ZMod 3) = zmultiples (blochC (ZMod 3)) := by
  rw [blochC_zmod_three]
  exact blochGroup_eq_zmultiples_nsmul zmultiples_preBlochSymbol_neg_one_zmod_three
    addOrderOf_boundary_preBlochSymbol_neg_one_zmod_three

/-- `c` has infinite order in `P(𝔽₃)`, so `B(𝔽₃)` is infinite cyclic. -/
@[simp]
theorem addOrderOf_blochC_zmod_three : addOrderOf (blochC (ZMod 3)) = 0 := by
  rw [blochC_zmod_three, addOrderOf_nsmul' _ two_ne_zero,
    addOrderOf_preBlochSymbol_neg_one_zmod_three, Nat.zero_div]

/-- `ℤ ≃+ B(𝔽₃)`, sending `1` to `c`. -/
noncomputable def blochGroupZModThreeEquiv : ℤ ≃+ blochGroup (ZMod 3) :=
  (intEquivZMultiples (addOrderOf_eq_zero_iff.1 addOrderOf_blochC_zmod_three)).trans
    (AddEquiv.addSubgroupCongr blochGroup_zmod_three.symm)

@[simp]
theorem coe_blochGroupZModThreeEquiv_apply_one :
    (blochGroupZModThreeEquiv 1 : preBloch (ZMod 3)) = blochC (ZMod 3) := by
  simp [blochGroupZModThreeEquiv]

/-- The hypothesis `4 ≤ ENat.card F` of `TauCeti.two_nsmul_preBlochInvSymbol` cannot be dropped: in
`P(𝔽₃)`, `2 • ⟨-1⟩ = 4 • [-1]`, and `[-1]` has infinite order. -/
theorem two_nsmul_preBlochInvSymbol_neg_one_zmod_three_ne_zero :
    2 • preBlochInvSymbol (-1 : ZMod 3) ≠ 0 := by
  rw [preBlochInvSymbol_neg_one, smul_smul]
  intro h
  have := addOrderOf_dvd_of_nsmul_eq_zero h
  rw [addOrderOf_preBlochSymbol_neg_one_zmod_three, zero_dvd_iff] at this
  exact absurd this (by decide)

/-- The hypothesis `4 ≤ ENat.card F` of `TauCeti.three_nsmul_blochC` cannot be dropped: in
`P(𝔽₃)`, `3 • c = 6 • [-1]` and `⟨-1⟩ = 2 • [-1]`, and `[-1]` has infinite order. -/
theorem three_nsmul_blochC_ne_preBlochInvSymbol_zmod_three :
    3 • blochC (ZMod 3) ≠ preBlochInvSymbol (-1 : ZMod 3) := by
  rw [blochC_zmod_three, preBlochInvSymbol_neg_one]
  intro h
  have h4 : 4 • preBlochSymbol (-1 : ZMod 3) = 0 := by linear_combination (norm := module) h
  have := addOrderOf_dvd_of_nsmul_eq_zero h4
  rw [addOrderOf_preBlochSymbol_neg_one_zmod_three, zero_dvd_iff] at this
  exact four_ne_zero this

end ZModThree

/-! ### Fields with four elements -/

section CardFour

variable {F : Type*} [Field F] {ω : F}

/-- For `ω ∉ {0, 1}` in a field with four elements: `ω ≠ ω²`, and the hypotheses of the
five-term relation at `(ω, ω²)` with last arguments `ω, ω², ω`, and at `(ω², ω)` with last
arguments `ω², ω, ω²`. -/
private theorem fiveTerm_hyps_of_card_eq_four (hF : Nat.card F = 4) (h0 : ω ≠ 0) (h1 : ω ≠ 1) :
    ω ≠ ω ^ 2 ∧ (ω ^ 2 ≠ 0 ∧ ω ^ 2 ≠ 1 ∧ ω * ω = ω ^ 2 ∧
      ω ^ 2 * (ω * (ω ^ 2 - 1)) = (ω - 1) * ω ^ 2 ∧ ω * (1 - ω ^ 2) = 1 - ω) ∧
    (ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 * ω ^ 2 = ω ∧
      ω * (ω ^ 2 * (ω - 1)) = (ω ^ 2 - 1) * ω ∧ ω ^ 2 * (1 - ω) = 1 - ω ^ 2) := by
  have h2 := two_eq_zero_of_natCard_eq_four hF
  have h3 := pow_three_eq_one_of_sq_add_add_one_eq_zero
    ((sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).2 ⟨h0, h1⟩)
  have hsq0 : ω ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have hsq1 : ω ^ 2 ≠ 1 := fun h ↦ h1 (by linear_combination h3 - ω * h)
  have hne : ω ≠ ω ^ 2 := fun h ↦ h1 (mul_left_cancel₀ h0 (by linear_combination -h))
  exact ⟨hne, ⟨hsq0, hsq1, by ring,
      by linear_combination (ω ^ 2 - 2) * h3 + (ω ^ 2 - 1) * h2,
      by linear_combination -h3 + (ω - 1) * h2⟩,
    ⟨h0, h1, by linear_combination ω * h3,
      by linear_combination (ω - 2) * h3 + (ω - 1) * h2,
      by linear_combination -h3 + (ω ^ 2 - 1) * h2⟩⟩

/-- In a field with four elements, `[ω²] = -[ω]` and `5 • [ω] = 0`. For `ω ∉ {0, 1}` the
five-term relations at `(ω, ω²)` and `(ω², ω)` read `3 • [ω] - 2 • [ω²] = 0` and
`3 • [ω²] - 2 • [ω] = 0`; for `ω ∈ {0, 1}` all the symbols vanish. -/
private theorem preBlochSymbol_relations_of_card_eq_four (hF : Nat.card F = 4) :
    preBlochSymbol (ω ^ 2) = -preBlochSymbol ω ∧ 5 • preBlochSymbol ω = 0 := by
  rcases eq_or_ne ω 0 with rfl | h0
  · simp
  rcases eq_or_ne ω 1 with rfl | h1
  · simp
  obtain ⟨-, h₁, h₂⟩ := fiveTerm_hyps_of_card_eq_four hF h0 h1
  have r₁ := preBlochSymbol_fiveTerm_of_mul_eq _ _ _ _ _ h₁
  have r₂ := preBlochSymbol_fiveTerm_of_mul_eq _ _ _ _ _ h₂
  exact ⟨by linear_combination (norm := module) r₁ + r₂,
    by linear_combination (norm := module) 3 • r₁ + 2 • r₂⟩

/-- For `ω ∉ {0, 1}` in a field with four elements, `[ω] ↦ 1`, `[ω²] ↦ -1` satisfies the
five-term relations at the only admissible pairs `(ω, ω²)` and `(ω², ω)`, so it defines a
homomorphism `P(F) →+ ℤ/5`. -/
private theorem exists_hom_of_card_eq_four (hF : Nat.card F = 4) (h0 : ω ≠ 0) (h1 : ω ≠ 1) :
    ∃ φ : preBloch F →+ ZMod 5, φ (preBlochSymbol ω) = 1 := by
  classical
  obtain ⟨hne, ⟨hsq0, hsq1, ha₁, hb₁, hc₁⟩, ⟨-, -, ha₂, hb₂, hc₂⟩⟩ :=
    fiveTerm_hyps_of_card_eq_four hF h0 h1
  -- The elements other than `0` and `1` are the roots `ω` and `ω²` of `X² + X + 1`.
  have hroot {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) : x = ω ∨ x = ω ^ 2 :=
    (sq_add_add_one_eq_zero_iff_eq_or_eq_sq
      ((sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).2 ⟨h0, h1⟩)).1
      ((sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).2 ⟨hx0, hx1⟩)
  let f : F → ZMod 5 := fun x ↦ if x = ω then 1 else if x = ω ^ 2 then -1 else 0
  have fω : f ω = 1 := ite_eq_left rfl
  have fω2 : f (ω ^ 2) = -1 := (ite_eq_right hne.symm).trans (ite_eq_left rfl)
  refine ⟨preBloch.lift f (fun x hx ↦ ?_) (fun x y hxy ↦ ?_), by
    rw [preBloch.lift_preBlochSymbol, fω]⟩
  · rw [mem_exceptionalUnits_iff_ne, not_and_or, not_ne_iff, not_ne_iff] at hx
    rcases hx with rfl | rfl
    · exact (ite_eq_right h0.symm).trans (ite_eq_right hsq0.symm)
    · exact (ite_eq_right h1.symm).trans (ite_eq_right hsq1.symm)
  · obtain ⟨hx0, hx1, hy0, hy1, hxy'⟩ := isFiveTermAdmissible_iff_ne.1 hxy
    rcases hroot hx0 hx1 with rfl | rfl <;> rcases hroot hy0 hy1 with rfl | rfl
    · exact absurd rfl hxy'
    · obtain ⟨ea, eb, ec⟩ := fiveTerm_arguments_eq_of_mul_eq hsq0 hsq1 ha₁ hb₁ hc₁
      rw [ea, eb, ec, fω, fω2]
      decide
    · obtain ⟨ea, eb, ec⟩ := fiveTerm_arguments_eq_of_mul_eq h0 h1 ha₂ hb₂ hc₂
      rw [ea, eb, ec, fω, fω2]
      decide
    · exact absurd rfl hxy'

/-- Over a field with four elements, every `[x]` is a multiple of `[ω]` for `ω ∉ {0, 1}`: either
`[x] = 0`, or `x` is `ω` or `ω²`, and `[ω²] = -[ω]`. -/
private theorem preBlochSymbol_mem_zmultiples_of_card_eq_four (hF : Nat.card F = 4) (h0 : ω ≠ 0)
    (h1 : ω ≠ 1) (x : F) : preBlochSymbol x ∈ zmultiples (preBlochSymbol ω) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne x 1 with rfl | hx1
  · simp
  rcases (sq_add_add_one_eq_zero_iff_eq_or_eq_sq
      ((sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).2 ⟨h0, h1⟩)).1
      ((sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).2 ⟨hx0, hx1⟩) with rfl | rfl
  · exact mem_zmultiples _
  · rw [(preBlochSymbol_relations_of_card_eq_four hF).1]
    exact neg_mem (mem_zmultiples _)

/-- Over a commutative ring `A` with four elements, `P(A)` is generated by `[ω]` for any
`ω ∉ {0, 1}`. An exceptional unit `x` makes `A` a field, in which `x` is `ω` or `ω²` and
`[ω²] = -[ω]`. The other rings with four elements, `ℤ/4`, `𝔽₂[ε]/(ε²)` and `𝔽₂ × 𝔽₂`, have no
exceptional unit, so `P(A) = 0` for them. -/
theorem zmultiples_preBlochSymbol_of_card_eq_four {A : Type*} [CommRing A] (hA : Nat.card A = 4)
    {ω : A} (h0 : ω ≠ 0) (h1 : ω ≠ 1) : zmultiples (preBlochSymbol ω) = ⊤ := by
  refine eq_top_of_forall_preBlochSymbol_mem fun x hx ↦ ?_
  -- An exceptional unit makes `A` a field.
  obtain ⟨hx, hx1⟩ := mem_exceptionalUnits.1 hx
  let _ := (isField_of_natCard_eq_four hA hx hx1).toField
  exact preBlochSymbol_mem_zmultiples_of_card_eq_four hA h0 h1 x

/-- Over a field with four elements, `[ω]` has order five for any `ω ∉ {0, 1}`. -/
theorem addOrderOf_preBlochSymbol_of_card_eq_four (hF : Nat.card F = 4) (h0 : ω ≠ 0)
    (h1 : ω ≠ 1) : addOrderOf (preBlochSymbol ω) = 5 := by
  obtain ⟨φ, hφ⟩ := exists_hom_of_card_eq_four hF h0 h1
  exact addOrderOf_eq_of_map_eq_one (preBlochSymbol_relations_of_card_eq_four hF).2 φ hφ

/-- The pre-Bloch group of a field with four elements has five elements. -/
@[simp]
theorem card_preBloch_of_card_eq_four (hF : Nat.card F = 4) : Nat.card (preBloch F) = 5 := by
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF
  obtain ⟨h0, h1⟩ := (sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).1 hω
  rw [← addOrderOf_eq_card_of_forall_mem_zmultiples
    ((eq_top_iff' _).1 (zmultiples_preBlochSymbol_of_card_eq_four hF h0 h1)),
    addOrderOf_preBlochSymbol_of_card_eq_four hF h0 h1]

/-- Over a field with four elements, the boundary of `[ω]` vanishes. For `ω ∉ {0, 1}` it is
`ω ∧ (1 - ω)`, which is killed by three because `(1 - ω)³ = 1`, and by five because
`5 • [ω] = 0`. -/
private theorem boundary_preBlochSymbol_of_card_eq_four (hF : Nat.card F = 4) :
    preBloch.boundary F (preBlochSymbol ω) = 0 := by
  rcases eq_or_ne ω 0 with rfl | h0
  · simp
  rcases eq_or_ne ω 1 with rfl | h1
  · simp
  -- `1 - ω ∉ {0, 1}` is a root of `X² + X + 1`, so a cube root of unity.
  have h3 : (1 - ω) ^ 3 = 1 := pow_three_eq_one_of_sq_add_add_one_eq_zero <|
    (sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).2
      ⟨sub_ne_zero.2 h1.symm, fun h ↦ h0 (by rwa [sub_eq_self] at h)⟩
  obtain ⟨u, hu⟩ : ∃ u : Fˣ, (u : F) = ω := ⟨Units.mk0 ω h0, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fˣ, (v : F) = 1 - ω := ⟨Units.mk0 (1 - ω) (sub_ne_zero.2 h1.symm), rfl⟩
  have hbd := preBloch.boundary_preBlochSymbol_coe (u := u) (v := v) (by rw [hu, hv]; ring)
  rw [hu] at hbd
  have h3v : 3 • ofMul v = (0 : Additive Fˣ) := by
    rw [← ofMul_pow, (Units.ext (by rw [Units.val_pow_eq_pow_val, hv, h3, Units.val_one]) :
      v ^ 3 = 1), ofMul_one]
  have h3b : 3 • preBloch.boundary F (preBlochSymbol ω) = 0 := by
    rw [hbd, ← map_nsmul (antisymSquare.mk ℤ (Additive Fˣ) (ofMul u)), h3v, map_zero]
  have h5b : 5 • preBloch.boundary F (preBlochSymbol ω) = 0 := by
    rw [← map_nsmul, (preBlochSymbol_relations_of_card_eq_four hF).2, map_zero]
  linear_combination (norm := module) 2 • h3b - h5b

/-- Over a commutative ring `A` with four elements, `B(A) = P(A)`. An exceptional unit `ω` makes
`A` a field, over which the boundary of `[ω]` vanishes; the symbols of the exceptional units
generate `P(A)`. -/
theorem blochGroup_eq_top_of_card_eq_four {A : Type*} [CommRing A] (hA : Nat.card A = 4) :
    blochGroup A = ⊤ := by
  refine eq_top_of_forall_preBlochSymbol_mem fun ω hω ↦ ?_
  -- An exceptional unit makes `A` a field.
  obtain ⟨hω, hω1⟩ := mem_exceptionalUnits.1 hω
  let _ := (isField_of_natCard_eq_four hA hω hω1).toField
  exact mem_blochGroup.2 (boundary_preBlochSymbol_of_card_eq_four hA)

/-- `ℤ/5 ≃+ P(F)` for a field `F` with four elements, sending `1` to `[ω]` for any
`ω ∉ {0, 1}`. -/
noncomputable def preBlochEquivOfCardEqFour (hF : Nat.card F = 4) (h0 : ω ≠ 0) (h1 : ω ≠ 1) :
    ZMod 5 ≃+ preBloch F :=
  zmodAddEquivOfGenerator ((eq_top_iff' _).1 (zmultiples_preBlochSymbol_of_card_eq_four hF h0 h1))
    (card_preBloch_of_card_eq_four hF)

@[simp]
theorem preBlochEquivOfCardEqFour_apply_one (hF : Nat.card F = 4) (h0 : ω ≠ 0) (h1 : ω ≠ 1) :
    preBlochEquivOfCardEqFour hF h0 h1 1 = preBlochSymbol ω := by
  rw [preBlochEquivOfCardEqFour, zmodAddEquivOfGenerator_apply_one]

/-- `ℤ/5 ≃+ B(F)` for a field `F` with four elements, sending `1` to `[ω]` for any `ω ∉ {0, 1}`:
the Bloch group is all of `P(F)`. -/
noncomputable def blochGroupEquivOfCardEqFour (hF : Nat.card F = 4) (h0 : ω ≠ 0) (h1 : ω ≠ 1) :
    ZMod 5 ≃+ blochGroup F :=
  (preBlochEquivOfCardEqFour hF h0 h1).trans
    ((AddEquiv.addSubgroupCongr (blochGroup_eq_top_of_card_eq_four hF)).trans
      AddSubgroup.topEquiv).symm

@[simp]
theorem coe_blochGroupEquivOfCardEqFour_apply_one (hF : Nat.card F = 4) (h0 : ω ≠ 0)
    (h1 : ω ≠ 1) : (blochGroupEquivOfCardEqFour hF h0 h1 1 : preBloch F) = preBlochSymbol ω := by
  simp [blochGroupEquivOfCardEqFour]

end CardFour

/-! ### The field with five elements -/

section ZModFive

local instance fact_prime_five_blochSmallField : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `[-1] = 0` in `P(𝔽₅)`: the five-term relation at `(2, 3)` reads `[4] = 0`. -/
@[simp]
theorem preBlochSymbol_neg_one_zmod_five : preBlochSymbol (-1 : ZMod 5) = 0 := by
  rw [(by decide : (-1 : ZMod 5) = 4)]
  linear_combination (norm := module)
    preBlochSymbol_fiveTerm_of_mul_eq (2 : ZMod 5) 3 4 2 3 (by decide)

/-- `[2] = 2 • [3]` in `P(𝔽₅)`: the five-term relation at `(3, 4)` reads `2 • [3] - [2] = 0`. -/
theorem preBlochSymbol_two_zmod_five : preBlochSymbol (2 : ZMod 5) = 2 • preBlochSymbol 3 := by
  linear_combination (norm := module)
    -preBlochSymbol_fiveTerm_of_mul_eq (3 : ZMod 5) 4 3 2 4 (by decide)

/-- `6 • [3] = 0` in `P(𝔽₅)`: the five-term relation at `(2, 4)` reads `3 • [2] - 2 • [4] = 0`. -/
private theorem six_nsmul_preBlochSymbol_three_zmod_five :
    6 • preBlochSymbol (3 : ZMod 5) = 0 := by
  have h4 := preBlochSymbol_neg_one_zmod_five
  rw [(by decide : (-1 : ZMod 5) = 4)] at h4
  linear_combination (norm := module)
    preBlochSymbol_fiveTerm_of_mul_eq (2 : ZMod 5) 4 2 4 2 (by decide) + 2 • h4 -
      3 • preBlochSymbol_two_zmod_five

/-- `P(𝔽₅)` is generated by `[3]`: `[2] = 2 • [3]` and `[4] = [-1] = 0`. -/
theorem zmultiples_preBlochSymbol_three_zmod_five :
    zmultiples (preBlochSymbol (3 : ZMod 5)) = ⊤ := by
  refine eq_top_of_forall_preBlochSymbol_mem fun x hx ↦ ?_
  obtain rfl | rfl | rfl : x = 2 ∨ x = 3 ∨ x = 4 :=
    (by decide : ∀ x : ZMod 5, x ≠ 0 ∧ x ≠ 1 → x = 2 ∨ x = 3 ∨ x = 4) x
      (mem_exceptionalUnits_iff_ne.1 hx)
  · rw [preBlochSymbol_two_zmod_five]
    exact nsmul_mem (mem_zmultiples _) 2
  · exact mem_zmultiples _
  · rw [(by decide : (4 : ZMod 5) = -1), preBlochSymbol_neg_one_zmod_five]
    exact zero_mem _

/-- `[3]` has order six in `P(𝔽₅)`. For the lower bound, the table `[2] ↦ 2`, `[3] ↦ 1`,
`[4] ↦ 0` satisfies every five-term relation, so it defines a homomorphism `P(𝔽₅) →+ ℤ/6`. -/
@[simp]
theorem addOrderOf_preBlochSymbol_three_zmod_five :
    addOrderOf (preBlochSymbol (3 : ZMod 5)) = 6 := by
  obtain ⟨φ, hφ⟩ := preBloch.exists_addMonoidHom_apply_preBlochSymbol_eq
    (fun x : ZMod 5 ↦ (![0, 0, 2, 1, 0] : Fin 5 → ZMod 6) ⟨x.val, x.val_lt⟩) (· ^ 3)
    (by decide) rfl rfl (by decide)
  exact addOrderOf_eq_of_map_eq_one six_nsmul_preBlochSymbol_three_zmod_five φ (hφ 3)

/-- `P(𝔽₅)` has six elements. -/
@[simp]
theorem card_preBloch_zmod_five : Nat.card (preBloch (ZMod 5)) = 6 := by
  rw [← addOrderOf_eq_card_of_forall_mem_zmultiples
    ((eq_top_iff' _).1 zmultiples_preBlochSymbol_three_zmod_five),
    addOrderOf_preBlochSymbol_three_zmod_five]

/-- `c = [2]` in `P(𝔽₅)`: `c = [2] + [1 - 2]`, and `[1 - 2] = [-1] = 0`. -/
theorem blochC_zmod_five : blochC (ZMod 5) = preBlochSymbol 2 := by
  rw [blochC_eq (x := 2) (by decide) (by decide), (by decide : (1 - 2 : ZMod 5) = -1),
    preBlochSymbol_neg_one_zmod_five, add_zero]

/-- The boundary of `[3]` in `P(𝔽₅)` is the diagonal class `3 ∧ 3`, since `1 - 3 = 3`. It has order
two: it is killed by two, and it is nonzero because `3` is not a square in `𝔽₅`. -/
private theorem addOrderOf_boundary_preBlochSymbol_three_zmod_five :
    addOrderOf (preBloch.boundary (ZMod 5) (preBlochSymbol 3)) = 2 := by
  obtain ⟨u, hu⟩ : ∃ u : (ZMod 5)ˣ, (u : ZMod 5) = 3 := ⟨⟨3, 2, by decide, by decide⟩, rfl⟩
  have hbd := preBloch.boundary_preBlochSymbol_coe (u := u) (v := u) (by rw [hu]; decide)
  rw [hu] at hbd
  rw [hbd]
  refine addOrderOf_eq_prime (antisymSquare.two_nsmul_mk_self _) ?_
  rw [← antisymSquare.diag_apply, ne_eq, antisymSquare.diag_eq_zero_iff,
    ← even_iff_exists_two_nsmul, even_ofMul_iff, ← Units.isSquare_coe_iff, hu]
  decide

/-- `[3] ∉ B(𝔽₅)`: its boundary `3 ∧ 3` is nonzero. The boundary into the exterior square, which
kills `3 ∧ 3`, would not detect this. -/
theorem preBlochSymbol_three_notMem_blochGroup_zmod_five :
    preBlochSymbol (3 : ZMod 5) ∉ blochGroup (ZMod 5) := fun h ↦ by
  have := addOrderOf_boundary_preBlochSymbol_three_zmod_five
  rw [mem_blochGroup.1 h, addOrderOf_zero] at this
  exact absurd this (by decide)

/-- `B(𝔽₅)` is generated by `c = [2] = 2 • [3]`: the boundary of `[3]` is the diagonal class
`3 ∧ 3`, since `1 - 3 = 3`. It is nonzero because `3` is not a square in `𝔽₅`, and it is killed
by two. -/
theorem blochGroup_zmod_five : blochGroup (ZMod 5) = zmultiples (blochC (ZMod 5)) := by
  rw [blochC_zmod_five, preBlochSymbol_two_zmod_five]
  exact blochGroup_eq_zmultiples_nsmul zmultiples_preBlochSymbol_three_zmod_five
    addOrderOf_boundary_preBlochSymbol_three_zmod_five

/-- `c` has order three in `P(𝔽₅)`, so `B(𝔽₅)` is cyclic of order three. -/
@[simp]
theorem addOrderOf_blochC_zmod_five : addOrderOf (blochC (ZMod 5)) = 3 := by
  have h := addOrderOf_preBlochSymbol_three_zmod_five
  rw [blochC_zmod_five, preBlochSymbol_two_zmod_five, addOrderOf_nsmul_of_dvd two_ne_zero ⟨3, h⟩,
    h]

/-- `ℤ/6 ≃+ P(𝔽₅)`, sending `1` to `[3]`. -/
noncomputable def preBlochZModFiveEquiv : ZMod 6 ≃+ preBloch (ZMod 5) :=
  zmodAddEquivOfGenerator ((eq_top_iff' _).1 zmultiples_preBlochSymbol_three_zmod_five)
    card_preBloch_zmod_five

/-- `P(𝔽₅)` is cyclic. -/
instance : IsAddCyclic (preBloch (ZMod 5)) :=
  isAddCyclic_of_surjective _ preBlochZModFiveEquiv.surjective

@[simp]
theorem preBlochZModFiveEquiv_apply_one :
    preBlochZModFiveEquiv 1 = preBlochSymbol (3 : ZMod 5) := by
  rw [preBlochZModFiveEquiv, zmodAddEquivOfGenerator_apply_one]

/-- `ℤ/3 ≃+ B(𝔽₅)`, sending `1` to `c`. -/
noncomputable def blochGroupZModFiveEquiv : ZMod 3 ≃+ blochGroup (ZMod 5) :=
  (zmodEquivZMultiples addOrderOf_blochC_zmod_five).trans
    (AddEquiv.addSubgroupCongr blochGroup_zmod_five.symm)

@[simp]
theorem coe_blochGroupZModFiveEquiv_apply_one :
    (blochGroupZModFiveEquiv 1 : preBloch (ZMod 5)) = blochC (ZMod 5) := by
  simp [blochGroupZModFiveEquiv]

end ZModFive

/-! ### The field with seven elements -/

section ZModSeven

local instance fact_prime_seven_blochSmallField : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- In `P(𝔽₇)`: `[2] = [6] = 2 • [3]`, `[4] = -(2 • [3])`, `[5] = 3 • [3]` and `8 • [3] = 0`,
from the five-term relations at `(2, 6)`, `(4, 5)`, `(6, 3)`, `(2, 3)` and `(3, 4)`. -/
private theorem preBlochSymbol_relations_zmod_seven :
    preBlochSymbol (2 : ZMod 7) = 2 • preBlochSymbol 3 ∧
      preBlochSymbol (4 : ZMod 7) = -(2 • preBlochSymbol 3) ∧
      preBlochSymbol (5 : ZMod 7) = 3 • preBlochSymbol 3 ∧
      preBlochSymbol (6 : ZMod 7) = 2 • preBlochSymbol 3 ∧ 8 • preBlochSymbol (3 : ZMod 7) = 0 := by
  have h26 := preBlochSymbol_fiveTerm_of_mul_eq (2 : ZMod 7) 6 3 2 3 (by decide)
  have h45 := preBlochSymbol_fiveTerm_of_mul_eq (4 : ZMod 7) 5 3 4 6 (by decide)
  have h63 := preBlochSymbol_fiveTerm_of_mul_eq (6 : ZMod 7) 3 4 3 6 (by decide)
  have h23 := preBlochSymbol_fiveTerm_of_mul_eq (2 : ZMod 7) 3 5 6 4 (by decide)
  have h34 := preBlochSymbol_fiveTerm_of_mul_eq (3 : ZMod 7) 4 6 4 3 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := module) h23 + h45 - h63 - 2 • h26
  · linear_combination (norm := module) h63 + 2 • h26
  · linear_combination (norm := module) -h45 - h26
  · linear_combination (norm := module) -h26
  · linear_combination (norm := module) h34 + 2 • h63 + 5 • h26

/-- `[-1] = 2 • [3]` in `P(𝔽₇)`: the five-term relation at `(2, 6)` reads `2 • [3] - [6] = 0`. -/
theorem preBlochSymbol_neg_one_zmod_seven :
    preBlochSymbol (-1 : ZMod 7) = 2 • preBlochSymbol 3 := by
  rw [(by decide : (-1 : ZMod 7) = 6)]
  exact preBlochSymbol_relations_zmod_seven.2.2.2.1

/-- `P(𝔽₇)` is generated by `[3]`: `[2] = [6] = 2 • [3]`, `[4] = -(2 • [3])` and
`[5] = 3 • [3]`. -/
theorem zmultiples_preBlochSymbol_three_zmod_seven :
    zmultiples (preBlochSymbol (3 : ZMod 7)) = ⊤ := by
  obtain ⟨h2, h4, h5, h6, -⟩ := preBlochSymbol_relations_zmod_seven
  refine eq_top_of_forall_preBlochSymbol_mem fun x hx ↦ ?_
  obtain rfl | rfl | rfl | rfl | rfl : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 :=
    (by decide : ∀ x : ZMod 7, x ≠ 0 ∧ x ≠ 1 → x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6) x
      (mem_exceptionalUnits_iff_ne.1 hx)
  · exact h2 ▸ nsmul_mem (mem_zmultiples _) 2
  · exact mem_zmultiples _
  · exact h4 ▸ neg_mem (nsmul_mem (mem_zmultiples _) 2)
  · exact h5 ▸ nsmul_mem (mem_zmultiples _) 3
  · exact h6 ▸ nsmul_mem (mem_zmultiples _) 2

/-- `[3]` has order eight in `P(𝔽₇)`. For the lower bound, the table `[2] ↦ 2`, `[3] ↦ 1`,
`[4] ↦ 6`, `[5] ↦ 3`, `[6] ↦ 2` satisfies every five-term relation, so it defines a homomorphism
`P(𝔽₇) →+ ℤ/8`. -/
@[simp]
theorem addOrderOf_preBlochSymbol_three_zmod_seven :
    addOrderOf (preBlochSymbol (3 : ZMod 7)) = 8 := by
  obtain ⟨φ, hφ⟩ := preBloch.exists_addMonoidHom_apply_preBlochSymbol_eq
    (fun x : ZMod 7 ↦ (![0, 0, 2, 1, 6, 3, 2] : Fin 7 → ZMod 8) ⟨x.val, x.val_lt⟩) (· ^ 5)
    (by decide) rfl rfl (by decide)
  exact addOrderOf_eq_of_map_eq_one preBlochSymbol_relations_zmod_seven.2.2.2.2 φ (hφ 3)

/-- `P(𝔽₇)` has eight elements. -/
@[simp]
theorem card_preBloch_zmod_seven : Nat.card (preBloch (ZMod 7)) = 8 := by
  rw [← addOrderOf_eq_card_of_forall_mem_zmultiples
    ((eq_top_iff' _).1 zmultiples_preBlochSymbol_three_zmod_seven),
    addOrderOf_preBlochSymbol_three_zmod_seven]

/-- `c = 2 • [-1]` in `P(𝔽₇)`: `c = [2] + [1 - 2] = [2] + [-1]`, and `[2] = [-1]`. -/
theorem blochC_zmod_seven : blochC (ZMod 7) = 2 • preBlochSymbol (-1 : ZMod 7) := by
  rw [blochC_eq (x := 2) (by decide) (by decide), (by decide : (1 - 2 : ZMod 7) = -1), two_nsmul,
    preBlochSymbol_neg_one_zmod_seven, preBlochSymbol_relations_zmod_seven.1]

/-- `B(𝔽₇)` is generated by `[-1] = 2 • [3]`: the boundary of `[3]` is `3 ∧ 5 = -(3 ∧ 3)`, since
`1 - 3 = 5 = 3⁻¹`. It is nonzero because `3` is not a square in `𝔽₇`, and it is killed by two. -/
theorem blochGroup_zmod_seven :
    blochGroup (ZMod 7) = zmultiples (preBlochSymbol (-1 : ZMod 7)) := by
  obtain ⟨u, hu, hu'⟩ : ∃ u : (ZMod 7)ˣ, (u : ZMod 7) = 3 ∧ ((u⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 5 :=
    ⟨⟨3, 5, by decide, by decide⟩, rfl, rfl⟩
  have hbd := preBloch.boundary_preBlochSymbol_coe (u := u) (v := u⁻¹) (by rw [hu, hu']; decide)
  rw [ofMul_inv, map_neg, hu] at hbd
  rw [preBlochSymbol_neg_one_zmod_seven]
  refine blochGroup_eq_zmultiples_nsmul zmultiples_preBlochSymbol_three_zmod_seven
    (addOrderOf_eq_prime ?_ ?_) <;> rw [hbd]
  · rw [smul_neg, antisymSquare.two_nsmul_mk_self, neg_zero]
  · rw [neg_ne_zero, ← antisymSquare.diag_apply, ne_eq, antisymSquare.diag_eq_zero_iff,
      ← even_iff_exists_two_nsmul, even_ofMul_iff, ← Units.isSquare_coe_iff, hu]
    decide

/-- `[-1]` has order four in `P(𝔽₇)`, so `B(𝔽₇)` is cyclic of order four. -/
@[simp]
theorem addOrderOf_preBlochSymbol_neg_one_zmod_seven :
    addOrderOf (preBlochSymbol (-1 : ZMod 7)) = 4 := by
  have h := addOrderOf_preBlochSymbol_three_zmod_seven
  rw [preBlochSymbol_neg_one_zmod_seven, addOrderOf_nsmul_of_dvd two_ne_zero ⟨4, h⟩, h]

/-- `c = 2 • [-1]` has order two in `P(𝔽₇)`. -/
@[simp]
theorem addOrderOf_blochC_zmod_seven : addOrderOf (blochC (ZMod 7)) = 2 := by
  have h := addOrderOf_preBlochSymbol_neg_one_zmod_seven
  rw [blochC_zmod_seven, addOrderOf_nsmul_of_dvd two_ne_zero ⟨2, h⟩, h]

/-- Over `𝔽₇` the inversion symbol `⟨-1⟩ = 2 • [-1]` is the universal torsion class `c`. -/
theorem preBlochInvSymbol_neg_one_zmod_seven :
    preBlochInvSymbol (-1 : ZMod 7) = blochC (ZMod 7) := by
  rw [preBlochInvSymbol_neg_one, blochC_zmod_seven]

/-- The inversion symbol `⟨-1⟩` is nonzero over `𝔽₇`: it is `c`, of order two. -/
theorem preBlochInvSymbol_neg_one_zmod_seven_ne_zero :
    preBlochInvSymbol (-1 : ZMod 7) ≠ 0 := by
  rw [preBlochInvSymbol_neg_one_zmod_seven, ne_eq, ← AddMonoid.addOrderOf_eq_one_iff,
    addOrderOf_blochC_zmod_seven]
  decide

/-- `c = 2 • [4]` in `P(𝔽₇)`: `c = [4] + [1 - 4]`, and `1 - 4 = 4`. -/
theorem blochC_zmod_seven_eq_two_nsmul_preBlochSymbol_four :
    blochC (ZMod 7) = 2 • preBlochSymbol (4 : ZMod 7) := by
  rw [blochC_eq (x := 4) (by decide) (by decide), (by decide : (1 - 4 : ZMod 7) = 4), two_nsmul]

/-- `ℤ/8 ≃+ P(𝔽₇)`, sending `1` to `[3]`. -/
noncomputable def preBlochZModSevenEquiv : ZMod 8 ≃+ preBloch (ZMod 7) :=
  zmodAddEquivOfGenerator ((eq_top_iff' _).1 zmultiples_preBlochSymbol_three_zmod_seven)
    card_preBloch_zmod_seven

/-- `P(𝔽₇)` is cyclic. -/
instance : IsAddCyclic (preBloch (ZMod 7)) :=
  isAddCyclic_of_surjective _ preBlochZModSevenEquiv.surjective

@[simp]
theorem preBlochZModSevenEquiv_apply_one :
    preBlochZModSevenEquiv 1 = preBlochSymbol (3 : ZMod 7) := by
  rw [preBlochZModSevenEquiv, zmodAddEquivOfGenerator_apply_one]

/-- `ℤ/4 ≃+ B(𝔽₇)`, sending `1` to `[-1]`. -/
noncomputable def blochGroupZModSevenEquiv : ZMod 4 ≃+ blochGroup (ZMod 7) :=
  (zmodEquivZMultiples addOrderOf_preBlochSymbol_neg_one_zmod_seven).trans
    (AddEquiv.addSubgroupCongr blochGroup_zmod_seven.symm)

@[simp]
theorem coe_blochGroupZModSevenEquiv_apply_one :
    (blochGroupZModSevenEquiv 1 : preBloch (ZMod 7)) = preBlochSymbol (-1 : ZMod 7) := by
  simp [blochGroupZModSevenEquiv]

end ZModSeven

/-! ### The field with eleven elements -/

section ZModEleven

local instance fact_prime_eleven_blochSmallField : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩

/-- In `P(𝔽₁₁)`, the symbols `[3]`, `[6]`, `[7]`, `[8]` and `[10]` as multiples of `[2]`. -/
private theorem preBlochSymbol_relations_zmod_eleven :
    preBlochSymbol (3 : ZMod 11) = 4 • preBlochSymbol 2 ∧
      preBlochSymbol (6 : ZMod 11) = 5 • preBlochSymbol 2 ∧
      preBlochSymbol (7 : ZMod 11) = 4 • preBlochSymbol 2 ∧
      preBlochSymbol (8 : ZMod 11) = 2 • preBlochSymbol 2 ∧
      preBlochSymbol (10 : ZMod 11) = -(3 • preBlochSymbol 2) := by
  have h23 := preBlochSymbol_fiveTerm_of_mul_eq (2 : ZMod 11) 3 7 9 6 (by decide)
  have h24 := preBlochSymbol_fiveTerm_of_mul_eq (2 : ZMod 11) 4 2 8 4 (by decide)
  have h26 := preBlochSymbol_fiveTerm_of_mul_eq (2 : ZMod 11) 6 3 5 9 (by decide)
  have h27 := preBlochSymbol_fiveTerm_of_mul_eq (2 : ZMod 11) 7 9 7 2 (by decide)
  have h210 := preBlochSymbol_fiveTerm_of_mul_eq (2 : ZMod 11) 10 5 3 5 (by decide)
  have h36 := preBlochSymbol_fiveTerm_of_mul_eq (3 : ZMod 11) 6 2 3 7 (by decide)
  have h510 := preBlochSymbol_fiveTerm_of_mul_eq (5 : ZMod 11) 10 2 7 9 (by decide)
  have h67 := preBlochSymbol_fiveTerm_of_mul_eq (6 : ZMod 11) 7 3 8 10 (by decide)
  have h85 := preBlochSymbol_fiveTerm_of_mul_eq (8 : ZMod 11) 5 2 9 10 (by decide)
  have h86 := preBlochSymbol_fiveTerm_of_mul_eq (8 : ZMod 11) 6 9 6 8 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := module) -h23 - h27 - h36
  · linear_combination (norm := module) -h24 - h26 - h210 - h85
  · linear_combination (norm := module) -h24 - h510 - h85
  · linear_combination (norm := module) -h24
  · linear_combination (norm := module) h23 + h24 + h67 + h86

/-- In `P(𝔽₁₁)`, the symbols `[4]`, `[5]` and `[9]` as multiples of `[2]`, and `12 • [2] = 0`. -/
private theorem preBlochSymbol_relations_zmod_eleven' :
    preBlochSymbol (4 : ZMod 11) = -(4 • preBlochSymbol 2) ∧
      preBlochSymbol (5 : ZMod 11) = -(6 • preBlochSymbol 2) ∧
      preBlochSymbol (9 : ZMod 11) = 6 • preBlochSymbol 2 ∧
      12 • preBlochSymbol (2 : ZMod 11) = 0 := by
  obtain ⟨h3, h6, h7, h8, h10⟩ := preBlochSymbol_relations_zmod_eleven
  have h23 := preBlochSymbol_fiveTerm_of_mul_eq (2 : ZMod 11) 3 7 9 6 (by decide)
  have h28 := preBlochSymbol_fiveTerm_of_mul_eq (2 : ZMod 11) 8 4 10 8 (by decide)
  have h68 := preBlochSymbol_fiveTerm_of_mul_eq (6 : ZMod 11) 8 5 2 7 (by decide)
  have h79 := preBlochSymbol_fiveTerm_of_mul_eq (7 : ZMod 11) 9 6 10 9 (by decide)
  rw [h3, h7, h6] at h23
  rw [h8, h10] at h28
  rw [h6, h8, h7] at h68
  rw [h7, h6, h10] at h79
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (norm := module) h28
  · linear_combination (norm := module) h68
  · linear_combination (norm := module) -h23
  · linear_combination (norm := module) h79

/-- `P(𝔽₁₁)` is generated by `[2]`. -/
theorem zmultiples_preBlochSymbol_two_zmod_eleven :
    zmultiples (preBlochSymbol (2 : ZMod 11)) = ⊤ := by
  obtain ⟨h3, h6, h7, h8, h10⟩ := preBlochSymbol_relations_zmod_eleven
  obtain ⟨h4, h5, h9, -⟩ := preBlochSymbol_relations_zmod_eleven'
  refine eq_top_of_forall_preBlochSymbol_mem fun x hx ↦ ?_
  have hg := mem_zmultiples (preBlochSymbol (2 : ZMod 11))
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 :=
    (by decide : ∀ x : ZMod 11, x ≠ 0 ∧ x ≠ 1 →
      x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10) x
      (mem_exceptionalUnits_iff_ne.1 hx)
  · exact hg
  · exact h3 ▸ nsmul_mem hg 4
  · exact h4 ▸ neg_mem (nsmul_mem hg 4)
  · exact h5 ▸ neg_mem (nsmul_mem hg 6)
  · exact h6 ▸ nsmul_mem hg 5
  · exact h7 ▸ nsmul_mem hg 4
  · exact h8 ▸ nsmul_mem hg 2
  · exact h9 ▸ nsmul_mem hg 6
  · exact h10 ▸ neg_mem (nsmul_mem hg 3)

/-- `[2]` has order twelve in `P(𝔽₁₁)`. For the lower bound, the table of the multiples of `[2]`
satisfies every five-term relation in `ℤ/12`, so it defines a homomorphism `P(𝔽₁₁) →+ ℤ/12`. -/
@[simp]
theorem addOrderOf_preBlochSymbol_two_zmod_eleven :
    addOrderOf (preBlochSymbol (2 : ZMod 11)) = 12 := by
  obtain ⟨φ, hφ⟩ := preBloch.exists_addMonoidHom_apply_preBlochSymbol_eq
    (fun x : ZMod 11 ↦ (![0, 0, 1, 4, 8, 6, 5, 4, 2, 6, 9] : Fin 11 → ZMod 12) ⟨x.val, x.val_lt⟩)
    (· ^ 9) (by decide) rfl rfl (by decide)
  exact addOrderOf_eq_of_map_eq_one preBlochSymbol_relations_zmod_eleven'.2.2.2 φ (hφ 2)

/-- `P(𝔽₁₁)` has twelve elements. -/
@[simp]
theorem card_preBloch_zmod_eleven : Nat.card (preBloch (ZMod 11)) = 12 := by
  rw [← addOrderOf_eq_card_of_forall_mem_zmultiples
    ((eq_top_iff' _).1 zmultiples_preBlochSymbol_two_zmod_eleven),
    addOrderOf_preBlochSymbol_two_zmod_eleven]

/-- `c = -(2 • [2])` in `P(𝔽₁₁)`: `c = [2] + [1 - 2] = [2] + [10]`, and `[10] = -(3 • [2])`. -/
theorem blochC_zmod_eleven : blochC (ZMod 11) = -(2 • preBlochSymbol (2 : ZMod 11)) := by
  rw [blochC_eq (x := 2) (by decide) (by decide), (by decide : (1 - 2 : ZMod 11) = 10),
    preBlochSymbol_relations_zmod_eleven.2.2.2.2]
  module

/-- `B(𝔽₁₁)` is generated by `c = -(2 • [2])`: the boundary of `[2]` is `2 ∧ (-1) = 5 • (2 ∧ 2)`,
since `-1 = 2 ^ 5`. It is nonzero because `2` is not a square in `𝔽₁₁`, and it is killed by two. -/
theorem blochGroup_zmod_eleven : blochGroup (ZMod 11) = zmultiples (blochC (ZMod 11)) := by
  obtain ⟨u, hu⟩ : ∃ u : (ZMod 11)ˣ, (u : ZMod 11) = 2 := ⟨⟨2, 6, by decide, by decide⟩, rfl⟩
  have h2 := antisymSquare.two_nsmul_mk_self (R := ℤ) (ofMul u)
  have hbd := preBloch.boundary_preBlochSymbol_coe (u := u) (v := u ^ 5)
    (by rw [Units.val_pow_eq_pow_val, hu]; decide)
  rw [ofMul_pow, map_nsmul, hu] at hbd
  replace hbd : preBloch.boundary (ZMod 11) (preBlochSymbol 2) =
      antisymSquare.mk ℤ _ (ofMul u) (ofMul u) := by
    linear_combination (norm := module) hbd + 2 • h2
  rw [blochC_zmod_eleven, zmultiples_neg]
  refine blochGroup_eq_zmultiples_nsmul zmultiples_preBlochSymbol_two_zmod_eleven
    (addOrderOf_eq_prime ?_ ?_) <;> rw [hbd]
  · exact h2
  · rw [← antisymSquare.diag_apply, ne_eq, antisymSquare.diag_eq_zero_iff,
      ← even_iff_exists_two_nsmul, even_ofMul_iff, ← Units.isSquare_coe_iff, hu]
    decide

/-- `c` has order six in `P(𝔽₁₁)`, so `B(𝔽₁₁)` is cyclic of order six. -/
@[simp]
theorem addOrderOf_blochC_zmod_eleven : addOrderOf (blochC (ZMod 11)) = 6 := by
  have h := addOrderOf_preBlochSymbol_two_zmod_eleven
  rw [blochC_zmod_eleven, addOrderOf_neg, addOrderOf_nsmul_of_dvd two_ne_zero ⟨6, h⟩, h]

/-- The inversion symbol `⟨-1⟩` is nonzero over `𝔽₁₁`: it is `3 • c`, and `c` has order six. -/
theorem preBlochInvSymbol_neg_one_zmod_eleven_ne_zero :
    preBlochInvSymbol (-1 : ZMod 11) ≠ 0 := by
  rw [← three_nsmul_blochC (by norm_num), ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero,
    addOrderOf_blochC_zmod_eleven]
  decide

/-- `ℤ/12 ≃+ P(𝔽₁₁)`, sending `1` to `[2]`. -/
noncomputable def preBlochZModElevenEquiv : ZMod 12 ≃+ preBloch (ZMod 11) :=
  zmodAddEquivOfGenerator ((eq_top_iff' _).1 zmultiples_preBlochSymbol_two_zmod_eleven)
    card_preBloch_zmod_eleven

/-- `P(𝔽₁₁)` is cyclic. -/
instance : IsAddCyclic (preBloch (ZMod 11)) :=
  isAddCyclic_of_surjective _ preBlochZModElevenEquiv.surjective

@[simp]
theorem preBlochZModElevenEquiv_apply_one :
    preBlochZModElevenEquiv 1 = preBlochSymbol (2 : ZMod 11) := by
  rw [preBlochZModElevenEquiv, zmodAddEquivOfGenerator_apply_one]

/-- `ℤ/6 ≃+ B(𝔽₁₁)`, sending `1` to `c`. -/
noncomputable def blochGroupZModElevenEquiv : ZMod 6 ≃+ blochGroup (ZMod 11) :=
  (zmodEquivZMultiples addOrderOf_blochC_zmod_eleven).trans
    (AddEquiv.addSubgroupCongr blochGroup_zmod_eleven.symm)

@[simp]
theorem coe_blochGroupZModElevenEquiv_apply_one :
    (blochGroupZModElevenEquiv 1 : preBloch (ZMod 11)) = blochC (ZMod 11) := by
  simp [blochGroupZModElevenEquiv]

end ZModEleven

end TauCeti
