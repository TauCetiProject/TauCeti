/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.InversionSymbol
public import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Pre-Bloch and Bloch groups of small finite fields

This file computes the pre-Bloch group `P(F)` and the Bloch group `B(F)` of the fields with two,
three, four, five and seven elements directly from the presentation of `P(F)`. These are the cases
that the general results for fields with at least four elements leave open or that serve as test
cases for them.

* `𝔽₂` has no exceptional unit, so `P(𝔽₂) = B(𝔽₂) = 0`.
* Over `𝔽₃` there is no admissible pair, so `P(𝔽₃)` is infinite cyclic on `[-1]`. Its boundary is
  the nonzero diagonal class `(-1) ∧ (-1)`, which is killed by two, so `B(𝔽₃) = 2 P(𝔽₃)` is
  infinite cyclic on `c = 2 • [-1] = ⟨-1⟩`. Here `3 • c ≠ ⟨-1⟩`, so the hypothesis
  `4 ≤ ENat.card F` of `TauCeti.three_nsmul_blochC` cannot be dropped.
* For a field `F` with four elements and either `ω ∉ {0, 1}`, `P(F)` is cyclic of order five on
  `[ω]`, with `[ω²] = -[ω]`, and `B(F) = P(F)`.
* `P(𝔽₅)` is cyclic of order six on `[3]`, with `[2] = 2 • [3]` and `[4] = [-1] = 0`, and `B(𝔽₅)`
  is cyclic of order three on `c = [2]`.
* `P(𝔽₇)` is cyclic of order eight on `[3]`, with `[-1] = 2 • [3]`, and `B(𝔽₇)` is cyclic of order
  four on `[-1]`, with `c = 2 • [-1] = 2 • [4]`.

In each case the upper bound comes from finitely many five-term relations. Their arguments are
checked by `decide` over `𝔽₅` and `𝔽₇`, and with `linear_combination` from `2 = 0` and `ω³ = 1`
over a field with four elements. The lower bound comes from a table of values in `ℤ`, `ℤ/5`,
`ℤ/6` or `ℤ/8` that satisfies every five-term relation. Over `𝔽_p` the inverses in the relation
can be computed as `(p - 2)`-th powers, so this is again a finite check. Over a field with four
elements the only pairs to check are `(ω, ω²)` and `(ω², ω)`. The Bloch group is the kernel of
the boundary. Over `𝔽₃`, `𝔽₅` and `𝔽₇` the boundary of the generator is a diagonal class `u ∧ u`
with `u` not a square, which is nonzero and killed by two. Over a field with four elements it is
killed by both three and five, so it is zero.

With `zmodAddEquivOfGenerator`, the generation and cardinality statements give isomorphisms
`ℤ/5 ≃+ P(F)` for `F` with four elements, sending `1` to `[ω]`, and `ℤ/6 ≃+ P(𝔽₅)` and
`ℤ/8 ≃+ P(𝔽₇)`, sending `1` to `[3]`. That `P(𝔽₃)` is infinite cyclic is also an example at the
end of `TauCeti.RingTheory.BlochGroup.PreBloch`, read off from its presentation as a free abelian
group.

## Main results

* The `Subsingleton (preBloch (ZMod 2))` instance and `TauCeti.blochGroup_zmod_two`:
  `P(𝔽₂) = B(𝔽₂) = 0`.
* `TauCeti.blochGroup_zmod_three`, `TauCeti.addOrderOf_blochC_zmod_three`: `B(𝔽₃)` is infinite
  cyclic on `c`.
* `TauCeti.three_nsmul_blochC_ne_preBlochInvSymbol_zmod_three`: `3 • c ≠ ⟨-1⟩` in `P(𝔽₃)`.
* `TauCeti.zmultiples_preBlochSymbol_of_card_eq_four`,
  `TauCeti.addOrderOf_preBlochSymbol_of_card_eq_four`, `TauCeti.card_preBloch_of_card_eq_four`:
  over a field with four elements, `P(F)` is cyclic of order five on `[ω]` for `ω ∉ {0, 1}`.
* `TauCeti.blochGroup_eq_top_of_card_eq_four`: over a field with four elements, `B(F) = P(F)`.
* `TauCeti.zmultiples_preBlochSymbol_three_zmod_five`,
  `TauCeti.addOrderOf_preBlochSymbol_three_zmod_five`: `P(𝔽₅)` is cyclic of order six on `[3]`.
* `TauCeti.blochGroup_zmod_five`, `TauCeti.addOrderOf_blochC_zmod_five`: `B(𝔽₅)` is cyclic of
  order three on `c = [2]`.
* `TauCeti.zmultiples_preBlochSymbol_three_zmod_seven`,
  `TauCeti.addOrderOf_preBlochSymbol_three_zmod_seven`: `P(𝔽₇)` is cyclic of order eight on `[3]`.
* `TauCeti.blochGroup_zmod_seven`, `TauCeti.addOrderOf_preBlochSymbol_neg_one_zmod_seven`: `B(𝔽₇)`
  is cyclic of order four on `[-1]`.

## References

* C. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics **145**, AMS, 2013, Chapter VI, Example 5.1.1 and Exercise 5.3.
-/

public section

open AddSubgroup Additive
open scoped Ring

namespace TauCeti

/-! ### Tools for the computations -/

/-- Over a field, the last three arguments `y/x`, `(1 - x⁻¹)/(1 - y⁻¹)` and `(1 - x)/(1 - y)` of
the five-term relation at `(x, y)` are the solutions `a`, `b`, `c` of equations without
inverses. -/
private theorem fiveTerm_args_eq {F : Type*} [Field F] {x y a b c : F} (hy0 : y ≠ 0)
    (hy1 : y ≠ 1) (ha : a * x = y) (hb : b * (x * (y - 1)) = (x - 1) * y)
    (hc : c * (1 - y) = 1 - x) :
    y * x⁻¹ʳ = a ∧ (1 - x⁻¹ʳ) * (1 - y⁻¹ʳ)⁻¹ʳ = b ∧ (1 - x) * (1 - y)⁻¹ʳ = c := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hy0 (by rw [← ha, mul_zero])
  have hy : y - 1 ≠ 0 := sub_ne_zero.2 hy1
  have hy' : 1 - y ≠ 0 := sub_ne_zero.2 hy1.symm
  simp only [Ring.inverse_eq_inv]
  refine ⟨by rw [← ha, mul_inv_cancel_right₀ hx0], ?_, by rw [← hc, mul_inv_cancel_right₀ hy']⟩
  field_simp
  linear_combination -hb

/-- The five-term relation over a field, with its last three arguments given by equations
without inverses, so that over a finite field all hypotheses can be checked by `decide`. In the
degenerate cases `x = 1` and `x = y` it holds because `[0] = [1] = 0`. -/
private theorem preBlochSymbol_fiveTerm_of_mul_eq {F : Type*} [Field F] (x y a b c : F)
    (h : y ≠ 0 ∧ y ≠ 1 ∧ a * x = y ∧ b * (x * (y - 1)) = (x - 1) * y ∧ c * (1 - y) = 1 - x) :
    preBlochSymbol x - preBlochSymbol y + preBlochSymbol a - preBlochSymbol b +
      preBlochSymbol c = 0 := by
  obtain ⟨hy0, hy1, ha, hb, hc⟩ := h
  have hx0 : x ≠ 0 := by rintro rfl; exact hy0 (by rw [← ha, mul_zero])
  have hy : y - 1 ≠ 0 := sub_ne_zero.2 hy1
  rcases eq_or_ne x 1 with rfl | hx1
  · -- Here `a = y` and `b = c = 0`.
    obtain rfl : a = y := by simpa using ha
    obtain rfl : b = 0 := by simpa [hy] using hb
    obtain rfl : c = 0 := by simpa [sub_ne_zero.2 hy1.symm] using hc
    simp
  rcases eq_or_ne x y with rfl | hxy
  · -- Here `a = b = c = 1`.
    obtain rfl : a = 1 := mul_right_cancel₀ hx0 (by rw [ha, one_mul])
    obtain rfl : b = 1 := mul_right_cancel₀ (mul_ne_zero hx0 hy) (by rw [hb, one_mul, mul_comm])
    obtain rfl : c = 1 := mul_right_cancel₀ (sub_ne_zero.2 hx1.symm) (by rw [hc, one_mul])
    simp
  obtain ⟨ea, eb, ec⟩ := fiveTerm_args_eq hy0 hy1 ha hb hc
  rw [← ea, ← eb, ← ec]
  exact preBlochSymbol_fiveTerm (isFiveTermAdmissible_iff_ne.2 ⟨hx0, hx1, hy0, hy1, hxy⟩)

/-- Over a field, a function `f` vanishing at `0` and `1` that satisfies the five-term relation
with inverses computed by a function `i` inverting every nonzero element, such as
`x ↦ x ^ (q - 2)` over a field with `q` elements, induces a homomorphism out of the pre-Bloch
group with `[x] ↦ f x`. -/
private theorem exists_hom_preBlochSymbol {F G : Type*} [Field F] [AddCommGroup G] (f : F → G)
    (i : F → F) (hi : ∀ x, x ≠ 0 → x * i x = 1) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (h : ∀ x y, x ≠ 0 → x ≠ 1 → y ≠ 0 → y ≠ 1 → x ≠ y →
      f x - f y + f (y * i x) - f ((1 - i x) * i (1 - i y)) + f ((1 - x) * i (1 - y)) = 0) :
    ∃ φ : preBloch F →+ G, ∀ x, φ (preBlochSymbol x) = f x := by
  have hinv {z : F} (hz : z ≠ 0) : z⁻¹ʳ = i z := by
    rw [Ring.inverse_eq_inv, eq_comm]
    exact eq_inv_of_mul_eq_one_right (hi z hz)
  refine ⟨preBloch.lift f (fun x hx ↦ ?_) (fun x y hxy ↦ ?_), preBloch.lift_preBlochSymbol _ _ _⟩
  · rw [mem_exceptionalUnits_iff_ne, not_and_or, not_ne_iff, not_ne_iff] at hx
    rcases hx with rfl | rfl
    exacts [h0, h1]
  · obtain ⟨hx0, hx1, hy0, hy1, hne⟩ := isFiveTermAdmissible_iff_ne.1 hxy
    have hiy : 1 - i y ≠ 0 := sub_ne_zero.2 fun h ↦ hy1 (by simpa [← h] using hi y hy0)
    rw [hinv hx0, hinv hy0, hinv hiy, hinv (sub_ne_zero.2 hy1.symm)]
    exact h x y hx0 hx1 hy0 hy1 hne

/-- If the symbols of all exceptional units are multiples of `g`, then `g` generates the
pre-Bloch group. -/
private theorem zmultiples_eq_top_of_forall {A : Type*} [CommRing A] {g : preBloch A}
    (h : ∀ x ∈ exceptionalUnits A, preBlochSymbol x ∈ zmultiples g) : zmultiples g = ⊤ := by
  rw [eq_top_iff, ← closure_preBlochSymbol_image_exceptionalUnits, closure_le]
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- An element killed by `n` that some homomorphism sends to `1 : ℤ/n` has order `n`. -/
private theorem addOrderOf_eq_of_map_eq_one {G : Type*} [AddGroup G] {g : G} {n : ℕ}
    (hn : n • g = 0) (φ : G →+ ZMod n) (hφ : φ g = 1) : addOrderOf g = n :=
  Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero hn)
    (ZMod.addOrderOf_one n ▸ hφ ▸ addOrderOf_map_dvd φ g)

/-- If `g` generates the pre-Bloch group and its boundary has order `n`, then the Bloch group is
generated by `n • g`. -/
private theorem blochGroup_eq_zmultiples_nsmul {A : Type*} [CommRing A] {g : preBloch A} {n : ℕ}
    (hg : zmultiples g = ⊤) (hn : addOrderOf (preBloch.boundary A g) = n) :
    blochGroup A = zmultiples (n • g) := by
  refine le_antisymm (fun z hz ↦ ?_) (zmultiples_le.2 ?_)
  swap
  · rw [mem_blochGroup, map_nsmul, ← hn, addOrderOf_nsmul_eq_zero]
  obtain ⟨k, rfl⟩ := mem_zmultiples_iff.1 (hg ▸ mem_top z)
  rw [mem_blochGroup, map_zsmul] at hz
  obtain ⟨m, rfl⟩ : (n : ℤ) ∣ k := hn ▸ addOrderOf_dvd_iff_zsmul_eq_zero.2 hz
  exact mem_zmultiples_iff.2 ⟨m, by module⟩

/-- The diagonal class `u ∧ u` of a unit that is not a square is nonzero. -/
private theorem mk_self_ne_zero {A : Type*} [CommRing A] {u : Aˣ} (hu : ∀ a : A, a ^ 2 ≠ u) :
    antisymSquare.mk ℤ (Additive Aˣ) (ofMul u) (ofMul u) ≠ 0 := by
  rw [← antisymSquare.diag_apply, ne_eq, antisymSquare.diag_eq_zero_iff]
  rintro ⟨c, hc⟩
  refine hu c.toMul ?_
  rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, ← hc, toMul_ofMul]

/-! ### The field with two elements -/

/-- `P(𝔽₂) = 0`: the only unit of `𝔽₂` is `1`, which is not exceptional. -/
instance : Subsingleton (preBloch (ZMod 2)) := by
  refine subsingleton_preBloch (Set.eq_empty_of_forall_notMem fun x ↦ ?_)
  have : ∀ x : ZMod 2, ¬(x ≠ 0 ∧ x ≠ 1) := by decide
  simpa only [mem_exceptionalUnits_iff_ne] using this x

/-- `B(𝔽₂) = 0`, since `P(𝔽₂) = 0`. -/
theorem blochGroup_zmod_two : blochGroup (ZMod 2) = ⊥ :=
  AddSubgroup.eq_bot_of_subsingleton _

/-! ### The field with three elements -/

section ZModThree

/-- `P(𝔽₃)` is generated by `[-1]`, the symbol of its only exceptional unit. -/
theorem zmultiples_preBlochSymbol_neg_one_zmod_three :
    zmultiples (preBlochSymbol (-1 : ZMod 3)) = ⊤ := by
  refine zmultiples_eq_top_of_forall fun x hx ↦ ?_
  obtain rfl : x = -1 := (by decide : ∀ x : ZMod 3, x ≠ 0 ∧ x ≠ 1 → x = -1) x
    (mem_exceptionalUnits_iff_ne.1 hx)
  exact mem_zmultiples _

/-- `[-1]` has infinite order in `P(𝔽₃)`: there is no admissible pair, so `[-1] ↦ 1` defines a
homomorphism `P(𝔽₃) →+ ℤ`. -/
theorem addOrderOf_preBlochSymbol_neg_one_zmod_three :
    addOrderOf (preBlochSymbol (-1 : ZMod 3)) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_hom_preBlochSymbol
    (fun x : ZMod 3 ↦ (![0, 0, 1] : Fin 3 → ℤ) ⟨x.val, x.val_lt⟩) id (by decide) rfl rfl
    (by decide)
  have h1 : φ (preBlochSymbol (-1 : ZMod 3)) = 1 := hφ (-1)
  have h := addOrderOf_map_dvd φ (preBlochSymbol (-1 : ZMod 3))
  rw [h1, addOrderOf_eq_zero_iff'.2 fun n hn ↦ by simpa using hn.ne'] at h
  exact Nat.eq_zero_of_zero_dvd h

/-- `c = 2 • [-1]` in `P(𝔽₃)`: `c = [-1] + [1 - (-1)]` and `1 - (-1) = -1`. -/
theorem blochC_zmod_three : blochC (ZMod 3) = 2 • preBlochSymbol (-1 : ZMod 3) := by
  rw [blochC_eq (x := -1) (by decide) (by decide), (by decide : (1 - -1 : ZMod 3) = -1),
    two_nsmul]

/-- `B(𝔽₃) = 2 P(𝔽₃)` is generated by `c = 2 • [-1]`: the boundary of `[-1]` is the diagonal class
`(-1) ∧ (-1)`, since `1 - (-1) = -1`. It is nonzero because `-1` is not a square in `𝔽₃`, and it
is killed by two. -/
theorem blochGroup_zmod_three : blochGroup (ZMod 3) = zmultiples (blochC (ZMod 3)) := by
  obtain ⟨u, hu⟩ : ∃ u : (ZMod 3)ˣ, (u : ZMod 3) = -1 := ⟨⟨-1, -1, by decide, by decide⟩, rfl⟩
  have hbd := preBloch.boundary_preBlochSymbol_coe (u := u) (v := u) (by rw [hu]; decide)
  rw [hu] at hbd
  rw [blochC_zmod_three]
  refine blochGroup_eq_zmultiples_nsmul zmultiples_preBlochSymbol_neg_one_zmod_three
    (addOrderOf_eq_prime ?_ ?_) <;> rw [hbd]
  · exact antisymSquare.two_nsmul_mk_self _
  · exact mk_self_ne_zero (by rw [hu]; decide)

/-- `c` has infinite order in `P(𝔽₃)`, so `B(𝔽₃)` is infinite cyclic. -/
theorem addOrderOf_blochC_zmod_three : addOrderOf (blochC (ZMod 3)) = 0 := by
  rw [blochC_zmod_three, addOrderOf_nsmul' _ two_ne_zero,
    addOrderOf_preBlochSymbol_neg_one_zmod_three, Nat.zero_div]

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

/-- A commutative ring with four elements and an exceptional unit `x` is a field. Here
`1 - x ≠ x`, since otherwise `2` would be a unit while `4 = 0`, so `0`, `1`, `x` and `1 - x` are
the four elements, and the last three are units. -/
private theorem isField_of_card_eq_four {A : Type*} [CommRing A] (hA : Nat.card A = 4) {x : A}
    (hx : x ∈ exceptionalUnits A) : IsField A := by
  classical
  obtain ⟨hu, hv⟩ := mem_exceptionalUnits.1 hx
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  have := Fintype.ofFinite A
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.1 (by rw [hA]; norm_num)
  have hA' : Fintype.card A = 4 := by rw [← Nat.card_eq_fintype_card, hA]
  have hx0 : x ≠ 0 := hu.ne_zero
  have hx1 : x ≠ 1 := fun h ↦ hv.ne_zero (by rw [h, sub_self])
  have hv0 : 1 - x ≠ 0 := hv.ne_zero
  have hv1 : 1 - x ≠ 1 := fun h ↦ hx0 (by linear_combination -h)
  have hne : x ≠ 1 - x := fun h ↦ by
    have h4 := Nat.cast_card_eq_zero A
    rw [hA', Nat.cast_ofNat] at h4
    have h2 := IsUnit.of_mul_eq_one (a := (2 : A)) x (by linear_combination h)
    have h22 : IsUnit ((2 : A) * 2) := h2.mul h2
    rw [(by norm_num : (2 : A) * 2 = 4), h4] at h22
    exact not_isUnit_zero h22
  have hS : ({0, 1, x, 1 - x} : Finset A) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [hx0.symm, hv0.symm]),
      Finset.card_insert_of_notMem (by simp [hx1.symm, hv1.symm]), Finset.card_pair hne, hA']
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {y} hy ↦ ?_⟩
  have hy' : y ∈ ({0, 1, x, 1 - x} : Finset A) := hS ▸ Finset.mem_univ y
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
  rcases hy' with rfl | rfl | rfl | rfl
  exacts [absurd rfl hy, ⟨1, mul_one 1⟩, hu.exists_right_inv, hv.exists_right_inv]

/-- In a field with four elements, `2 = 0` and `x ^ 3 = 1` for every `x ≠ 0`. -/
private theorem two_eq_zero_and_pow_three_eq_one (hF : Nat.card F = 4) :
    (2 : F) = 0 ∧ ∀ x : F, x ≠ 0 → x ^ 3 = 1 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; norm_num)
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hF
  refine ⟨mul_self_eq_zero.1 ?_, fun x hx ↦ by
    simpa [hF] using FiniteField.pow_card_sub_one_eq_one x hx⟩
  have h := FiniteField.cast_card_eq_zero (K := F)
  rw [hF, Nat.cast_ofNat] at h
  linear_combination h

/-- A type with `0`, `1` and four elements has an element `ω ∉ {0, 1}`. -/
private theorem exists_ne_zero_ne_one_of_card_eq_four {A : Type*} [Zero A] [One A]
    (hA : Nat.card A = 4) : ∃ ω : A, ω ≠ 0 ∧ ω ≠ 1 := by
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  exact ENat.exists_ne_ne_of_three_le (by rw [ENat.card_eq_coe_natCard, hA]; norm_num) 0 1

/-- In a field with four elements, every `x ∉ {0, 1}` is a root of `X² + X + 1 = (X - ω)(X - ω²)`
for any one such root `ω`, so it is `ω` or `ω²`. -/
private theorem eq_or_eq_sq_of_card_eq_four (hF : Nat.card F = 4) (h0 : ω ≠ 0) (h1 : ω ≠ 1)
    {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) : x = ω ∨ x = ω ^ 2 := by
  obtain ⟨-, h3⟩ := two_eq_zero_and_pow_three_eq_one hF
  have hq {z : F} (hz0 : z ≠ 0) (hz1 : z ≠ 1) : z ^ 2 + z + 1 = 0 :=
    (mul_eq_zero.1 (by linear_combination h3 z hz0 : (z - 1) * (z ^ 2 + z + 1) = 0)).resolve_left
      (sub_ne_zero.2 hz1)
  have h := mul_eq_zero.1 (by linear_combination hq hx0 hx1 - x * hq h0 h1 + h3 ω h0 :
    (x - ω) * (x - ω ^ 2) = 0)
  exact h.imp sub_eq_zero.1 sub_eq_zero.1

/-- For `ω ∉ {0, 1}` in a field with four elements: `ω ≠ ω²`, and the hypotheses of the
five-term relation at `(ω, ω²)` with last arguments `ω, ω², ω`, and at `(ω², ω)` with last
arguments `ω², ω, ω²`. -/
private theorem fiveTerm_hyps_of_card_eq_four (hF : Nat.card F = 4) (h0 : ω ≠ 0) (h1 : ω ≠ 1) :
    ω ≠ ω ^ 2 ∧ (ω ^ 2 ≠ 0 ∧ ω ^ 2 ≠ 1 ∧ ω * ω = ω ^ 2 ∧
      ω ^ 2 * (ω * (ω ^ 2 - 1)) = (ω - 1) * ω ^ 2 ∧ ω * (1 - ω ^ 2) = 1 - ω) ∧
    (ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 * ω ^ 2 = ω ∧
      ω * (ω ^ 2 * (ω - 1)) = (ω ^ 2 - 1) * ω ∧ ω ^ 2 * (1 - ω) = 1 - ω ^ 2) := by
  obtain ⟨h2, h3⟩ := two_eq_zero_and_pow_three_eq_one hF
  have h3 := h3 ω h0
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
    rcases eq_or_eq_sq_of_card_eq_four hF h0 h1 hx0 hx1 with rfl | rfl <;>
      rcases eq_or_eq_sq_of_card_eq_four hF h0 h1 hy0 hy1 with rfl | rfl
    · exact absurd rfl hxy'
    · obtain ⟨ea, eb, ec⟩ := fiveTerm_args_eq hsq0 hsq1 ha₁ hb₁ hc₁
      rw [ea, eb, ec, fω, fω2]
      decide
    · obtain ⟨ea, eb, ec⟩ := fiveTerm_args_eq h0 h1 ha₂ hb₂ hc₂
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
  rcases eq_or_eq_sq_of_card_eq_four hF h0 h1 hx0 hx1 with rfl | rfl
  · exact mem_zmultiples _
  · rw [(preBlochSymbol_relations_of_card_eq_four hF).1]
    exact neg_mem (mem_zmultiples _)

/-- Over a commutative ring `A` with four elements, `P(A)` is generated by `[ω]` for any
`ω ∉ {0, 1}`. An exceptional unit `x` makes `A` a field, in which `x` is `ω` or `ω²` and
`[ω²] = -[ω]`. The other rings with four elements, `ℤ/4`, `𝔽₂[ε]/(ε²)` and `𝔽₂ × 𝔽₂`, have no
exceptional unit, so `P(A) = 0` for them. -/
theorem zmultiples_preBlochSymbol_of_card_eq_four {A : Type*} [CommRing A] (hA : Nat.card A = 4)
    {ω : A} (h0 : ω ≠ 0) (h1 : ω ≠ 1) : zmultiples (preBlochSymbol ω) = ⊤ := by
  refine zmultiples_eq_top_of_forall fun x hx ↦ ?_
  -- An exceptional unit makes `A` a field.
  let _ := (isField_of_card_eq_four hA hx).toField
  exact preBlochSymbol_mem_zmultiples_of_card_eq_four hA h0 h1 x

/-- Over a field with four elements, `[ω]` has order five for any `ω ∉ {0, 1}`. -/
theorem addOrderOf_preBlochSymbol_of_card_eq_four (hF : Nat.card F = 4) (h0 : ω ≠ 0)
    (h1 : ω ≠ 1) : addOrderOf (preBlochSymbol ω) = 5 := by
  obtain ⟨φ, hφ⟩ := exists_hom_of_card_eq_four hF h0 h1
  exact addOrderOf_eq_of_map_eq_one (preBlochSymbol_relations_of_card_eq_four hF).2 φ hφ

/-- The pre-Bloch group of a field with four elements has five elements. -/
theorem card_preBloch_of_card_eq_four (hF : Nat.card F = 4) : Nat.card (preBloch F) = 5 := by
  obtain ⟨ω, h0, h1⟩ := exists_ne_zero_ne_one_of_card_eq_four hF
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
  have h3 := (two_eq_zero_and_pow_three_eq_one hF).2 (1 - ω) (sub_ne_zero.2 h1.symm)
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
  rw [eq_top_iff, ← closure_preBlochSymbol_image_exceptionalUnits, closure_le]
  rintro _ ⟨ω, hω, rfl⟩
  -- An exceptional unit makes `A` a field.
  let _ := (isField_of_card_eq_four hA hω).toField
  exact mem_blochGroup.2 (boundary_preBlochSymbol_of_card_eq_four hA)

/-- `ℤ/5 ≃+ P(F)` for a field `F` with four elements, sending `1` to `[ω]` for any
`ω ∉ {0, 1}`. -/
example (hF : Nat.card F = 4) (h0 : ω ≠ 0) (h1 : ω ≠ 1) :
    ∃ e : ZMod 5 ≃+ preBloch F, e 1 = preBlochSymbol ω :=
  ⟨zmodAddEquivOfGenerator ((eq_top_iff' _).1 (zmultiples_preBlochSymbol_of_card_eq_four hF h0 h1))
    (card_preBloch_of_card_eq_four hF), zmodAddEquivOfGenerator_apply_one _ _⟩

end CardFour

/-! ### The field with five elements -/

section ZModFive

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `[-1] = 0` in `P(𝔽₅)`: the five-term relation at `(2, 3)` reads `[4] = 0`. -/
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
  refine zmultiples_eq_top_of_forall fun x hx ↦ ?_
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
theorem addOrderOf_preBlochSymbol_three_zmod_five :
    addOrderOf (preBlochSymbol (3 : ZMod 5)) = 6 := by
  obtain ⟨φ, hφ⟩ := exists_hom_preBlochSymbol
    (fun x : ZMod 5 ↦ (![0, 0, 2, 1, 0] : Fin 5 → ZMod 6) ⟨x.val, x.val_lt⟩) (· ^ 3)
    (by decide) rfl rfl (by decide)
  exact addOrderOf_eq_of_map_eq_one six_nsmul_preBlochSymbol_three_zmod_five φ (hφ 3)

/-- `P(𝔽₅)` has six elements. -/
theorem card_preBloch_zmod_five : Nat.card (preBloch (ZMod 5)) = 6 := by
  rw [← addOrderOf_eq_card_of_forall_mem_zmultiples
    ((eq_top_iff' _).1 zmultiples_preBlochSymbol_three_zmod_five),
    addOrderOf_preBlochSymbol_three_zmod_five]

/-- `c = [2]` in `P(𝔽₅)`: `c = [2] + [1 - 2]`, and `[1 - 2] = [-1] = 0`. -/
theorem blochC_zmod_five : blochC (ZMod 5) = preBlochSymbol 2 := by
  rw [blochC_eq (x := 2) (by decide) (by decide), (by decide : (1 - 2 : ZMod 5) = -1),
    preBlochSymbol_neg_one_zmod_five, add_zero]

/-- `B(𝔽₅)` is generated by `c = [2] = 2 • [3]`: the boundary of `[3]` is the diagonal class
`3 ∧ 3`, since `1 - 3 = 3`. It is nonzero because `3` is not a square in `𝔽₅`, and it is killed
by two. -/
theorem blochGroup_zmod_five : blochGroup (ZMod 5) = zmultiples (blochC (ZMod 5)) := by
  obtain ⟨u, hu⟩ : ∃ u : (ZMod 5)ˣ, (u : ZMod 5) = 3 := ⟨⟨3, 2, by decide, by decide⟩, rfl⟩
  have hbd := preBloch.boundary_preBlochSymbol_coe (u := u) (v := u) (by rw [hu]; decide)
  rw [hu] at hbd
  rw [blochC_zmod_five, preBlochSymbol_two_zmod_five]
  refine blochGroup_eq_zmultiples_nsmul zmultiples_preBlochSymbol_three_zmod_five
    (addOrderOf_eq_prime ?_ ?_) <;> rw [hbd]
  · exact antisymSquare.two_nsmul_mk_self _
  · exact mk_self_ne_zero (by rw [hu]; decide)

/-- `c` has order three in `P(𝔽₅)`, so `B(𝔽₅)` is cyclic of order three. -/
theorem addOrderOf_blochC_zmod_five : addOrderOf (blochC (ZMod 5)) = 3 := by
  have h := addOrderOf_preBlochSymbol_three_zmod_five
  rw [blochC_zmod_five, preBlochSymbol_two_zmod_five, addOrderOf_nsmul_of_dvd two_ne_zero ⟨3, h⟩,
    h]

/-- `ℤ/6 ≃+ P(𝔽₅)`, sending `1` to `[3]`. -/
example : ∃ e : ZMod 6 ≃+ preBloch (ZMod 5), e 1 = preBlochSymbol 3 :=
  ⟨zmodAddEquivOfGenerator ((eq_top_iff' _).1 zmultiples_preBlochSymbol_three_zmod_five)
    card_preBloch_zmod_five, zmodAddEquivOfGenerator_apply_one _ _⟩

end ZModFive

/-! ### The field with seven elements -/

section ZModSeven

local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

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
  refine zmultiples_eq_top_of_forall fun x hx ↦ ?_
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
theorem addOrderOf_preBlochSymbol_three_zmod_seven :
    addOrderOf (preBlochSymbol (3 : ZMod 7)) = 8 := by
  obtain ⟨φ, hφ⟩ := exists_hom_preBlochSymbol
    (fun x : ZMod 7 ↦ (![0, 0, 2, 1, 6, 3, 2] : Fin 7 → ZMod 8) ⟨x.val, x.val_lt⟩) (· ^ 5)
    (by decide) rfl rfl (by decide)
  exact addOrderOf_eq_of_map_eq_one preBlochSymbol_relations_zmod_seven.2.2.2.2 φ (hφ 3)

/-- `P(𝔽₇)` has eight elements. -/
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
  · exact neg_ne_zero.2 (mk_self_ne_zero (by rw [hu]; decide))

/-- `[-1]` has order four in `P(𝔽₇)`, so `B(𝔽₇)` is cyclic of order four. -/
theorem addOrderOf_preBlochSymbol_neg_one_zmod_seven :
    addOrderOf (preBlochSymbol (-1 : ZMod 7)) = 4 := by
  have h := addOrderOf_preBlochSymbol_three_zmod_seven
  rw [preBlochSymbol_neg_one_zmod_seven, addOrderOf_nsmul_of_dvd two_ne_zero ⟨4, h⟩, h]

/-- `c = 2 • [4]` in `P(𝔽₇)`: `c = [4] + [1 - 4]`, and `1 - 4 = 4`. -/
example : blochC (ZMod 7) = 2 • preBlochSymbol (4 : ZMod 7) := by
  rw [blochC_eq (x := 4) (by decide) (by decide), (by decide : (1 - 4 : ZMod 7) = 4), two_nsmul]

/-- `ℤ/8 ≃+ P(𝔽₇)`, sending `1` to `[3]`. -/
example : ∃ e : ZMod 8 ≃+ preBloch (ZMod 7), e 1 = preBlochSymbol 3 :=
  ⟨zmodAddEquivOfGenerator ((eq_top_iff' _).1 zmultiples_preBlochSymbol_three_zmod_seven)
    card_preBloch_zmod_seven, zmodAddEquivOfGenerator_apply_one _ _⟩

end ZModSeven

end TauCeti
