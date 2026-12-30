/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.RingTheory.Valuation.Extension
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Algebra.Ring.Units
import TauCeti.RingTheory.Valuation.FractionalIdeal

/-!
# Additive orders of discrete valuations

This file packages the additive order attached to a `ℤᵐ⁰`-valued valuation and develops the
facts that do not depend on a choice of constant field. The convention is
`ord_v f = -log (v f)`, so a uniformizer of a surjective valuation has order one.
The definition, characteristic lemmas, multiplication and addition laws apply to valuations on
rings, using nonzero valuation values to exclude the support where necessary. Finite products
require commutativity. Equivalence comparisons and the characterization of uniformizers also
apply to rings: for a rank-one discrete valuation, a uniformizer is an element of order `-log γ`,
where `γ` is the generator below `1` of the value group. On a ring the valuation need not attain
`γ` (the `t`-adic valuation on `k[t², t³]`), so a uniformizer need not exist. Inverse and
quotient laws are stated on division rings; valuation-subring results are stated on fields.
When the value group is all of `ℤᵐ⁰ˣ`, for instance for a valuation onto `ℤᵐ⁰`, its generator
below `1` is `exp (-1)`, so uniformizers are the elements of order one; the valuation need not
attain `exp (-1)` for this. A valuation from a division ring that attains `exp (-1)` is onto
`ℤᵐ⁰`, as `exp (-1)` generates `ℤᵐ⁰ˣ`; so such a valuation is onto exactly when some unit has order
one (`Valuation.surjective_iff_exists_ord_eq_one`). The underlying facts about monoid-with-zero
homomorphisms are in `TauCeti.Algebra.GroupWithZero.Range`. The facts about surjective valuations
that do not involve the order are in `TauCeti.RingTheory.Valuation.Surjective` and the files it
points to.
As `WithZero.log 0 = 0`, the order has the junk value `ord_v f = 0` whenever `v f = 0`.
On a division ring, `v f = 0` is equivalent to `f = 0`; hypotheses excluding zero are
included where necessary.
Along a field extension, a ramification formula `ord_w = e · ord_v` with `e > 0` makes `w` an
extension of `v` in the sense of `Valuation.HasExtension`
(`Valuation.HasExtension.of_ord_algebraMap_eq_mul`).
The file also defines the valuation-power character `Valuation.powChar v u : Fˣ →* A`,
`x ↦ u ^ WithZero.log (v x) = u ^ (-ord_v x)` (with simp lemma `Valuation.powChar_apply`),
used to build modulus characters of the diagonal torus. A homomorphism `Fˣ →* Multiplicative ℤ`
given by the order of a valuation is invariant under the maps that preserve the valuation
(`Valuation.comp_unitsMap_eq_self`).
-/

public section

open scoped WithZero

open MonoidWithZeroHom

namespace Valuation

section Ring

variable {F : Type*} [Ring F]

/-- The additive order attached to a `ℤᵐ⁰`-valued valuation, given by its negative logarithm.
A uniformizer of a surjective valuation has order one. The order has the junk value zero
whenever the valuation vanishes, in particular at zero. -/
noncomputable def ord (v : _root_.Valuation F ℤᵐ⁰) (f : F) : ℤ :=
  -WithZero.log (v f)

theorem ord_def (v : _root_.Valuation F ℤᵐ⁰) (f : F) : ord v f = -WithZero.log (v f) :=
  (rfl)

/-- The order function commutes with restriction along a ring homomorphism. -/
@[simp]
theorem ord_comap {K : Type*} [Ring K] (v : _root_.Valuation F ℤᵐ⁰) (f : K →+* F)
    (x : K) : ord (v.comap f) x = ord v (f x) := by
  rw [ord_def, ord_def, _root_.Valuation.comap_apply]

/-- The order has its junk value zero on the valuation support. -/
theorem ord_eq_zero_of_map_eq_zero (v : _root_.Valuation F ℤᵐ⁰) {f : F} (hf : v f = 0) :
    ord v f = 0 := by
  simp [ord_def, hf]

/-- Nonzero order excludes the valuation support. -/
theorem valuation_ne_zero_of_ord_ne_zero (v : _root_.Valuation F ℤᵐ⁰) {f : F}
    (hf : ord v f ≠ 0) : v f ≠ 0 :=
  fun h ↦ hf (ord_eq_zero_of_map_eq_zero v h)

/-- Subtracting an element in the valuation support does not change the order. -/
theorem ord_sub_of_map_right_eq_zero (v : _root_.Valuation F ℤᵐ⁰) {f g : F}
    (hg : v g = 0) : ord v (f - g) = ord v f := by
  rw [ord_def, v.map_sub_of_right_eq_zero hg, ← ord_def]

@[simp]
theorem ord_zero (v : _root_.Valuation F ℤᵐ⁰) : ord v 0 = 0 :=
  ord_eq_zero_of_map_eq_zero v (map_zero v)

@[simp]
theorem ord_one (v : _root_.Valuation F ℤᵐ⁰) : ord v 1 = 0 := by
  simp [ord_def]

@[simp]
theorem ord_pow (v : _root_.Valuation F ℤᵐ⁰) (f : F) (n : ℕ) :
    ord v (f ^ n) = n * ord v f := by
  simp [ord_def, map_pow, WithZero.log_pow, mul_neg]

@[simp]
theorem ord_neg (v : _root_.Valuation F ℤᵐ⁰) (f : F) : ord v (-f) = ord v f := by
  simp [ord_def, _root_.Valuation.map_neg]

/-- Multiplication by the image of a unit of `ℤ`, that is, by a sign, does not change the order. -/
@[simp]
theorem ord_intCast_units_mul (v : _root_.Valuation F ℤᵐ⁰) (ε : ℤˣ) (f : F) :
    ord v ((ε : ℤ) * f) = ord v f := by
  obtain rfl | rfl := Int.units_eq_one_or ε <;> simp

/-- Outside the valuation support, the valuation is recovered from the order as
`exp (-ord v f)`. -/
theorem valuation_eq_exp_neg_ord (v : _root_.Valuation F ℤᵐ⁰) {f : F} (hf : v f ≠ 0) :
    v f = WithZero.exp (-ord v f) := by
  rw [ord_def, neg_neg, WithZero.exp_log hf]

/-- Outside the valuation support, `ord v f = n` exactly when `v f = exp (-n)`. -/
theorem ord_eq_iff_valuation_eq_exp_neg (v : _root_.Valuation F ℤᵐ⁰) {f : F}
    (hf : v f ≠ 0) {n : ℤ} : ord v f = n ↔ v f = WithZero.exp (-n) := by
  rw [valuation_eq_exp_neg_ord v hf, WithZero.exp_inj, neg_inj]

/-- **Every integer is an order** when the valuation is surjective onto `ℤᵐ⁰`: an element of
valuation `exp (-n)` has order `n`. -/
theorem ord_surjective (v : _root_.Valuation F ℤᵐ⁰) (hv : Function.Surjective v) :
    Function.Surjective (ord v) := fun n => by
  obtain ⟨f, hf⟩ := hv (WithZero.exp (-n))
  exact ⟨f, by simp [ord_def, hf]⟩

/-- **Uniformizers are the elements of order `-log γ`** for a rank-one discrete
`ℤᵐ⁰`-valuation, where `γ` is the generator below `1` of its value group. As `γ < 1`, this order
is positive, so elements of the valuation support, of junk order zero, do not qualify. -/
theorem isUniformizer_iff_ord_eq_neg_log_generator (v : _root_.Valuation F ℤᵐ⁰)
    [v.IsRankOneDiscrete] {t : F} :
    v.IsUniformizer t ↔ ord v t = -WithZero.log (IsRankOneDiscrete.generator v : ℤᵐ⁰) := by
  rw [IsUniformizer.iff]
  refine ⟨fun ht ↦ by rw [ord_def, ht], fun ht ↦ ?_⟩
  have hg := IsRankOneDiscrete.generator_ne_zero v
  have hpos : 0 < -WithZero.log (IsRankOneDiscrete.generator v : ℤᵐ⁰) := by
    rw [neg_pos, ← WithZero.log_one, WithZero.log_lt_log hg one_ne_zero]
    exact Units.val_lt_val.mpr (IsRankOneDiscrete.generator_lt_one v)
  have ht0 : v t ≠ 0 := valuation_ne_zero_of_ord_ne_zero v (ht ▸ hpos.ne')
  rwa [ord_eq_iff_valuation_eq_exp_neg v ht0, neg_neg, WithZero.exp_log hg] at ht

/-- **The generator of a full value group is `exp (-1)`**: for a discrete `ℤᵐ⁰`-valuation whose
value group is all of `ℤᵐ⁰ˣ`, the generator below `1` is the generator `exp (-1)` of `ℤᵐ⁰ˣ` below
`1`. Unlike Mathlib's `IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range`, the valuation
need not attain `exp (-1)`, which on a ring it may not (the `t`-adic valuation on `k[t², t³]`). -/
theorem IsRankOneDiscrete.generator_eq_exp_neg_one_of_valueGroup_eq_top
    {v : _root_.Valuation F ℤᵐ⁰} [v.IsRankOneDiscrete] (hv : v.valueGroup = ⊤) :
    IsRankOneDiscrete.generator v = Units.mk0 (WithZero.exp (-1)) WithZero.exp_ne_zero := by
  rw [← IsRankOneDiscrete.valueGroup_genLTOne_eq_generator]
  exact (LinearOrderedCommGroup.Subgroup.genLTOne_unique _ (Units.val_lt_val.mp <| by simp)
    (TauCeti.zpowers_mk0_exp_neg_one_eq_top.trans hv.symm)).symm

/-- **Uniformizers are the elements of order one** for a discrete `ℤᵐ⁰`-valuation with full value
group: the generator below `1` of its value group is then `exp (-1)`. The valuation need not attain
`exp (-1)`; on a ring it may not, and then neither side holds for any element. -/
theorem isUniformizer_iff_ord_eq_one_of_valueGroup_eq_top (v : _root_.Valuation F ℤᵐ⁰)
    [v.IsRankOneDiscrete] (hv : v.valueGroup = ⊤) {t : F} :
    v.IsUniformizer t ↔ ord v t = 1 := by
  rw [isUniformizer_iff_ord_eq_neg_log_generator,
    IsRankOneDiscrete.generator_eq_exp_neg_one_of_valueGroup_eq_top hv, Units.val_mk0,
    WithZero.log_exp, neg_neg]

theorem ord_mul (v : _root_.Valuation F ℤᵐ⁰) {f g : F} (hf : v f ≠ 0) (hg : v g ≠ 0) :
    ord v (f * g) = ord v f + ord v g := by
  rw [ord_def, ord_def, ord_def, map_mul, WithZero.log_mul hf hg]
  ring

/-- The order is additive on products of units, which lie outside the valuation support. -/
@[simp]
theorem ord_units_mul (v : _root_.Valuation F ℤᵐ⁰) (f g : Fˣ) :
    ord v ((f : F) * (g : F)) = ord v (f : F) + ord v (g : F) :=
  ord_mul v (f.isUnit.map v.toMonoidHom).ne_zero (g.isUnit.map v.toMonoidHom).ne_zero

/-- The valuation-power character `Fˣ →* A` sending a unit `x` to `u ^ WithZero.log (v x)`
(equivalently `u ^ (-v.ord x)`).

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC): `New.normAbsChar` (`src/Lib/LocalGL/Iwahori/ParahoricStructure.lean`). -/
def powChar {A : Type*} [Group A] (v : _root_.Valuation F ℤᵐ⁰) (u : A) : Fˣ →* A where
  toFun x := u ^ WithZero.log (v (x : F))
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul, map_mul,
      WithZero.log_mul (x.isUnit.map v).ne_zero (y.isUnit.map v).ne_zero, zpow_add]

@[simp]
theorem powChar_apply {A : Type*} [Group A] (v : _root_.Valuation F ℤᵐ⁰) (u : A) (x : Fˣ) :
    v.powChar u x = u ^ WithZero.log (v (x : F)) := by
  rfl

/-- Let the homomorphism `o` on the units be the order of a `ℤᵐ⁰`-valued valuation `v`. If `σ`
preserves `v`, then it preserves `o`. -/
theorem comp_unitsMap_eq_self {v : _root_.Valuation F ℤᵐ⁰} {o : Fˣ →* Multiplicative ℤ}
    (ho : ∀ u : Fˣ, (o u).toAdd = ord v u) {σ : F →* F} (hσ : ∀ x, v (σ x) = v x) :
    o.comp (Units.map σ) = o :=
  MonoidHom.ext fun u ↦ Multiplicative.toAdd.injective <| by
    rw [MonoidHom.comp_apply, ho, ho, Units.coe_map, ord_def, ord_def, hσ]

/-- The ultrametric inequality in additive form. The sum must lie outside the valuation
support, where the order has its junk value. -/
theorem min_ord_le_ord_add (v : _root_.Valuation F ℤᵐ⁰) {f g : F} (h : v (f + g) ≠ 0) :
    min (ord v f) (ord v g) ≤ ord v (f + g) := by
  rcases eq_or_ne (v f) 0 with hf | hf
  · simp only [ord_def, v.map_add_of_left_eq_zero hf, hf, WithZero.log_zero, neg_zero]
    exact min_le_right _ _
  rcases eq_or_ne (v g) 0 with hg | hg
  · simp only [ord_def, v.map_add_of_right_eq_zero hg, hg, WithZero.log_zero, neg_zero]
    exact min_le_left _ _
  simpa only [ord_def, min_le_iff, neg_le_neg_iff, WithZero.log_le_log h hf,
    WithZero.log_le_log h hg] using le_max_iff.mp (v.map_add f g)

/-- The order reverses the valuation: an element of larger order has smaller valuation.  The
hypotheses exclude the valuation support, where the order has its junk value. -/
theorem ord_lt_ord_iff_valuation_gt (v : _root_.Valuation F ℤᵐ⁰) {f g : F} (hf : v f ≠ 0)
    (hg : v g ≠ 0) : ord v f < ord v g ↔ v g < v f := by
  rw [ord_def, ord_def, neg_lt_neg_iff, WithZero.log_lt_log hg hf]

/-- **The order of a sum of summands of distinct orders.** If both summands lie outside the
valuation support and have distinct orders, the order of their sum is the smaller order. -/
theorem ord_add_eq_min_of_ord_ne (v : _root_.Valuation F ℤᵐ⁰) {f g : F}
    (hf : v f ≠ 0) (hg : v g ≠ 0) (h : ord v f ≠ ord v g) :
    ord v (f + g) = min (ord v f) (ord v g) := by
  -- Distinct orders mean distinct valuations, so the sum takes the larger valuation, whose
  -- order is the smaller one, as `-log` is antitone away from `0`.
  have hanti : AntitoneOn (fun γ : ℤᵐ⁰ ↦ -WithZero.log γ) {0}ᶜ := fun a ha b hb hab ↦
    neg_le_neg ((WithZero.log_le_log ha hb).mpr hab)
  rw [ord_def, v.map_add_of_distinct_val fun hfg ↦ h (by rw [ord_def, ord_def, hfg])]
  exact hanti.map_max hf hg

/-- If `r + s = 1` and `r` has positive order, then `s` has order zero. -/
theorem ord_eq_zero_of_add_eq_one_of_ord_pos (v : _root_.Valuation F ℤᵐ⁰) {r s : F}
    (h : r + s = 1) (hr : 0 < ord v r) : ord v s = 0 := by
  rw [eq_sub_of_add_eq' h, sub_eq_add_neg, ord_add_eq_min_of_ord_ne v (by simp)
    (by rw [map_neg]; exact valuation_ne_zero_of_ord_ne_zero v hr.ne')
    (by rw [ord_one, ord_neg]; omega), ord_one, ord_neg]
  omega

/-- The valuation of a finite sum with a strict minimum of orders: the summand of least order
dominates.  It is stated on the valuation because both
`Valuation.map_sum_ne_zero_of_forall_ord_lt` and
`Valuation.ord_sum_eq_of_forall_lt` read off from it. -/
private theorem valuation_sum_eq_of_forall_ord_lt (v : _root_.Valuation F ℤᵐ⁰) {ι : Type*}
    {s : Finset ι} {f : ι → F} {j : ι} (hj : j ∈ s) (hfj : v (f j) ≠ 0)
    (hlt : ∀ i ∈ s, i ≠ j → v (f i) ≠ 0 → ord v (f j) < ord v (f i)) :
    v (∑ i ∈ s, f i) = v (f j) := by
  classical
  refine v.map_sum_eq_of_lt hj fun i hi ↦ ?_
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  rcases eq_or_ne (v (f i)) 0 with h0 | h0
  · rw [h0]
    exact pos_iff_ne_zero.mpr hfj
  · exact (ord_lt_ord_iff_valuation_gt v hfj h0).mp (hlt i hi.1 hi.2 h0)

/-- A finite sum whose distinguished summand has nonzero valuation and strictly least order
among the summands with nonzero valuation lies outside the valuation support. -/
theorem map_sum_ne_zero_of_forall_ord_lt (v : _root_.Valuation F ℤᵐ⁰) {ι : Type*} {s : Finset ι}
    {f : ι → F} {j : ι} (hj : j ∈ s) (hfj : v (f j) ≠ 0)
    (hlt : ∀ i ∈ s, i ≠ j → v (f i) ≠ 0 → ord v (f j) < ord v (f i)) :
    v (∑ i ∈ s, f i) ≠ 0 := by
  rw [valuation_sum_eq_of_forall_ord_lt v hj hfj hlt]
  exact hfj

/-- **The order of a finite sum with a strict minimum**: if one summand has strictly smaller
order than each other summand with nonzero valuation, the sum has that order. This is the
`Finset.sum` form of `Valuation.ord_add_eq_min_of_ord_ne`; only the distinguished summand
must have nonzero valuation. Summands in the valuation support impose no order condition. -/
theorem ord_sum_eq_of_forall_lt (v : _root_.Valuation F ℤᵐ⁰) {ι : Type*} {s : Finset ι}
    {f : ι → F} {j : ι} (hj : j ∈ s) (hfj : v (f j) ≠ 0)
    (hlt : ∀ i ∈ s, i ≠ j → v (f i) ≠ 0 → ord v (f j) < ord v (f i)) :
    ord v (∑ i ∈ s, f i) = ord v (f j) := by
  rw [ord_def, ord_def, valuation_sum_eq_of_forall_ord_lt v hj hfj hlt]

/-- If some `A j₁` has nonzero valuation and each term `A j` with nonzero valuation has order
congruent to `j` modulo `e`, then `∑ j, A j` has the same valuation as a term `A j₀` of nonzero
valuation and order at most `ord v (A j₁)`. -/
private theorem exists_valuation_sum_eq_of_ord_eq_mul_add_natCast (v : _root_.Valuation F ℤᵐ⁰)
    {e : ℕ} (A : Fin e → F)
    (hAord : ∀ j, v (A j) ≠ 0 → ∃ m : ℤ, ord v (A j) = (e : ℤ) * m + (j : ℕ))
    {j₁ : Fin e} (hj₁ : v (A j₁) ≠ 0) :
    ∃ j₀, v (A j₀) ≠ 0 ∧ ord v (A j₀) ≤ ord v (A j₁) ∧ v (∑ j, A j) = v (A j₀) := by
  classical
  set J : Finset (Fin e) := {j | v (A j) ≠ 0} with hJdef
  have hJ : J.Nonempty := ⟨j₁, by simp [hJdef, hj₁]⟩
  obtain ⟨j₀, hj₀J, hj₀⟩ := J.exists_min_image (fun j ↦ ord v (A j)) hJ
  have hj₀A : v (A j₀) ≠ 0 := by simpa [hJdef] using hj₀J
  have hlt : ∀ j ∈ (Finset.univ : Finset (Fin e)), j ≠ j₀ → v (A j) ≠ 0 →
      ord v (A j₀) < ord v (A j) := by
    intro j _ hne hAj
    obtain ⟨m, hm⟩ := hAord j hAj
    obtain ⟨m₀, hm₀⟩ := hAord j₀ hj₀A
    have hord_ne : ord v (A j) ≠ ord v (A j₀) := by
      rw [hm, hm₀]
      intro hcontra
      apply hne
      apply Fin.ext
      have hmod := congrArg (· % (e : ℤ)) hcontra
      simpa only [Int.mul_add_emod_self_left, ← Int.natCast_emod,
        Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j₀.isLt, Int.natCast_inj] using hmod
    exact lt_of_le_of_ne (hj₀ j (by simp [hJdef, hAj])) hord_ne.symm
  exact ⟨j₀, hj₀A, hj₀ j₁ (by simp [hJdef, hj₁]),
    valuation_sum_eq_of_forall_ord_lt v (Finset.mem_univ j₀) hj₀A hlt⟩

/-- **A sum with a term outside the valuation support whose terms outside the support have orders
congruent to their indices modulo `e` lies outside the valuation support**: if `v (A j₁) ≠ 0` and
each `A j` with `v (A j) ≠ 0` satisfies `ord v (A j) = e * m + j` for some `m : ℤ`, then the
nonzero-valuation terms have pairwise distinct orders and cannot cancel. -/
theorem map_sum_ne_zero_of_ord_eq_mul_add_natCast (v : _root_.Valuation F ℤᵐ⁰) {e : ℕ}
    (A : Fin e → F)
    (hAord : ∀ j, v (A j) ≠ 0 → ∃ m : ℤ, ord v (A j) = (e : ℤ) * m + (j : ℕ))
    {j₁ : Fin e} (hj₁ : v (A j₁) ≠ 0) : v (∑ j, A j) ≠ 0 := by
  obtain ⟨j₀, hj₀A, -, hval⟩ := exists_valuation_sum_eq_of_ord_eq_mul_add_natCast v A hAord hj₁
  rwa [hval]

/-- **Upper bound on the order of a sum whose terms outside the valuation support have orders
congruent to their indices modulo `e`**: if `v (A j₁) ≠ 0` and each `A j` with `v (A j) ≠ 0`
satisfies `ord v (A j) = e * m + j` for some `m : ℤ`, then `ord v (∑ j, A j) ≤ ord v (A j₁)`. -/
theorem ord_sum_le_of_ord_eq_mul_add_natCast (v : _root_.Valuation F ℤᵐ⁰) {e : ℕ}
    (A : Fin e → F)
    (hAord : ∀ j, v (A j) ≠ 0 → ∃ m : ℤ, ord v (A j) = (e : ℤ) * m + (j : ℕ))
    {j₁ : Fin e} (hj₁ : v (A j₁) ≠ 0) : ord v (∑ j, A j) ≤ ord v (A j₁) := by
  obtain ⟨j₀, -, hle, hval⟩ := exists_valuation_sum_eq_of_ord_eq_mul_add_natCast v A hAord hj₁
  calc ord v (∑ j, A j) = ord v (A j₀) := by simp only [ord_def, hval]
    _ ≤ ord v (A j₁) := hle

/-- **Equivalent valuations agree on which elements have nonnegative order.** Equivalence
identifies the valuation support and preserves comparison with `1` away from the support.

Only equivalence is needed; neither valuation has to be surjective. -/
theorem IsEquiv.ord_nonneg_iff {v w : _root_.Valuation F ℤᵐ⁰} (h : v.IsEquiv w)
    (f : F) : 0 ≤ ord v f ↔ 0 ≤ ord w f := by
  rcases eq_or_ne (v f) 0 with hf | hf
  · simp [ord_def, hf, h.eq_zero.mp hf]
  have hw : w f ≠ 0 := h.eq_zero.ne.mp hf
  simp only [ord_def, neg_nonneg, WithZero.log_le_iff_le_exp hf,
    WithZero.log_le_iff_le_exp hw, WithZero.exp_zero]
  exact h.le_one_iff_le_one

/-- **Equivalent valuations agree on which elements have order zero.** Outside their common
support, order zero says the valuation is `1`; within the support, both orders have junk value
zero.

Only equivalence is needed; neither valuation has to be surjective. -/
theorem IsEquiv.ord_eq_zero_iff {v w : _root_.Valuation F ℤᵐ⁰} (h : v.IsEquiv w)
    (f : F) : ord v f = 0 ↔ ord w f = 0 := by
  rcases eq_or_ne (v f) 0 with hf | hf
  · simp [ord_def, hf, h.eq_zero.mp hf]
  have hw : w f ≠ 0 := h.eq_zero.ne.mp hf
  simpa only [ord_eq_iff_valuation_eq_exp_neg v hf,
    ord_eq_iff_valuation_eq_exp_neg w hw, neg_zero, WithZero.exp_zero]
    using h.eq_one_iff_eq_one

end Ring

section CommRing

variable {F : Type*} [CommRing F]

theorem ord_prod (v : _root_.Valuation F ℤᵐ⁰) {ι : Type*} (s : Finset ι) {f : ι → F}
    (hf : ∀ i ∈ s, v (f i) ≠ 0) : ord v (∏ i ∈ s, f i) = ∑ i ∈ s, ord v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ord_mul v (hf a (Finset.mem_insert_self a s))
        (by simpa only [map_prod] using
          Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end CommRing

section DivisionRing

variable {F : Type*} [DivisionRing F]

@[simp]
theorem ord_inv (v : _root_.Valuation F ℤᵐ⁰) (f : F) : ord v f⁻¹ = -ord v f := by
  simp [ord_def, map_inv₀, WithZero.log_inv]

@[simp]
theorem ord_zpow (v : _root_.Valuation F ℤᵐ⁰) (f : F) (n : ℤ) :
    ord v (f ^ n) = n * ord v f := by
  simp [ord_def, map_zpow₀, WithZero.log_zpow, mul_neg]

theorem ord_div (v : _root_.Valuation F ℤᵐ⁰) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord v (f / g) = ord v f - ord v g := by
  rw [div_eq_mul_inv, ord_mul v (v.ne_zero_iff.mpr hf) (v.ne_zero_iff.mpr (inv_ne_zero hg)),
    ord_inv, sub_eq_add_neg]

/-- The order of a quotient by an integral power. -/
theorem ord_div_zpow (v : _root_.Valuation F ℤᵐ⁰) {f t : F} (hf : f ≠ 0) (ht : t ≠ 0)
    (n : ℤ) : ord v (f / t ^ n) = ord v f - n * ord v t := by
  rw [ord_div v hf (zpow_ne_zero _ ht), ord_zpow]

/-- **A valuation that takes the value `exp (-1)` is surjective onto `ℤᵐ⁰`**: `exp (-1)` generates
the units of `ℤᵐ⁰`, and on a division ring a valuation attaining a generator is surjective. -/
theorem surjective_of_map_eq_exp_neg_one (v : _root_.Valuation F ℤᵐ⁰) {t : F}
    (ht : v t = WithZero.exp (-1)) : Function.Surjective v :=
  (v : F →*₀ ℤᵐ⁰).surjective_of_mem_range_of_zpowers_eq_top ⟨t, ht⟩
    TauCeti.zpowers_mk0_exp_neg_one_eq_top

/-- A `ℤᵐ⁰`-valued valuation on a division ring is surjective exactly when some unit has order
one. -/
theorem surjective_iff_exists_ord_eq_one (v : _root_.Valuation F ℤᵐ⁰) :
    Function.Surjective v ↔ ∃ t : Fˣ, ord v (t : F) = 1 := by
  refine ⟨fun hv ↦ ?_, fun ⟨t, ht⟩ ↦ v.surjective_of_map_eq_exp_neg_one
    ((v.ord_eq_iff_valuation_eq_exp_neg (v.ne_zero_iff.2 t.ne_zero)).1 ht)⟩
  obtain ⟨t, ht⟩ := v.ord_surjective hv 1
  exact ⟨.mk0 t (v.ne_zero_iff.1 (v.valuation_ne_zero_of_ord_ne_zero (by simp [ht]))), ht⟩

end DivisionRing

section Field

variable {F : Type*} [Field F]

theorem mem_valuationSubring_iff_ord_nonneg (v : _root_.Valuation F ℤᵐ⁰) {f : F} :
    f ∈ v.valuationSubring ↔ 0 ≤ ord v f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [_root_.Valuation.mem_valuationSubring_iff,
      valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr hf), ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega

/-- **A valuation extension from a ramification formula.** Let `L / K` be a field extension and
`v`, `w` be `ℤᵐ⁰`-valued valuations on `K` and `L` with `ord_w r = e · ord_v r` for every `r ∈ K`
and some `e > 0`. Then `w` extends `v` in the sense of `Valuation.HasExtension`; this supplies the
local map between the valuation rings and the induced embedding of residue fields. -/
theorem HasExtension.of_ord_algebraMap_eq_mul {L : Type*} [Field L] [Algebra F L]
    {v : _root_.Valuation F ℤᵐ⁰} {w : _root_.Valuation L ℤᵐ⁰} {e : ℤ} (he : 0 < e)
    (h : ∀ r : F, ord w (algebraMap F L r) = e * ord v r) : v.HasExtension w where
  val_isEquiv_comap := isEquiv_of_val_le_one fun x => by
    rw [comap_apply, ← mem_valuationSubring_iff, ← mem_valuationSubring_iff,
      mem_valuationSubring_iff_ord_nonneg, mem_valuationSubring_iff_ord_nonneg, h,
      mul_nonneg_iff_of_pos_left he]

/-- For a ring of integers `R` of a `ℤᵐ⁰`-valued valuation, any element of `R` of valuation
`exp (-1)` generates the maximal ideal of `R`. -/
theorem Integers.maximalIdeal_eq_span_of_map_eq_exp_neg_one {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra R F] {v : _root_.Valuation F ℤᵐ⁰} (hv : v.Integers R) {π : R}
    (hπ : v (algebraMap R F π) = WithZero.exp (-1)) :
    IsLocalRing.maximalIdeal R = Ideal.span {π} := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hv.isUnit_iff_valuation_eq_one, ← ne_eq,
    ← (hv.map_le_one x).lt_iff_ne, Ideal.mem_span_singleton, hv.dvd_iff_le, hπ,
    TauCeti.lt_one_iff_le_exp_neg_one]

/-- For a `ℤᵐ⁰`-valued valuation, any integer of valuation `exp (-1)` generates the maximal ideal
of the valuation ring. -/
theorem maximalIdeal_eq_span_of_map_eq_exp_neg_one (v : _root_.Valuation F ℤᵐ⁰)
    {π : v.valuationSubring} (hπ : v π = WithZero.exp (-1)) :
    IsLocalRing.maximalIdeal v.valuationSubring = Ideal.span {π} :=
  (valuationSubring.integers v).maximalIdeal_eq_span_of_map_eq_exp_neg_one
    (by rw [Algebra.algebraMap_ofSubsemiring_apply, hπ])

theorem isUnit_iff_ord_eq_zero (v : _root_.Valuation F ℤᵐ⁰) {x : v.valuationSubring}
    (hx : (x : F) ≠ 0) : IsUnit x ↔ ord v (x : F) = 0 := by
  rw [_root_.Valuation.Integers.isUnit_iff_valuation_eq_one
      (_root_.Valuation.valuationSubring.integers v),
    Algebra.algebraMap_ofSubsemiring_apply,
    ord_eq_iff_valuation_eq_exp_neg v (v.ne_zero_iff.mpr hx),
    neg_zero, WithZero.exp_zero]

/-- A field unit belongs to the valuation-ring unit subgroup exactly when its order is zero. -/
theorem mem_unitGroup_iff_ord_eq_zero (v : _root_.Valuation F ℤᵐ⁰) (f : Fˣ) :
    f ∈ v.valuationSubring.unitGroup ↔ v.ord (f : F) = 0 := by
  rw [mem_unitGroup_iff, ord_eq_iff_valuation_eq_exp_neg v (v.ne_zero_iff.mpr f.ne_zero)]
  simp

/-- Multiplication by a valuation-ring unit does not change the order. -/
@[simp]
theorem ord_mul_coe_unitGroup (v : _root_.Valuation F ℤᵐ⁰) (f : F)
    (u : v.valuationSubring.unitGroup) : ord v (f * (u : Fˣ)) = ord v f := by
  have hu : v (u : Fˣ) = 1 := (mem_unitGroup_iff F v (u : Fˣ)).mp u.property
  simp [ord_def, map_mul, hu]

theorem mem_maximalIdeal_iff_ord_pos (v : _root_.Valuation F ℤᵐ⁰)
    {f : v.valuationSubring} (hf : (f : F) ≠ 0) :
    f ∈ IsLocalRing.maximalIdeal v.valuationSubring ↔ 0 < ord v (f : F) := by
  rw [_root_.Valuation.mem_maximalIdeal_iff, valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr hf),
    ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

/-- A unit `u` of the valuation ring with `0 < ord_v (u - 1)` has residue one. -/
theorem unitGroupToResidueFieldUnits_eq_one_of_ord_sub_one_pos (v : _root_.Valuation F ℤᵐ⁰)
    (u : v.valuationSubring.unitGroup) (h : 0 < ord v (((u : Fˣ) : F) - 1)) :
    v.valuationSubring.unitGroupToResidueFieldUnits u = 1 := by
  have hne : ((u : Fˣ) : F) - 1 ≠ 0 := fun h0 => by simp [h0, ord_zero] at h
  have hmem : ((u : Fˣ) : F) - 1 ∈ v.valuationSubring :=
    (mem_valuationSubring_iff_ord_nonneg v).2 h.le
  rw [← MonoidHom.mem_ker, ValuationSubring.ker_unitGroupToResidueFieldUnits, Subgroup.mem_comap,
    Subgroup.coe_subtype, ValuationSubring.mem_principalUnitGroup_iff]
  exact (v.valuationSubring.valuation_lt_one_iff ⟨_, hmem⟩).1
    ((mem_maximalIdeal_iff_ord_pos v (f := ⟨_, hmem⟩) hne).2 h)

/-- If `r + s = 1` with `r` of positive order and `s` a unit of the valuation ring, then the
residue of `s` is one. -/
theorem unitGroupToResidueFieldUnits_eq_one_of_add_eq_one (v : _root_.Valuation F ℤᵐ⁰) {r : F}
    {s : v.valuationSubring.unitGroup} (h : r + ((s : Fˣ) : F) = 1) (hr : 0 < ord v r) :
    v.valuationSubring.unitGroupToResidueFieldUnits s = 1 :=
  unitGroupToResidueFieldUnits_eq_one_of_ord_sub_one_pos v s (by
    rwa [show ((s : Fˣ) : F) - 1 = -r by rw [← h]; ring, ord_neg])

/-- If `r + s = 1` and `r` has positive order, then `s` is a principal unit. -/
theorem mem_principalUnitGroup_of_add_eq_one (v : _root_.Valuation F ℤᵐ⁰) {r : F} {s : Fˣ}
    (h : r + s = 1) (hr : 0 < ord v r) : s ∈ v.valuationSubring.principalUnitGroup := by
  have hs := v.unitGroupToResidueFieldUnits_eq_one_of_add_eq_one (s := ⟨s,
    (v.mem_unitGroup_iff_ord_eq_zero s).2 (v.ord_eq_zero_of_add_eq_one_of_ord_pos h hr)⟩) h hr
  rwa [← MonoidHom.mem_ker, ValuationSubring.ker_unitGroupToResidueFieldUnits,
    Subgroup.mem_comap] at hs

/-- If `r + s = 1` and `r` has negative order, then `s = -r c` for a principal unit `c` with
`r⁻¹ + c = 1`. -/
theorem exists_eq_neg_mul_of_add_eq_one (v : _root_.Valuation F ℤᵐ⁰) {r s : Fˣ}
    (h : (r : F) + s = 1) (hr : ord v (r : F) < 0) :
    ∃ c ∈ v.valuationSubring.principalUnitGroup, ((r⁻¹ : Fˣ) : F) + c = 1 ∧ s = -1 * r * c := by
  have h' := Units.val_inv_add_val_neg_mul_inv_eq_one h
  exact ⟨_, v.mem_principalUnitGroup_of_add_eq_one h'
    (by rw [Units.val_inv_eq_inv_val, ord_inv]; omega), h', by ext; simp⟩

/-- A nonzero scalar belongs to a principal lattice exactly when its order is at
least that of the generator. -/
theorem mem_span_singleton_iff_ord_le (v : _root_.Valuation F ℤᵐ⁰) (a b : Fˣ) :
    (a : F) ∈ Submodule.span v.valuationSubring.toSubring {(b : F)} ↔ ord v b ≤ ord v a := by
  rw [v.mem_span_singleton_iff_valuation_le, ← not_lt, ← not_lt,
    ord_lt_ord_iff_valuation_gt v (v.ne_zero_iff.mpr a.ne_zero) (v.ne_zero_iff.mpr b.ne_zero)]

/-- Two nonzero generators give the same lattice precisely when their orders agree. -/
theorem span_singleton_eq_iff_ord_eq (v : _root_.Valuation F ℤᵐ⁰) (a b : Fˣ) :
    Submodule.span v.valuationSubring.toSubring {(a : F)} =
      Submodule.span v.valuationSubring.toSubring {(b : F)} ↔ ord v a = ord v b := by
  rw [v.span_singleton_eq_iff_valuation_eq,
    ord_eq_iff_valuation_eq_exp_neg v (v.ne_zero_iff.mpr a.ne_zero),
    ← valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr b.ne_zero)]

end Field

end Valuation
