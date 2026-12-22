/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Int
public import TauCeti.GroupTheory.Index.Indicator
public import TauCeti.RingTheory.Norm.Complex
import TauCeti.Algebra.Order.Ring.Units
import TauCeti.RingTheory.NormTrace.Prod

/-!
# The norm character of an algebra

Let `L` be an algebra over a commutative ring `K`, and write `N_{L/K}(Lˣ)` for the image of
`Lˣ` under the norm `Algebra.normUnits K : Lˣ →* Kˣ`. When this subgroup has index dividing two,
its sign indicator is a homomorphism `Kˣ →* ℤˣ`, equal to `1` on the norms and to `-1` off them.
This is the **norm character** `η_{L/K}` (`TauCeti.normCharacter K L`). Its main case is a
quadratic étale algebra over a local field: a separable quadratic field extension, whose norm
group has index two by local class field theory, or the split algebra `K × K`, whose norm is
onto.

The index condition is not built into the type. When it fails (as for a quadratic extension of
number fields, whose norm group has infinite index) `normCharacter K L` is defined to be the
trivial character; every statement below that reads off its values assumes the index condition.
This keeps the character a total function of `L`, so that a family of local norm characters,
one at each place of a global field, needs no accompanying family of proofs.

The characteristic facts are that its kernel is `N_{L/K}(Lˣ)` (`TauCeti.ker_normCharacter`), that
it is onto exactly when this subgroup has index two, that it depends on `L` only up to
`K`-isomorphism (`TauCeti.normCharacter_congr`), and that it is continuous as soon as the norm
group is open (`TauCeti.continuous_normCharacter`). Two cases are computed here.

* **Split.** For `K × K` the norm `(x, y) ↦ x y` is onto, so `η_{K × K / K} = 1`
  (`TauCeti.normCharacter_prod_self`).
* **Archimedean.** For `ℂ/ℝ` the norms are the positive reals, so `η_{ℂ/ℝ}` is the sign
  (`TauCeti.normCharacter_real_complex_eq_one_iff`,
  `TauCeti.normCharacter_real_complex_eq_neg_one_iff`).

## Main definitions

* `TauCeti.normCharacter K L`: the norm character `Kˣ →* ℤˣ`.

## References

* J. S. Milne, *Class Field Theory*, Chapter III, Theorem 3.1, and Chapter III, §4.
-/

public section

noncomputable section

namespace TauCeti

section Defs

variable (K L : Type*) [CommRing K] [Ring L] [Algebra K L]

open Classical in
/-- **The norm character** `η_{L/K} : Kˣ →* ℤˣ` of a `K`-algebra `L`: the sign indicator
`Subgroup.signIndicatorHom` of the norm group `N_{L/K}(Lˣ)`, the range of
`Algebra.normUnits K : Lˣ →* Kˣ`, when that subgroup has index dividing two, so that `η_{L/K}` is
`1` on norms and `-1` off them; when the index does not divide two it is the trivial character.

For a quadratic étale algebra over a local field the index divides two, and this is the
character whose kernel is the norm group. -/
def normCharacter : Kˣ →* ℤˣ :=
  if h : (Algebra.normUnits K : Lˣ →* Kˣ).range.index ∣ 2 then
    (Algebra.normUnits K : Lˣ →* Kˣ).range.signIndicatorHom h
  else 1

variable {K L}

/-- When the norm group has index dividing two, the norm character is its sign indicator. -/
theorem normCharacter_of_index_dvd_two
    (h : (Algebra.normUnits K : Lˣ →* Kˣ).range.index ∣ 2) :
    normCharacter K L = (Algebra.normUnits K : Lˣ →* Kˣ).range.signIndicatorHom h := by
  simp [normCharacter, h]

/-- When the norm group has index not dividing two, the norm character is trivial. -/
theorem normCharacter_of_not_index_dvd_two
    (h : ¬(Algebra.normUnits K : Lˣ →* Kˣ).range.index ∣ 2) :
    normCharacter K L = 1 := by
  simp [normCharacter, h]

/-- When the norm group has index dividing two, the norm character takes the value of the sign
indicator of the norm group. -/
theorem normCharacter_apply_of_index_dvd_two
    (h : (Algebra.normUnits K : Lˣ →* Kˣ).range.index ∣ 2) (a : Kˣ) :
    normCharacter K L a = (Algebra.normUnits K : Lˣ →* Kˣ).range.signIndicator a := by
  rw [normCharacter_of_index_dvd_two h, Subgroup.signIndicatorHom_apply]

/-- **The norm character is trivial on norms**, whatever the index of the norm group. -/
@[simp]
theorem normCharacter_normUnits (y : Lˣ) : normCharacter K L (Algebra.normUnits K y) = 1 := by
  by_cases h : (Algebra.normUnits K : Lˣ →* Kˣ).range.index ∣ 2
  · rw [normCharacter_apply_of_index_dvd_two h,
      Subgroup.signIndicator_of_mem _ (MonoidHom.mem_range.2 ⟨y, rfl⟩)]
  · rw [normCharacter_of_not_index_dvd_two h, one_apply]

/-- When the norm group has index dividing two, the norm character takes the value `1` exactly
on the norms. -/
theorem normCharacter_eq_one_iff (h : (Algebra.normUnits K : Lˣ →* Kˣ).range.index ∣ 2)
    {a : Kˣ} : normCharacter K L a = 1 ↔ a ∈ (Algebra.normUnits K : Lˣ →* Kˣ).range := by
  rw [normCharacter_apply_of_index_dvd_two h, Subgroup.signIndicator_eq_one_iff]

/-- When the norm group has index dividing two, the norm character takes the value `-1` exactly
off the norms. -/
theorem normCharacter_eq_neg_one_iff (h : (Algebra.normUnits K : Lˣ →* Kˣ).range.index ∣ 2)
    {a : Kˣ} : normCharacter K L a = -1 ↔ a ∉ (Algebra.normUnits K : Lˣ →* Kˣ).range := by
  rw [normCharacter_apply_of_index_dvd_two h, Subgroup.signIndicator_eq_neg_one_iff]

/-- **The kernel of the norm character is the norm group**, when the latter has index dividing
two. -/
theorem ker_normCharacter (h : (Algebra.normUnits K : Lˣ →* Kˣ).range.index ∣ 2) :
    (normCharacter K L).ker = (Algebra.normUnits K : Lˣ →* Kˣ).range := by
  rw [normCharacter_of_index_dvd_two h, Subgroup.ker_signIndicatorHom]

/-- If every unit of `K` is a norm, the norm character is trivial. -/
theorem normCharacter_eq_one_of_range_eq_top
    (h : (Algebra.normUnits K : Lˣ →* Kˣ).range = ⊤) : normCharacter K L = 1 :=
  MonoidHom.ext fun a ↦ by
    obtain ⟨y, rfl⟩ : a ∈ (Algebra.normUnits K : Lˣ →* Kˣ).range := h ▸ Subgroup.mem_top a
    exact normCharacter_normUnits y

/-- **The norm character is onto when the norm group has index two**: it then takes the value
`-1`, on any non-norm. -/
theorem normCharacter_surjective_of_index_eq_two
    (h : (Algebra.normUnits K : Lˣ →* Kˣ).range.index = 2) :
    Function.Surjective (normCharacter K L) := by
  rw [normCharacter_of_index_dvd_two (h ▸ dvd_rfl)]
  exact (Subgroup.signIndicatorHom_surjective_iff_index_eq_two _ _).2 h

/-- When the norm group has index dividing two, the norm character is trivial exactly when every
unit of `K` is a norm. -/
theorem normCharacter_eq_one_iff_range_eq_top
    (h : (Algebra.normUnits K : Lˣ →* Kˣ).range.index ∣ 2) :
    normCharacter K L = 1 ↔ (Algebra.normUnits K : Lˣ →* Kˣ).range = ⊤ := by
  refine ⟨fun h1 ↦ ?_, normCharacter_eq_one_of_range_eq_top⟩
  rw [← ker_normCharacter h, h1, MonoidHom.ker_one]

/-- **The norm character depends on `L` only up to `K`-isomorphism.** -/
theorem normCharacter_congr {L' : Type*} [Ring L'] [Algebra K L'] (e : L ≃ₐ[K] L') :
    normCharacter K L = normCharacter K L' := by
  by_cases h : (Algebra.normUnits K : Lˣ →* Kˣ).range.index ∣ 2
  · have h' : (Algebra.normUnits K : L'ˣ →* Kˣ).range.index ∣ 2 := e.range_normUnits_eq ▸ h
    ext a
    rw [normCharacter_apply_of_index_dvd_two h, normCharacter_apply_of_index_dvd_two h',
      e.range_normUnits_eq]
  · have h' : ¬(Algebra.normUnits K : L'ˣ →* Kˣ).range.index ∣ 2 := e.range_normUnits_eq ▸ h
    rw [normCharacter_of_not_index_dvd_two h, normCharacter_of_not_index_dvd_two h']

/-- **The norm character is continuous when the norm group is open.** The values lie in the
discrete group `ℤˣ`, and the kernel is either the norm group or, when the index does not divide
two, everything. -/
theorem continuous_normCharacter [TopologicalSpace K] [ContinuousMul K]
    (h : IsOpen ((Algebra.normUnits K : Lˣ →* Kˣ).range : Set Kˣ)) :
    Continuous (normCharacter K L) := by
  by_cases h2 : (Algebra.normUnits K : Lˣ →* Kˣ).range.index ∣ 2
  · refine continuous_of_continuousAt_one _ ?_
    rw [ContinuousAt, map_one, nhds_discrete ℤˣ, Filter.tendsto_pure]
    filter_upwards [h.mem_nhds (Subgroup.one_mem _)] with a ha
    exact (normCharacter_eq_one_iff h2).2 ha
  · rw [normCharacter_of_not_index_dvd_two h2]
    exact continuous_const

end Defs

section Split

variable (K : Type*) [CommRing K]

/-- **The norm of the split algebra `K × K` is onto**: `(a, 1)` has norm `a`. -/
theorem range_normUnits_prod_self : (Algebra.normUnits K : (K × K)ˣ →* Kˣ).range = ⊤ := by
  refine eq_top_iff.2 fun a _ ↦ ?_
  have ha : IsUnit ((a : K), (1 : K)) := Prod.isUnit_iff.2 ⟨a.isUnit, isUnit_one⟩
  exact ⟨ha.unit, Units.ext (by simp [Algebra.norm_prod])⟩

/-- **The norm character of the split quadratic algebra is trivial.** -/
@[simp]
theorem normCharacter_prod_self : normCharacter K (K × K) = 1 :=
  normCharacter_eq_one_of_range_eq_top (range_normUnits_prod_self K)

end Split

section Real

/-- **The norm character of `ℂ/ℝ` is the sign**: it is `1` exactly at the positive reals, which
are the norms `|z|²` of nonzero complex numbers. -/
theorem normCharacter_real_complex_eq_one_iff (a : ℝˣ) :
    normCharacter ℝ ℂ a = 1 ↔ 0 < (a : ℝ) := by
  have h : (Algebra.normUnits ℝ : ℂˣ →* ℝˣ).range.index ∣ 2 := by
    rw [← normGroup_def, normGroup_real_complex, Units.index_posSubgroup]
  rw [normCharacter_eq_one_iff h, ← normGroup_def, normGroup_real_complex, Units.mem_posSubgroup]

/-- The norm character of `ℂ/ℝ` is `-1` exactly at the negative reals. -/
theorem normCharacter_real_complex_eq_neg_one_iff (a : ℝˣ) :
    normCharacter ℝ ℂ a = -1 ↔ (a : ℝ) < 0 := by
  rw [← Int.units_ne_iff_eq_neg, ne_eq, normCharacter_real_complex_eq_one_iff, not_lt,
    a.ne_zero.le_iff_lt]

/-- The norm character of `ℂ/ℝ` is continuous: its kernel, the positive reals, is open. -/
theorem continuous_normCharacter_real_complex : Continuous (normCharacter ℝ ℂ) := by
  refine continuous_normCharacter ?_
  rw [← normGroup_def, normGroup_real_complex, Units.coe_posSubgroup]
  exact isOpen_Ioi.preimage Units.continuous_val

end Real

end TauCeti
