/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Int
public import TauCeti.GroupTheory.Index.Indicator
public import TauCeti.RingTheory.Norm.Equiv
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# The norm character of an algebra

Let `L` be an algebra over a commutative ring `K`, and write `N_{L/K}(Lˣ)` for the norm group
`TauCeti.normGroup K L`. When this subgroup has index dividing two,
its sign indicator is a homomorphism `Kˣ →* ℤˣ`, equal to `1` on the norms and to `-1` off them.
This is the **norm character** `η_{L/K}` (`TauCeti.normCharacter K L`). Its main case is a
quadratic étale algebra over a local field: a separable quadratic field extension, whose norm
group has index two by local class field theory, or the split algebra `K × K`, whose norm is
onto.

The index condition is not built into the type. When it fails (as for a quadratic extension of
number fields, whose norm group has infinite index) `normCharacter K L` is defined to be the
trivial character. It is `1` on the norms unconditionally (`TauCeti.normCharacter_normUnits`);
the statements below that identify its values off the norms, its kernel or its image assume the
index condition, or derive it. This keeps the character a total function of `L`, so that a
family of local norm characters, one at each place of a global field, needs no accompanying
family of proofs.

When the index divides two, the kernel is `N_{L/K}(Lˣ)` (`TauCeti.ker_normCharacter`), and
conversely any homomorphism `Kˣ →* ℤˣ` with kernel `N_{L/K}(Lˣ)` is the norm character
(`TauCeti.normCharacter_eq_of_ker_eq`): this is how the norm character is identified with a
local Artin map followed by a sign.
At index two the character is onto (`TauCeti.normCharacter_surjective_of_index_eq_two`).
It depends on `L` only up to `K`-isomorphism (`AlgEquiv.normCharacter_eq`). When translations
on `Kˣ` are continuous, an open norm group gives a continuous character
(`TauCeti.continuous_normCharacter_of_isOpen`). The split algebra has trivial character
(`TauCeti.normCharacter_prod_self`).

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
`Subgroup.signIndicatorHom` of the norm group `normGroup K L`, the range of
`Algebra.normUnits K : Lˣ →* Kˣ`, when that subgroup has index dividing two, so that `η_{L/K}` is
`1` on norms and `-1` off them; when the index does not divide two it is the trivial character.

For a quadratic étale algebra over a local field the index divides two, and this is the
character whose kernel is the norm group. -/
def normCharacter : Kˣ →* ℤˣ :=
  if h : (normGroup K L).index ∣ 2 then (normGroup K L).signIndicatorHom h else 1

variable {K L}

/-- When the norm group has index dividing two, the norm character is its sign indicator. -/
theorem normCharacter_of_index_dvd_two
    (h : (normGroup K L).index ∣ 2) :
    normCharacter K L = (normGroup K L).signIndicatorHom h := by
  simp [normCharacter, h]

/-- When the norm group has index not dividing two, the norm character is trivial. -/
theorem normCharacter_of_not_index_dvd_two
    (h : ¬ (normGroup K L).index ∣ 2) :
    normCharacter K L = 1 := by
  simp [normCharacter, h]

/-- When the norm group has index dividing two, the norm character takes the value of the sign
indicator of the norm group. -/
theorem normCharacter_apply_of_index_dvd_two
    (h : (normGroup K L).index ∣ 2) (a : Kˣ) :
    normCharacter K L a = (normGroup K L).signIndicator a := by
  rw [normCharacter_of_index_dvd_two h, Subgroup.signIndicatorHom_apply]

/-- **The norm character is trivial on norms**, whatever the index of the norm group. -/
@[simp]
theorem normCharacter_normUnits (y : Lˣ) : normCharacter K L (Algebra.normUnits K y) = 1 := by
  by_cases h : (normGroup K L).index ∣ 2
  · rw [normCharacter_apply_of_index_dvd_two h,
      Subgroup.signIndicator_of_mem _ (normUnits_mem_normGroup K L y)]
  · rw [normCharacter_of_not_index_dvd_two h, one_apply]

/-- When the norm group has index dividing two, the norm character takes the value `1` exactly
on the norms. -/
theorem normCharacter_eq_one_iff (h : (normGroup K L).index ∣ 2)
    {a : Kˣ} : normCharacter K L a = 1 ↔ a ∈ normGroup K L := by
  rw [normCharacter_apply_of_index_dvd_two h, Subgroup.signIndicator_eq_one_iff]

/-- When the norm group has index dividing two, the norm character takes the value `-1` exactly
off the norms. -/
theorem normCharacter_eq_neg_one_iff (h : (normGroup K L).index ∣ 2)
    {a : Kˣ} : normCharacter K L a = -1 ↔ a ∉ normGroup K L := by
  rw [normCharacter_apply_of_index_dvd_two h, Subgroup.signIndicator_eq_neg_one_iff]

/-- **The kernel of the norm character is the norm group**, when the latter has index dividing
two. -/
theorem ker_normCharacter (h : (normGroup K L).index ∣ 2) :
    (normCharacter K L).ker = normGroup K L := by
  rw [normCharacter_of_index_dvd_two h, Subgroup.ker_signIndicatorHom]

/-- **The norm character is onto when the norm group has index two**: it then takes the value
`-1`, on any non-norm. -/
theorem normCharacter_surjective_of_index_eq_two
    (h : (normGroup K L).index = 2) :
    Function.Surjective (normCharacter K L) := by
  rw [normCharacter_of_index_dvd_two h.dvd]
  exact (Subgroup.signIndicatorHom_surjective_iff_index_eq_two _ _).2 h

/-- When the norm group has index dividing two, the norm character is trivial exactly when every
unit of `K` is a norm. -/
theorem normCharacter_eq_one_iff_normGroup_eq_top
    (h : (normGroup K L).index ∣ 2) :
    normCharacter K L = 1 ↔ normGroup K L = ⊤ := by
  rw [← MonoidHom.ker_eq_top_iff, ker_normCharacter h]

/-- If every unit of `K` is a norm, the norm character is trivial. -/
theorem normCharacter_eq_one_of_normGroup_eq_top (h : normGroup K L = ⊤) :
    normCharacter K L = 1 :=
  (normCharacter_eq_one_iff_normGroup_eq_top (by simp [h])).2 h

/-- **A sign character whose kernel is the norm group is the norm character.** If the kernel of
`χ : Kˣ →* ℤˣ` is the norm group, then the norm group has index dividing two, the order of `ℤˣ`,
and `χ` is the norm character. -/
theorem normCharacter_eq_of_ker_eq {χ : Kˣ →* ℤˣ} (h : χ.ker = normGroup K L) :
    normCharacter K L = χ := by
  have hidx : (normGroup K L).index ∣ 2 := by
    rw [← h, Subgroup.index_ker]
    simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card χ.range
  ext a : 1
  by_cases ha : a ∈ normGroup K L
  · rw [(normCharacter_eq_one_iff hidx).2 ha, eq_comm, ← MonoidHom.mem_ker, h]
    exact ha
  · rw [(normCharacter_eq_neg_one_iff hidx).2 ha]
    refine ((Int.units_eq_one_or (χ a)).resolve_left fun h1 ↦ ha ?_).symm
    rwa [← h, MonoidHom.mem_ker]

/-- **The norm character depends on `L` only up to `K`-isomorphism.** -/
theorem _root_.AlgEquiv.normCharacter_eq {L' : Type*} [Ring L'] [Algebra K L'] (e : L ≃ₐ[K] L') :
    normCharacter K L = normCharacter K L' := by
  simp only [normCharacter, e.normGroup_eq]

/-- If translations on `Kˣ` are continuous and the norm group is open, the norm character
is continuous. -/
theorem continuous_normCharacter_of_isOpen [TopologicalSpace Kˣ] [ContinuousConstSMul Kˣ Kˣ]
    (ho : IsOpen (normGroup K L : Set Kˣ)) :
    Continuous (normCharacter K L) := by
  by_cases h2 : (normGroup K L).index ∣ 2
  · exact (normCharacter K L).continuous_of_isOpen_ker (by rwa [ker_normCharacter h2])
  · rw [normCharacter_of_not_index_dvd_two h2]
    exact continuous_const

end Defs

/-- **The norm character of the split quadratic algebra is trivial.** -/
@[simp]
theorem normCharacter_prod_self (K : Type*) [CommRing K] : normCharacter K (K × K) = 1 :=
  normCharacter_eq_one_of_normGroup_eq_top (normGroup_prod_self K)

end TauCeti
