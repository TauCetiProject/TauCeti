/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Basic

/-!
# Lower Artin conductors

For a group acting on a local ring, `lowerArtinConductor` weights the quotient finranks of
`Representation.invariants` by the orders of the lower `ramificationGroup`s relative to inertia.
The sum truncates at any index where the representation becomes trivial on the corresponding
ramification group (`lowerArtinConductor_eq_sum_range_of_le_ker`) over a nontrivial coefficient
ring. In the tame case, only the inertia term contributes
(`lowerArtinConductor_eq_inertia_codimension_of_tame`). If inertia acts trivially, the conductor
vanishes (`lowerArtinConductor_eq_zero_of_isTrivial`).

See Serre, *Corps Locaux*, Chapter VI, §2.
-/

public noncomputable section

namespace Representation

open TauCeti.IsLocalRing (ramificationGroup ramificationGroup_antitone)

variable {G k V : Type*} [Group G] [CommRing k] [AddCommGroup V] [Module k V]
variable (ρ : Representation k G V) (S : Type*) [CommRing S] [IsLocalRing S] [MulSemiringAction G S]

/-- The lower Artin conductor of `ρ` for the action on `S` is the rational sum over the
nonnegative lower ramification indices, weighted by `|Gᵢ| / |G₀|`. For a finite-dimensional
representation over a field, each quotient finrank is the codimension of the `Gᵢ`-invariants.
The sum uses `finsum`, so it is zero by convention if the summands have infinite support.
See Serre, *Corps Locaux*, Chapter VI, §2. -/
def lowerArtinConductor : ℚ :=
  ∑ᶠ i : ℕ, (Nat.card (ramificationGroup G S i) : ℚ) / Nat.card (ramificationGroup G S 0) *
    Module.finrank k (V ⧸ invariants (ρ.comp (ramificationGroup G S i).subtype))

/-- Over a nontrivial coefficient ring, if `ρ` is trivial on `Gₙ`, only lower ramification
indices strictly below `n` contribute to the lower Artin conductor. -/
theorem lowerArtinConductor_eq_sum_range_of_le_ker [Nontrivial k]
    {n : ℕ} (hn : ramificationGroup G S n ≤ ρ.ker) :
    ρ.lowerArtinConductor S = ∑ i ∈ Finset.range n,
      (Nat.card (ramificationGroup G S i) : ℚ) / Nat.card (ramificationGroup G S 0) *
        Module.finrank k (V ⧸ invariants (ρ.comp (ramificationGroup G S i).subtype)) := by
  rw [lowerArtinConductor]
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  apply Finset.mem_range.mpr
  by_contra h
  have hni : (n : ℤ) ≤ i := by exact_mod_cast Nat.le_of_not_gt h
  have hker : ramificationGroup G S i ≤ ρ.ker :=
    (ramificationGroup_antitone G S hni).trans hn
  have : Representation.IsTrivial (ρ.comp (ramificationGroup G S i).subtype) :=
    ⟨fun g ↦ MonoidHom.mem_ker.mp (hker g.property)⟩
  rw [Function.mem_support, Representation.invariants_eq_top,
    Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero] at hi
  exact hi rfl

/-- The lower Artin conductor vanishes if the restriction of `ρ` to inertia is trivial. -/
@[simp]
theorem lowerArtinConductor_eq_zero_of_isTrivial
    [Representation.IsTrivial (ρ.comp (ramificationGroup G S 0).subtype)] :
    ρ.lowerArtinConductor S = 0 := by
  cases subsingleton_or_nontrivial k with
  | inl hk =>
    rw [lowerArtinConductor]
    by_cases h : Finite (ramificationGroup G S 0)
    · refine finsum_of_infinite_support (Set.infinite_univ.mono fun i _ ↦ ?_)
      have hi : (0 : ℤ) ≤ i := Int.natCast_nonneg i
      have : Finite (ramificationGroup G S i) :=
        Finite.of_injective _ (Subgroup.inclusion_injective (ramificationGroup_antitone G S hi))
      simp only [Function.mem_support, Module.finrank_subsingleton, Nat.cast_one, mul_one]
      exact div_ne_zero (by exact_mod_cast (Nat.card_pos (α := ramificationGroup G S i)).ne')
        (by exact_mod_cast (Nat.card_pos (α := ramificationGroup G S 0)).ne')
    · have : Infinite (ramificationGroup G S 0) := not_finite_iff_infinite.mp h
      rw [Nat.card_eq_zero_of_infinite (α := ramificationGroup G S 0)]
      simp
  | inr hk =>
    have hker : ramificationGroup G S (↑(0 : ℕ)) ≤ ρ.ker := fun g hg ↦
      MonoidHom.mem_ker.mpr (Representation.isTrivial_def
        (ρ.comp (ramificationGroup G S 0).subtype) ⟨g, hg⟩)
    rw [ρ.lowerArtinConductor_eq_sum_range_of_le_ker S hker,
      Finset.range_zero, Finset.sum_empty]

/-- If inertia is finite and `ρ` over a nontrivial coefficient ring is trivial on `G₁`, its
lower Artin conductor is the finrank of the quotient by its inertia invariants.
Over the zero ring, Mathlib assigns finrank one to every module, so this formula does not
extend to that case. -/
theorem lowerArtinConductor_eq_inertia_codimension_of_tame
    [Nontrivial k] [Finite (ramificationGroup G S 0)]
    (htame : ramificationGroup G S 1 ≤ ρ.ker) :
    ρ.lowerArtinConductor S =
      Module.finrank k (V ⧸ invariants (ρ.comp (ramificationGroup G S 0).subtype)) := by
  have hcard : (Nat.card (ramificationGroup G S 0) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩ :
      Nat.card (ramificationGroup G S 0) ≠ 0)
  have hker : ramificationGroup G S (↑(1 : ℕ)) ≤ ρ.ker := by
    rwa [Int.natCast_one]
  rw [ρ.lowerArtinConductor_eq_sum_range_of_le_ker S hker, Finset.sum_range_one, Int.natCast_zero,
    div_self hcard, one_mul]

end Representation
