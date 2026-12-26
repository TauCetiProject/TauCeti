/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope
public import TauCeti.RingTheory.DividedPowers.RegularFactorial

/-!
# Generators of a rational divided power envelope

Maps to rings with torsion can be compared on the divided power generators.
For targets with regular factorials, preserving a divided power ideal can be
checked on the original generators of the source ideal.
-/

public section

namespace TauCeti.periodPDEnvelopeOfIdeal

open scoped Nat

variable {p : ℕ} [Fact p.Prime] {A T : Type*} [CommRing A] [Algebra ℤ_[p] A]
  [CommRing T] {I : Ideal A}

local notation "D" => periodPDEnvelopeOfIdeal p I

/-- Ring maps agreeing on the base and all positive divided powers agree everywhere.
The target need not be torsion-free. -/
theorem ringHom_ext_of_dpow {f g : D →+* T}
    (h : ∀ a : A, f (algebraMap A D a) = g (algebraMap A D a))
    (hd : ∀ (x : I) (n : ℕ), n ≠ 0 →
      f (inclusion p I x (periodPDEnvelope.dp p A x n)) =
      g (inclusion p I x (periodPDEnvelope.dp p A x n))) : f = g := by
  let S : Subalgebra A D := { f.eqLocusS g with algebraMap_mem' := h }
  have hle : D ≤ S.map (D).val := by
    apply (periodPDEnvelopeOfIdeal_le_iff p I).mpr
    intro x hx n
    let y : I := ⟨x, hx⟩
    refine Subalgebra.mem_map.mpr ⟨inclusion p I y (periodPDEnvelope.dp p A y n), ?_, ?_⟩
    · change f _ = g _
      by_cases hn : n = 0
      · rw [hn, periodPDEnvelope.dp_zero, map_one, map_one, map_one]
      exact hd y n hn
    · exact (coe_inclusion p I y _).trans (periodPDEnvelope.coe_dp p A x n)
  exact RingHom.ext fun x ↦ by
    obtain ⟨y, hy, he⟩ := Subalgebra.mem_map.mp (hle x.property)
    have hyx : y = x := Subtype.ext he
    exact hyx ▸ (show f y = g y from hy)

/-- A map into a ring with regular factorials that sends `I` into a divided power ideal
automatically preserves the divided powers of its elements. -/
theorem map_inclusion_dp {J : Ideal T} (d : DividedPowers J)
    (hT : ∀ n : ℕ, IsSMulRegular T (n ! : T)) (f : D →+* T)
    (hf : ∀ x ∈ I, f (algebraMap A D x) ∈ J) (x : I) (n : ℕ) :
    f (inclusion p I x (periodPDEnvelope.dp p A x n)) = d.dpow n (f (algebraMap A D x)) := by
  symm
  apply (d.dpow_eq_iff_of_isSMulRegular (hT n) (hf _ x.property)).mpr
  rw [← dividedPowers_dpow_algebraMap, ← map_natCast f, ← map_mul,
    (dividedPowers p I).factorial_mul_dpow_eq_pow (algebraMap_mem_pdIdeal p I x.property),
    map_pow]

/-- If the target ideal also contains `p`, the entire base-compatible divided power
ideal maps into it. -/
theorem map_pdIdeal_le {J : Ideal T} (d : DividedPowers J)
    (hT : ∀ n : ℕ, IsSMulRegular T (n ! : T)) (hpJ : (p : T) ∈ J) (f : D →+* T)
    (hf : ∀ x ∈ I, f (algebraMap A D x) ∈ J) :
    (pdIdeal p I).map f ≤ J := by
  rw [pdIdeal_eq_sup, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast,
    sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.map_le_iff_le_comap,
    augmentationIdeal_le_iff]
  refine ⟨fun x n hn ↦ ?_, hpJ⟩
  rw [Ideal.mem_comap, map_inclusion_dp d hT f hf]
  exact d.dpow_mem hn (hf _ x.property)

end TauCeti.periodPDEnvelopeOfIdeal
