/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.ArchimedeanDensely
public import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

/-!
# Residue factorization and inertia for rank-one valuation rings

Let a valuation subring have Archimedean value group and let `p` be nonzero in the field.
Each element of the maximal ideal has a power divisible by `p`.
Consequently every ring map to a reduced ring of characteristic `p` factors uniquely
through the residue field and is invariant under inertia. The hypotheses apply in
particular to the valuation rings of algebraic extensions of the `p`-adic numbers with
the extended valuation. The calculation requires no continuity of the map.

This is the ring-map calculation in DiamondsAndVStacks D6.7.
-/

public section

open IsLocalRing

namespace ValuationSubring

variable {K : Type*} [Field K] (A : ValuationSubring K) [MulArchimedean A.ValueGroup]
variable {p : ℕ}

/-- Every element of the maximal ideal has a power divisible by any natural number
that is nonzero in the field. -/
theorem exists_dvd_pow_of_mem_maximalIdeal (hp : (p : K) ≠ 0) {x : A}
    (hx : x ∈ maximalIdeal A) : ∃ n : ℕ, (p : A) ∣ x ^ n := by
  obtain ⟨n, hn⟩ := exists_pow_lt₀ ((A.valuation_lt_one_iff x).mp hx)
    (Units.mk0 _ (A.valuation.ne_zero_iff.mpr hp))
  let y : A := ⟨(x : K) ^ n / (p : K), A.mem_of_valuation_le_one _ (by
    rw [A.valuation.map_div, A.valuation.map_pow]
    exact (div_le_one₀ (A.valuation.pos_iff.mpr hp)).mpr hn.le)⟩
  refine ⟨n, y, A.subtype_injective ?_⟩
  rw [map_pow, map_mul, map_natCast, A.coe_subtype]
  exact (mul_div_cancel₀ _ hp).symm

variable {B : Type*} [CommRing B] [IsReduced B] [CharP B p]

/-- A map into a reduced ring of characteristic `p` kills the maximal ideal when
`p` is nonzero in the field. -/
theorem maximalIdeal_le_ker_of_charP (hp : (p : K) ≠ 0) (f : A →+* B) :
    maximalIdeal A ≤ RingHom.ker f := by
  intro x hx
  obtain ⟨n, y, hy⟩ := A.exists_dvd_pow_of_mem_maximalIdeal hp hx
  apply RingHom.mem_ker.mpr
  apply IsNilpotent.eq_zero
  refine ⟨n, ?_⟩
  rw [← map_pow, hy]
  simp only [map_mul, map_natCast, CharP.cast_eq_zero B p, zero_mul]

/-- A map into a reduced ring of characteristic `p` factors uniquely through the
residue field when `p` is nonzero in the source field. -/
theorem existsUnique_residueFieldLift_of_charP (hp : (p : K) ≠ 0) (f : A →+* B) :
    ∃! g : ResidueField A →+* B, g.comp (residue A) = f := by
  have hk := A.maximalIdeal_le_ker_of_charP hp f
  refine ⟨TauCeti.residueFieldLift f hk, RingHom.ext (TauCeti.residueFieldLift_residue f hk), ?_⟩
  intro g hg
  ext z
  obtain ⟨x, rfl⟩ := residue_surjective z
  exact (DFunLike.congr_fun hg x).trans (TauCeti.residueFieldLift_residue f hk x).symm

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ K]

/-- Inertia fixes all such maps. The action on an integral element is defined because
inertia lies in the decomposition group, and the two elements have the same residue. -/
theorem map_smul_eq_of_mem_inertiaGroup_of_charP (hp : (p : K) ≠ 0) (f : A →+* B)
    {σ : Γ} (hσ : σ ∈ A.inertiaGroup Γ) (x : A) :
    f ⟨σ • (x : K), A.smul_mem_of_mem_decompositionGroup Γ
      (A.inertiaGroup_le_decompositionGroup Γ hσ) x.property⟩ = f x := by
  obtain ⟨g, hg, _⟩ := A.existsUnique_residueFieldLift_of_charP hp f
  rw [← hg, RingHom.comp_apply, RingHom.comp_apply]
  apply congrArg g
  apply TauCeti.residue_eq_residue_iff.mpr
  apply (A.valuation_lt_one_iff _).mpr
  apply A.mem_nonunits_iff.mp
  have h := (A.isFrob_iff Γ).mp ((A.mem_inertiaGroup_iff Γ).mp hσ)
  have h := h.2 (x : K) x.property
  rw [pow_one] at h
  exact h

end ValuationSubring
