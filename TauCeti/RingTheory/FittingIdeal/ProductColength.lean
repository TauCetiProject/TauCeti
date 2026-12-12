/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import TauCeti.RingTheory.FittingIdeal.ColengthDvd
public import TauCeti.Topology.Algebra.Valued.Integer
import TauCeti.LinearAlgebra.Quotient.Prod
import TauCeti.RingTheory.FittingIdeal.Prod

/-!
# Colength bounds for a product of ideals over a valuation ring

Let `O` be a valuation ring with maximal ideal `𝔪`. For nonzero `a`, the colength bound
for the product submodule `(a) × 𝔪` in `O × O` holds for `z` exactly when `v(z) < v(a)`
in multiplicative notation. The proof computes the zeroth Fitting ideal of the quotient
using the product formula.

When `O` is the ring of integers of a densely normed ultrametric field, the admissible
norms have supremum `‖a‖`, and the quotient has infinite length for every nonunit `a`.
For a square root of the residue characteristic in an algebraic closure of a local field,
the strict threshold is `1/2` in the additive valuation normalized to take value `1` on
the residue characteristic.
-/

public section

open IsLocalRing Submodule TauCeti
open scoped NormedField

namespace Submodule

/-- Over a ring with total divisibility, the colength bound for the product submodule
`I × J` holds exactly for the elements of the ideal `I * J`. -/
theorem colengthDvd_top_prod_iff_mem_mul {R : Type*} [CommRing R] [PreValuationRing R]
    (I J : Ideal R) (z : R) :
    (⊤ : Submodule R (R × R)).ColengthDvd (Submodule.prod I J) z ↔ z ∈ I * J := by
  let N := Submodule.prod I J
  have e := Quotient.equiv (N.comap (⊤ : Submodule R (R × R)).subtype) N
    (topEquiv : (⊤ : Submodule R (R × R)) ≃ₗ[R] R × R)
    (map_comap_eq_of_surjective topEquiv.surjective N)
  rw [colengthDvd_iff_mem_fittingIdeal, fittingIdeal_congr (e.trans (quotientProdEquiv I J)),
    fittingIdeal_prod_zero, fittingIdeal_quotient_zero, fittingIdeal_quotient_zero]

end Submodule

namespace TauCeti

/-- The colength bound for the product submodule `(a) × 𝔪` holds exactly below the
multiplicative valuation of the nonzero generator `a`. -/
theorem colengthDvd_top_prod_span_maximalIdeal_iff {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {a z : v.integer} (ha : a ≠ 0) :
    (⊤ : Submodule v.integer (v.integer × v.integer)).ColengthDvd
      (Submodule.prod (Ideal.span {a}) (maximalIdeal v.integer)) z ↔ v (z : K) < v (a : K) := by
  rw [colengthDvd_top_prod_iff_mem_mul, Ideal.mem_span_singleton_mul]
  refine Iff.trans ?_ ((Valuation.integer.integers v).dvdNotUnit_iff_lt (x := a) (y := z))
  simp [DvdNotUnit, ha, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, eq_comm]

section DenselyNormed

variable {K : Type*} [DenselyNormedField K] [IsUltrametricDist K]

local notation "O" => Valued.integer K
local notation "𝔪" => maximalIdeal O

/-- In a densely normed field the norms of admissible colength bounds for `(a) × 𝔪`
have least upper bound `‖a‖`. -/
theorem isLUB_norm_colengthDvd_top_prod_span_maximalIdeal (a : O) :
    IsLUB ((fun z : O ↦ ‖(z : K)‖) '' {z | (⊤ : Submodule O (O × O)).ColengthDvd
      (Submodule.prod (Ideal.span {a}) 𝔪) z}) ‖(a : K)‖ := by
  simp only [colengthDvd_top_prod_iff_mem_mul, Ideal.mem_span_singleton_mul]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    simp only [Subring.coe_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Valued.integer.mem_maximalIdeal_iff.mp hc).le
  · intro b hb
    have hz : 0 ≤ b := by
      have := hb ⟨0, ⟨0, (maximalIdeal O).zero_mem, mul_zero a⟩, rfl⟩
      simpa using this
    by_contra! h
    have ha : 0 < ‖(a : K)‖ := hz.trans_lt h
    obtain ⟨c, hc, hc'⟩ := NormedField.exists_lt_norm_lt K (div_nonneg hz ha.le)
      ((div_lt_one ha).2 h)
    let u : O := ⟨c, Valued.integer.mem_iff_norm_le_one.mpr hc'.le⟩
    have hu : u ∈ 𝔪 := Valued.integer.mem_maximalIdeal_iff.mpr hc'
    have hle : ‖(a : K) * c‖ ≤ b := hb ⟨a * u, ⟨u, hu, rfl⟩, rfl⟩
    exact ((div_lt_iff₀ ha).mp hc).not_ge (by simpa [norm_mul, mul_comm] using hle)

/-- Over a densely normed field the quotient by the product submodule `(a) × 𝔪` has
infinite length whenever `a` is a nonunit. -/
theorem length_quotient_prod_span_maximalIdeal_eq_top {a : O} (ha : a ∈ 𝔪) :
    Module.length O ((O × O) ⧸ Submodule.prod (Ideal.span {a}) 𝔪) = ⊤ := by
  rw [(quotientProdEquiv (Ideal.span {a}) 𝔪).length_eq, Module.length_prod]
  suffices h : Module.length O (O ⧸ Ideal.span {a}) = ⊤ by simp [h]
  by_contra h
  have hnoeth := (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp h)).1
  apply TauCeti.not_fg_maximalIdeal_integer (K := K)
  apply fg_of_fg_map_of_fg_inf_ker (Ideal.span {a}).mkQ (hnoeth.noetherian _)
  rw [ker_mkQ, inf_eq_right.mpr ((Ideal.span_singleton_le_iff_mem 𝔪).mpr ha)]
  exact fg_span_singleton _

-- The second projection of the product submodule is the non-finitely-generated maximal ideal.
example (I : Ideal O) : ¬ (Submodule.prod I 𝔪).FG := by
  intro h
  have hfg : Submodule.FG (maximalIdeal O) := by
    simpa only [prod_map_snd] using h.map (LinearMap.snd O O O)
  exact not_fg_maximalIdeal_integer hfg

end DenselyNormed

end TauCeti
