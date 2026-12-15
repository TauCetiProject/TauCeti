/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AddPDerivation.Torsion
import Mathlib.RingTheory.Jacobson.Ideal

/-!
# Additive `p`-derivations on `p`-local rings

A commutative ring `R` is `p`-local when every prime other than `p` is invertible in `R`; we
state this as the hypothesis `∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)`. In any commutative
ring with an additive `p`-derivation, `p`-power torsion is nilpotent
(`TauCeti.AddPDerivation.pow_eq_zero_of_natCast_pow_mul_eq_zero`).

If `R` is `p`-local, every element of finite additive order is killed by a power of `p` (by
`TauCeti.exists_natCast_pow_mul_eq_zero_of_mem_scalarTorsionIdeal`), hence is nilpotent. So a
nonzero `p`-local ring with an additive `p`-derivation has characteristic zero, and its rational
elements form a copy of `ℤ[S⁻¹]`; and the map to the torsion-free quotient detects units.

When moreover `p` is not invertible, a rational element `t` of `R` is a unit exactly when
`t ≠ 0` and `v_p(t) = 0` (`TauCeti.isUnit_unitDenSubringHom_iff`). Since `δ` acts on rational
elements by `t ↦ (t - t ^ p) / p`, which lowers positive valuations by one, iterating `δ` on a
nonzero rational element eventually produces a rational unit. This descent is the algebraic
input to the criterion of Carmeli, Schlank and Yanovski that bootstraps `1`-semiadditivity of a
stable `p`-local symmetric monoidal `∞`-category to higher semiadditivity.

## Main results

* `TauCeti.AddPDerivation.isNilpotent_of_mem_scalarTorsionIdeal`: in a `p`-local ring, torsion
  elements are nilpotent.
* `TauCeti.AddPDerivation.charZero`: a nonzero `p`-local ring with an additive `p`-derivation
  has characteristic zero.
* `TauCeti.AddPDerivation.isUnit_mk_scalarTorsionIdeal_iff`: the map to the torsion-free quotient
  detects units.
* `TauCeti.AddPDerivation.exists_isUnit_iterate`: some iterate of `δ` sends a nonzero rational
  element to a rational unit.

## References

* S. Carmeli, T. M. Schlank and L. Yanovski, *Ambidexterity in chromatic homotopy theory*,
  Invent. Math. 228 (2022), §4.1: Propositions 4.1.10, 4.1.11, 4.1.13 and 4.1.16; the proof of
  Proposition 4.3.7.
-/

public section

namespace TauCeti

variable {p : ℕ} {R : Type*} [CommRing R]

namespace AddPDerivation

variable [hp : Fact p.Prime] (δ : AddPDerivation p R)
include δ

section PLocal

variable (hR : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R))
include hR

/-- In a `p`-local ring with an additive `p`-derivation, every element of finite additive order is
nilpotent (Carmeli, Schlank and Yanovski, Proposition 4.1.10). -/
theorem isNilpotent_of_mem_scalarTorsionIdeal {x : R} (hx : x ∈ scalarTorsionIdeal ℤ R) :
    IsNilpotent x := by
  obtain ⟨d, hd⟩ := exists_natCast_pow_mul_eq_zero_of_mem_scalarTorsionIdeal hR hx
  exact ⟨_, δ.pow_eq_zero_of_natCast_pow_mul_eq_zero hd⟩

/-- A nonzero `p`-local ring with an additive `p`-derivation has characteristic zero, so
`ℤ[S⁻¹]` embeds into it (`TauCeti.unitDenSubringHom_injective`; Carmeli, Schlank and Yanovski,
Proposition 4.1.11). -/
theorem charZero [Nontrivial R] : CharZero R := by
  refine charZero_of_inj_zero fun n hn ↦ ?_
  by_contra hn0
  -- Otherwise `1` has finite additive order, hence is nilpotent.
  have h1 : (1 : R) ∈ scalarTorsionIdeal ℤ R :=
    mem_scalarTorsionIdeal_int_iff.mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn0, by simpa using hn⟩)
  exact not_isNilpotent_one (δ.isNilpotent_of_mem_scalarTorsionIdeal hR h1)

/-- In a `p`-local ring with an additive `p`-derivation, the map to the torsion-free quotient
`R ⧸ scalarTorsionIdeal ℤ R` detects units, since its kernel consists of nilpotent elements
(Carmeli, Schlank and Yanovski, Proposition 4.1.16). -/
theorem isUnit_mk_scalarTorsionIdeal_iff {x : R} :
    IsUnit (Ideal.Quotient.mk (scalarTorsionIdeal ℤ R) x) ↔ IsUnit x := by
  -- The torsion ideal consists of nilpotent elements, so it lies in the Jacobson radical.
  have : IsLocalHom (Ideal.Quotient.mk (scalarTorsionIdeal ℤ R)) :=
    isLocalHom_of_le_jacobson fun y hy ↦ Ring.mem_jacobson_iff.mpr fun z ↦
      ((Commute.all y z).isNilpotent_mul_right
        (δ.isNilpotent_of_mem_scalarTorsionIdeal hR hy)).isUnit_add_one
  exact isUnit_map_iff _ x

/-- **Descent to a rational unit** (Carmeli, Schlank and Yanovski, proof of Proposition 4.3.7): in
a `p`-local ring with an additive `p`-derivation `δ`, some iterate of `δ` sends a nonzero rational
element to a rational unit. If `p` is invertible every nonzero rational element is a unit;
otherwise `δ` acts on rational elements by `t ↦ (t - t ^ p) / p`, which lowers the `p`-adic
valuation by one until it reaches zero. -/
theorem exists_isUnit_iterate {x : R} (hx : x ∈ rationalSubring R) (hx0 : x ≠ 0) :
    ∃ k : ℕ, δ^[k] x ∈ rationalSubring R ∧ IsUnit (δ^[k] x) := by
  have : Nontrivial R := nontrivial_of_ne x 0 hx0
  obtain ⟨t, rfl⟩ := mem_rationalSubring_iff_exists_unitDenSubringHom.mp hx
  have ht0 : (t : ℚ) ≠ 0 := fun h ↦ hx0 (by rw [show t = 0 from Subtype.ext h, _root_.map_zero])
  by_cases hpR : IsUnit (p : R)
  · exact ⟨0, hx, isUnit_unitDenSubringHom_of_isUnit_natCast hR hpR ht0⟩
  -- The valuation of `t` is a natural number, since `p` does not divide its denominator.
  have hv := padicValRat_eq_padicValInt_num_of_not_isUnit hpR t
  -- Induct on the valuation: `δ` replaces `t` by `rat p t`, of valuation one less.
  suffices H : ∀ (v : ℕ) (t : unitDenSubring R), (t : ℚ) ≠ 0 → padicValRat p t = v →
      ∃ k : ℕ, δ^[k] (unitDenSubringHom R t) ∈ rationalSubring R ∧
        IsUnit (δ^[k] (unitDenSubringHom R t)) from H _ t ht0 hv
  intro v
  induction v with
  | zero =>
    intro t ht0 hv
    exact ⟨0, mem_rationalSubring_iff_exists_unitDenSubringHom.mpr ⟨t, rfl⟩,
      (isUnit_unitDenSubringHom_iff hR hpR t).mpr ⟨ht0, by simpa using hv⟩⟩
  | succ v ih =>
    intro t _ hv
    have hpos : 0 < padicValRat p t := by
      rw [hv]
      positivity
    obtain ⟨k, hk⟩ := ih ⟨rat p t, rat_mem_unitDenSubring t.property⟩
      (rat_ne_zero hpos) (by rw [padicValRat_rat hpos, hv]; push_cast; ring)
    refine ⟨k + 1, ?_⟩
    rwa [Function.iterate_succ_apply, δ.map_unitDenSubringHom t]

end PLocal

end AddPDerivation

end TauCeti
