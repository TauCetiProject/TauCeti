/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.DecentBasis.Existence
public import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Valuation

/-!
# The slope decomposition over a complete discretely valued field

Let `O` be a complete discrete valuation ring with algebraically closed residue field of
characteristic `p` and fraction field `L`, let `φ` be an endomorphism of `O` which lifts the
`p ^ f`-power Frobenius, with `f ≠ 0`, and let `σ` be its extension to `L`. By the Dieudonné–Manin
theorem, a finite-dimensional `L`-vector space with an injective `σ`-semilinear endomorphism `Φ` is
the direct sum of the slope spaces of `Φ` with respect to a uniformizer `π` fixed by `φ`. The slope
spaces do not depend on the uniformizer.

## Main results

* `LinearMap.iSup_slopeSpace_eq_top`: the slope spaces span.
* `LinearMap.isInternal_slopeSpace_of_irreducible`: if the slope spaces span, in finite or infinite
  dimension, then the space is their internal direct sum.
* `LinearMap.slopeSpace_eq_of_irreducible`: the slope spaces do not depend on the uniformizer.

## References

* M. Demazure, *Lectures on p-divisible groups*, Lecture Notes in Math. 302, Springer, 1972,
  Chapter IV.
-/

public section

open IsLocalRing Module

namespace LinearMap

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {φ : O →+* O} {π ϖ : O}
  {L : Type*} [Field L] [Algebra O L] {σ : L →+* L}
  {V : Type*} [AddCommMonoid V] [Module L V] {Φ : V →ₛₗ[σ] V}

/-- **The slope decomposition over a discretely valued field.** Let `σ` be the extension to the
fraction field `L` of an endomorphism `φ` of a discrete valuation ring `O` which maps a uniformizer
`π` to a uniformizer. If the slope spaces of a `σ`-semilinear endomorphism of `V` span `V`, then
`V` is their internal direct sum. -/
theorem isInternal_slopeSpace_of_irreducible [IsFractionRing O L]
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hπ : Irreducible π)
    (hφπ : Irreducible (φ π)) (h : ⨆ q, Φ.slopeSpace (algebraMap O L π) q = ⊤) :
    DirectSum.IsInternal (Φ.slopeSpace (algebraMap O L π)) :=
  have hπv := TauCeti.IsDiscreteValuationRing.isUniformizer_algebraMap_of_irreducible L hπ
  isInternal_slopeSpace (TauCeti.IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ
    hφπ) hπv.ne_zero hπv.val_lt_one.ne h

variable {p f : ℕ} [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O]

/-- **The slope spaces span.** Let `O` be a complete discrete valuation ring with algebraically
closed residue field of characteristic `p`, let `φ` be an endomorphism of `O` which fixes a
uniformizer `π` and lifts the `p ^ f`-power Frobenius, with `f ≠ 0`, and let `σ` be its extension to
the fraction field `L`. The slope spaces of an injective `σ`-semilinear endomorphism of a
finite-dimensional `L`-vector space span it. -/
theorem iSup_slopeSpace_eq_top [IsFractionRing O L] {V : Type*} [AddCommMonoid V] [Module L V]
    [Module.Finite L V] {Φ : V →ₛₗ[σ] V}
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
    (hΦ : Function.Injective Φ) : ⨆ q, Φ.slopeSpace (algebraMap O L π) q = ⊤ :=
  let := Module.addCommMonoidToAddCommGroup L (M := V)
  (iSup_slopeSpace Φ _).trans (span_iterate_eq_zpow_smul_eq_top hσ hf hφ hπ hφπ hΦ)

omit [Fact p.Prime] in
/-- **Slope spaces do not depend on the uniformizer.** Let `O` be a complete discrete valuation
ring with algebraically closed residue field of characteristic `p`, let `φ` be an endomorphism of
`O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`, and let `σ` be an extension of `φ` to a
field `L` over `O`. A `σ`-semilinear endomorphism of an `L`-vector space has the same slope spaces
with respect to all uniformizers of `O`. -/
theorem slopeSpace_eq_of_irreducible (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x))
    (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π)
    (hϖ : Irreducible ϖ) (q : ℚ) :
    Φ.slopeSpace (algebraMap O L π) q = Φ.slopeSpace (algebraMap O L ϖ) q := by
  have key {π ϖ : O} (hπ : Irreducible π) (hϖ : Irreducible ϖ) :
      Φ.slopeSpace (algebraMap O L π) q ≤ Φ.slopeSpace (algebraMap O L ϖ) q := by
    refine slopeSpace_le_iff.2 fun r a x hr ha hx ↦ ?_
    obtain ⟨u, hu⟩ := exists_units_iterate_smul_eq_of_irreducible hσ hf hφ hπ hϖ hr hx
    exact (Submodule.smul_mem_iff' _ (Units.map (algebraMap O L : O →* L) u)).1
      (mem_slopeSpace_of_iterate_eq hr ha hu)
  exact (key hπ hϖ).antisymm (key hϖ hπ)

end LinearMap
