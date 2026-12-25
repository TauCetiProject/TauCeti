/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.RelativeTrace

/-!
# Block idempotents from character sums

Let `ρ` be a representation of a finite group `G` on a finite free module over a commutative ring
`k`, with character `χ`, whose matrix coefficients satisfy the orthogonality relations with a
constant `c` in `k`. Then `c ∑_g χ(g⁻¹) g` is a relative trace from the trivial subgroup, and over a
domain it is a block idempotent of `k[G]`. For a character of defect zero these relations hold over
a local ring of residue characteristic `p`, so its idempotent is a block there.

## Main results

* `Representation.IsMatrixCoefficientOrthogonal.sum_conjRepresentation_eq_smul_characterSum`:
  `c ∑_g χ(g⁻¹) g` is a relative trace `Tr_1^G(a)`.
* `Representation.IsMatrixCoefficientOrthogonal.isBlockIdempotent_smul_characterSumCenter`: over a
  domain, `c ∑_g χ(g⁻¹) g` is a block idempotent when `ρ` acts on a nonzero module.
-/

public section

namespace Representation.IsMatrixCoefficientOrthogonal

open TauCeti.Representation

variable {k G V : Type*} [CommRing k] [Group G] [Fintype G] [AddCommGroup V]
  [Module k V] {ρ : Representation k G V} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {β : Module.Basis ι k V} {c : k}

/-- **The idempotent of a character is a relative trace from `1`.** If the matrix coefficients of
`ρ` satisfy the orthogonality relations with constant `c`, then for every index `i`,
`c ∑_g χ(g⁻¹) g = Tr_1^G(a)` with `a = c² ∑_g ρ(g⁻¹)ᵢᵢ g`. -/
theorem sum_conjRepresentation_eq_smul_characterSum (h : ρ.IsMatrixCoefficientOrthogonal β c)
    (i : ι) :
    ∑ x, TauCeti.conjRepresentation k G x
        (∑ g, MonoidAlgebra.single g (c * (c * LinearMap.toMatrix β β (ρ g⁻¹) i i))) =
      c • characterSum ρ := by
  have hcoeff (f : G → k) (g : G) :
      (∑ g, MonoidAlgebra.single g (f g) : MonoidAlgebra k G).coeff g = f g := by
    classical
    simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]
  ext g
  rw [MonoidAlgebra.coeff_smul_apply, characterSum_coeff, Representation.character,
    ← h.mul_sum_toMatrix_conj_eq_trace i g, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
    MonoidAlgebra.coeff_sum, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [TauCeti.coeff_conjRepresentation, hcoeff]

variable [IsDomain k] [Nonempty ι]

/-- **Primitivity of the idempotent of a character.** Over a domain, if the matrix coefficients of
`ρ` on a nonzero free module satisfy the orthogonality relations with constant `c`, then
`c ∑_g χ(g⁻¹) g` is a block idempotent of `k[G]`. -/
theorem isBlockIdempotent_smul_characterSumCenter (h : ρ.IsMatrixCoefficientOrthogonal β c) :
    TauCeti.IsBlockIdempotent (c • characterSumCenter ρ) := by
  -- `c ∑_g χ(g⁻¹) g` acts on `ρ` as the identity, and a central idempotent below it acts on `ρ`
  -- as `0` or `1`, so it is `0` or all of it.
  have hcoe : ((c • characterSumCenter ρ : Subalgebra.center k (MonoidAlgebra k G)) :
      MonoidAlgebra k G) = c • characterSum ρ := by
    rw [Subalgebra.coe_smul, characterSumCenter_coe]
  have : Module.Free k V := .of_basis β
  have : Nontrivial V := β.repr.toEquiv.nontrivial
  -- an element acting as the scalar `a` multiplies `c ∑ g, χ(g⁻¹) g` by `a`
  have hmul (f : Subalgebra.center k (MonoidAlgebra k G)) {a : k}
      (ha : ρ.asAlgebraHom f = a • 1) :
      f * (c • characterSumCenter ρ) = a • (c • characterSumCenter ρ) := by
    refine Subtype.ext ?_
    rw [Subalgebra.coe_mul, hcoe, Subalgebra.coe_smul, hcoe, mul_smul_comm, smul_comm a c]
    congr 1
    ext g
    rw [ρ.mul_characterSum_coeff, ha, mul_smul_comm, mul_one, map_smul,
      MonoidAlgebra.coeff_smul_apply, characterSum_coeff, Representation.character]
  have hact := h.asAlgebraHom_smul_characterSum
  rw [← hcoe] at hact
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq ?_ (fun h0 ↦ ?_) fun f hf _ hfe ↦ ?_
  · rw [IsIdempotentElem, hmul _ (hact.trans (one_smul k _).symm), one_smul]
  · rw [h0, ZeroMemClass.coe_zero, map_zero] at hact
    exact one_ne_zero hact.symm
  · rw [← hfe]
    rcases asAlgebraHom_eq_zero_or_eq_one_of_span_range_eq_top h.span_range_eq_top
      (hf.map (Subalgebra.val _)) f.property with h0 | h1
    · exact .inl ((hmul f (h0.trans (zero_smul k _).symm)).trans (zero_smul k _))
    · exact .inr ((hmul f (h1.trans (one_smul k _).symm)).trans (one_smul k _))

end Representation.IsMatrixCoefficientOrthogonal
