/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.Dominance
import TauCeti.Algebra.Regular.SMul

/-!
# Specht multiplicities in Young permutation modules

For a Young diagram `lam` and a partition `μ` of its number of cells, the multiplicity of the
Specht representation `S^lam` in the Young permutation module `M^μ` over `ℚ` is the dimension
of the intertwiner space

`Hom_{Sₙ}(S^lam, M^μ)`.

This file defines that number as `TauCeti.spechtMultiplicity lam μ` and proves the unitriangular
part of Young's rule:

* it vanishes unless the shape of `lam` dominates `μ`;
* it is one when `μ` is the shape of `lam`.

These results describe the diagonal and the zero region of the Kostka multiplicity matrix.  In
particular, they supply the unitriangular part of the multiplicity statement in Young's rule.

## Main definitions

* `TauCeti.spechtMultiplicity`: the multiplicity of `S^lam` in `M^μ`.
* `TauCeti.spechtSelfMultiplicityEquiv`: the canonical equivalence
  `R ≃ₗ[R] Hom_{Sₙ}(S^lam, M^lam)` given by scalar multiples of the inclusion, over any
  commutative ring `R` in which multiplication by `2` is injective.

## Main results

* `TauCeti.spechtMultiplicity_eq_zero_of_not_dominates`: the multiplicity vanishes outside the
  dominance cone.
* `TauCeti.dominates_of_spechtMultiplicity_ne_zero`: a nonzero multiplicity forces dominance.
* `TauCeti.spechtSelfMultiplicityEquiv_symm_apply`: the inverse reads off the coefficient of
  `{t}` in the image of `e_t` for any tableau `t`.
* `TauCeti.spechtMultiplicity_self`: the diagonal multiplicity is one.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapters 4 and 13.
* B. E. Sagan, *The Symmetric Group*, 2nd ed. (2001), Section 2.11.
-/

public section

namespace TauCeti

open YoungTableau

variable {lam : YoungDiagram}

/-- **The multiplicity of `S^lam` in the Young permutation module `M^μ`**: the dimension of
the space of equivariant linear maps from the Specht representation of `lam` to `M^μ`.

Over `ℚ`, the group algebra of the symmetric group is semisimple and the rational Specht modules
are absolutely irreducible, so this intertwiner dimension is the number of copies of `S^lam` in
`M^μ`.  Young's rule identifies it with the Kostka number of the same two shapes. -/
noncomputable def spechtMultiplicity (lam : YoungDiagram) (μ : lam.card.Partition) : ℕ :=
  Module.finrank ℚ
    (Representation.IntertwiningMap (spechtSubrepresentation (R := ℚ) lam).toRepresentation
      (permutationModule (R := ℚ) μ).ρ)

/-- The Specht multiplicity is the dimension of the corresponding intertwiner space. -/
theorem spechtMultiplicity_def (lam : YoungDiagram) (μ : lam.card.Partition) :
    spechtMultiplicity lam μ = Module.finrank ℚ
      (Representation.IntertwiningMap (spechtSubrepresentation (R := ℚ) lam).toRepresentation
        (permutationModule (R := ℚ) μ).ρ) := (rfl)

/-- **The Specht multiplicity vanishes outside the dominance cone.**  This is the zero region of
the unitriangular multiplicity matrix in Young's rule. -/
@[simp]
theorem spechtMultiplicity_eq_zero_of_not_dominates (μ : lam.card.Partition)
    (h : ¬(shapePartition lam).Dominates μ) : spechtMultiplicity lam μ = 0 := by
  have : Subsingleton
      (Representation.IntertwiningMap (spechtSubrepresentation (R := ℚ) lam).toRepresentation
        (permutationModule (R := ℚ) μ).ρ) :=
    ⟨fun f g => sub_eq_zero.mp
      (intertwiningMap_eq_zero_of_not_dominates μ h (f - g))⟩
  exact Module.finrank_zero_of_subsingleton

/-- **A nonzero Specht multiplicity forces dominance.** -/
theorem dominates_of_spechtMultiplicity_ne_zero (μ : lam.card.Partition)
    (h : spechtMultiplicity lam μ ≠ 0) : (shapePartition lam).Dominates μ := by
  by_contra hdom
  exact h (spechtMultiplicity_eq_zero_of_not_dominates μ hdom)

/-! ### The diagonal intertwiner space -/

section CommRing

variable {R : Type*} [CommRing R]

/-- If the coefficient of `{t}` in `f e_t` vanishes, so does `f`.  The column group acts
on `f e_t` by its sign, and every tabloid outside the orbit of `{t}` is fixed by a column
transposition. -/
private theorem intertwiningMap_eq_zero_of_coeff_eq_zero (h2 : IsLeftRegular (2 : R))
    (t : YoungTableau lam)
    (f : Representation.IntertwiningMap (spechtSubrepresentation (R := R) lam).toRepresentation
      (permutationModule (R := R) (shapePartition lam)).ρ)
    (hf : (f ⟨polytabloid t, polytabloid_mem_spechtSubrepresentation t⟩).coeff (tabloid t) = 0) :
    f = 0 := by
  let e : (spechtSubrepresentation (R := R) lam).toSubmodule :=
    ⟨polytabloid t, polytabloid_mem_spechtSubrepresentation t⟩
  have hcoeff (q : Equiv.Perm (Fin lam.card)) (hq : q ∈ colSubgroup t)
      (T : Equiv.Perm (Fin lam.card) ⧸ youngSubgroup (shapePartition lam)) :
      (f e).coeff (q⁻¹ • T) = ((Equiv.Perm.sign q : ℤ) : R) * (f e).coeff T := by
    have he : (spechtSubrepresentation (R := R) lam).toRepresentation q e =
        ((Equiv.Perm.sign q : ℤ) : R) • e := by
      apply Subtype.ext
      simp only [Subrepresentation.coe_toRepresentation_apply, Submodule.coe_smul, e]
      rw [← polytabloid_relabel, polytabloid_relabel_of_mem_colSubgroup hq]
    rw [← Representation.coeff_ofMulAction, ← f.isIntertwining, he, map_smul,
      MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  have he : f e = 0 := by
    ext T
    rw [MonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
    obtain ⟨s, rfl⟩ := tabloid_surjective T
    by_cases h : RowMeetsColumnTwice s t
    · obtain ⟨x, y, hxy, hr, hc⟩ := (rowMeetsColumnTwice_def _ _).mp h
      apply h2.isSMulRegular.eq_zero_of_eq_neg
      simpa [Equiv.Perm.sign_swap hxy, smul_tabloid_eq_self_iff.mpr (swap_mem_rowSubgroup hr)]
        using hcoeff _ (swap_mem_colSubgroup hc) (tabloid s)
    · obtain ⟨q, hq, hs⟩ := exists_mem_colSubgroup_tabloid_eq_inv_smul h
      rw [hs, hcoeff q hq, hf, mul_zero]
  apply Representation.IntertwiningMap.ext
  rw [Representation.IntertwiningMap.zero_toLinearMap]
  refine (Submodule.linearMap_eq_zero_iff_of_span_eq_top f.toLinearMap
    (spechtSubrepresentation_span_orbit_polytabloid_eq_top t)).2 ?_
  rintro ⟨_, ⟨σ, rfl⟩⟩
  rw [Representation.IntertwiningMap.toLinearMap_apply, f.isIntertwining, he, map_zero]

/-- **Every diagonal intertwiner is a unique scalar multiple of the inclusion** `S^lam ↪ M^lam`
when multiplication by `2` is injective in `R`. The scalar is the coefficient of `{t}` in the
image of `e_t` for any tableau `t`, even when the order of its column group is zero in `R`. -/
noncomputable def spechtSelfMultiplicityEquiv (lam : YoungDiagram) (h2 : IsLeftRegular (2 : R)) :
    R ≃ₗ[R] Representation.IntertwiningMap (spechtSubrepresentation (R := R) lam).toRepresentation
      (permutationModule (R := R) (shapePartition lam)).ρ :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton R _ (spechtSubrepresentation (R := R) lam).subtype) <| by
    obtain ⟨t⟩ := YoungTableau.nonempty lam
    let e : (spechtSubrepresentation (R := R) lam).toSubmodule :=
      ⟨polytabloid t, polytabloid_mem_spechtSubrepresentation t⟩
    constructor
    · intro a b h
      apply toSpanSingleton_polytabloid_injective (R := R) t
      simpa only [LinearMap.toSpanSingleton_apply, Representation.IntertwiningMap.smul_apply,
        Subrepresentation.coe_subtype, e] using DFunLike.congr_fun h e
    · intro f
      refine ⟨(f e).coeff (tabloid t), Eq.symm <| sub_eq_zero.mp ?_⟩
      apply intertwiningMap_eq_zero_of_coeff_eq_zero h2 t
      simp [e]

/-- The diagonal equivalence sends `κ` to `κ` times the inclusion. -/
@[simp]
theorem spechtSelfMultiplicityEquiv_apply (lam : YoungDiagram) (h2 : IsLeftRegular (2 : R))
    (κ : R) :
    spechtSelfMultiplicityEquiv lam h2 κ = κ • (spechtSubrepresentation (R := R) lam).subtype :=
  (rfl)

/-- The inverse diagonal equivalence recovers the scalar from the coefficient of `{t}` in
`f e_t`. Any tableau `t` works; it is not determined by the left-hand side. -/
theorem spechtSelfMultiplicityEquiv_symm_apply (h2 : IsLeftRegular (2 : R)) (t : YoungTableau lam)
    (f : Representation.IntertwiningMap (spechtSubrepresentation (R := R) lam).toRepresentation
      (permutationModule (R := R) (shapePartition lam)).ρ) :
    (spechtSelfMultiplicityEquiv lam h2).symm f =
      (f ⟨polytabloid t, polytabloid_mem_spechtSubrepresentation t⟩).coeff (tabloid t) := by
  obtain ⟨κ, rfl⟩ := (spechtSelfMultiplicityEquiv lam h2).surjective f
  rw [LinearEquiv.symm_apply_apply, spechtSelfMultiplicityEquiv_apply lam h2 κ]
  simp only [Representation.IntertwiningMap.smul_apply, Subrepresentation.coe_subtype,
    MonoidAlgebra.coeff_smul_apply, polytabloid_coeff_tabloid, smul_eq_mul, mul_one]

end CommRing

/-- **The diagonal Specht multiplicity is one.**  There is exactly one copy of `S^lam` in
`M^lam`: every equivariant map `S^lam → M^lam` is a scalar multiple of the inclusion. -/
@[simp]
theorem spechtMultiplicity_self (lam : YoungDiagram) :
    spechtMultiplicity lam (shapePartition lam) = 1 := by
  have h2 : IsLeftRegular (2 : ℚ) := (IsRegular.of_ne_zero two_ne_zero).left
  rw [spechtMultiplicity, ← (spechtSelfMultiplicityEquiv lam h2).finrank_eq]
  exact Module.finrank_self ℚ

end TauCeti
