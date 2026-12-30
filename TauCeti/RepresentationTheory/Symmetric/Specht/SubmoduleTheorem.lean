/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Symmetric.Dominance
public import TauCeti.RepresentationTheory.Symmetric.Factorization
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module
import Mathlib.RepresentationTheory.Maschke
import TauCeti.Algebra.Regular.SMul
import TauCeti.RepresentationTheory.InvariantForm.Radical

/-!
# James's submodule theorem, and the irreducibility of the Specht module

Over any field, every subrepresentation `U` of the Young permutation module `M^μ` is comparable with
the Specht module `S^μ` in a very strong sense: either `S^μ ≤ U`, or `U` is orthogonal to `S^μ` for
the tabloid form.  This dichotomy is **James's submodule theorem**, and it is proved here
(`TauCeti.spechtSubrepresentation_le_or_le_orthogonal`).  When `S^μ` meets its orthogonal complement
only in zero, a subrepresentation strictly inside `S^μ` is orthogonal to `S^μ` and therefore zero,
so `S^μ` is an atom of the lattice of subrepresentations of `M^μ`, hence irreducible.  This happens
over an ordered field, where the tabloid form is positive definite, and over every field in which
`n!` is not zero.  Over a field of small positive characteristic `S^μ` can meet its orthogonal
complement; that intersection is studied in
`TauCeti/RepresentationTheory/Symmetric/Specht/FormRadical.lean`.

The engine is the behaviour of the column antisymmetrizer `b_t` on a single tabloid, which is
James's Lemma 4.6: over any commutative ring, `b_t · {s}` is either `0` or `± e_t`
(`TauCeti.YoungTableau.exists_eq_smul_polytabloid_single`).  Writing `{s} = σ · {t}`, the two cases
are exactly the two cases of the row/column criterion of
`TauCeti.RepresentationTheory.Symmetric.Vanishing`, read with the roles of the two tableaux
exchanged.

* If a row of `relabel σ t` meets a column of `t` in two distinct labels `x ≠ y`, then the
  transposition `τ` of `x` and `y` lies in the column group of `t` while fixing the tabloid `{s}`.
  The map `q ↦ q τ` is then a fixed-point-free involution of the column group that keeps `q · {s}`
  and changes the sign of `q`, so the summands `sign q • (q · {s})` of `b_t · {s}` cancel in pairs
  and `b_t · {s} = 0`, over rings of characteristic two as well.
* Otherwise the row-column factorization of
  `TauCeti.RepresentationTheory.Symmetric.Factorization` writes `σ⁻¹ = p q` with `p` in the row
  group and `q` in the column group of `t`.  The row group is the stabilizer of `{t}`, so
  `{s} = q⁻¹ · {t}` (`TauCeti.YoungTableau.exists_mem_colSubgroup_tabloid_eq_inv_smul`),
  and `b_t` absorbs `q⁻¹` through its sign: `b_t · {s} = sign q • e_t`.

By linearity `b_t` sends every vector `v` of `M^μ` to a multiple of `e_t`.  Since `b_t` is
self-adjoint for the tabloid form
(`TauCeti.YoungTableau.tabloidForm_asAlgebraHom_columnAntisymmetrizer`) and `e_t = b_t · {t}` has
coefficient `1` at `{t}`, the multiple is `⟨v, e_t⟩`: over any commutative ring,

`b_t v = ⟨v, e_t⟩ e_t`

(`TauCeti.YoungTableau.asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul`).  This gives the
dichotomy.  Either some vector of `U` is not orthogonal to `e_t` -- and then `e_t` itself lies in
`U`, and with it the span of its orbit, which is all of `S^μ` -- or `U`, being invariant, is
orthogonal to the whole orbit of `e_t`.

The dimension of `S^μ`, the standard basis of polytabloids indexing it, and the statement that
the `S^μ` exhaust the irreducibles of `Sₙ` and are pairwise non-isomorphic are not proved here.
Neither is the comparison of `S^μ` with the left ideal `ℚ[Sₙ] c_t`, which is
irreducible by
`TauCeti.YoungTableau.isIrreducible_spechtIdealRep` through an argument that shares the row-column
factorization but not the tabloid form.

## Main results

* `TauCeti.YoungTableau.eq_coeff_smul_polytabloid_of_forall_mem_colSubgroup`: when multiplication
  by `2` is injective, every vector on which the column group acts by sign is a multiple of `e_t`.
* `TauCeti.YoungTableau.exists_eq_smul_polytabloid_single`: the column antisymmetrizer sends a
  tabloid to a multiple of the polytabloid (James's Lemma 4.6).
* `TauCeti.YoungTableau.tabloidForm_asAlgebraHom_columnAntisymmetrizer`: the column
  antisymmetrizer is self-adjoint for the tabloid form.
* `TauCeti.YoungTableau.asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul`: the identity
  `b_t v = ⟨v, e_t⟩ e_t` over any commutative ring.
* `TauCeti.spechtSubrepresentation_le_or_le_orthogonal`: **James's submodule theorem**, over any
  field.
* `TauCeti.isAtom_spechtSubrepresentation` and `TauCeti.isIrreducible_spechtSubrepresentation`:
  a Specht module that meets its orthogonal complement only in zero is a minimal subrepresentation
  of `M^μ`, hence irreducible.
* `TauCeti.disjoint_orthogonalSubrepresentation_spechtSubrepresentation`: this holds over every
  field in which `n!` is not zero.
* `TauCeti.isIrreducible_spechtModule_of_natCast_factorial_ne_zero`: the partition-indexed form,
  with `TauCeti.isIrreducible_spechtModule` the instance in characteristic zero.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4:
  Lemma 4.6, the submodule theorem 4.8, and the case `S^μ ∩ (S^μ)^⊥ = 0` of Theorem 4.9.
* B. E. Sagan, *The Symmetric Group*, 2nd ed. (2001), Section 2.4.
-/

public section

namespace TauCeti

open YoungDiagram (ofPartition card_ofPartition)
open scoped BigOperators

namespace YoungTableau

/-! ### James's lemma: the column antisymmetrizer of a tabloid -/

/-- If no row of `s` meets a column of `t` twice, then `{s}` lies in the column-group orbit
of `{t}`. The inverse occurs because the row-column factorization applies to the permutation
relabelling `s` to `t`. -/
theorem exists_mem_colSubgroup_tabloid_eq_inv_smul {μ : YoungDiagram} {s t : YoungTableau μ}
    (h : ¬ RowMeetsColumnTwice s t) :
    ∃ q ∈ colSubgroup t, tabloid s = q⁻¹ • tabloid t := by
  obtain ⟨σ, rfl⟩ := exists_relabel_eq t s
  rw [rowMeetsColumnTwice_relabel_left_iff] at h
  obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_mul.mp (mem_mul_of_not_rowMeetsColumnTwice h)
  have hσ : σ = q⁻¹ * p⁻¹ := by rw [← mul_inv_rev, hpq, inv_inv]
  refine ⟨q, SetLike.mem_coe.mp hq, ?_⟩
  rw [tabloid_relabel, hσ, mul_smul,
    smul_tabloid_eq_self_iff.mpr (inv_mem (SetLike.mem_coe.mp hp))]

variable {R : Type*} [CommRing R] {μ : YoungDiagram}

/-- **The column-sign line.** If the column group of `t` acts on `v` by sign and multiplication
by `2` is injective, then `v` is the multiple of `e_t` given by its coefficient at `{t}`.
Only `2` needs to be cancelled, not the order of the column group. -/
theorem eq_coeff_smul_polytabloid_of_forall_mem_colSubgroup (h2 : IsLeftRegular (2 : R))
    (t : YoungTableau μ) (v : (permutationModule (R := R) (shapePartition μ)).V)
    (hv : ∀ q ∈ colSubgroup t, (permutationModule (R := R) (shapePartition μ)).ρ q v =
      ((Equiv.Perm.sign q : ℤ) : R) • v) :
    v = v.coeff (tabloid t) • polytabloid (R := R) t := by
  let w := v - v.coeff (tabloid t) • polytabloid (R := R) t
  suffices hw : w = 0 from sub_eq_zero.mp hw
  have hw₀ : w.coeff (tabloid t) = 0 := by simp [w]
  have hcoeff (q : Equiv.Perm (Fin μ.card)) (hq : q ∈ colSubgroup t)
      (T : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) :
      w.coeff (q⁻¹ • T) = ((Equiv.Perm.sign q : ℤ) : R) * w.coeff T := by
    have hw : (permutationModule (R := R) (shapePartition μ)).ρ q w =
        ((Equiv.Perm.sign q : ℤ) : R) • w := by
      dsimp only [w]
      rw [map_sub, hv q hq, map_smul, ← polytabloid_relabel,
        polytabloid_relabel_of_mem_colSubgroup hq, smul_sub, smul_comm (v.coeff (tabloid t))]
    rw [← Representation.coeff_ofMulAction, hw, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  ext T
  rw [MonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
  obtain ⟨s, rfl⟩ := tabloid_surjective T
  by_cases h : RowMeetsColumnTwice s t
  · -- A column transposition fixes this tabloid but negates its coefficient.
    obtain ⟨x, y, hxy, hr, hc⟩ := (rowMeetsColumnTwice_def _ _).mp h
    apply h2.isSMulRegular.eq_zero_of_eq_neg
    simpa [Equiv.Perm.sign_swap hxy, smul_tabloid_eq_self_iff.mpr (swap_mem_rowSubgroup hr)]
      using hcoeff _ (swap_mem_colSubgroup hc) (tabloid s)
  · obtain ⟨q, hq, hs⟩ := exists_mem_colSubgroup_tabloid_eq_inv_smul h
    rw [hs, hcoeff q hq, hw₀, mul_zero]

attribute [local instance] YoungTableau.decidablePredMemColSubgroup

/-- When no row of `s` meets a column of `t` twice, the column antisymmetrizer of `t` sends the
tabloid of `s` to a signed multiple of the polytabloid `e_t`, the sign being that of some
permutation. -/
private theorem exists_asAlgebraHom_columnAntisymmetrizer_single_eq_sign_smul
    (s t : YoungTableau μ) (h : ¬ RowMeetsColumnTwice s t) :
    ∃ q : Equiv.Perm (Fin μ.card),
      (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
          (columnAntisymmetrizer (R := R) t) (MonoidAlgebra.single (tabloid s) 1) =
        ((Equiv.Perm.sign q : ℤ) : R) • polytabloid (R := R) t := by
  obtain ⟨q, hq, hs⟩ := exists_mem_colSubgroup_tabloid_eq_inv_smul h
  refine ⟨q, ?_⟩
  have htab : MonoidAlgebra.single (tabloid s) (1 : R) =
      (permutationModule (R := R) (shapePartition μ)).ρ q⁻¹
        (MonoidAlgebra.single (tabloid t) 1) := by
    rw [Representation.ofMulAction_single, hs]
  rw [htab, ← Representation.asAlgebraHom_single_one
      (permutationModule (R := R) (shapePartition μ)).ρ,
    ← mul_apply_eq_comp, ← map_mul,
    mul_columnAntisymmetrizer_right t ⟨q⁻¹, inv_mem hq⟩,
    Equiv.Perm.sign_inv, map_smul, LinearMap.smul_apply, ← polytabloid_def]

/-- **James's Lemma 4.6.**  Over any commutative ring, the column antisymmetrizer of `t` sends a
`μ`-tabloid to a multiple of the polytabloid `e_t`; the multiple is `0` or a sign. -/
theorem exists_eq_smul_polytabloid_single (t : YoungTableau μ)
    (T : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) :
    ∃ κ : R, (κ = 0 ∨ κ = 1 ∨ κ = -1) ∧
      (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
          (columnAntisymmetrizer (R := R) t) (MonoidAlgebra.single T 1) =
        κ • polytabloid (R := R) t := by
  obtain ⟨s, rfl⟩ := tabloid_surjective T
  by_cases h : RowMeetsColumnTwice s t
  · -- The transposition of the two shared labels is a nonidentity column permutation of `t`
    -- fixing the tabloid of `s`.
    obtain ⟨x, y, hxy, hrow, hcol⟩ := (rowMeetsColumnTwice_def _ _).mp h
    exact ⟨0, Or.inl rfl, by
      rw [zero_smul]
      exact asAlgebraHom_columnAntisymmetrizer_single_eq_zero t (shapePartition μ) (tabloid s)
        (swap_mem_colSubgroup hcol) (Equiv.swap_eq_one_iff.not.mpr hxy)
        (smul_tabloid_eq_self_iff.mpr (swap_mem_rowSubgroup hrow))⟩
  · obtain ⟨q, hq⟩ := exists_asAlgebraHom_columnAntisymmetrizer_single_eq_sign_smul (R := R) s t h
    refine ⟨((Equiv.Perm.sign q : ℤ) : R), Or.inr ?_, hq⟩
    rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [h]

/-! ### The column antisymmetrizer and the tabloid form -/

/-- **The column antisymmetrizer is self-adjoint for the tabloid form**, over any commutative
ring: `⟨b_t v, w⟩ = ⟨v, b_t w⟩` for all `v` and `w` in the Young permutation module. -/
theorem tabloidForm_asAlgebraHom_columnAntisymmetrizer (t : YoungTableau μ)
    (v w : (permutationModule (R := R) (shapePartition μ)).V) :
    tabloidForm (R := R) (shapePartition μ)
        ((permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
          (columnAntisymmetrizer (R := R) t) v) w =
      tabloidForm (R := R) (shapePartition μ) v
        ((permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
          (columnAntisymmetrizer (R := R) t) w) := by
  -- The symmetric group acts by isometries, so moving a permutation across the form inverts it, and
  -- inversion is a sign-preserving involution of the column group.
  rw [asAlgebraHom_columnAntisymmetrizer_apply, asAlgebraHom_columnAntisymmetrizer_apply,
    map_sum, LinearMap.sum_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.inv (colSubgroup t)) _ _ fun q => ?_
  rw [map_smul, LinearMap.smul_apply, map_smul]
  simp only [Equiv.inv_apply, InvMemClass.coe_inv, Equiv.Perm.sign_inv, smul_eq_mul]
  rw [permutationForm_ofMulAction_left]

/-- **The column antisymmetrizer acts on `M^μ` by `v ↦ ⟨v, e_t⟩ e_t`**, over any commutative ring,
where `⟨·, ·⟩` is the tabloid form and `e_t` the polytabloid of `t`. -/
theorem asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul (t : YoungTableau μ)
    (v : (permutationModule (R := R) (shapePartition μ)).V) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := R) t) v =
      tabloidForm (R := R) (shapePartition μ) v (polytabloid (R := R) t) •
        polytabloid (R := R) t := by
  -- Both sides are linear in `v`, so take `v` to be a tabloid.
  suffices h : (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
      (columnAntisymmetrizer (R := R) t) =
        (tabloidForm (R := R) (shapePartition μ) (polytabloid (R := R) t)).smulRight
          (polytabloid (R := R) t) by
    rw [permutationForm_comm]
    exact DFunLike.congr_fun h v
  refine (permutationModuleBasis (R := R) (shapePartition μ)).ext fun T ↦ ?_
  rw [MonoidAlgebra.basis_apply, LinearMap.smulRight_apply, permutationForm_comm]
  obtain ⟨κ, -, hκ⟩ := exists_eq_smul_polytabloid_single (R := R) t T
  -- The coefficient `κ` is read off at the tabloid of `t`, where `e_t` has coefficient `1`.
  have h := tabloidForm_asAlgebraHom_columnAntisymmetrizer (R := R) t (MonoidAlgebra.single T 1)
    (MonoidAlgebra.single (tabloid t) 1)
  rw [← polytabloid_def, hκ, map_smul, LinearMap.smul_apply, permutationForm_single_right,
    polytabloid_coeff_tabloid, mul_one, smul_eq_mul, mul_one] at h
  rw [hκ, h]

end YoungTableau

/-! ### The submodule theorem -/

open YoungTableau

/-- **James's submodule theorem.**  Over any field, a subrepresentation `U` of the Young permutation
module `M^μ` either contains the Specht module `S^μ` or is orthogonal to it for the tabloid form. -/
theorem spechtSubrepresentation_le_or_le_orthogonal {k : Type*} [Field k] (μ : YoungDiagram)
    (U : Subrepresentation (permutationModule (R := k) (shapePartition μ)).ρ) :
    spechtSubrepresentation (R := k) μ ≤ U ∨
      U ≤ orthogonalSubrepresentation (spechtSubrepresentation (R := k) μ) := by
  obtain ⟨t⟩ := YoungTableau.nonempty μ
  rw [← cyclicSubrepresentation_polytabloid t]
  rcases (Representation.isInvariantForm_iff.mpr
    (tabloidForm_invariant _)).cyclicSubrepresentation_le_or_forall_apply_eq_zero
      (asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul t) U with h | h
  · exact .inl h
  · refine .inr ?_
    rw [← Subrepresentation.toSubmodule_le_toSubmodule, toSubmodule_orthogonalSubrepresentation]
    intro u hu
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    exact (permutationForm_comm w u).trans (h u hu w hw)

/-! ### Irreducibility -/

section Field

variable {k : Type*} [Field k]

/-- **The tabloid form is nondegenerate on the Specht module when the order of the symmetric group
is not zero in the field**: over a field in which `(μ.card)!` is not zero, `S^μ` meets its
orthogonal complement for the tabloid form only in zero. -/
theorem disjoint_orthogonalSubrepresentation_spechtSubrepresentation (μ : YoungDiagram)
    (h : (μ.card.factorial : k) ≠ 0) :
    Disjoint (spechtSubrepresentation (R := k) μ)
      (orthogonalSubrepresentation (spechtSubrepresentation (R := k) μ)) := by
  have : NeZero (Nat.card (Equiv.Perm (Fin μ.card)) : k) :=
    ⟨by rwa [Nat.card_perm, Nat.card_fin]⟩
  -- By Maschke's theorem the intersection has an invariant complement `W`.
  obtain ⟨W, hW⟩ := exists_isCompl (spechtSubrepresentation (R := k) μ ⊓
    orthogonalSubrepresentation (spechtSubrepresentation (R := k) μ))
  rw [disjoint_iff]
  rcases spechtSubrepresentation_le_or_le_orthogonal μ W with hle | hle
  · -- If `W` contains `S^μ`, then it contains the intersection, which is therefore zero.
    exact hW.disjoint.eq_bot_of_le (inf_le_left.trans hle)
  · -- Otherwise `W` is orthogonal to `S^μ`, hence so is all of `M^μ`; but `e_t` and `{t}` pair to
    -- `1`.
    have htop : orthogonalSubrepresentation (spechtSubrepresentation (R := k) μ) = ⊤ :=
      top_le_iff.mp (hW.sup_eq_top.ge.trans (sup_le inf_le_right hle))
    obtain ⟨t⟩ := YoungTableau.nonempty μ
    have hmem : MonoidAlgebra.single (tabloid t) (1 : k) ∈
        (orthogonalSubrepresentation (spechtSubrepresentation (R := k) μ)).toSubmodule := by
      rw [htop, Subrepresentation.toSubmodule_top]
      exact Submodule.mem_top
    rw [toSubmodule_orthogonalSubrepresentation, LinearMap.BilinForm.mem_orthogonal_iff] at hmem
    have h0 : tabloidForm (R := k) (shapePartition μ) (polytabloid (R := k) t)
        (MonoidAlgebra.single (tabloid t) 1) = 0 :=
      hmem _ (polytabloid_mem_spechtSubrepresentation t)
    rw [permutationForm_single_right, polytabloid_coeff_tabloid, mul_one] at h0
    exact absurd h0 one_ne_zero

/-- **The Specht module is a minimal subrepresentation of `M^μ`** as soon as it meets its orthogonal
complement only in zero.  The hypothesis holds over an ordered field
(`TauCeti.isCompl_orthogonalSubrepresentation`) and over a field in which `(μ.card)!` is not zero
(`TauCeti.disjoint_orthogonalSubrepresentation_spechtSubrepresentation`). -/
theorem isAtom_spechtSubrepresentation {μ : YoungDiagram}
    (h : Disjoint (spechtSubrepresentation (R := k) μ)
      (orthogonalSubrepresentation (spechtSubrepresentation (R := k) μ))) :
    IsAtom (spechtSubrepresentation (R := k) μ) := by
  refine ⟨spechtSubrepresentation_ne_bot μ, fun U hU => ?_⟩
  -- By the submodule theorem, a subrepresentation strictly inside `S^μ` is orthogonal to `S^μ`.
  rcases spechtSubrepresentation_le_or_le_orthogonal μ U with hle | hle
  · exact absurd (le_antisymm hU.le hle) hU.ne
  · exact le_bot_iff.mp (h hU.le hle)

/-- **The Specht module is irreducible** as soon as it meets its orthogonal complement only in zero.
This is the irreducibility statement in the case `S^μ ∩ (S^μ)^⊥ = 0` of James's Theorem 4.9, for
`S^μ` as the span of the polytabloids inside the Young permutation module. -/
theorem isIrreducible_spechtSubrepresentation {μ : YoungDiagram}
    (h : Disjoint (spechtSubrepresentation (R := k) μ)
      (orthogonalSubrepresentation (spechtSubrepresentation (R := k) μ))) :
    (spechtSubrepresentation (R := k) μ).toRepresentation.IsIrreducible :=
  Representation.isIrreducible_toRepresentation_of_isAtom (isAtom_spechtSubrepresentation h)

/-- **Specht modules are irreducible over every field in which `n!` is not zero**, that is, over
every field of characteristic zero or of characteristic larger than `n`.  The statement is for the
Specht module `TauCeti.spechtModule μ` of a partition `μ` of `n`, a representation of `Sₙ`. -/
theorem isIrreducible_spechtModule_of_natCast_factorial_ne_zero {n : ℕ} (μ : n.Partition)
    (h : (n.factorial : k) ≠ 0) :
    _root_.Representation.IsIrreducible (spechtModule (R := k) μ).ρ :=
  -- `spechtModule μ` is the diagram-indexed Specht representation restricted along the isomorphism
  -- of groups given by the relabelling `Fin n ≃ Fin (YoungDiagram.ofPartition μ).card`.
  (MulEquiv.isIrreducible_comp_equiv_iff (finCongr (card_ofPartition μ).symm).permCongrHom
    (spechtSubrepresentation (R := k) (ofPartition μ)).toRepresentation).mpr
    (isIrreducible_spechtSubrepresentation
      (disjoint_orthogonalSubrepresentation_spechtSubrepresentation _
        (by rwa [card_ofPartition])))

/-- **The Specht module of a partition is irreducible** over every field of characteristic zero. -/
instance isIrreducible_spechtModule [CharZero k] {n : ℕ} (μ : n.Partition) :
    _root_.Representation.IsIrreducible (spechtModule (R := k) μ).ρ :=
  isIrreducible_spechtModule_of_natCast_factorial_ne_zero μ
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

end Field

end TauCeti
