/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.Dominance
import TauCeti.RepresentationTheory.AsModule

/-!
# Distinctness of Specht modules

`Nat.Partition.spechtModule_iso_iff` states that Specht modules over a commutative ring with
`2 ≠ 0` are isomorphic exactly when their partitions agree.
`Nat.Partition.nonempty_linearEquiv_spechtModule_asModule_iff` gives the same criterion for
the underlying group-algebra modules. Over `ℚ` this is the irredundancy half of the
classification. In degrees zero and one the partition is unique over every ring; in degree two
the sign and trivial lines become isomorphic when `2 = 0`.

An isomorphism `S^μ ≅ S^ν` lets us test dominance on the inclusion `S^ν ↪ M^ν`. If `μ` did not
dominate `ν`, twice this inclusion would vanish. But the coefficient of `{t}` in `2 • e_t` is
`2`, so we only need `2 ≠ 0`, not injectivity of multiplication by `2`.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4.
* B. E. Sagan, *The Symmetric Group*, 2nd ed. (2001), Section 2.4.
-/

public section

namespace TauCeti

open CategoryTheory
open scoped MonoidAlgebra

variable {R : Type*} [CommRing R] {n : ℕ}

/-- When `2 ≠ 0`, an isomorphism from `S^μ` to `S^ν` forces `μ` to dominate `ν`. -/
private theorem dominates_of_spechtModule_iso {μ ν : n.Partition} (h2 : (2 : R) ≠ 0)
    (i : spechtModule (R := R) μ ≅ spechtModule (R := R) ν) : μ.Dominates ν := by
  let toDiagram (D : YoungDiagram) :
      Representation.Equiv (spechtModule (R := R) (shapePartition D)).ρ
        (spechtSubrepresentation (R := R) D).toRepresentation := by
    have hid : (finCongr (rfl : D.card = D.card)).permCongrHom.toMonoidHom =
        MonoidHom.id (Equiv.Perm (Fin D.card)) := by
      ext σ x
      simp only [MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
        finCongr_refl, Equiv.refl_symm, Equiv.refl_apply, MonoidHom.id_apply]
    simpa only [spechtModule, FDRep.of_ρ', hid, MonoidHom.comp_id] using
      spechtSubrepresentationCongr (R := R) (ofPartition_shapePartition D)
        (YoungDiagram.card_ofPartition (shapePartition D)).symm rfl
  by_contra h
  -- Transport the source to apply the diagram-indexed annihilation theorem.
  have hzero (f : Representation.IntertwiningMap (spechtModule (R := R) μ).ρ
      (permutationModule (R := R) ν).ρ) : (2 : R) • f = 0 := by
    obtain ⟨⟨D, rfl⟩, hD⟩ := YoungDiagram.equivPartition.surjective μ
    simp only [YoungDiagram.equivPartition, Equiv.coe_fn_mk, toPartition_eq_shapePartition] at hD
    subst μ
    let e := (toDiagram D).intertwiningMapCongr (.refl (permutationModule (R := R) ν).ρ)
    apply e.injective
    rw [map_smul, map_zero]
    exact ν.two_smul_intertwiningMap_eq_zero_of_not_dominates h (e f)
  -- Precomposition with the isomorphism reflects vanishing of twice the inclusion.
  obtain ⟨⟨D, rfl⟩, hD⟩ := YoungDiagram.equivPartition.surjective ν
  simp only [YoungDiagram.equivPartition, Equiv.coe_fn_mk, toPartition_eq_shapePartition] at hD
  subst ν
  let e := (FDRep.isoToEquiv i).trans (toDiagram D)
  let precomp := (e.intertwiningMapCongr
    (.refl (permutationModule (R := R) (shapePartition D)).ρ)).symm
  have hsub := hzero (precomp (spechtSubrepresentation (R := R) D).subtype)
  rw [← map_smul, precomp.map_eq_zero_iff] at hsub
  apply h2
  apply D.toSpanSingleton_spechtSubrepresentation_subtype_injective (R := R)
  simpa only [LinearMap.toSpanSingleton_apply, zero_smul] using hsub

/-- **Specht modules have distinct partition labels.** Two Specht modules for `Sₙ` are
isomorphic if and only if their partitions are equal, provided `2 ≠ 0` when `n ≥ 2`. -/
@[simp]
theorem _root_.Nat.Partition.spechtModule_iso_iff (μ ν : n.Partition) (h2 : 2 ≤ n → (2 : R) ≠ 0) :
    Nonempty (spechtModule (R := R) μ ≅ spechtModule (R := R) ν) ↔ μ = ν := by
  constructor
  · rintro ⟨i⟩
    rcases n with _ | _ | n
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim (α := Nat.Partition 1) _ _
    have h := h2 (Nat.le_add_left 2 n)
    exact (dominates_of_spechtModule_iso h i).antisymm (dominates_of_spechtModule_iso h i.symm)
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- **Specht modules with distinct shapes carry non-isomorphic `R[Sₙ]`-modules** when
`2 ≠ 0` for `n ≥ 2`. This is `Nat.Partition.spechtModule_iso_iff` in the module language.

Unlike the `FDRep` statement this is not a `simp` lemma: `FDRep.of_ρ'` unfolds
`(spechtModule μ).ρ` before the simplifier can match the left-hand side. -/
theorem _root_.Nat.Partition.nonempty_linearEquiv_spechtModule_asModule_iff (μ ν : n.Partition)
    (h2 : 2 ≤ n → (2 : R) ≠ 0) :
    Nonempty (_root_.Representation.asModule (spechtModule (R := R) μ).ρ ≃ₗ[R[Equiv.Perm (Fin n)]]
      _root_.Representation.asModule (spechtModule (R := R) ν).ρ) ↔ μ = ν := by
  simpa only [nonempty_fdRepIso_iff, Representation.nonempty_equiv_iff] using
    μ.spechtModule_iso_iff ν h2

end TauCeti
