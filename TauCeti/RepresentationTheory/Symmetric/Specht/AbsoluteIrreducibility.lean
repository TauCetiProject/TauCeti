/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.FormRadical

/-!
# Absolute irreducibility of Specht modules

Let `k` be a field over which the tabloid form is nondegenerate on the Specht module `S^μ`, that is,
over which the form radical of `S^μ` is zero.  Every endomorphism of `S^μ` that commutes with the
symmetric-group action is then scalar.  Equivalently, the endomorphism algebra of `S^μ` is `k`.  The
hypothesis holds over an ordered field such as `ℚ` (`TauCeti.spechtFormRadical_eq_bot`), and over
every field in which `n!` is not zero
(`TauCeti.spechtFormRadical_eq_bot_of_natCast_factorial_ne_zero`).  For `k = ℚ` this is the
Schur-index-one statement needed to pass from the rational Specht classification to irreducible
complex representations.

The proof uses the same column-antisymmetrizer calculation as James's submodule theorem.  For a
tableau `t`, the antisymmetrizer `b_t` maps `S^μ` into the line spanned by the polytabloid `e_t`,
by the rule `v ↦ ⟨v, e_t⟩ e_t`.  Since `S^μ` is irreducible and the form on it is not zero, its
equivariant endomorphisms are scalar by the general statement for invariant forms,
`TauCeti.Representation.IsInvariantForm.algebraMap_intertwiningMap_bijective`.

## Main results

* `TauCeti.algebraMap_intertwiningMap_spechtSubrepresentation_bijective`: the scalar map onto the
  equivariant endomorphisms of the diagram-indexed Specht representation is bijective when that
  representation meets its orthogonal complement only in zero.
* `TauCeti.algebraMap_intertwiningMap_spechtModule_bijective`: the scalar map onto the equivariant
  endomorphisms of `S^μ` is bijective when the form radical of `S^μ` is zero.
* `TauCeti.spechtModuleIntertwiningEndAlgEquiv` and `TauCeti.spechtModuleEndAlgEquiv`: the algebra
  of equivariant endomorphisms of `S^μ`, equivalently of its `k[S_n]`-linear endomorphisms, is
  isomorphic to `k` when the form radical of `S^μ` is zero.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4.
* B. E. Sagan, *The Symmetric Group*, 2nd ed. (2001), Section 2.4.
-/

public section

namespace TauCeti

open YoungTableau

variable {k : Type*} [Field k]

/-- **The equivariant endomorphisms of the diagram-indexed Specht representation are the scalars**,
over any field over which it meets its orthogonal complement only in zero. -/
theorem algebraMap_intertwiningMap_spechtSubrepresentation_bijective {μ : YoungDiagram}
    (h : Disjoint (spechtSubrepresentation (R := k) μ)
      (orthogonalSubrepresentation (spechtSubrepresentation (R := k) μ))) :
    Function.Bijective (algebraMap k (Representation.IntertwiningMap
      (spechtSubrepresentation (R := k) μ).toRepresentation
      (spechtSubrepresentation (R := k) μ).toRepresentation)) := by
  obtain ⟨t⟩ := YoungTableau.nonempty μ
  let e : (spechtSubrepresentation (R := k) μ).toSubmodule :=
    ⟨polytabloid t, polytabloid_mem_spechtSubrepresentation t⟩
  have he : e ≠ 0 := fun h0 ↦ polytabloid_ne_zero (R := k) t (congrArg Subtype.val h0)
  have ha (v : (spechtSubrepresentation (R := k) μ).toSubmodule) :
      (spechtSubrepresentation (R := k) μ).toRepresentation.asAlgebraHom
        (columnAntisymmetrizer (R := k) t) v =
        tabloidForm (R := k) (shapePartition μ) v.val (polytabloid (R := k) t) • e :=
    Subtype.ext <| by
      rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply]
      exact asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul t v.val
  have hB : Representation.IsInvariantForm (permutationModule (R := k) (shapePartition μ)).ρ
      (tabloidForm (R := k) (shapePartition μ)) :=
    Representation.isInvariantForm_iff.mpr (tabloidForm_invariant _)
  -- By definition the restricted form takes the value of the tabloid form at the underlying
  -- vectors, both in `ha` and in the last line.
  refine (hB.restrict (spechtSubrepresentation (R := k) μ)).algebraMap_intertwiningMap_bijective
    (isIrreducible_spechtSubrepresentation h) ha he fun h0 ↦ ?_
  -- If the restricted form were zero, then `S^μ` would lie in its orthogonal complement.
  refine spechtSubrepresentation_ne_bot (R := k) μ (h.eq_bot_of_le ?_)
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, toSubmodule_orthogonalSubrepresentation]
  intro v hv
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  exact fun w hw ↦ LinearMap.congr_fun₂ h0 ⟨w, hw⟩ ⟨v, hv⟩

variable {n : ℕ} {μ : n.Partition}

/-- **The equivariant endomorphisms of a Specht module are the scalars**, over any field over which
its form radical is zero. -/
theorem algebraMap_intertwiningMap_spechtModule_bijective
    (h : spechtFormRadical (R := k) μ = ⊥) :
    Function.Bijective (algebraMap k (Representation.IntertwiningMap (spechtModule (R := k) μ).ρ
      (spechtModule (R := k) μ).ρ)) := by
  obtain ⟨t⟩ := YoungTableau.nonempty (YoungDiagram.ofPartition μ)
  obtain ⟨a, ha⟩ := exists_asAlgebraHom_spechtModule_eq_smul (R := k) t
  let e : spechtModule (R := k) μ := ⟨polytabloid t, polytabloid_mem_spechtSubrepresentation t⟩
  have he : e ≠ 0 := fun h0 ↦ polytabloid_ne_zero (R := k) t (congrArg Subtype.val h0)
  have : Nontrivial (spechtModule (R := k) μ) := ⟨e, 0, he⟩
  have hne : spechtFormRadical (R := k) μ ≠ ⊤ := h ▸ bot_ne_top
  exact (isInvariantForm_spechtModuleForm μ).algebraMap_intertwiningMap_bijective
    ((isIrreducible_spechtModule_iff_spechtFormRadical_eq_bot hne).mpr h) ha he
    (spechtFormRadical_eq_top_iff_spechtModuleForm_eq_zero.not.mp hne)

/-- The algebra of intertwining endomorphisms of a Specht module is the field, when its form radical
is zero. -/
noncomputable def spechtModuleIntertwiningEndAlgEquiv (h : spechtFormRadical (R := k) μ = ⊥) :
    Representation.IntertwiningMap (spechtModule (R := k) μ).ρ (spechtModule (R := k) μ).ρ
      ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k _)
    (algebraMap_intertwiningMap_spechtModule_bijective h)).symm

/-- The algebra of `k[S_n]`-linear endomorphisms of a Specht module is the field, when its form
radical is zero. -/
noncomputable def spechtModuleEndAlgEquiv (h : spechtFormRadical (R := k) μ = ⊥) :
    Module.End (MonoidAlgebra k (Equiv.Perm (Fin n)))
      (_root_.Representation.asModule (spechtModule (R := k) μ).ρ) ≃ₐ[k] k :=
  (Representation.IntertwiningMap.equivAlgEnd (ρ := (spechtModule (R := k) μ).ρ)).symm.trans
    (spechtModuleIntertwiningEndAlgEquiv h)

end TauCeti
