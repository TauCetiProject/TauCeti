/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.FormRadical
import TauCeti.RepresentationTheory.Irreducible.Absolute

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
and it does not act by zero.  Since `S^μ` is irreducible, its equivariant endomorphisms are scalar
by `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul`.

## Main results

* `TauCeti.algebraMap_intertwiningMap_spechtSubrepresentation_bijective`: the scalar map onto the
  equivariant endomorphisms of the diagram-indexed Specht representation is bijective when that
  representation meets its orthogonal complement only in zero.
* `TauCeti.algebraMap_intertwiningMap_spechtModule_bijective`: the scalar map onto the equivariant
  endomorphisms of `S^μ` is bijective.
* `TauCeti.spechtModuleIntertwiningEndAlgEquiv` and `TauCeti.spechtModuleEndAlgEquiv`: the algebra
  of equivariant endomorphisms of `S^μ`, equivalently of its `k[S_n]`-linear endomorphisms, is
  isomorphic to `k`.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4.
* B. E. Sagan, *The Symmetric Group*, 2nd ed. (2001), Section 2.4.
-/

public section

namespace TauCeti

open YoungTableau

variable {k : Type*} [Field k]

/-- **Every equivariant endomorphism of the diagram-indexed Specht representation is scalar**, over
any field over which it meets its orthogonal complement only in zero. -/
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
  refine (isIrreducible_spechtSubrepresentation h)
    |>.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul
      (fun v ↦ ⟨_, ha v⟩) fun h0 ↦ polytabloid_ne_zero (R := k) t ?_
  -- If `b_t` acted by zero, then `e_t` would be orthogonal to all of `S^μ`.
  have hmem : polytabloid (R := k) t ∈
      orthogonalSubrepresentation (spechtSubrepresentation (R := k) μ) := by
    rw [← Subrepresentation.mem_toSubmodule, toSubmodule_orthogonalSubrepresentation,
      LinearMap.BilinForm.mem_orthogonal_iff]
    exact fun w hw ↦
      (smul_eq_zero.mp ((ha ⟨w, hw⟩).symm.trans (DFunLike.congr_fun h0 _))).resolve_right he
  exact (Submodule.mem_bot k).mp (h.le_bot ⟨polytabloid_mem_spechtSubrepresentation t, hmem⟩)

variable {n : ℕ} {μ : n.Partition}

/-- **Every equivariant endomorphism of a Specht module is scalar**, over any field over which its
form radical is zero. -/
theorem algebraMap_intertwiningMap_spechtModule_bijective
    (h : spechtFormRadical (R := k) μ = ⊥) :
    Function.Bijective (algebraMap k (Representation.IntertwiningMap (spechtModule (R := k) μ).ρ
      (spechtModule (R := k) μ).ρ)) := by
  obtain ⟨t⟩ := YoungTableau.nonempty (YoungDiagram.ofPartition μ)
  obtain ⟨a, ha⟩ := exists_asAlgebraHom_spechtModule_eq_smul (R := k) t
  let e : spechtModule (R := k) μ := ⟨polytabloid t, polytabloid_mem_spechtSubrepresentation t⟩
  have he : e ≠ 0 := fun h0 ↦ polytabloid_ne_zero (R := k) t (congrArg Subtype.val h0)
  have : Nontrivial (spechtModule (R := k) μ) := ⟨e, 0, he⟩
  have hirr := (isIrreducible_spechtModule_iff_spechtFormRadical_eq_bot
    (h ▸ bot_ne_top)).mpr h
  refine hirr.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul
    (fun v ↦ ⟨_, ha v⟩) fun h0 ↦ he ?_
  -- If `a` acted by zero, then `e` would be orthogonal to all of `S^μ`.
  have hmem : e ∈ spechtFormRadical (R := k) μ := mem_spechtFormRadical_iff.mpr fun w ↦
    ((isSymm_spechtModuleForm μ).eq w e).symm.trans <|
      (smul_eq_zero.mp ((ha w).symm.trans (DFunLike.congr_fun h0 w))).resolve_right he
  rw [h] at hmem
  exact (Submodule.mem_bot k).mp hmem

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
