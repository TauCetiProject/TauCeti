/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.FormRadical

/-!
# The equivariant endomorphisms of a Specht module

Let `k` be a commutative ring in which nonzero factors cancel.  Suppose the tabloid form is not
zero on the Specht module `S^μ`, or equivalently that its form radical is proper.  This already
excludes the zero ring.  Every endomorphism of `S^μ` that commutes with the symmetric-group action
is then scalar.  Equivalently, the endomorphism algebra of `S^μ` is `k`.  The Specht module itself
may be reducible, for instance for `μ = (2, 1)` over a field of characteristic three.

When `k` is a field and `S^μ` is moreover irreducible, this gives its absolute irreducibility.
Over `k = ℚ`, where the form radical is zero (`Nat.Partition.spechtFormRadical_eq_bot`), it is the
Schur-index-one statement needed to pass from the rational Specht classification to irreducible
complex representations.

The proof uses the same column-antisymmetrizer calculation as James's submodule theorem.  For a
tableau `t`, the antisymmetrizer `b_t` acts on `S^μ` by `v ↦ ⟨v, e_t⟩ e_t`, where `e_t` is the
polytabloid of `t`.  The standard polytabloid basis makes `S^μ` free over `k`.  Since `e_t`
generates `S^μ` and the restricted form is not zero, the result follows from
`TauCeti.Representation.IsInvariantForm.algebraMap_intertwiningMap_bijective`.

## Main results

* `TauCeti.algebraMap_intertwiningMap_spechtSubrepresentation_bijective`: the scalar map onto the
  equivariant endomorphisms of the diagram-indexed Specht representation is bijective when that
  representation is not contained in its orthogonal complement.
* `TauCeti.algebraMap_intertwiningMap_spechtModule_bijective`: the scalar map onto the equivariant
  endomorphisms of `S^μ` is bijective when the form radical of `S^μ` is proper.
* `TauCeti.spechtModuleIntertwiningEndAlgEquiv` and `TauCeti.spechtModuleEndAlgEquiv`: the algebra
  of equivariant endomorphisms of `S^μ`, equivalently of its `k[S_n]`-linear endomorphisms, is
  isomorphic to `k` when the form radical of `S^μ` is proper.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4.
* B. E. Sagan, *The Symmetric Group*, 2nd ed. (2001), Section 2.4.
-/

public section

namespace TauCeti

open YoungTableau

variable {k : Type*} [CommRing k] [IsCancelMulZero k]

/-- Over a commutative ring in which nonzero factors cancel, the diagram-indexed Specht
representation has only scalar equivariant endomorphisms when it is not contained in its
orthogonal complement. -/
theorem algebraMap_intertwiningMap_spechtSubrepresentation_bijective {μ : YoungDiagram}
    (h : ¬ spechtSubrepresentation (R := k) μ ≤
      orthogonalSubrepresentation (spechtSubrepresentation (R := k) μ)) :
    Function.Bijective (algebraMap k (Representation.IntertwiningMap
      (spechtSubrepresentation (R := k) μ).toRepresentation
      (spechtSubrepresentation (R := k) μ).toRepresentation)) := by
  obtain ⟨t⟩ := YoungTableau.nonempty μ
  let e : (spechtSubrepresentation (R := k) μ).toSubmodule :=
    ⟨polytabloid t, polytabloid_mem_spechtSubrepresentation t⟩
  have he : (spechtSubrepresentation (R := k) μ).toRepresentation.cyclicSubrepresentation e = ⊤ :=
    Subrepresentation.toSubmodule_injective <| by
      rw [Representation.toSubmodule_cyclicSubrepresentation, Subrepresentation.toSubmodule_top]
      exact spechtSubrepresentation_span_orbit_polytabloid_eq_top t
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
    ha he fun h0 ↦ h ?_
  -- If the restricted form were zero, then `S^μ` would lie in its orthogonal complement.
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, toSubmodule_orthogonalSubrepresentation]
  intro v hv
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  exact fun w hw ↦ LinearMap.congr_fun₂ h0 ⟨w, hw⟩ ⟨v, hv⟩

variable {n : ℕ} {μ : n.Partition}

/-- **The equivariant endomorphisms of a Specht module are the scalars** over a commutative ring
in which nonzero factors cancel, provided its form radical is proper. -/
theorem algebraMap_intertwiningMap_spechtModule_bijective
    (h : μ.spechtFormRadical (R := k) ≠ ⊤) :
    Function.Bijective (algebraMap k (Representation.IntertwiningMap (spechtModule (R := k) μ).ρ
      (spechtModule (R := k) μ).ρ)) := by
  obtain ⟨t⟩ := YoungTableau.nonempty (YoungDiagram.ofPartition μ)
  obtain ⟨a, ha⟩ := exists_asAlgebraHom_spechtModule_eq_smul (R := k) t
  exact (isInvariantForm_spechtModuleForm μ).algebraMap_intertwiningMap_bijective ha
    (cyclicSubrepresentation_spechtModule_polytabloid_eq_top t)
    (Nat.Partition.spechtFormRadical_eq_top_iff_spechtModuleForm_eq_zero.not.mp h)

/-- Over a commutative ring `k` in which nonzero factors cancel, the algebra of intertwining
endomorphisms of a Specht module is isomorphic to `k` when its form radical is proper. -/
noncomputable def spechtModuleIntertwiningEndAlgEquiv (h : μ.spechtFormRadical (R := k) ≠ ⊤) :
    Representation.IntertwiningMap (spechtModule (R := k) μ).ρ (spechtModule (R := k) μ).ρ
      ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k _)
    (algebraMap_intertwiningMap_spechtModule_bijective h)).symm

/-- Over a commutative ring `k` in which nonzero factors cancel, the algebra of `k[S_n]`-linear
endomorphisms of a Specht module is isomorphic to `k` when its form radical is proper. -/
noncomputable def spechtModuleEndAlgEquiv (h : μ.spechtFormRadical (R := k) ≠ ⊤) :
    Module.End (MonoidAlgebra k (Equiv.Perm (Fin n)))
      (_root_.Representation.asModule (spechtModule (R := k) μ).ρ) ≃ₐ[k] k :=
  (Representation.IntertwiningMap.equivAlgEnd (ρ := (spechtModule (R := k) μ).ρ)).symm.trans
    (spechtModuleIntertwiningEndAlgEquiv h)

end TauCeti
