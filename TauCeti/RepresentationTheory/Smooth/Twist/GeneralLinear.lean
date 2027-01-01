/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.GeneralLinear
public import TauCeti.RepresentationTheory.Isotypic.NormalSubgroup
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.CentralCharacter
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix

/-!
# Unramified twists of irreducible smooth representations of `GL_n(F)`

Let `F` be a nonarchimedean local field and `GL_n(F)°` the open normal subgroup of `GL_n(F)` of the
matrices whose determinant is a unit (`TauCeti.unitDetSubgroup`). The characters of `GL_n(F)` that
are trivial on `GL_n(F)°` are the unramified ones. This file shows that two irreducible
representations of `GL_n(F)` over an uncountable algebraically closed field, one of which is smooth,
are unramified twists of each other exactly when one is its own isotypic component for the
restriction of the other to `GL_n(F)°`.

## Main results

* `isotypicComponentSubrepOfNormal_unitDetSubgroup_eq_top_iff_exists_equiv_charTwist`, in the
  namespace `Representation`: the characterization of the unramified twists of an irreducible smooth
  representation.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter II, §3.
-/

public section

open TauCeti Matrix

namespace Representation

variable {F ι : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype ι] [DecidableEq ι]

/-- The centre of `GL_n(F)` acts by scalars on every irreducible smooth representation over an
uncountable algebraically closed field. -/
private theorem exists_forall_apply_eq_smul_of_mem_center {k V : Type*} [Field k] [IsAlgClosed k]
    [Uncountable k] [AddCommGroup V] [Module k V] (ρ : Representation k (GL ι F) V)
    [ρ.IsIrreducible] [IsSmooth ρ] :
    ∀ z ∈ Subgroup.center (GL ι F), ∃ c : k, ∀ v, ρ z v = c • v := by
  obtain ⟨ω, ⟨-, hω⟩, -⟩ := IsIrreducible.existsUnique_centralCharacter_of_isSmooth (ρ := ρ)
    fun _ ↦ QuotientGroup.countable_of_isOpen
  exact fun z hz ↦ ⟨ω ⟨z, hz⟩, hω ⟨z, hz⟩⟩

/-- **The irreducible representations in the component of `σ` are its unramified twists.** Let `ρ`
and `σ` be irreducible representations of `GL_n(F)` over an uncountable algebraically closed field,
and let `σ` be smooth. Then `ρ` is its own isotypic component for the restriction of `σ` to
`GL_n(F)°` exactly when it is equivalent to the twist of `σ` by a character that is trivial on
`GL_n(F)°`. In both cases `ρ` is smooth. -/
theorem isotypicComponentSubrepOfNormal_unitDetSubgroup_eq_top_iff_exists_equiv_charTwist
    {k V W : Type*} [Field k] [IsAlgClosed k] [Uncountable k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    {ρ : Representation k (GL ι F) V} [ρ.IsIrreducible]
    {σ : Representation k (GL ι F) W} [σ.IsIrreducible] [IsSmooth σ] :
    ρ.isotypicComponentSubrepOfNormal σ (unitDetSubgroup F ι) = ⊤ ↔
      ∃ χ : GL ι F →* kˣ, unitDetSubgroup F ι ≤ χ.ker ∧ Nonempty ((charTwist χ σ).Equiv ρ) := by
  refine ⟨fun h ↦ ?_, fun ⟨χ, hχ, ⟨e⟩⟩ ↦ ?_⟩
  · -- A nonzero vector in the image of an equivariant map from `σ` is smooth, so `ρ` is smooth.
    obtain ⟨f, hf⟩ := isotypicComponentSubrepOfNormal_eq_top_iff.1 h
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hf
    have : IsSmooth ρ := IsIrreducible.isSmooth_of_isOpen_stabilizer inferInstance hw <|
      mem_smoothVectors_iff.1 <| (ρ.mem_smoothVectors_comp_subtype_iff
        (isOpen_unitDetSubgroup F ι)).1 (f.apply_mem_smoothVectors (IsSmooth.mem_smoothVectors w))
    exact (isotypicComponentSubrepOfNormal_eq_top_iff_exists_equiv_charTwist
      σ.exists_forall_apply_eq_smul_of_mem_center ρ.exists_forall_apply_eq_smul_of_mem_center).1 h
  · rw [← ρ.isotypicComponentSubrepOfNormal_charTwist hχ,
      ← Subrepresentation.toSubmodule_injective.eq_iff, toSubmodule_isotypicComponentSubrepOfNormal,
      Subrepresentation.toSubmodule_top]
    exact isotypicComponent_eq_top_of_equiv (e.symm.res (unitDetSubgroup F ι).subtype)

end Representation
