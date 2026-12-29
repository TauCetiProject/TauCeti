/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.FinitelyPresented
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Mackey
import TauCeti.RepresentationTheory.Smooth.FinitelyPresented.DirectSum
import TauCeti.RepresentationTheory.Smooth.FinitelyPresented.Exact

/-!
# Finite presentation and open subgroups of finite index

Let `H` be an open subgroup of finite index in a topological group `G` and `A` a commutative ring.
This file proves that a representation `ρ` of `G` over `A` is finitely presented in the smooth
sense (`Representation.IsFinitelyPresented`) exactly when its restriction to `H` is. The
corresponding statement for finite type is `Representation.finite_asModule_comp_subtype_iff`.

It allows finiteness statements for `GL₂(F)/ϖ^ℤ`, with `F` a `p`-adic field with uniformizer `ϖ`,
to be proved on the open subgroup of finite index formed by the classes of the matrices whose
determinant is a unit, which is an amalgam of two compact open subgroups.

Both directions rest on the description of finitely presented representations as quotients of one
compact induction of finite length by a subrepresentation of finite type.

* From `G` to `H`: by the Mackey decomposition, the restriction to `H` of `c-Ind_U^G W` is the
  direct sum over the finitely many double cosets `H s U` of compact inductions from the compact
  open subgroups `H ∩ s U s⁻¹`, so it is finitely presented.
* From `H` to `G`: a compact open subgroup `U` of `H` is one of `G`, and a surjective intertwiner
  `c-Ind_U^H W → ρ|_H` extends along `c-Ind_U^H W → c-Ind_U^G W` to a map `c-Ind_U^G W → ρ`.
  As `c-Ind_U^G W` is of finite type over `H`, the kernel of the extension is of finite type if that
  of the original map is.

The index has to be finite in both directions. Let `A` be a field, `G` discrete and infinite, and
`H` trivial. The regular representation `A[G]` is finitely presented, but its restriction to `H` is
infinite-dimensional, hence not finitely presented. If `G` is not finitely generated, the trivial
representation `A` of `G` is not finitely presented, although its restriction to `H` is.

## Main results

* `Representation.IsFinitelyPresented.comp_subtype`: the restriction of a finitely presented
  representation to an open subgroup of finite index is finitely presented.
* `Representation.IsFinitelyPresented.of_comp_subtype`: a representation whose restriction to an
  open subgroup of finite index is finitely presented is finitely presented.
* `Representation.isFinitelyPresented_comp_subtype_iff`: the resulting equivalence.

## References

* J. Shotton, *The category of finitely presented smooth mod p representations of GL₂(F)*,
  Documenta Mathematica 25 (2020), 143–157, Lemma 2.8.
* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, Remarque 1.4(ii).
-/

public section

open scoped MonoidAlgebra

universe u v

namespace Representation

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {H : Subgroup G}

/-- The restriction to an open subgroup of finite index of a compact induction of finite length
from a compact open subgroup is finitely presented, by the Mackey decomposition. -/
private theorem isFinitelyPresented_compactInduction_comp_subtype [H.FiniteIndex]
    (hH : IsOpen (H : Set G)) {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    {W : Type u} [AddCommGroup W] [Module A W] (σ : Representation A (U : Subgroup G) W)
    [IsSmooth σ] (hW : IsFiniteLength A W) :
    IsFinitelyPresented (σ.compactInduction.toRepresentation.comp H.subtype) := by
  -- The inducing subgroup `H ∩ s U s⁻¹` of the summand of `H s U`.
  let M (s : G) : OpenSubgroup H := ⟨(TauCeti.mackeySubgroup s (U : Subgroup G) H).subgroupOf H,
    (U : Subgroup G).isOpen_mackeySubgroup_subgroupOf H U.isOpen s⟩
  have hM (s : G) : IsCompact (M s : Set H) :=
    (U : Subgroup G).isCompact_mackeySubgroup_subgroupOf H (H.isClosed_of_isOpen hH) hU s
  have hfp := IsFinitelyPresented.directSum
    (V := fun D : DoubleCoset.Quotient (H : Set G) ((U : Subgroup G) : Set G) ↦
      (σ.mackeyRep H D.out).compactInduction.toSubmodule)
    (ρ := fun D ↦ (σ.mackeyRep H D.out).compactInduction.toRepresentation) ⟨M 1, hM 1⟩
    fun D ↦ isFinitelyPresented_compactInduction (hM D.out) (σ.mackeyRep H D.out) hW
  exact hfp.of_equiv (σ.compactInductionMackeyEquiv hH _ DoubleCoset.out_eq').symm

variable {V : Type*} [AddCommGroup V] [Module A V] {ρ : Representation A G V}

namespace IsFinitelyPresented

/-- The restriction of a finitely presented representation to an open subgroup of finite index is
finitely presented. -/
theorem comp_subtype [H.FiniteIndex] (h : IsFinitelyPresented ρ) (hH : IsOpen (H : Set G)) :
    IsFinitelyPresented (ρ.comp H.subtype) := by
  obtain ⟨U, W, hU, hW, p, hp, hpk⟩ := h.exists_surjective_finite_asModule_ker
  exact (isFinitelyPresented_compactInduction_comp_subtype hH hU W.obj.ρ hW).of_surjective
    (V := W.obj.ρ.compactInduction.toSubmodule) (g := p.res H.subtype)
    (by rwa [IntertwiningMap.coe_res])
    ((p.finite_asModule_ker_res_subtype_iff (V := W.obj.ρ.compactInduction.toSubmodule) H).2 hpk)

/-- A representation whose restriction to an open subgroup of finite index is finitely presented is
finitely presented. -/
theorem of_comp_subtype [H.FiniteIndex] (hH : IsOpen (H : Set G))
    (h : IsFinitelyPresented (ρ.comp H.subtype)) : IsFinitelyPresented ρ := by
  obtain ⟨U, W, hU, hW, p, hp, hpk⟩ := h.exists_surjective_finite_asModule_ker
  -- `U` as a compact open subgroup of `G`, and `W` as a representation of it.
  have hUo : IsOpen ((U : Subgroup H).map H.subtype : Set G) := by
    rw [Subgroup.coe_map]
    exact hH.isOpenMap_subtypeVal _ U.isOpen
  have hUc : IsCompact ((U : Subgroup H).map H.subtype : Set G) := by
    rw [Subgroup.coe_map]
    exact hU.image continuous_subtypeVal
  let U' : OpenSubgroup G := ⟨(U : Subgroup H).map H.subtype, hUo⟩
  let σ : Representation A (U' : Subgroup G) W.obj.V := W.obj.ρ.comp
    ((U : Subgroup H).equivMapOfInjective H.subtype H.subtype_injective).symm.toMonoidHom
  have : IsSmooth σ := isSmooth_comp_equivMapOfInjective_symm W.obj.ρ
  obtain ⟨P, j, hPj, -⟩ := p.exists_compactInduction_extend hH U.isOpen
  have hσ := isFinitelyPresented_compactInduction (U := U') hUc σ hW
  have := hσ.finite_asModule
  obtain ⟨hP, hPk⟩ := IntertwiningMap.surjective_and_finite_asModule_ker_of_res
    (W := σ.compactInduction.toSubmodule) (V := W.obj.ρ.compactInduction.toSubmodule) hPj hp hpk
  exact hσ.of_surjective (V := σ.compactInduction.toSubmodule) hP hPk

end IsFinitelyPresented

/-- **Finite presentation can be tested on an open subgroup of finite index.** -/
theorem isFinitelyPresented_comp_subtype_iff [H.FiniteIndex] (hH : IsOpen (H : Set G)) :
    IsFinitelyPresented (ρ.comp H.subtype) ↔ IsFinitelyPresented ρ :=
  ⟨.of_comp_subtype hH, fun h ↦ h.comp_subtype hH⟩

end Representation
