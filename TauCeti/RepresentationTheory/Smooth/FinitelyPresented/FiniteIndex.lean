/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.FinitelyPresented.Exact
import TauCeti.GroupTheory.DoubleCoset.Finite
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Mackey

/-!
# Finite presentation and restriction to an open subgroup of finite index

Let `G` be a topological group, `Q` an open subgroup of finite index and `A` a commutative ring. A
representation of `G` over `A` is finitely presented in the smooth sense
(`Representation.IsFinitelyPresented`) exactly when its restriction to `Q` is
(`Representation.isFinitelyPresented_comp_subtype_iff`). This lets one check finite presentation
for a group such as `GL₂(F) ⧸ ϖ^ℤ` on the finite-index subgroup of elements whose determinant is a
unit, which is an amalgamated product of two compact open subgroups.

The restriction to `Q` of a compact induction `c-Ind_U^G W` from a compact open subgroup `U` is, by
the Mackey decomposition `Representation.compactInductionMackeyEquiv`, the direct sum over the
finitely many double cosets `Q s U` of the compact inductions from the compact open subgroups
`Q ∩ s U s⁻¹` of `Q`. So it is finitely presented when `W` has finite length
(`Representation.isFinitelyPresented_compactInduction_comp_subtype`). Writing a finitely
presented representation as the quotient of such a compact induction by a subrepresentation of
finite type, and using that finite type is insensitive to restriction to `Q`
(`Representation.IntertwiningMap.finite_asModule_ker_res_iff`), gives restriction. Conversely, a
compact open subgroup `U` of `Q` is one of `G`, and a surjection `c-Ind_U^Q W → ρ|_Q` with kernel of
finite type extends along `c-Ind_U^Q W → c-Ind_U^G W` to a map `c-Ind_U^G W → ρ`
(`Representation.IntertwiningMap.exists_compactInduction_extend`). As `c-Ind_U^G W` is of finite
type over `Q`, the kernel of the extension is of finite type over `Q`, hence over `G`.

The index has to be finite in both directions. Let `A` be a field, `G` discrete and infinite, and
`Q` trivial. The regular representation `A[G]` is finitely presented, but its restriction to `Q` is
infinite-dimensional, hence not finitely presented. If `G` is not finitely generated, the trivial
representation `A` of `G` is not finitely presented, although its restriction to `Q` is.

## Main results

* `Representation.isFinitelyPresented_compactInduction_comp_subtype`: the restriction to an open
  subgroup of finite index of a compact induction of finite length is finitely presented.
* `Representation.isFinitelyPresented_comp_subtype_iff`: a representation is finitely presented
  exactly when its restriction to an open subgroup of finite index is.

## References

* J. Shotton, *The category of finitely presented smooth mod p representations of GL₂(F)*,
  Documenta Mathematica 25 (2020), 143–157, Lemma 2.8.
* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, Remarque 1.4(ii).
-/

public section

open TauCeti

universe u v

namespace Representation

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {Q : Subgroup G}

/-- **Restricting a compact induction to an open subgroup of finite index.** The restriction to an
open subgroup `Q` of finite index of the compact induction `c-Ind_U^G W` of a smooth representation
of finite length of a compact open subgroup `U` is finitely presented: it is the direct sum, over
the finitely many double cosets `Q s U`, of the compact inductions to `Q` from the compact open
subgroups `Q ∩ s U s⁻¹`. -/
theorem isFinitelyPresented_compactInduction_comp_subtype (hQ : IsOpen (Q : Set G))
    [Q.FiniteIndex] {U : OpenSubgroup G} (hU : IsCompact (U : Set G)) {W : Type u}
    [AddCommGroup W] [Module A W] (σ : Representation A (U : Subgroup G) W) [IsSmooth σ]
    (hW : IsFiniteLength A W) :
    IsFinitelyPresented (σ.compactInduction.toRepresentation.comp Q.subtype) := by
  -- The Mackey subgroup `Q ∩ s U s⁻¹`, as a compact open subgroup of `Q`.
  let M (s : G) : OpenSubgroup Q :=
    ⟨(mackeySubgroup s U Q).subgroupOf Q, Subgroup.isOpen_mackeySubgroup_subgroupOf _ Q U.isOpen s⟩
  have hM (s : G) : IsCompact (M s : Set Q) :=
    Subgroup.isCompact_mackeySubgroup_subgroupOf _ Q (Subgroup.isClosed_of_isOpen Q hQ) hU s
  -- Representatives of the double cosets `Q s U`, kept opaque: unfolding `Quotient.out` on
  -- double cosets makes the unifier time out.
  obtain ⟨r, hr⟩ : ∃ r : DoubleCoset.Quotient (Q : Set G) ((U : Subgroup G) : Set G) → G,
      ∀ D, DoubleCoset.mk Q U (r D) = D := ⟨fun D ↦ D.out, DoubleCoset.out_eq'⟩
  exact (isFinitelyPresented_directSum
    (V := fun D ↦ (σ.mackeyRep Q (r D)).compactInduction.toSubmodule) ⟨M 1, hM 1⟩ fun D ↦
      isFinitelyPresented_compactInduction (U := M (r D)) (hM _) (σ.mackeyRep Q (r D)) hW).of_equiv
    (σ.compactInductionMackeyEquiv hQ r hr).symm

/-- **Finite presentation and restriction to an open subgroup of finite index.** A
representation over a commutative ring is finitely presented exactly when its restriction to an open
subgroup `Q` of finite index is. -/
theorem isFinitelyPresented_comp_subtype_iff {V : Type*} [AddCommGroup V] [Module A V]
    {ρ : Representation A G V} (hQ : IsOpen (Q : Set G)) [Q.FiniteIndex] :
    IsFinitelyPresented (ρ.comp Q.subtype) ↔ IsFinitelyPresented ρ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨U, W, hU, hW, p, hp, hpk⟩ := h.exists_surjective_finite_asModule_ker
    -- `U` as a compact open subgroup of `G`, and `W` as a representation of it.
    have hUo : IsOpen ((U : Subgroup Q).map Q.subtype : Set G) := by
      rw [Subgroup.coe_map]
      exact hQ.isOpenMap_subtypeVal _ U.isOpen
    have hUc : IsCompact ((U : Subgroup Q).map Q.subtype : Set G) := by
      rw [Subgroup.coe_map]
      exact hU.image continuous_subtypeVal
    let U' : OpenSubgroup G := ⟨(U : Subgroup Q).map Q.subtype, hUo⟩
    let σ : Representation A (U' : Subgroup G) W.obj.V := W.obj.ρ.comp
      ((U : Subgroup Q).equivMapOfInjective Q.subtype Q.subtype_injective).symm.toMonoidHom
    have : IsSmooth σ := isSmooth_comp_equivMapOfInjective_symm W.obj.ρ
    obtain ⟨P, j, hPj, -⟩ := p.exists_compactInduction_extend hQ U.isOpen
    have hσ := isFinitelyPresented_compactInduction (U := U') hUc σ hW
    have := hσ.finite_asModule
    obtain ⟨hP, hPk⟩ := IntertwiningMap.surjective_and_finite_asModule_ker_of_res
      (W := σ.compactInduction.toSubmodule) (V := W.obj.ρ.compactInduction.toSubmodule) hPj hp hpk
    exact hσ.of_surjective (V := σ.compactInduction.toSubmodule) hP hPk
  · obtain ⟨U, W, hU, hW, p, hp, hpk⟩ := h.exists_surjective_finite_asModule_ker
    exact (isFinitelyPresented_compactInduction_comp_subtype hQ hU W.obj.ρ hW).of_surjective
      (V := W.obj.ρ.compactInduction.toSubmodule) (g := p.res Q.subtype)
      (by rwa [IntertwiningMap.coe_res]) ((p.finite_asModule_ker_res_iff Q).2 hpk)

end Representation
