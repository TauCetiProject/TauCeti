/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.FinitelyPresented
import TauCeti.GroupTheory.DoubleCoset.Finite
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
* From `H` to `G`: a compact open subgroup `U` of `H` is one of `G`, and a map `c-Ind_U^H W → ρ|_H`
  extends along `c-Ind_U^H W → c-Ind_U^G W` to a map `c-Ind_U^G W → ρ`. As `c-Ind_U^G W` is of
  finite type over `H`, the kernel of the extension is of finite type if that of the original map
  is.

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

omit [TopologicalSpace G] [SeparatelyContinuousMul G] in
/-- Let `P : σ → ρ` be an intertwiner of representations of `G`, with `σ` of finite type. If a
surjection `p : τ → ρ|_H` with kernel of finite type factors through `P` over a subgroup `H` of
finite index, then `P` is surjective with kernel of finite type. -/
private theorem surjective_and_finite_asModule_ker_of_res [H.FiniteIndex] {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {σ : Representation A G M}
    [Module.Finite A[G] σ.asModule] {τ : Representation A H N} {P : IntertwiningMap σ ρ}
    {j : IntertwiningMap τ (σ.comp H.subtype)} {p : IntertwiningMap τ (ρ.comp H.subtype)}
    (hPj : ∀ x, P (j x) = p x) (hp : Function.Surjective p)
    (hpk : Module.Finite A[H] p.ker.toRepresentation.asModule) :
    Function.Surjective P ∧ Module.Finite A[G] P.ker.toRepresentation.asModule := by
  have := (finite_asModule_comp_subtype_iff (ρ := σ) H).2 ‹_›
  have h : (P.res H.subtype).comp j = p := DFunLike.ext _ _ fun x ↦ by
    rw [IntertwiningMap.comp_apply, IntertwiningMap.coe_res, hPj]
  refine ⟨fun v ↦ ?_, (P.finite_asModule_ker_res_subtype_iff H).1
    (IntertwiningMap.finite_asModule_ker_of_comp (f := j) (h ▸ hp) (h ▸ hpk))⟩
  obtain ⟨x, rfl⟩ := hp v
  exact ⟨j x, hPj x⟩

/-- Let `H` be an open subgroup of `G` and `τ` a smooth representation of a compact open subgroup
`U` of `H`. Then `τ` is also a representation `σ` of `U` as a compact open subgroup `U'` of `G`, and
an intertwiner `p : c-Ind_U^H τ → ρ|_H` extends to `P : c-Ind_{U'}^G σ → ρ` along an intertwiner
`j : c-Ind_U^H τ → (c-Ind_{U'}^G σ)|_H`. -/
private theorem exists_compactInduction_extend (hH : IsOpen (H : Set G)) {U : OpenSubgroup H}
    (hU : IsCompact (U : Set H)) {W : Type*} [AddCommGroup W] [Module A W]
    (τ : Representation A (U : Subgroup H) W) [IsSmooth τ]
    (p : IntertwiningMap τ.compactInduction.toRepresentation (ρ.comp H.subtype)) :
    ∃ (U' : OpenSubgroup G) (σ : Representation A (U' : Subgroup G) W),
      IsCompact (U' : Set G) ∧ IsSmooth σ ∧
        ∃ (P : IntertwiningMap σ.compactInduction.toRepresentation ρ)
          (j : IntertwiningMap τ.compactInduction.toRepresentation
            (σ.compactInduction.toRepresentation.comp H.subtype)), ∀ x, P (j x) = p x := by
  let e := (U : Subgroup H).equivMapOfInjective H.subtype H.subtype_injective
  let U' : OpenSubgroup G := ⟨(U : Subgroup H).map H.subtype, hH.isOpenMap_subtypeVal _ U.isOpen⟩
  have he (u : (U' : Subgroup G)) : ((e.symm u : H) : G) = u :=
    congrArg Subtype.val (e.apply_symm_apply u)
  have hec : Continuous e.symm := Topology.IsInducing.subtypeVal.continuous_iff.2
    (Topology.IsInducing.subtypeVal.continuous_iff.2
      (continuous_subtypeVal.congr fun u ↦ (he u).symm))
  let σ : Representation A (U' : Subgroup G) W := τ.comp e.symm.toMonoidHom
  have : IsSmooth σ := IsSmooth.comp hec
  let ι := compactInductionUnit (τ := τ) U.isOpen
  let ι' := compactInductionUnit (τ := σ) U'.isOpen
  let φ : IntertwiningMap σ (ρ.comp (U' : Subgroup G).subtype) :=
    (p.toLinearMap ∘ₗ ι.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _ fun u w ↦ by
      have h := IntertwiningMap.isIntertwining _ _ p (e.symm u : H) (ι w)
      rw [MonoidHom.comp_apply, Subgroup.subtype_apply, he] at h
      exact (congrArg p (IntertwiningMap.isIntertwining _ _ ι (e.symm u) w)).trans h
  let ψ : IntertwiningMap τ
      ((σ.compactInduction.toRepresentation.comp H.subtype).comp (U : Subgroup H).subtype) :=
    ι'.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun u w ↦ by
      have h := IntertwiningMap.isIntertwining _ _ ι' (e u) w
      have hu : σ (e u) = τ u := congrArg τ (e.symm_apply_apply u)
      rw [hu] at h
      -- `e u` and `u` have the same image in `G`.
      exact h
  let P := φ.compactInductionLift U'.isOpen
  let j := ψ.compactInductionLift U.isOpen
  have hPj : (P.res H.subtype).comp j = p :=
    IntertwiningMap.compactInduction_ext U.isOpen fun w hw ↦ by
      rw [← compactInductionUnit_apply U.isOpen w hw, IntertwiningMap.comp_apply,
        IntertwiningMap.compactInductionLift_apply_compactInductionUnit, IntertwiningMap.coe_res]
      exact φ.compactInductionLift_apply_compactInductionUnit U'.isOpen w
  refine ⟨U', σ, hU.image continuous_subtypeVal, this, P, j, fun x ↦ ?_⟩
  rw [← hPj, IntertwiningMap.comp_apply, IntertwiningMap.coe_res]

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
  obtain ⟨U', σ, hU', _, P, j, hPj⟩ := exists_compactInduction_extend hH hU W.obj.ρ p
  have hσ := isFinitelyPresented_compactInduction hU' σ hW
  have := hσ.finite_asModule
  obtain ⟨hP, hPk⟩ := surjective_and_finite_asModule_ker_of_res
    (M := σ.compactInduction.toSubmodule) (N := W.obj.ρ.compactInduction.toSubmodule) hPj hp hpk
  exact hσ.of_surjective (V := σ.compactInduction.toSubmodule) hP hPk

end IsFinitelyPresented

/-- **Finite presentation can be tested on an open subgroup of finite index.** -/
theorem isFinitelyPresented_comp_subtype_iff [H.FiniteIndex] (hH : IsOpen (H : Set G)) :
    IsFinitelyPresented (ρ.comp H.subtype) ↔ IsFinitelyPresented ρ :=
  ⟨.of_comp_subtype hH, fun h ↦ h.comp_subtype hH⟩

end Representation
