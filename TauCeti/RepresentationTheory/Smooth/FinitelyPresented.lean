/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.FinitelyGenerated
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Smooth.CompactInduction.FiniteKernel
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Artinian.Torsion
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Finitely presented smooth representations

Let `G` be a topological group and `A` a commutative ring. A representation `ρ` of `G` on an
`A`-module `V` is *finitely presented in the smooth sense* (`Representation.IsFinitelyPresented`)
when there are compact open subgroups `U₁, U₂` of `G`, smooth representations `W₁, W₂` of `U₁, U₂`
on `A`-modules of finite length, and an exact sequence of representations of `G`
`c-Ind_{U₁}^G W₁ → c-Ind_{U₂}^G W₂ → V → 0`.

This is the finiteness notion of Colmez–Dospinescu–Nizioł and Shotton for smooth torsion
representations of `p`-adic groups over the integers `𝒪` of a finite extension of `ℚ_p`. It is
not finite presentation over the group algebra `A[G]`: for `G = ℚ_p` and `A = 𝔽_p`, the
representation `𝔽_p[ℚ_p ⧸ ℤ_p] = c-Ind_{ℤ_p}^{ℚ_p} 𝔽_p` is finitely presented in the smooth sense,
while the kernel of `𝔽_p[ℚ_p] → 𝔽_p[ℚ_p ⧸ ℤ_p]` is not finitely generated. The coefficient modules
`W₁, W₂` are taken in the universe of `A`, as every module of finite length is isomorphic to a
quotient of `A^n`.

A finitely presented representation is a quotient of a compact induction of a smooth finite-length
module (`Representation.IsFinitelyPresented.exists_surjective`). Hence it is smooth, finitely
generated over `A[G]` (by `Representation.finite_asModule_compactInduction`) and, over a domain
that is not a field such as `𝒪`, torsion, since a module of finite length over such a ring is
torsion and so is every compact induction of a torsion module
(`Representation.isTorsion_compactInduction`).

## Main definitions

* `Representation.IsFinitelyPresented ρ`: `ρ` is the cokernel of an intertwining map between
  compact inductions from compact open subgroups of smooth representations of finite length.

## Main results

* `Representation.isFinitelyPresented_compactInduction`: compact induction of a finite-length
  representation of a compact open subgroup is finitely presented.
* `Representation.isFinitelyPresented_of_subsingleton`: if `G` has a compact open subgroup, the
  zero representation is finitely presented.
* `Representation.IsFinitelyPresented.of_equiv`, `Representation.Equiv.isFinitelyPresented_iff`:
  equivalent representations are finitely presented together.
* `Representation.IsFinitelyPresented.isSmooth`,
  `Representation.IsFinitelyPresented.finite_asModule`,
  `Representation.IsFinitelyPresented.isTorsion`: a finitely presented representation is smooth,
  finitely generated over `A[G]`, and, over a domain that is not a field, torsion.
* `Representation.IsFinitelyPresented.exists_isTorsionBySet`: a finitely presented
  representation is killed by an ideal `I` with `A ⧸ I` Artinian.
* `Representation.exists_smoothRep_compactInduction_surjective_of_isFiniteLength`: if `G` has a
  compact open subgroup, a smooth representation of finite type whose finitely generated
  submodules have finite length is a quotient of a compact induction of finite length.
* `Representation.IsFinitelyPresented.exists_surjective_finite_asModule_ker`,
  `Representation.isFinitelyPresented_iff_exists_surjective_finite_asModule_ker`: a
  representation is finitely presented exactly when it is a quotient of one compact induction of
  finite length by a subrepresentation of finite type.
* `Representation.IsFinitelyPresented.exists_forall_le_surjective`: the inducing subgroup of such
  a presentation can be replaced by any sufficiently small open subgroup.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.2, p. 10.
* J. Shotton, *The category of finitely presented smooth mod p representations of GL₂(F)*,
  Documenta Mathematica 25 (2020), 143–157, Definition 2.3.
-/

public section

open scoped MonoidAlgebra

universe u v w

namespace Representation

variable {A : Type u} {G : Type v} {V : Type w} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V] {ρ : Representation A G V}

variable (ρ) in
/-- A representation is **finitely presented** in the smooth sense when it is the cokernel of an
intertwining map `c-Ind_{U₁}^G W₁ → c-Ind_{U₂}^G W₂` between compact inductions from compact
open subgroups `U₁, U₂` of smooth representations `W₁, W₂` on `A`-modules of finite length. This
is not finite presentation over the group algebra `A[G]`. -/
@[expose] def IsFinitelyPresented : Prop :=
  ∃ (U₁ U₂ : OpenSubgroup G) (W₁ : TauCeti.SmoothRep.{u} A (U₁ : Subgroup G))
    (W₂ : TauCeti.SmoothRep.{u} A (U₂ : Subgroup G)),
    IsCompact (U₁ : Set G) ∧ IsCompact (U₂ : Set G) ∧
      IsFiniteLength A W₁.obj.V ∧ IsFiniteLength A W₂.obj.V ∧
      ∃ (f : IntertwiningMap W₁.obj.ρ.compactInduction.toRepresentation
          W₂.obj.ρ.compactInduction.toRepresentation)
        (g : IntertwiningMap W₂.obj.ρ.compactInduction.toRepresentation ρ),
        Function.Exact f g ∧ Function.Surjective g

/-- **Compact inductions of finite length are finitely presented.** Compact induction from a
compact open subgroup of a representation on an `A`-module of finite length is finitely presented,
with the zero map as relations. The representation need not be smooth, as compact induction only
depends on its smooth vectors, and its module may lie in any universe. -/
theorem isFinitelyPresented_compactInduction {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    {W : Type*} [AddCommGroup W] [Module A W] (σ : Representation A (U : Subgroup G) W)
    (hW : IsFiniteLength A W) :
    IsFinitelyPresented σ.compactInduction.toRepresentation := by
  have : IsNoetherian A W := (isFiniteLength_iff_isNoetherian_isArtinian.1 hW).1
  -- A model `W'` of the smooth vectors in the universe of `A`, with its embedding `φ` into `W`.
  let e := FDRep.ofShrinkEquiv σ.smoothVectors.toRepresentation
  have := e.isSmooth_iff.2 inferInstance
  let W' := TauCeti.SmoothRep.of (FDRep.ofShrink σ.smoothVectors.toRepresentation).ρ
  let φ : IntertwiningMap W'.obj.ρ σ := σ.smoothVectors.subtype.comp e.toIntertwiningMap
  have hφ (w) : φ w = e w := by
    rw [IntertwiningMap.comp_apply, Subrepresentation.coe_subtype, Equiv.coe_toIntertwiningMap]
  have hφi : Function.Injective φ := fun v w h ↦
    e.injective (Subtype.ext ((hφ v).symm.trans (h.trans (hφ w))))
  have hW' : IsFiniteLength A W'.obj.V := hW.of_injective (f := φ.toLinearMap) hφi
  let F := compactInductionMap (G := G) φ
  -- A compactly induced vector is a sum of translates of identity-coset vectors of smooth vectors,
  -- which lie in the range of `F`.
  have hunit {w : W} (hw : IsOpen (σ.stabilizer w : Set (U : Subgroup G))) :
      compactInductionOfSmooth U.isOpen hw ∈ F.range := by
    obtain ⟨w, rfl⟩ : ∃ w', φ w' = w :=
      ⟨e.symm ⟨w, mem_smoothVectors_iff.2 hw⟩, by rw [hφ, e.apply_symm_apply]⟩
    exact ⟨_, compactInductionMap_compactInductionOfSmooth U.isOpen _
      (IsSmooth.isOpen_stabilizer w) hw⟩
  have hsurj : Function.Surjective F := fun v ↦ by
    rw [compactInduction_eq_sum_translate_compactInductionOfSmooth U.isOpen v]
    exact F.range.toSubmodule.sum_mem fun q _ ↦ F.range.apply_mem_toSubmodule q.out (hunit _)
  have hinj : Function.Injective F.toLinearMap := compactInductionMap_injective hφi
  -- The modules are given explicitly: unification fails to match their additive group structures.
  have hex := (LinearMap.exact_zero_iff_injective (R := A)
    (M := W'.obj.ρ.compactInduction.toSubmodule) (N := σ.compactInduction.toSubmodule)
    W'.obj.ρ.compactInduction.toSubmodule F.toLinearMap).2 hinj
  exact ⟨U, U, W', W', hU, hU, hW', hW', 0, F, hex, hsurj⟩

/-- If `G` has a compact open subgroup, the zero representation is finitely presented, as the
compact induction of the zero module. -/
theorem isFinitelyPresented_of_subsingleton [Subsingleton V]
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) : IsFinitelyPresented ρ := by
  obtain ⟨U, hU⟩ := hG
  let W : TauCeti.SmoothRep.{u} A (U : Subgroup G) :=
    TauCeti.SmoothRep.of (trivial A (U : Subgroup G) PUnit.{u + 1})
  have : Subsingleton W.obj.ρ.compactInduction.toSubmodule :=
    ⟨fun x y ↦ Subtype.ext (Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _))⟩
  have hW : IsFiniteLength A W.obj.V := .of_subsingleton
  refine ⟨U, U, W, W, hU, hU, hW, hW, 0, 0, fun y ↦ ?_, fun v ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩

/-- A representation equivalent to a finitely presented one is finitely presented. -/
theorem IsFinitelyPresented.of_equiv {V' : Type*} [AddCommMonoid V'] [Module A V']
    {σ : Representation A G V'} (h : IsFinitelyPresented ρ) (e : Equiv ρ σ) :
    IsFinitelyPresented σ := by
  obtain ⟨U₁, U₂, W₁, W₂, hU₁, hU₂, hW₁, hW₂, f, g, hfg, hg⟩ := h
  refine ⟨U₁, U₂, W₁, W₂, hU₁, hU₂, hW₁, hW₂, f, e.toIntertwiningMap.comp g, fun y ↦ ?_,
    e.surjective.comp hg⟩
  rw [← hfg y, IntertwiningMap.comp_apply]
  exact e.map_eq_zero_iff

/-- Equivalent representations are finitely presented together. -/
theorem Equiv.isFinitelyPresented_iff {V' : Type*} [AddCommMonoid V'] [Module A V']
    {σ : Representation A G V'} (e : Equiv ρ σ) :
    IsFinitelyPresented ρ ↔ IsFinitelyPresented σ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

namespace IsFinitelyPresented

/-- A finitely presented representation is a quotient of a compact induction from a compact open
subgroup of a smooth representation of finite length. -/
theorem exists_surjective (h : IsFinitelyPresented ρ) :
    ∃ (U : OpenSubgroup G) (W : TauCeti.SmoothRep.{u} A (U : Subgroup G)),
      IsCompact (U : Set G) ∧ IsFiniteLength A W.obj.V ∧
        ∃ g : IntertwiningMap W.obj.ρ.compactInduction.toRepresentation ρ,
          Function.Surjective g := by
  obtain ⟨_, U, _, W, -, hU, -, hW, -, g, -, hg⟩ := h
  exact ⟨U, W, hU, hW, g, hg⟩

/-- A finitely presented representation is smooth. -/
theorem isSmooth (h : IsFinitelyPresented ρ) : IsSmooth ρ := by
  obtain ⟨_, _, -, -, g, hg⟩ := h.exists_surjective
  exact IsSmooth.of_surjective g hg

/-- A finitely presented representation is finitely generated over the group algebra `A[G]`. -/
theorem finite_asModule (h : IsFinitelyPresented ρ) : Module.Finite A[G] ρ.asModule := by
  obtain ⟨U, W, -, hW, g, hg⟩ := h.exists_surjective
  have : IsNoetherian A W.obj.V := (isFiniteLength_iff_isNoetherian_isArtinian.1 hW).1
  have := finite_asModule_compactInduction U.isOpen W.obj.ρ
  exact finite_asModule_of_surjective g hg

/-- Over a domain that is not a field, such as the integers of a finite extension of `ℚ_p`, a
finitely presented representation is torsion. -/
theorem isTorsion [IsDomain A] (hA : ¬IsField A) (h : IsFinitelyPresented ρ) :
    Module.IsTorsion A V := by
  obtain ⟨U, W, -, hW, g, hg⟩ := h.exists_surjective
  have : IsArtinian A W.obj.V := (isFiniteLength_iff_isNoetherian_isArtinian.1 hW).2
  exact (isTorsion_compactInduction U.isOpen W.obj.ρ
    (Module.isTorsion_of_isArtinian hA)).of_surjective (f := g.toLinearMap) hg

/-- **A finitely presented representation is killed by an ideal of finite colength**: by the
annihilator of the coefficients of a compact induction of finite length mapping onto it. -/
theorem exists_isTorsionBySet (h : IsFinitelyPresented ρ) :
    ∃ I : Ideal A, IsArtinianRing (A ⧸ I) ∧ Module.IsTorsionBySet A V I := by
  obtain ⟨U, W, -, hW, g, hg⟩ := h.exists_surjective
  have hI := isTorsionBySet_compactInduction W.obj.ρ
    (Module.isTorsionBySet_annihilator (R := A) (M := W.obj.V))
  refine ⟨_, TauCeti.isArtinianRing_quotient_annihilator hW, fun v a ↦ ?_⟩
  obtain ⟨w, rfl⟩ := hg v
  rw [← map_smul, hI, map_zero]

end IsFinitelyPresented

section Presentation

variable {V : Type*} [AddCommGroup V] [Module A V] {ρ : Representation A G V}

/-- A finitely presented representation is a quotient of one compact induction of finite length
by a subrepresentation of finite type: the image of the first compact induction of a
presentation. -/
theorem IsFinitelyPresented.exists_surjective_finite_asModule_ker
    (h : IsFinitelyPresented ρ) :
    ∃ (U : OpenSubgroup G) (W : TauCeti.SmoothRep.{u} A (U : Subgroup G)),
      IsCompact (U : Set G) ∧ IsFiniteLength A W.obj.V ∧
        ∃ p : IntertwiningMap W.obj.ρ.compactInduction.toRepresentation ρ,
          Function.Surjective p ∧ Module.Finite A[G] p.ker.toRepresentation.asModule := by
  obtain ⟨U₁, U, W₁, W, hU₁, hU, hW₁, hW, f, p, hfp, hp⟩ := h
  have := (isFinitelyPresented_compactInduction hU₁ W₁.obj.ρ hW₁).finite_asModule
  exact ⟨U, W, hU, hW, p, hp, IntertwiningMap.finite_asModule_ker_of_exact
    (V := W₁.obj.ρ.compactInduction.toSubmodule) (W := W.obj.ρ.compactInduction.toSubmodule)
    (ρ := W₁.obj.ρ.compactInduction.toRepresentation) hfp⟩

/-- **The inducing subgroup of a presentation can be shrunk.** For a finitely presented
representation `ρ` there is a compact open subgroup `U` such that, for every open subgroup
`U' ≤ U`, `ρ` is a quotient of a compact induction from `U'` of a smooth representation of finite
length by a subrepresentation of finite type. -/
theorem IsFinitelyPresented.exists_forall_le_surjective (h : IsFinitelyPresented ρ) :
    ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ ∀ U' ≤ U,
      ∃ W : TauCeti.SmoothRep.{u} A (U' : Subgroup G), IsFiniteLength A W.obj.V ∧
        ∃ p : IntertwiningMap W.obj.ρ.compactInduction.toRepresentation ρ,
          Function.Surjective p ∧ Module.Finite A[G] p.ker.toRepresentation.asModule := by
  obtain ⟨U, W, hU, hW, p, hp, hpk⟩ := h.exists_surjective_finite_asModule_ker
  refine ⟨U, hU, fun U' hle ↦ ?_⟩
  have : IsNoetherian A W.obj.V := (isFiniteLength_iff_isNoetherian_isArtinian.1 hW).1
  let τ : Representation A (U' : Subgroup G) W.obj.V := W.obj.ρ.comp (Subgroup.inclusion hle)
  have : IsSmooth τ := IsSmooth.comp (continuous_inclusion hle)
  have : (U' : Subgroup G).IsFiniteRelIndex U :=
    Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact U'.isOpen hU
  obtain ⟨F, -, hF, hFk⟩ := IntertwiningMap.exists_compactInduction_surjective_of_surjective
    (τ := W.obj.ρ) (π := IntertwiningMap.id τ) Function.surjective_id inferInstance U'.isOpen
  exact ⟨TauCeti.SmoothRep.of τ, hW, p.comp F, hp.comp hF,
    IntertwiningMap.finite_asModule_ker_comp (V := τ.compactInduction.toSubmodule)
      (W := W.obj.ρ.compactInduction.toSubmodule) hF hFk hpk⟩

/-- If `G` has a compact open subgroup, a smooth representation of finite type whose finitely
generated submodules have finite length is a quotient of compact induction from a compact open
subgroup of a smooth representation of finite length whose module lies in the universe of the
coefficients, as the definition of `Representation.IsFinitelyPresented` requires. -/
theorem exists_smoothRep_compactInduction_surjective_of_isFiniteLength [IsSmooth ρ]
    [Module.Finite A[G] ρ.asModule] (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    (hfl : ∀ S : Submodule A V, S.FG → IsFiniteLength A S) :
    ∃ (U : OpenSubgroup G) (W : TauCeti.SmoothRep.{u} A (U : Subgroup G)),
      IsCompact (U : Set G) ∧ IsFiniteLength A W.obj.V ∧
        ∃ g : IntertwiningMap W.obj.ρ.compactInduction.toRepresentation ρ,
          Function.Surjective g := by
  obtain ⟨U, S, hU, hS, f, hf⟩ := exists_compactInduction_surjective_isFiniteLength (ρ := ρ) hG hfl
  have : IsNoetherian A S := (isFiniteLength_iff_isNoetherian_isArtinian.1 hS).1
  have : Small.{u} S := Module.Finite.small A S
  let e := Shrink.linearEquiv A S
  exact ⟨U, TauCeti.SmoothRep.of (trivial A (U : Subgroup G) (Shrink.{u} S)), hU,
    e.symm.isFiniteLength hS,
    f.comp (compactInductionMap (Equiv.trivialCongr _ e).toIntertwiningMap),
    hf.comp fun v ↦ ⟨compactInductionMap (Equiv.trivialCongr _ e.symm).toIntertwiningMap v,
      Subtype.ext (Subtype.ext (funext fun x ↦ by simp))⟩⟩

/-- **Finite presentation through one compact induction.** A representation is finitely
presented exactly when it is a quotient of one compact induction from a compact open subgroup of
a smooth representation of finite length, by a subrepresentation of finite type. -/
theorem isFinitelyPresented_iff_exists_surjective_finite_asModule_ker :
    IsFinitelyPresented ρ ↔ ∃ (U : OpenSubgroup G) (W : TauCeti.SmoothRep.{u} A (U : Subgroup G)),
      IsCompact (U : Set G) ∧ IsFiniteLength A W.obj.V ∧
        ∃ p : IntertwiningMap W.obj.ρ.compactInduction.toRepresentation ρ,
          Function.Surjective p ∧ Module.Finite A[G] p.ker.toRepresentation.asModule := by
  refine ⟨IsFinitelyPresented.exists_surjective_finite_asModule_ker, ?_⟩
  -- The kernel is a smooth representation of finite type killed by the annihilator of `W`, hence
  -- a quotient of a compact induction of finite length.
  rintro ⟨U, W, hU, hW, p, hp, hpk⟩
  -- Instance search does not find this additive group structure on its own.
  let : AddCommGroup p.ker.toSubmodule :=
    Submodule.addCommGroup (M := W.obj.ρ.compactInduction.toSubmodule) p.ker.toSubmodule
  have := TauCeti.isArtinianRing_quotient_annihilator hW
  have hI := isTorsionBySet_compactInduction W.obj.ρ
    (Module.isTorsionBySet_annihilator (R := A) (M := W.obj.V))
  have hfl (S : Submodule A p.ker.toSubmodule) (hS : S.FG) : IsFiniteLength A S :=
    have : Module.Finite A S := Module.Finite.iff_fg.2 hS
    TauCeti.isFiniteLength_of_isTorsionBySet (I := Module.annihilator A W.obj.V)
      fun x a ↦ Subtype.ext (Subtype.ext (hI (x := x.val.val) (a := a)))
  obtain ⟨U₁, W₁, hU₁, hW₁, g, hg⟩ :=
    exists_smoothRep_compactInduction_surjective_of_isFiniteLength (V := p.ker.toSubmodule)
      (ρ := p.ker.toRepresentation) ⟨U, hU⟩ hfl
  refine ⟨U₁, U, W₁, W, hU₁, hU, hW₁, hW, p.ker.subtype.comp g, p, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩, hp⟩
  · obtain ⟨z, hz⟩ := hg ⟨y, hy⟩
    exact ⟨z, by rw [IntertwiningMap.comp_apply, hz, Subrepresentation.coe_subtype]⟩
  · rintro ⟨z, rfl⟩
    rw [IntertwiningMap.comp_apply, Subrepresentation.coe_subtype]
    exact (g z).property

end Presentation

end Representation
