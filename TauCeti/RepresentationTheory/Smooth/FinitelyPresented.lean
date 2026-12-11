/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.FinitelyGenerated
import TauCeti.RingTheory.Artinian.Torsion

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

* `Representation.isFinitelyPresented_iff`: the defining exact sequence.
* `Representation.isFinitelyPresented_compactInduction`: compact induction of a smooth
  finite-length representation of a compact open subgroup is finitely presented.
* `Representation.isFinitelyPresented_of_subsingleton`: if `G` has a compact open subgroup, the
  zero representation is finitely presented.
* `Representation.IsFinitelyPresented.of_equiv`, `Representation.Equiv.isFinitelyPresented_iff`:
  equivalent representations are finitely presented together.
* `Representation.IsFinitelyPresented.isSmooth`,
  `Representation.IsFinitelyPresented.finite_asModule`,
  `Representation.IsFinitelyPresented.isTorsion`: a finitely presented representation is smooth,
  finitely generated over `A[G]`, and, over a domain that is not a field, torsion.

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
def IsFinitelyPresented : Prop :=
  ∃ (U₁ U₂ : OpenSubgroup G) (W₁ : TauCeti.SmoothRep.{u} A (U₁ : Subgroup G))
    (W₂ : TauCeti.SmoothRep.{u} A (U₂ : Subgroup G)),
    IsCompact (U₁ : Set G) ∧ IsCompact (U₂ : Set G) ∧
      IsFiniteLength A W₁.obj.V ∧ IsFiniteLength A W₂.obj.V ∧
      ∃ (f : IntertwiningMap W₁.obj.ρ.compactInduction.toRepresentation
          W₂.obj.ρ.compactInduction.toRepresentation)
        (g : IntertwiningMap W₂.obj.ρ.compactInduction.toRepresentation ρ),
        Function.Exact f g ∧ Function.Surjective g

/-- A representation is finitely presented exactly when it has a presentation
`c-Ind_{U₁}^G W₁ → c-Ind_{U₂}^G W₂ → V → 0` with `U₁, U₂` compact open and `W₁, W₂` smooth of
finite length. -/
theorem isFinitelyPresented_iff :
    IsFinitelyPresented ρ ↔
      ∃ (U₁ U₂ : OpenSubgroup G) (W₁ : TauCeti.SmoothRep.{u} A (U₁ : Subgroup G))
        (W₂ : TauCeti.SmoothRep.{u} A (U₂ : Subgroup G)),
        IsCompact (U₁ : Set G) ∧ IsCompact (U₂ : Set G) ∧
          IsFiniteLength A W₁.obj.V ∧ IsFiniteLength A W₂.obj.V ∧
          ∃ (f : IntertwiningMap W₁.obj.ρ.compactInduction.toRepresentation
              W₂.obj.ρ.compactInduction.toRepresentation)
            (g : IntertwiningMap W₂.obj.ρ.compactInduction.toRepresentation ρ),
            Function.Exact f g ∧ Function.Surjective g :=
  Iff.rfl

/-- **Compact inductions of finite length are finitely presented.** Compact induction from a
compact open subgroup of a smooth representation on an `A`-module of finite length is finitely
presented, with the zero map as relations. -/
theorem isFinitelyPresented_compactInduction {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    {W : Type u} [AddCommGroup W] [Module A W] (σ : Representation A (U : Subgroup G) W)
    [IsSmooth σ] (hW : IsFiniteLength A W) :
    IsFinitelyPresented σ.compactInduction.toRepresentation := by
  refine ⟨U, U, TauCeti.SmoothRep.of σ, TauCeti.SmoothRep.of σ, hU, hU, hW, hW, 0,
    IntertwiningMap.id _, fun y ↦ ?_, Function.surjective_id⟩
  simp only [IntertwiningMap.id_apply, IntertwiningMap.coe_zero, Set.range_zero,
    Set.mem_singleton_iff]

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
  have ht := isTorsion_compactInduction U.isOpen W.obj.ρ (Module.isTorsion_of_isArtinian hA)
  intro v
  obtain ⟨x, rfl⟩ := hg v
  obtain ⟨a, ha⟩ := ht (x := x)
  exact ⟨a, by rw [Submonoid.smul_def] at ha ⊢; rw [← map_smul, ha, map_zero]⟩

end IsFinitelyPresented

end Representation
