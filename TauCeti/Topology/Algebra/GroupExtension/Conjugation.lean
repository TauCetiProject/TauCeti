/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Equivariant

/-!
# Continuous conjugation on an abelian kernel

An extension of groups with abelian kernel induces an action of its quotient on the kernel.
For a topological extension, joint continuity follows by descending conjugation along the
open quotient map. For compact groups with a pro-p kernel, the action extends to the completed
group algebra over the p-adic integers.

This construction underlies the Iwasawa module attached to a tower of Galois extensions
(Sharifi, *Iwasawa Theory*, Definition 3.2.2 and Remark 3.2.5).

The continuous conjugation action was informed by Jz Pan's lean-iwasawa formalization
(<https://github.com/acmepjz/lean-iwasawa>, commit `07c82683ec20b663a8dfabe59a0c64450c289a32`,
Apache 2.0), specifically `XinfConjQuotient` and `continuous_XinfConjQuotient` in
`Iwasawalib/NumberTheory/ZpExtension/Linf.lean`.
-/

public section

open Topology TauCeti

namespace GroupExtension

variable {X E Γ : Type*} [CommGroup X] [Group E] [Group Γ]
  (S : GroupExtension X E Γ)

section Topology

variable [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Γ]
  [IsTopologicalGroup E]

/-- Conjugation descends to a jointly continuous action when the kernel has the induced topology
and the projection has the quotient topology. -/
theorem continuousSMul_conjugationAction (hi : IsInducing S.inl)
    (hq : IsQuotientMap S.rightHom) :
    letI := S.conjugationAction
    ContinuousSMul Γ X := by
  let := S.conjugationAction
  have hprod := (MonoidHom.isOpenQuotientMap_of_isQuotientMap hq).prodMap
    (IsOpenQuotientMap.id (X := X))
  refine ⟨hprod.isQuotientMap.continuous_iff.2 (hi.continuous_iff.2 ?_)⟩
  have h : (S.inl ∘ (fun a : Γ × X ↦ a.1 • a.2) ∘ Prod.map S.rightHom id) =
      (fun a : E × X ↦ a.1 * S.inl a.2 * a.1⁻¹) := by
    funext a
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq,
      conjugationAction_rightHom_smul, GroupExtension.inl_conjAct_comm]
  rw [h]
  exact (continuous_fst.mul (hi.continuous.comp continuous_snd)).mul continuous_fst.inv

end Topology

section Completed

variable {p : ℕ} [Fact p.Prime] [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace Γ] [IsTopologicalGroup E] [IsTopologicalGroup X]
  [CompactSpace X] [TotallyDisconnectedSpace X] [CompactSpace Γ]
  [SeparatelyContinuousMul Γ]

/-- The abelian pro-p kernel of a compact group extension is a module over the completed
group algebra of its quotient via conjugation. -/
@[instance_reducible]
noncomputable def conjugationModule (hi : IsInducing S.inl) (hq : IsQuotientMap S.rightHom)
    (hX : IsProP p X) : Module (completedGroupAlgebra ℤ_[p] Γ) (Additive X) :=
  letI := S.conjugationAction
  letI := S.continuousSMul_conjugationAction hi hq
  hX.completedGroupAlgebraModule Γ

/-- The conjugation module is the completed group algebra module for the descended action. -/
theorem conjugationModule_eq (hi : IsInducing S.inl) (hq : IsQuotientMap S.rightHom)
    (hX : IsProP p X) :
    letI := S.conjugationAction
    letI := S.continuousSMul_conjugationAction hi hq
    S.conjugationModule hi hq hX = hX.completedGroupAlgebraModule Γ := (rfl)

/-- Group-like elements of the completed group algebra act by conjugation by a lift. -/
theorem conjugationModule_of_smul (hi : IsInducing S.inl) (hq : IsQuotientMap S.rightHom)
    (hX : IsProP p X) (e : E) (x : X) :
    letI := S.conjugationModule hi hq hX
    completedGroupAlgebra.of ℤ_[p] Γ (S.rightHom e) • Additive.ofMul x =
      Additive.ofMul (S.conjAct e x) := by
  let := S.conjugationAction
  have := S.continuousSMul_conjugationAction hi hq
  rw [S.conjugationModule_eq hi hq hX, hX.completedGroupAlgebraModule_of_smul,
    ← Additive.ofMul_smul, S.conjugationAction_rightHom_smul]

/-- The completed conjugation action is jointly continuous. -/
theorem continuousSMul_conjugationModule (hi : IsInducing S.inl) (hq : IsQuotientMap S.rightHom)
    (hX : IsProP p X) :
    letI := S.conjugationModule hi hq hX
    ContinuousSMul (completedGroupAlgebra ℤ_[p] Γ) (Additive X) :=
  letI := S.conjugationAction
  letI := S.continuousSMul_conjugationAction hi hq
  hX.continuousSMul_completedGroupAlgebraModule Γ

/-- Restriction of scalars along the coefficient inclusion recovers the p-adic powers
on the abelian kernel. -/
theorem isScalarTower_conjugationModule (hi : IsInducing S.inl) (hq : IsQuotientMap S.rightHom)
    (hX : IsProP p X) :
    letI := hX.module
    letI := S.conjugationModule hi hq hX
    IsScalarTower ℤ_[p] (completedGroupAlgebra ℤ_[p] Γ) (Additive X) :=
  letI := S.conjugationAction
  letI := S.continuousSMul_conjugationAction hi hq
  hX.isScalarTower_completedGroupAlgebraModule Γ

/-- A commuting map of topological extensions intertwines the actions of their completed group
algebras. In particular this applies to restriction maps in Galois towers. -/
theorem map_conjugationModule_smul {Y F Δ : Type*} [CommGroup Y] [Group F] [Group Δ]
    [TopologicalSpace Y] [IsTopologicalGroup Y] [CompactSpace Y] [TotallyDisconnectedSpace Y]
    [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace Δ] [CompactSpace Δ]
    [SeparatelyContinuousMul Δ] (T : GroupExtension Y F Δ)
    (hi : IsInducing S.inl) (hq : IsQuotientMap S.rightHom)
    (hi' : IsInducing T.inl) (hq' : IsQuotientMap T.rightHom)
    (hX : IsProP p X) (hY : IsProP p Y)
    (f : X →* Y) (g : E →* F) (φ : Γ →* Δ) (hf : Continuous f) (hφ : Continuous φ)
    (hinl : T.inl.comp f = g.comp S.inl) (hright : T.rightHom.comp g = φ.comp S.rightHom)
    (a : completedGroupAlgebra ℤ_[p] Γ) (x : Additive X) :
    letI := S.conjugationModule hi hq hX
    letI := T.conjugationModule hi' hq' hY
    Additive.ofMul (f (a • x).toMul) =
      completedGroupAlgebra.map ℤ_[p] φ hφ a • Additive.ofMul (f x.toMul) := by
  let := S.conjugationAction
  let := T.conjugationAction
  have := S.continuousSMul_conjugationAction hi hq
  have := T.continuousSMul_conjugationAction hi' hq'
  exact hX.map_completedGroupAlgebraModule_smul hY φ hφ f hf
    (S.map_conjugationAction_smul T f g φ hinl hright) a x

end Completed

end GroupExtension
