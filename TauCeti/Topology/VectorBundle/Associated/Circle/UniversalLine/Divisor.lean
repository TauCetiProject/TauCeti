/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Circle.UniversalLine
public import TauCeti.Topology.VectorBundle.Section.Divisor

import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive

/-!
# Lines with the divisor of a section of the twisted universal line

Let `P → B` be a principal `G`-bundle, `ρ x : G → U(1)` a jointly continuous family of characters
indexed by the points of a space `X`, and `U` the universal line of charge one over `X × B`
(`TauCeti.PrincipalBundle.UniversalLine`). For a line bundle `E` over `X`, an equivariant family of
maps `α x : P b → E x` is a section of `pr_X^* E ⊗ U` over `X × B`
(`TauCeti.PrincipalBundle.UniversalLine.twistedSection`). In gauge theory `P` is a space of
configurations, `B` its quotient by the gauge group, and `α` the evaluation of the `E`-component of
the spinor.

This file identifies a line `D` over `X × B` carrying a section `s` with `pr_X^* E ⊗ U` when `s` has
the same divisor as the section given by `α`. That can be checked upstairs, on `X × P`: near each
point of `X × B` one compares the local equation of `s` with that of `α x (p b)`, for a local
section `p` of `P` and a local frame of `E`
(`TauCeti.PrincipalBundle.UniversalLine.sameDivisor_twistedSection`). If the zeros of `s` have empty
interior, there is an isomorphism `D ≃ pr_X^* E ⊗ U` carrying `s` to the section given by `α`
(`TauCeti.PrincipalBundle.UniversalLine.exists_continuousLinearEquiv_of_sameDivisor`), so

`c₁(D) = pr_X^* c₁(E) + c₁(U)`,

and the slant products of `c₁(D)` by the classes of points and of loops of `X` are those of `c₁(U)`.

## Main results

* `TauCeti.PrincipalBundle.UniversalLine.sameDivisor_twistedSection`: the criterion on `X × P`.
* `TauCeti.PrincipalBundle.UniversalLine.exists_continuousLinearEquiv_of_sameDivisor`: the
  isomorphism `D ≃ pr_X^* E ⊗ U`.
* `TauCeti.PrincipalBundle.firstChernClass_eq_of_sameDivisor_twistedSection`: the first Chern class
  of `D`.
* `TauCeti.PrincipalBundle.singularSlant_firstChernClass_eq_of_sameDivisor_twistedSection`: its
  slant products.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* S. K. Donaldson, P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §5.1 (universal bundles and slant products).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module MulOpposite AlgebraicTopology Topology
open scoped TensorProduct TauCeti.ModuleTopology

namespace TauCeti.PrincipalBundle

namespace UniversalLine

variable {G X B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  (ρ : X → G →ₜ* Circle) (hρ : Continuous fun q : X × G ↦ ρ q.1 q.2)
  {F F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F₁ E)] [FiberBundle F₁ E] [VectorBundle ℂ F₁ E]
  {D : X × B → Type*} [∀ q, AddCommGroup (D q)] [∀ q, Module ℂ (D q)]
  [TopologicalSpace (TotalSpace F D)] {s : ∀ q, D q} {α : ∀ x {b}, P b → E x}

omit [∀ q, AddCommGroup (D q)] [∀ q, Module ℂ (D q)] [TopologicalSpace (TotalSpace F D)] in
/-- **Local frames of `pr_X^* E ⊗ U`.** Let `p` be a local section of `P`, continuous at `b`, and
`e` a local section of `pr_X^* E`, continuous and nonzero at `q = (x, b)`. Then `e ⊗ [x, p, 1]` is
continuous and nonzero at `q`, and if `α x (p b) = c • e q`, the section of `pr_X^* E ⊗ U` given by
`α` is `c` times this frame at `q`. -/
theorem continuousAt_tmul_mk_and_ne_zero_and_twistedSection_eq_smul
    (hα : ∀ x {b} (p : P b) (g : G), α x (op g • p) = (ρ x g)⁻¹ • α x p)
    {p : ∀ b, P b} {e : ∀ q : X × B, E q.1} {q : X × B} {c : ℂ}
    (hp : ContinuousAt (fun b ↦ TotalSpace.mk' G b (p b)) q.2)
    (he : ContinuousAt (fun q : X × B ↦ TotalSpace.mk' F₁ q.1 (e q)) q) (he₀ : e q ≠ 0)
    (hαe : α q.1 (p q.2) = c • e q) :
    ContinuousAt (fun q ↦ TotalSpace.mk' (ProjectiveTensor ℂ F₁ ℂ)
      (E := fun q ↦ (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q ⊗[ℂ] UniversalLine P ρ hρ q) q
      ((e q : (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q) ⊗ₜ[ℂ] mk ρ hρ q.1 (p q.2) 1)) q ∧
    (e q : (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q) ⊗ₜ[ℂ] mk ρ hρ q.1 (p q.2) 1 ≠ 0 ∧
    twistedSection ρ hρ α q =
      c • ((e q : (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q) ⊗ₜ[ℂ] mk ρ hρ q.1 (p q.2) 1) := by
  have (x : X) : IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℂ F₁ E x
  have (x : X) : ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ F₁ E x
  refine ⟨?_, tmul_ne_zero he₀ ((mk_eq_zero_iff ρ hρ q.1 (p q.2) 1).not.2 one_ne_zero), ?_⟩
  · have h₁ : ContinuousAt (fun q : X × B ↦
        TotalSpace.mk' F₁ (E := ⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q (e q)) q :=
      (inducing_pullbackTotalSpaceEmbedding F₁ E _).continuousAt_iff.2 (continuousAt_id.prodMk he)
    have hmk : Continuous fun y : X × TotalSpace G P ↦ TotalSpace.mk' ℂ (E := UniversalLine P ρ hρ)
        (y.1, y.2.proj) (mk ρ hρ y.1 y.2.snd 1) :=
      continuous_totalSpaceMk_mk hρ (p := fun y : X × TotalSpace G P ↦ y.2.snd) continuous_fst
        continuous_snd continuous_const
    have h₂ : ContinuousAt (fun q : X × B ↦ TotalSpace.mk' ℂ (E := UniversalLine P ρ hρ) q
        (mk ρ hρ q.1 (p q.2) 1)) q :=
      hmk.continuousAt.comp (f := fun q : X × B ↦ (q.1, TotalSpace.mk' G q.2 (p q.2)))
        (continuousAt_fst.prodMk (hp.comp continuousAt_snd))
    exact h₁.tmul_section (𝕜 := ℂ) (E₂ := UniversalLine P ρ hρ) (b := fun q ↦ q)
      (w := fun q ↦ mk ρ hρ q.1 (p q.2) 1) h₂
  · refine (twistedSection_eq ρ hρ hα q.1 (p q.2)).trans ?_
    rw [hαe]
    exact (TensorProduct.smul_tmul' _ _ _).symm

/-- **Comparing divisors on `X × P`.** Let `α x : P b → E x` be an equivariant family of maps, and
`s` a section of a bundle `D` over `X × B`. Suppose that near every point of `X × B` there are a
local frame `σ` of `D`, a local section `p` of `P`, and a local frame `e` of `pr_X^* E`, in which
`s` and `α` have the same local equation: `s q = f q • σ q` and `α x (p b) = f (x, b) • e (x, b)`.
Then `s` has the same divisor as the section of `pr_X^* E ⊗ U` given by `α`. -/
theorem sameDivisor_twistedSection
    (hα : ∀ x {b} (p : P b) (g : G), α x (op g • p) = (ρ x g)⁻¹ • α x p)
    (h : ∀ q₀ : X × B, ∃ (σ : ∀ q, D q) (p : ∀ b, P b) (e : ∀ q : X × B, E q.1) (f : X × B → ℂ),
      ∀ᶠ q in 𝓝 q₀,
        (ContinuousAt (fun q ↦ TotalSpace.mk' F q (σ q)) q ∧ σ q ≠ 0 ∧ s q = f q • σ q) ∧
        ContinuousAt (fun b ↦ TotalSpace.mk' G b (p b)) q.2 ∧
        ContinuousAt (fun q : X × B ↦ TotalSpace.mk' F₁ q.1 (e q)) q ∧ e q ≠ 0 ∧
          α q.1 (p q.2) = f q • e q) :
    VectorBundle.SameDivisor ℂ F (ProjectiveTensor ℂ F₁ ℂ) s (twistedSection ρ hρ α) :=
  VectorBundle.sameDivisor_iff.2 fun q₀ ↦
    let ⟨σ, _, _, f, hf⟩ := h q₀
    ⟨σ, _, f, hf.mono fun _ ⟨hσ, hp, he, he₀, hαe⟩ ↦
      ⟨hσ, continuousAt_tmul_mk_and_ne_zero_and_twistedSection_eq_smul ρ hρ hα hp he he₀ hαe⟩⟩

/-- **A line with the divisor of `α` is `pr_X^* E ⊗ U`.** Let `D` be a complex line bundle over
`X × B` and `E` one over `X`, and let `s` be a section of `D`, nonzero on a dense set, with the same
divisor as the section of `pr_X^* E ⊗ U` given by `α`. Then there are complex-linear isomorphisms
`D ≃ pr_X^* E ⊗ U`, continuous on total spaces in both directions, carrying `s` to that section. -/
theorem exists_continuousLinearEquiv_of_sameDivisor [NormedAddCommGroup F] [NormedSpace ℂ F]
    [∀ q, TopologicalSpace (D q)] [FiberBundle F D] [VectorBundle ℂ F D]
    (hF : finrank ℂ F = 1) (hF₁ : finrank ℂ F₁ = 1)
    (h : VectorBundle.SameDivisor ℂ F (ProjectiveTensor ℂ F₁ ℂ) s (twistedSection ρ hρ α))
    (hs : Dense {q | s q ≠ 0}) :
    ∃ φ : ∀ q, D q ≃L[ℂ] (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q ⊗[ℂ] UniversalLine P ρ hρ q,
      (Continuous fun v : TotalSpace F D ↦ TotalSpace.mk' (ProjectiveTensor ℂ F₁ ℂ)
        (E := fun q ↦ (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q ⊗[ℂ] UniversalLine P ρ hρ q)
        v.proj (φ v.proj v.snd)) ∧
      (Continuous fun v : TotalSpace (ProjectiveTensor ℂ F₁ ℂ)
          (fun q ↦ (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q ⊗[ℂ] UniversalLine P ρ hρ q) ↦
        TotalSpace.mk' F v.proj ((φ v.proj).symm v.snd)) ∧
      ∀ q, φ q (s q) = twistedSection ρ hρ α q := by
  have (x : X) : IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℂ F₁ E x
  have (x : X) : ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ F₁ E x
  refine h.exists_continuousLinearEquiv hF ?_ hs
  rw [(ProjectiveTensor.linearEquiv ℂ F₁ ℂ).finrank_eq, finrank_tensorProduct, hF₁, finrank_self]

end UniversalLine

section FirstChernClass

variable {G X B : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace B]
  {P : B → Type} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {ρ : X → G →ₜ* Circle} {hρ : Continuous fun q : X × G ↦ ρ q.1 q.2}
  {F F₁ : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F₁ E)] [FiberBundle F₁ E] [VectorBundle ℂ F₁ E]
  {D : X × B → Type} [∀ q, AddCommGroup (D q)] [∀ q, Module ℂ (D q)]
  [∀ q, TopologicalSpace (D q)] [TopologicalSpace (TotalSpace F D)] [FiberBundle F D]
  [VectorBundle ℂ F D] {s : ∀ q, D q} {α : ∀ x {b}, P b → E x}

/-- **The first Chern class of a line with the divisor of `α`.** If a section `s` of a complex line
bundle `D` over `X × B`, nonzero on a dense set, has the same divisor as the section of
`pr_X^* E ⊗ U` given by `α`, then `c₁(D) = pr_X^* c₁(E) + c₁(U)`. -/
theorem firstChernClass_eq_of_sameDivisor_twistedSection
    (hF : finrank ℂ F = 1) (hF₁ : finrank ℂ F₁ = 1)
    (h : VectorBundle.SameDivisor ℂ F (ProjectiveTensor ℂ F₁ ℂ) s
      (UniversalLine.twistedSection ρ hρ α)) (hs : Dense {q | s q ≠ 0}) :
    firstChernClass F D =
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.fst : C(X × B, X))) 2
        (firstChernClass F₁ E) + firstChernClass ℂ (UniversalLine P ρ hρ) := by
  obtain ⟨φ, hφ, -⟩ := UniversalLine.exists_continuousLinearEquiv_of_sameDivisor ρ hρ hF hF₁ h hs
  exact firstChernClass_eq_singularCohomologyMap_add hF₁ (finrank_self ℂ) hφ

section Slant

/- Slant products carry the `ℤ`-linear structure `ModuleCat.instLinear`, and first Chern classes
the structure `Linear.preadditiveIntLinear`; see
`TauCeti.singularSlant_singularHomology₀Section_firstChernClass`. -/
attribute [local instance 1100] ModuleCat.instLinear

/-- **The slant products of a line with the divisor of `α` are those of the universal line.** If a
section `s` of a complex line bundle `D` over `X × B`, nonzero on a dense set, has the same divisor
as the section of `pr_X^* E ⊗ U` given by `α`, then `c₁(D) / x = c₁(U) / x` for every homology class
`x` of `X` of degree zero or one. The line `E` does not contribute. -/
theorem singularSlant_firstChernClass_eq_of_sameDivisor_twistedSection {R : ModuleCat.{0} ℤ}
    (hF : finrank ℂ F = 1) (hF₁ : finrank ℂ F₁ = 1)
    (h : VectorBundle.SameDivisor ℂ F (ProjectiveTensor ℂ F₁ ℂ) s
      (UniversalLine.twistedSection ρ hρ α)) (hs : Dense {q | s q ≠ 0})
    (u : R ⊗ ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ}
    (hpq : p + q = 2) (hq : q ≠ 0)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of X)) :
    TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of B) u p q 2 hpq x
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of B) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F D)) =
      TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of B) u p q 2
        hpq x (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of B) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass ℂ (UniversalLine P ρ hρ))) := by
  obtain ⟨φ, hφ, -⟩ := UniversalLine.exists_continuousLinearEquiv_of_sameDivisor ρ hρ hF hF₁ h hs
  exact singularSlant_firstChernClass_eq_of_fiberwise_pullback_fst_tensorProduct hF₁
    (finrank_self ℂ) hφ u hpq hq x

end Slant

end FirstChernClass

end TauCeti.PrincipalBundle
