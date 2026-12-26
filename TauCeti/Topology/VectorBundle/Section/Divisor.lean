/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.VectorBundle.Basic

import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.LineEquiv
import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Line bundles with sections having the same divisor

A section `s` of a line bundle `E` is given near a point by one scalar function: `s = f • σ` for a
local frame `σ`, that is a continuous section vanishing nowhere, and the function `f`, the *local
equation* of `s`, is determined up to a continuous factor vanishing nowhere. In algebraic geometry
the local equations, up to such factors, are the Cartier divisor of `s`, and the line bundle with
its section is recovered from them. This file proves the topological version over an arbitrary base.

Two sections `s` of `E` and `s'` of `E'` have the *same divisor*
(`TauCeti.VectorBundle.SameDivisor`) if near every point they have the same local equation in
suitable local frames. This records the multiplicities of the zeros and the way in which zeros
collide in a family, not only the zero sets: over `ℂ` the functions `z` and `z ^ 2` have the same
zeros, and different divisors.

If the points where `s` does not vanish are dense, the frames `σ` and `σ'` in which `s` and `s'`
have the same local equation correspond to each other independently of all choices. So there is
exactly one family of linear isomorphisms `E b ≃ E' b`, continuous on total spaces, that carries `s`
to `s'` (`TauCeti.VectorBundle.SameDivisor.exists_continuousLinearEquiv`,
`TauCeti.VectorBundle.eq_of_apply_eq_of_dense`), and having the same divisor is equivalent to the
existence of such a family (`TauCeti.VectorBundle.sameDivisor_iff_exists_continuousLinearEquiv`).
Density cannot be dropped: the zero sections of any two line bundles have the same divisor.

## Main definitions

* `TauCeti.VectorBundle.SameDivisor`: two sections of line bundles over the same base have the same
  local equations.

## Main results

* `TauCeti.VectorBundle.SameDivisor.exists_continuousLinearEquiv`: line bundles with sections having
  the same divisor, nonzero on a dense set, are isomorphic by an isomorphism carrying one section to
  the other.
* `TauCeti.VectorBundle.eq_of_apply_eq_of_dense`: such an isomorphism is unique.
* `TauCeti.VectorBundle.sameDivisor_iff_exists_continuousLinearEquiv`: the converse holds as well.

## References

The algebraic counterpart is the correspondence between effective Cartier divisors and invertible
sheaves with a regular section, R. Hartshorne, *Algebraic Geometry*, II.6 and II.7.
-/

public section

open Bundle Filter Topology

namespace TauCeti.VectorBundle

variable (𝕜 : Type*) {B : Type*} (F F' : Type*) {F'' : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B]
  {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)]
  [TopologicalSpace (TotalSpace F E)]
  {E' : B → Type*} [∀ b, AddCommGroup (E' b)] [∀ b, Module 𝕜 (E' b)]
  [TopologicalSpace (TotalSpace F' E')]
  {E'' : B → Type*} [∀ b, AddCommGroup (E'' b)] [∀ b, Module 𝕜 (E'' b)]
  [TopologicalSpace (TotalSpace F'' E'')]

/-- **Sections with the same divisor.** Sections `s` of `E` and `s'` of `E'`, two line bundles over
`B`, have the same divisor if near every point of `B` there are local frames `σ` of `E` and `σ'` of
`E'`, continuous and vanishing nowhere, in which they have the same local equation: `s = f • σ` and
`s' = f • σ'` for one scalar function `f`. -/
def SameDivisor (s : ∀ b, E b) (s' : ∀ b, E' b) : Prop :=
  ∀ b₀, ∃ (σ : ∀ b, E b) (σ' : ∀ b, E' b) (f : B → 𝕜), ∀ᶠ b in 𝓝 b₀,
    (ContinuousAt (fun b ↦ TotalSpace.mk' F b (σ b)) b ∧ σ b ≠ 0 ∧ s b = f b • σ b) ∧
    (ContinuousAt (fun b ↦ TotalSpace.mk' F' b (σ' b)) b ∧ σ' b ≠ 0 ∧ s' b = f b • σ' b)

variable {𝕜 F F'} {s : ∀ b, E b} {s' : ∀ b, E' b} {s'' : ∀ b, E'' b}

/-- The definition of having the same divisor, as an equivalence. -/
theorem sameDivisor_iff : SameDivisor 𝕜 F F' s s' ↔
    ∀ b₀, ∃ (σ : ∀ b, E b) (σ' : ∀ b, E' b) (f : B → 𝕜), ∀ᶠ b in 𝓝 b₀,
      (ContinuousAt (fun b ↦ TotalSpace.mk' F b (σ b)) b ∧ σ b ≠ 0 ∧ s b = f b • σ b) ∧
      (ContinuousAt (fun b ↦ TotalSpace.mk' F' b (σ' b)) b ∧ σ' b ≠ 0 ∧ s' b = f b • σ' b) :=
  Iff.rfl

namespace SameDivisor

/-- Having the same divisor is symmetric. -/
theorem symm (h : SameDivisor 𝕜 F F' s s') : SameDivisor 𝕜 F' F s' s := fun b₀ ↦
  let ⟨σ, σ', f, hf⟩ := h b₀
  ⟨σ', σ, f, hf.mono fun _ ↦ And.symm⟩

/-- Sections with the same divisor have the same zeros. -/
theorem eq_zero_iff (h : SameDivisor 𝕜 F F' s s') (b : B) : s b = 0 ↔ s' b = 0 := by
  obtain ⟨σ, σ', f, hf⟩ := h b
  obtain ⟨⟨-, hσ, hs⟩, -, hσ', hs'⟩ := hf.self_of_nhds
  rw [hs, hs', smul_eq_zero_iff_left hσ, smul_eq_zero_iff_left hσ']

end SameDivisor

section Line

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle 𝕜 F E]

/-- Wherever `τ` does not vanish, a section of a line bundle is a multiple of `τ`. -/
private theorem exists_forall_eq_smul (hF : Module.finrank 𝕜 F = 1) (σ τ : ∀ b, E b) :
    ∃ c : B → 𝕜, ∀ b, τ b ≠ 0 → σ b = c b • τ b := by
  choose! c hc using fun b (hb : τ b ≠ 0) ↦
    (⟨lineCoord hF hb (σ b), (lineCoord_smul_self hF hb _).symm⟩ : ∃ c : 𝕜, σ b = c • τ b)
  exact ⟨c, hc⟩

/-- **The transition between two local frames of a line bundle.** If `τ` is a local frame near
`b₀`, continuous and vanishing nowhere, then near `b₀` every section `σ` is `c • τ` for a scalar
function `c` that is continuous wherever `σ` is continuous and nonzero wherever `σ` is nonzero. -/
private theorem exists_eventually_eq_smul_and_continuousAt (hF : Module.finrank 𝕜 F = 1)
    {σ τ : ∀ b, E b} {b₀ : B}
    (hτ : ∀ᶠ b in 𝓝 b₀, ContinuousAt (fun b ↦ TotalSpace.mk' F b (τ b)) b ∧ τ b ≠ 0) :
    ∃ c : B → 𝕜, ∀ᶠ b in 𝓝 b₀, σ b = c b • τ b ∧
      (ContinuousAt (fun b ↦ TotalSpace.mk' F b (σ b)) b → ContinuousAt c b) ∧
      (σ b ≠ 0 → c b ≠ 0) := by
  obtain ⟨c, hc₁⟩ := exists_forall_eq_smul hF σ τ
  have hc : ∀ᶠ b in 𝓝 b₀, σ b = c b • τ b := hτ.mono fun b hb ↦ hc₁ b hb.2
  refine ⟨c, ?_⟩
  filter_upwards [hτ, hc.eventually_nhds] with b ⟨hτc, hτ₀⟩ hcb
  refine ⟨hcb.self_of_nhds, fun hσc ↦ continuousAt_of_eventually_eq_smul
    (φ := fun b ↦ TotalSpace.mk' F b (τ b)) hτc hσc (hcb.mono fun b hb ↦ by simp [← hb]) hτ₀,
    fun hσ₀ hc₀ ↦ hσ₀ (by rw [hcb.self_of_nhds, hc₀, zero_smul])⟩

/-- A continuous isomorphism from a line bundle carries a section to one with the same divisor. -/
theorem sameDivisor_apply (hF : Module.finrank 𝕜 F = 1) {Φ : ∀ b, E b ≃ₗ[𝕜] E' b}
    (hΦ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (Φ v.proj v.snd))
    (s : ∀ b, E b) : SameDivisor 𝕜 F F' s fun b ↦ Φ b (s b) := fun b₀ ↦ by
  have := Module.nontrivial_of_finrank_pos (R := 𝕜) (hF ▸ one_pos)
  obtain ⟨σ, hσ⟩ := VectorBundle.exists_eventually_continuousAt_and_ne_zero 𝕜 F (V := E) b₀
  obtain ⟨f, hf⟩ := exists_forall_eq_smul hF s σ
  exact ⟨σ, fun b ↦ Φ b (σ b), f, hσ.mono fun b ⟨hc, hb⟩ ↦ ⟨⟨hc, hb, hf b hb⟩,
    ContinuousAt.comp (f := fun b ↦ TotalSpace.mk' F b (σ b)) hΦ.continuousAt hc,
    (Φ b).map_eq_zero_iff.not.2 hb, (congrArg (Φ b) (hf b hb)).trans (map_smul _ _ _)⟩⟩

namespace SameDivisor

/-- Every section of a line bundle has the same divisor as itself. -/
theorem refl (hF : Module.finrank 𝕜 F = 1) (s : ∀ b, E b) : SameDivisor 𝕜 F F s s :=
  sameDivisor_apply hF (Φ := fun b ↦ .refl 𝕜 (E b)) continuous_id s

end SameDivisor

/-- **A linear map out of a line bundle is determined by the image of one section.** Two families of
linear maps `Φ b, Ψ b : E b → E' b` out of a line bundle, continuous on total spaces, are equal if
they agree on a section `s` of `E` whose nonvanishing points are dense. -/
theorem eq_of_apply_eq_of_dense [TopologicalSpace F'] [T2Space F']
    [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] (hF : Module.finrank 𝕜 F = 1)
    (hs : Dense {b | s b ≠ 0}) {Φ Ψ : ∀ b, E b →ₗ[𝕜] E' b}
    (hΦ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (Φ v.proj v.snd))
    (hΨ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (Ψ v.proj v.snd))
    (h : ∀ b, Φ b (s b) = Ψ b (s b)) : Φ = Ψ := by
  have := Module.nontrivial_of_finrank_pos (R := 𝕜) (hF ▸ one_pos)
  funext b₀
  obtain ⟨σ, hσ⟩ := VectorBundle.exists_eventually_continuousAt_and_ne_zero 𝕜 F (V := E) b₀
  obtain ⟨hσc, hσ₀⟩ := hσ.self_of_nhds
  -- `Φ` and `Ψ` agree on a frame `σ` where `s ≠ 0`, hence at the limit point `b₀`.
  have key : Φ b₀ (σ b₀) = Ψ b₀ (σ b₀) :=
    ContinuousAt.section_eq_of_frequently_eq (F := F') (s := fun b ↦ Φ b (σ b))
      (t := fun b ↦ Ψ b (σ b))
      (ContinuousAt.comp (f := fun b ↦ TotalSpace.mk' F b (σ b)) hΦ.continuousAt hσc)
      (ContinuousAt.comp (f := fun b ↦ TotalSpace.mk' F b (σ b)) hΨ.continuousAt hσc)
      ((mem_closure_iff_frequently.1 (hs b₀)).mono fun b hb ↦ by
        rw [← lineCoord_smul_self hF hb (σ b), map_smul, map_smul, h])
  ext v
  rw [← lineCoord_smul_self hF hσ₀ v, map_smul, map_smul, key]

end Line

namespace SameDivisor

/-- Having the same divisor is transitive, the middle bundle being a line bundle. -/
theorem trans [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [∀ b, TopologicalSpace (E' b)]
    [FiberBundle F' E'] [VectorBundle 𝕜 F' E'] [NormedAddCommGroup F''] [NormedSpace 𝕜 F'']
    [∀ b, TopologicalSpace (E'' b)] [FiberBundle F'' E''] [VectorBundle 𝕜 F'' E'']
    (hF' : Module.finrank 𝕜 F' = 1) (h : SameDivisor 𝕜 F F' s s')
    (h' : SameDivisor 𝕜 F' F'' s' s'') :
    SameDivisor 𝕜 F F'' s s'' := fun b₀ ↦ by
  obtain ⟨σ, σ', f, hf⟩ := h b₀
  obtain ⟨τ', τ'', g, hg⟩ := h' b₀
  -- The two frames of the middle bundle differ by a continuous factor `c` vanishing nowhere.
  obtain ⟨c, hc⟩ := exists_eventually_eq_smul_and_continuousAt hF' (σ := σ')
    (hg.mono fun _ hb ↦ ⟨hb.1.1, hb.1.2.1⟩)
  refine ⟨σ, fun b ↦ c b • τ'' b, f, ?_⟩
  filter_upwards [hf, hg, hc] with b ⟨h₁, h₂, h₂₀, hs'⟩
    ⟨⟨h₃, h₃₀, hs'₂⟩, h₄, h₄₀, hs''⟩ ⟨hcσ, hcc, hc₀⟩
  refine ⟨h₁, (hcc h₂).smul_section h₄, smul_ne_zero (hc₀ h₂₀) h₄₀, ?_⟩
  rw [hs'₂, hcσ, smul_smul] at hs'
  rw [hs'', smul_left_injective 𝕜 h₃₀ hs', smul_smul]

end SameDivisor

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [∀ b, TopologicalSpace (E' b)]
  [FiberBundle F' E'] [VectorBundle 𝕜 F' E']

namespace SameDivisor

/-- The transition between two pairs of frames in which `s` and `s'` have the same local equations
is the same for `E` and for `E'`, at every point that is a limit of points where `s` does not
vanish. -/
private theorem exists_smul_eq (hF : Module.finrank 𝕜 F = 1) {b₀ : B}
    (hs : ∃ᶠ b in 𝓝 b₀, s b ≠ 0) {σ τ : ∀ b, E b} {σ' τ' : ∀ b, E' b} {f g : B → 𝕜}
    (hf : ∀ᶠ b in 𝓝 b₀,
      (ContinuousAt (fun b ↦ TotalSpace.mk' F b (σ b)) b ∧ σ b ≠ 0 ∧ s b = f b • σ b) ∧
      (ContinuousAt (fun b ↦ TotalSpace.mk' F' b (σ' b)) b ∧ σ' b ≠ 0 ∧ s' b = f b • σ' b))
    (hg : ∀ᶠ b in 𝓝 b₀,
      (ContinuousAt (fun b ↦ TotalSpace.mk' F b (τ b)) b ∧ τ b ≠ 0 ∧ s b = g b • τ b) ∧
      (ContinuousAt (fun b ↦ TotalSpace.mk' F' b (τ' b)) b ∧ τ' b ≠ 0 ∧ s' b = g b • τ' b)) :
    ∃ c : 𝕜, σ b₀ = c • τ b₀ ∧ σ' b₀ = c • τ' b₀ := by
  obtain ⟨c, hc⟩ := exists_eventually_eq_smul_and_continuousAt hF (σ := σ)
    (hg.mono fun _ hb ↦ ⟨hb.1.1, hb.1.2.1⟩)
  have hcc : ContinuousAt c b₀ := hc.self_of_nhds.2.1 hf.self_of_nhds.1.1
  refine ⟨c b₀, hc.self_of_nhds.1, hf.self_of_nhds.2.1.section_eq_of_frequently_eq
    (hcc.smul_section hg.self_of_nhds.2.1) ?_⟩
  -- Where `s ≠ 0` the common factor `c` is the quotient of the two local equations.
  refine (hs.and_eventually (hf.and (hg.and hc))).mono fun b ⟨hsb, hfb, hgb, hcb⟩ ↦ ?_
  have hfb₀ : f b ≠ 0 := fun h ↦ hsb (by rw [hfb.1.2.2, h, zero_smul])
  have hgc : g b = f b * c b := smul_left_injective 𝕜 hgb.1.2.1 <| by
    simp only [← hgb.1.2.2, mul_smul, ← hcb.1, ← hfb.1.2.2]
  have h := hfb.2.2.2.symm.trans hgb.2.2.2
  rw [hgc, mul_smul] at h
  exact smul_right_injective _ hfb₀ h

/-- **Line bundles with sections having the same divisor are isomorphic.** Let `s` and `s'` be
sections of line bundles `E` and `E'` over an arbitrary space, with the same divisor, and suppose
that the points where `s` does not vanish are dense. Then there are linear isomorphisms
`Φ b : E b ≃ E' b`, continuous on total spaces in both directions, with `Φ b (s b) = s' b` at every
point. They are unique (`TauCeti.VectorBundle.eq_of_apply_eq_of_dense`). -/
theorem exists_continuousLinearEquiv [CompleteSpace 𝕜] (h : SameDivisor 𝕜 F F' s s')
    (hF : Module.finrank 𝕜 F = 1) (hF' : Module.finrank 𝕜 F' = 1) (hs : Dense {b | s b ≠ 0}) :
    ∃ Φ : ∀ b, E b ≃L[𝕜] E' b,
      (Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (Φ v.proj v.snd)) ∧
      (Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj ((Φ v.proj).symm v.snd)) ∧
      ∀ b, Φ b (s b) = s' b := by
  choose σ σ' f hf using h
  have hσ (b : B) : σ b b ≠ 0 := (hf b).self_of_nhds.1.2.1
  have hσ' (b : B) : σ' b b ≠ 0 := (hf b).self_of_nhds.2.2.1
  -- At `b`, the isomorphism carries the frame `σ b` chosen at `b` to the frame `σ' b`.
  let Φ (b : B) : E b ≃L[𝕜] E' b := (lineCoord hF (hσ b)).trans (lineCoord hF' (hσ' b)).symm
  have hΦσ (b : B) (c : 𝕜) : Φ b (c • σ b b) = c • σ' b b := by simp [Φ]
  have hΦ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (Φ v.proj v.snd) := by
    refine continuous_totalSpaceMk_of_eventually_apply_eq hF
      (fun b ↦ ((Φ b : E b ≃ₗ[𝕜] E' b) : E b →ₗ[𝕜] E' b)) fun b₀ ↦
      ⟨σ b₀, σ' b₀, (hf b₀).self_of_nhds.1.1, (hf b₀).self_of_nhds.2.1, hσ b₀,
        (hf b₀).eventually_nhds.mono fun b hb ↦ ?_⟩
    obtain ⟨c, hc, hc'⟩ := exists_smul_eq hF
      (mem_closure_iff_frequently.1 (hs b)) hb (hf b)
    exact (congrArg (Φ b) hc).trans ((hΦσ b c).trans hc'.symm)
  have : FiniteDimensional 𝕜 F := Module.finite_of_finrank_eq_succ hF
  refine ⟨Φ, hΦ, continuous_bundle_symm Φ hΦ, fun b ↦ ?_⟩
  rw [(hf b).self_of_nhds.1.2.2, hΦσ, (hf b).self_of_nhds.2.2.2]

end SameDivisor

/-- **Line bundles with a section are classified by divisors.** For sections `s` and `s'` of line
bundles `E` and `E'`, with `s` nonzero on a dense set, `s` and `s'` have the same divisor exactly
when an isomorphism `E ≃ E'`, continuous on total spaces, carries `s` to `s'`. -/
theorem sameDivisor_iff_exists_continuousLinearEquiv [CompleteSpace 𝕜]
    (hF : Module.finrank 𝕜 F = 1) (hF' : Module.finrank 𝕜 F' = 1) (hs : Dense {b | s b ≠ 0}) :
    SameDivisor 𝕜 F F' s s' ↔ ∃ Φ : ∀ b, E b ≃L[𝕜] E' b,
      (Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (Φ v.proj v.snd)) ∧
      ∀ b, Φ b (s b) = s' b := by
  refine ⟨fun h ↦ ?_, fun ⟨Φ, hΦ, hs'⟩ ↦ funext hs' ▸
    sameDivisor_apply hF (Φ := fun b ↦ (Φ b).toLinearEquiv) hΦ s⟩
  obtain ⟨Φ, hΦ, -, hs'⟩ := h.exists_continuousLinearEquiv hF hF' hs
  exact ⟨Φ, hΦ, hs'⟩

end TauCeti.VectorBundle
