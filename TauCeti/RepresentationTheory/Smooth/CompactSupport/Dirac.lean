/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.LocallyConstant.CompactSupport.Dirac

/-!
# The Dirac distribution at a fixed point

Let a group `G` act on a topological space `X` by homeomorphisms, and let `x₀ ∈ X` be fixed by
every element of `G`. Translating a test function does not change its value at `x₀`, so the Dirac
distribution `δ_{x₀}` on `C_c^∞(X, k)` (`LocallyConstant.compactlySupported.evalₗ`) is invariant
under the contragredient of the translation representation `TauCeti.compactlySupportedRep`.
Consequently, over a field, a multiple of `δ_{x₀}` is an eigenvector of the contragredient for a
linear character `χ` only if it vanishes or `χ = 1`.

Combined with the classification of distributions supported at a point of a Hausdorff space
(`LocallyConstant.compactlySupported.dualAnnihilator_range_extendByZero_compl_singleton`), this
describes the `χ`-eigendistributions supported at a fixed point: they are the multiples of
`δ_{x₀}` for `χ = 1`, and `0` otherwise. For the scalar action of the multiplicative group of a
nonarchimedean local field on its Schwartz–Bruhat space, with fixed point `0`, these are Tate's
eigendistributions supported at `0`.

## Main results

* `TauCeti.evalₗ_mem_invariants_dual_compactlySupportedRep`: `δ_{x₀}` is invariant.
* `TauCeti.evalₗ_mem_charEigenspace_dual_compactlySupportedRep_iff`: in an l-space, `δ_{x₀}` is a
  `χ`-eigenvector exactly when `χ = 1`.
* `TauCeti.charEigenspace_dual_compactlySupportedRep_inf_span_evalₗ_eq_bot_of_ne_one`: for `χ ≠ 1`,
  no nonzero multiple of `δ_{x₀}` is a `χ`-eigenvector.

## References

* S. S. Kudla, *Tate's thesis*, in *An introduction to the Langlands program*, Birkhäuser, 2003,
  Chapter 6, §3, pp. 115–116.
-/

public section

open LocallyConstant.compactlySupported

namespace TauCeti

variable {k G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {x : X}

/-- **The Dirac distribution at a fixed point is invariant**: if every `g ∈ G` fixes `x`, then
`δ_x` is invariant under the contragredient of the translation representation. -/
theorem evalₗ_mem_invariants_dual_compactlySupportedRep [CommRing k]
    (hx : ∀ g : G, g • x = x) :
    evalₗ k k x ∈ (compactlySupportedRep k G X k).dual.invariants := by
  refine fun g => LinearMap.ext fun f => ?_
  simp [Module.Dual.transpose_apply, hx]

variable [Field k]

/-- **No eigendistribution with nontrivial character at a fixed point.** If every `g ∈ G` fixes
`x` and `χ ≠ 1`, then the only multiple of `δ_x` that is a `χ`-eigenvector of the contragredient
of the translation representation is `0`. -/
theorem charEigenspace_dual_compactlySupportedRep_inf_span_evalₗ_eq_bot_of_ne_one
    (hx : ∀ g : G, g • x = x) {χ : G →* kˣ} (hχ : χ ≠ 1) :
    (compactlySupportedRep k G X k).dual.charEigenspace χ ⊓ (k ∙ evalₗ k k x) = ⊥ := by
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 hχ
  refine (Submodule.eq_bot_iff _).2 fun T hT => ?_
  obtain ⟨hTχ, hTδ⟩ := Submodule.mem_inf.1 hT
  -- `T` is a multiple of `δ_x`, hence invariant, and also a `χ(g)`-eigenvector of `g`.
  have hinv := (Submodule.span_singleton_le_iff_mem _ _).2
    (evalₗ_mem_invariants_dual_compactlySupportedRep hx) hTδ g
  have heig := (Representation.mem_charEigenspace_iff _ χ).1 hTχ g
  have h1 : (χ g : k) • T = (1 : k) • T := by rw [one_smul, ← heig, hinv]
  by_contra hT0
  exact hg (Units.ext (smul_left_injective k hT0 h1))

/-- In an l-space, the Dirac distribution at a point `x` fixed by `G` is a `χ`-eigenvector of the
contragredient of the translation representation exactly when `χ` is trivial. -/
theorem evalₗ_mem_charEigenspace_dual_compactlySupportedRep_iff [T2Space X]
    [WeaklyLocallyCompactSpace X] [TotallyDisconnectedSpace X] (hx : ∀ g : G, g • x = x)
    {χ : G →* kˣ} :
    evalₗ k k x ∈ (compactlySupportedRep k G X k).dual.charEigenspace χ ↔ χ = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hχ
    -- `δ_x ≠ 0`, as `δ_x` is surjective onto `k`.
    obtain ⟨f, hf⟩ := evalₗ_surjective (R := k) (M := k) x 1
    have h0 := (Submodule.eq_bot_iff _).1
      (charEigenspace_dual_compactlySupportedRep_inf_span_evalₗ_eq_bot_of_ne_one hx hχ) _
      (Submodule.mem_inf.2 ⟨h, Submodule.mem_span_singleton_self _⟩)
    simp [h0] at hf
  · rw [h, Representation.charEigenspace_one]
    exact evalₗ_mem_invariants_dual_compactlySupportedRep hx

end TauCeti
