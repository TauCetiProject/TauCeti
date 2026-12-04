/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant
public import TauCeti.RepresentationTheory.Smooth.Exponent.UOperator
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

import TauCeti.RepresentationTheory.Smooth.Exponent.Eigenvector
import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori

/-!
# Joint `U`-operator eigenvectors from pro-`p` Iwahori exponents

Specializes `Representation.IsExponent.exists_uOperator_eigenvector_of_subrepresentation` to
`GL_m(K)` at pro-`p` Iwahori level `I₁` and the dominant diagonal submonoid `T⁺`, where the
`U_t`-operators commute automatically via `Representation.iwahoriUOperatorHom`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean`
  (`New.exists_sorted_isIwahoriEigen_of_diagGL_smul`).
-/

public section

namespace Representation

open Matrix

section Iwahori

variable {R K Γ₀ V W : Type*} [Field R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {m : Type*} [Fintype m] [LinearOrder m] {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R} {ℓ : V →ₗ[R] W}

/-- At pro-`p` Iwahori level `I₁` on `GL_m(K)`, any exponent `ℓ` for `(I₁, T⁺, ξ)` nonvanishing on
a subrepresentation `W₀` with finite-dimensional `I₁`-invariants produces a nonzero `I₁`-invariant
`y ∈ W₀` with `U_t y = ξ t • y` for all dominant diagonal `t ∈ T⁺`. -/
theorem IsExponent.exists_uOperator_eigenvector_of_subrepresentation_iwahoriOne
    (hℓ : IsExponent ρ _ hI _ ξ ℓ) (W₀ : Subrepresentation ρ)
    [Module.Finite R (W₀.toSubmodule.submoduleOf (invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)))]
    {x : V} (hxW : x ∈ W₀) (hx_ne : ℓ x ≠ 0) :
    ∃ y ∈ W₀, y ≠ 0 ∧ y ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) ∧
      ∀ t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m,
        ρ.uOperator _ hI t y = ξ t • y := by
  refine hℓ.exists_uOperator_eigenvector_of_subrepresentation W₀ (fun s t v _ hv ↦ ?_) hxW hx_ne
  let vK := (Valued.v (R := K)).valuationSubring.valuation
  obtain ⟨ds, -, hds⟩ := vK.mem_dominantDiagSubmonoid_iff.mp s.property
  obtain ⟨dt, -, hdt⟩ := vK.mem_dominantDiagSubmonoid_iff.mp t.property
  have hst : s * t = t * s := Subtype.ext <| by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← hds, ← hdt, ← map_mul, ← map_mul, mul_comm]
  have h1 := congrArg (fun f ↦ (f ⟨v, hv⟩ : V)) (map_mul (ρ.iwahoriUOperatorHom hI) s t)
  have h2 := congrArg (fun f ↦ (f ⟨v, hv⟩ : V)) (map_mul (ρ.iwahoriUOperatorHom hI) t s)
  simp only [mul_apply_eq_comp, coe_iwahoriUOperatorHom_apply] at h1 h2; rw [← h1, hst, h2]

end Iwahori

end Representation
