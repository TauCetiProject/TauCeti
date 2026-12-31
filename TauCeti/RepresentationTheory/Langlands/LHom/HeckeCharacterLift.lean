/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.DeterminantSatake
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Basic
public import TauCeti.RepresentationTheory.Langlands.NormalizedBorelInduction
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# The lift of a Hecke character from `GL₁` to `GL₂`

Let `χ` be a Hecke character of a number field `K`. Along the L-homomorphism `(z, w) ↦ (diag(z, z),
w)` from the L-group of `GL₁` to that of `GL₂`, the character `χ` has a weak lift: the
representation of `GL₂` that is induced from the character `χ ⊗ χ` of the Borel subgroup, with
normalized induction. At almost all finite places `v` its Satake parameter is
`diag(χ_v(ϖ_v), χ_v(ϖ_v))`. More generally, for integers `k₀` and `k₁` the normalized induction of
`χ ^ k₀ ⊗ χ ^ k₁` is a weak lift along `z ↦ diag(z ^ k₀, z ^ k₁)`.

The set of Frobenius elements at each place is arbitrary, since the L-homomorphism is trivial on the
Weil or Galois group. The results concern the finite part of the representation. Its irreducibility,
its archimedean component and its automorphy are not treated here.

## Main results

* `TauCeti.Langlands.LHom.isWeakLift_diagonalZPow_normalizedBorelInduction`: the lift along
  `z ↦ diag(z ^ k₀, z ^ k₁)`.
* `TauCeti.Langlands.LHom.isWeakLift_diagonalZPow_one_normalizedBorelInduction`: the lift along the
  scalar matrices.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
* R. P. Langlands, *On the notion of an automorphic representation*, Proc. Sympos. Pure Math. **33**
  (1979), Part 1.
-/

public section

open Filter IsDedekindDomain Matrix NumberField TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

namespace TauCeti.Langlands.LHom

open HeckeCharacter

variable {W : Type*} [Group W] [TopologicalSpace W] {Φ : HeightOneSpectrum (𝓞 K) → Set W}

/-- **The normalized induction of `χ ^ k₀ ⊗ χ ^ k₁` is a weak lift of the Hecke character `χ`**
along the L-homomorphism `z ↦ diag(z ^ k₀, z ^ k₁)` from the L-group of `GL₁` to that of `GL₂`. -/
theorem isWeakLift_diagonalZPow_normalizedBorelInduction (χ : HeckeCharacter K) (k : Fin 2 → ℤ) :
    (diagonalZPow ℂ W k).IsWeakLift Φ (χ.detRepresentation (Fin 1))
      (V' := normalizedBorelInductionSpace fun i ↦ χ ^ k i)
      (normalizedBorelInduction fun i ↦ χ ^ k i) := by
  rw [isWeakLift_iff]
  filter_upwards [χ.eventually_conductorExponent_eq_zero] with v hv
  obtain ⟨ϖ, π, hϖ, hπ⟩ :=
    IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit (v.adicCompletionIntegers K)
      (v.adicCompletion K)
  refine ⟨GeneralLinearGroup.scalar (Fin 1) (χ.finiteComponent v π),
    (HeckeCharacter.hasSatakeParameterAt_detRepresentation_fin_one_iff hϖ hπ).2 ⟨hv, by simp⟩,
    fun w _ ↦ ?_⟩
  convert hasSatakeParameterAt_normalizedBorelInduction
    (fun i ↦ χ.conductorExponent_zpow_eq_zero (k i) v hv) hϖ hπ using 1
  rw [generalLinearHom_diagonalZPow_apply]
  simp

/-- **The weak lift of a Hecke character along the scalar matrices.** The normalized induction of
`χ ⊗ χ` is a weak lift of `χ` along the L-homomorphism `(z, w) ↦ (diag(z, z), w)` from the L-group
of `GL₁` to that of `GL₂`. -/
theorem isWeakLift_diagonalZPow_one_normalizedBorelInduction (χ : HeckeCharacter K) :
    (diagonalZPow ℂ W (1 : Fin 2 → ℤ)).IsWeakLift Φ (χ.detRepresentation (Fin 1))
      (V' := normalizedBorelInductionSpace fun _ ↦ χ) (normalizedBorelInduction fun _ ↦ χ) := by
  have h : (fun i ↦ χ ^ (1 : Fin 2 → ℤ) i) = fun _ ↦ χ := funext fun _ ↦ zpow_one χ
  exact h ▸ isWeakLift_diagonalZPow_normalizedBorelInduction χ 1

end TauCeti.Langlands.LHom
