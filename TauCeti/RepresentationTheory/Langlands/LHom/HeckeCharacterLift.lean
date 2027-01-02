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
# Weak lifts to normalized inductions of Hecke characters on `GL₂`

Let `χ` be a Hecke character of a number field `K`. Along the L-homomorphism `(z, w) ↦ (diag(z, z),
w)` from the L-group of `GL₁` to that of `GL₂`, the character `χ` has a weak lift: the
representation of `GL₂` that is induced from the character `χ ⊗ χ` of the Borel subgroup, with
normalized induction. At almost all finite places `v` its Satake parameter is
`diag(χ_v(ϖ_v), χ_v(ϖ_v))`. More generally, for integers `k₀` and `k₁` the normalized induction of
`χ ^ k₀ ⊗ χ ^ k₁` is a weak lift along `z ↦ diag(z ^ k₀, z ^ k₁)`.

We also determine when the normalized induction of two Hecke characters `χ₀ ⊗ χ₁` is a weak lift
along the L-homomorphism of a continuous homomorphism `r : W → GL₂(ℂ)`: at almost all `v` the values
of `r` at the Frobenius elements must be conjugate to `diag(χ₀(ϖ_v), χ₁(ϖ_v))`.

The set of Frobenius elements at each place is arbitrary. In the results on a single Hecke character
it plays no role, since the L-homomorphism is trivial on the Weil or Galois group there. The results
concern the finite part of the representation. Its irreducibility, its archimedean component and its
automorphy are not treated here.

## Main results

* `TauCeti.Langlands.LHom.isWeakLift_diagonalZPow_normalizedBorelInduction`: the lift along
  `z ↦ diag(z ^ k₀, z ^ k₁)`.
* `TauCeti.Langlands.LHom.isWeakLift_diagonalZPow_one_normalizedBorelInduction`: the lift along the
  scalar matrices.
* `TauCeti.Langlands.LHom.isWeakLift_ofContinuousMonoidHom_normalizedBorelInduction_iff`: when the
  normalized induction of two Hecke characters is a weak lift along `r : W → GL₂(ℂ)`.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
* R. P. Langlands, *On the notion of an automorphic representation*, Proc. Sympos. Pure Math. **33**
  (1979), Part 1.
-/

public section

open Filter IsDedekindDomain Matrix NumberField TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields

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

/-- **The normalized induction of two Hecke characters as a weak lift along `r : W → GL₂(ℂ)`**: the
normalized induction of `χ₀ ⊗ χ₁` is a weak lift of `π` along a continuous homomorphism `r` exactly
if `π` has Satake parameters at almost all places and, at almost all places `v`, the values of `r`
at the Frobenius elements at `v` are conjugate to `diag(χ₀(c), χ₁(c))`, for the prime idele class
`c` at `v`. -/
theorem isWeakLift_ofContinuousMonoidHom_normalizedBorelInduction_iff {K : Type} [Field K]
    [NumberField K] {Φ : HeightOneSpectrum (𝓞 K) → Set W} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 K) K)) V}
    {r : W →ₜ* GL (Fin 2) ℂ} {χ : Fin 2 → HeckeCharacter K} :
    (ofContinuousMonoidHom n r).IsWeakLift Φ π (V' := normalizedBorelInductionSpace χ)
        (normalizedBorelInduction χ) ↔
      (∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t) ∧
        ∀ᶠ v in cofinite, ∀ w ∈ Φ v,
          IsConj (GeneralLinearGroup.diagonal fun i ↦ χ i (primeIdeleClass K v)) (r w) := by
  rw [isWeakLift_ofContinuousMonoidHom_iff]
  refine and_congr_right fun _ ↦ eventually_congr ?_
  filter_upwards [eventually_all.2 fun i ↦ (χ i).eventually_conductorExponent_eq_zero] with v hv
  have h := hasSatakeParameterAt_normalizedBorelInduction_primeIdeleClass hv
  exact forall₂_congr fun _ _ ↦ ⟨h.isConj, h.congr_isConj⟩

end TauCeti.Langlands.LHom
