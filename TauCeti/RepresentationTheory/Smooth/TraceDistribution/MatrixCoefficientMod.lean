/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.TestFunction
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CentralCharacter
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CharacterValue
import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CompactMatrixCoefficients

/-!
# Traces and orbital integrals of matrix coefficients

Let `G` be a topological group with centre `Z`, and let `ρ` be a smooth representation of `G` with
central character `ω` whose matrix coefficients have compact support modulo `Z`. Let `μ` be a Haar
measure on `G ⧸ Z`. The function `f(g) = l(ρ(g⁻¹) v)`, for a smooth linear form `l` and a vector
`v`, is a test function with central character `ω⁻¹` (`Representation.matrixCoefficientMod`). This
file computes its traces and its orbital integrals at the elements `g` whose conjugates `x⁻¹ g x`
tend to infinity modulo `Z` as `x` does.

Let `σ` be another smooth representation with central character `ω`. If every intertwining map from
`ρ` to `σ` is zero, then `tr σ(f) = 0`. To compute `tr ρ(f)`, suppose that the endomorphisms of `ρ`
are scalars, and let `l` and `v` satisfy the normalised orthogonality relation
`∑_x l(ρ(x⁻¹) w) ρ(x) v = w`, where `x` runs over `G ⧸ H`. Here `H` is an open subgroup that
contains `Z`, is compact modulo `Z`, and acts on `l` and on `v` by the same scalars. Then

`tr ρ(f) = μ(H ⧸ Z)` and `∫_{G ⧸ Z} f(x⁻¹ g x) dμ = μ(H ⧸ Z) Θ_ρ(g⁻¹)`,

where `Θ_ρ` is the character of `ρ`. So `μ(H ⧸ Z)⁻¹ f` is a pseudo-coefficient of `ρ`: its traces
are those of a projection onto `ρ`, and its orbital integrals are the values of the character.

If `G ⧸ Z` is compact and `ρ` is finite-dimensional, then `g ↦ tr ρ(g⁻¹)` is a sum of matrix
coefficients. If `ρ` is not zero, then the same formulas hold for this function, with the total
volume of `G ⧸ Z` in place of `μ(H ⧸ Z)`.

## Main definitions

* `Representation.characterMod ρ hρ`: the test function `g ↦ tr ρ(g⁻¹)`, if `G ⧸ Z` is compact.

## Main results

* `Representation.traceDistributionMod_matrixCoefficientMod_eq_zero`,
  `Representation.traceDistributionMod_matrixCoefficientMod_self`: the traces of `f`.
* `Representation.integral_orbitalIntegrand_matrixCoefficientMod`: the orbital integrals of `f`.
* `Representation.traceDistributionMod_characterMod_eq_zero`,
  `Representation.traceDistributionMod_characterMod_self`: the traces of `g ↦ tr ρ(g⁻¹)`.
* `Representation.integral_orbitalIntegrand_characterMod`: its orbital integrals.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §7 and §15.
* Harish-Chandra, *Harmonic analysis on reductive p-adic groups*, notes by G. van Dijk, Lecture
  Notes in Mathematics 162, Springer, 1970.
-/

public section

open Filter Function LocallyConstant Module Topology TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

section Ring

variable {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] {ω : Subgroup.center G →* Aˣ}
  {ρ : Representation A G V} [ρ.HasCompactMatrixCoefficientsModCenter]
  (hρ : ∀ (z : Subgroup.center G) v, ρ z v = ω z • v) (hG : HasCofinalUnitProOrder A G)
  (μ : HaarMeasureWithValues A (G ⧸ Subgroup.center G))

/-- **The trace of a matrix coefficient on another representation vanishes.** If every intertwining
map from `ρ` to `σ` is zero, for instance if they are irreducible and not equivalent, then the
matrix coefficient `g ↦ l(ρ(g⁻¹) v)` has trace zero on `σ`. -/
theorem traceDistributionMod_matrixCoefficientMod_eq_zero [T2Space (G ⧸ Subgroup.center G)]
    {σ : Representation A G W} [σ.IsSmooth]
    [σ.HasFiniteProjectiveInvariants] (hσ : ∀ (z : Subgroup.center G) w, σ z w = ω z • w)
    [Subsingleton (ρ.IntertwiningMap σ)] (l : ρ.dual.smoothVectors.toSubmodule) (v : V) :
    σ.traceDistributionMod hσ hG (ρ.matrixCoefficientMod hρ l v) μ = 0 := by
  rw [traceDistributionMod_apply, ← (σ.smoothTrace hG).map_zero]
  congr 1
  exact Subtype.ext (integratedActionMod_matrixCoefficientMod_eq_zero ρ hρ μ hσ l v)

variable [ρ.HasFiniteProjectiveInvariants]

/-- **Orbital integrals of a normalised matrix coefficient are character values.** Let `H` be an
open subgroup that contains the centre `Z` and is compact modulo `Z`, and suppose that every `h ∈ H`
multiplies the smooth linear form `l` and the vector `v` by the same scalar. Suppose that
`∑_x l(ρ(x⁻¹) w) ρ(x) v = w` for all `w`, where `x` runs over `G ⧸ H`. If `x⁻¹ h x` tends to
infinity modulo `Z` as `h` tends to `g` and `x` to infinity modulo `Z`, then the orbital integral at
`g` of the matrix coefficient `g ↦ l(ρ(g⁻¹) v)` is `μ(H ⧸ Z)` times the value of the character of
`ρ` at `g⁻¹`. -/
theorem integral_orbitalIntegrand_matrixCoefficientMod [T2Space G] (H : OpenSubgroup G)
    (hZ : Subgroup.center G ≤ H)
    (hH : IsCompact
      (Subgroup.quotientOpenSubgroup (Subgroup.center G) H : Set (G ⧸ Subgroup.center G)))
    (l : ρ.dual.smoothVectors.toSubmodule) {v : V}
    (hlv : ∀ h ∈ H, ∃ a : A, (∀ w, (l : Dual A V) (ρ h w) = a * (l : Dual A V) w) ∧ ρ h v = a • v)
    (hv : ∀ w, ∑ᶠ x : G ⧸ (H : Subgroup G), (l : Dual A V) (ρ x.out⁻¹ w) • ρ x.out v = w)
    {g : G} (hg : Tendsto (fun p : G × G ↦ ((p.2⁻¹ * p.1 * p.2 : G) : G ⧸ Subgroup.center G))
      (𝓝 g ×ˢ Filter.comap ((↑) : G → G ⧸ Subgroup.center G) (cocompact (G ⧸ Subgroup.center G)))
      (cocompact (G ⧸ Subgroup.center G)))
    {c : A} (hc : ρ.HasCharacterValueAt hG g⁻¹ c) :
    μ.integral (compactlySupportedMod.orbitalIntegrand g
        (QuotientGroup.tendsto_mk_conj_of_tendsto_prod hg) (ρ.matrixCoefficientMod hρ l v)) =
      μ ((Subgroup.quotientOpenSubgroup (Subgroup.center G) H).toCompactOpens hH) * c := by
  have hF (x : G) : (compactlySupportedMod.orbitalIntegrand g
      (QuotientGroup.tendsto_mk_conj_of_tendsto_prod hg) (ρ.matrixCoefficientMod hρ l v) :
        LocallyConstant (G ⧸ Subgroup.center G) A) x =
        ρ.matrixCoefficient (l : Dual A V) v (x⁻¹ * g⁻¹ * x) := by
    rw [compactlySupportedMod.orbitalIntegrand_apply_mk, matrixCoefficientMod_apply,
      matrixCoefficient_apply]
    congr 3
    group
  rw [μ.integral_quotient_eq_smul_finsum H hZ hH _ fun h hh x ↦ ?_, smul_eq_mul, hc.unique
    (HasCompactMatrixCoefficientsModCenter.hasCharacterValueAt_finsum_matrixCoefficient hG H hZ
      l.property hv (QuotientGroup.tendsto_mk_conj_inv hg))]
  · simp only [hF]
  · obtain ⟨a, hla, hva⟩ := hlv h⁻¹ (inv_mem hh)
    rw [hF, hF, ← ρ.matrixCoefficient_conj_of_eq_smul (k := h⁻¹) (LinearMap.ext hla) hva
      (x⁻¹ * g⁻¹ * x)]
    congr 1
    group

end Ring

section Field

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] {ω : Subgroup.center G →* kˣ} {ρ : Representation k G V}
  [ρ.HasCompactMatrixCoefficientsModCenter] [ρ.HasFiniteProjectiveInvariants]
  [T2Space (G ⧸ Subgroup.center G)]
  (hρ : ∀ (z : Subgroup.center G) v, ρ z v = ω z • v) (hG : HasCofinalUnitProOrder k G)
  (μ : HaarMeasureWithValues k (G ⧸ Subgroup.center G))

/-- **The trace of a normalised matrix coefficient on its own representation.** Let the scalars be a
field and suppose that the endomorphisms of `ρ` are scalars. Let `H` be an open subgroup that
contains the centre `Z` and is compact modulo `Z`, and suppose that every `h ∈ H` multiplies the
smooth linear form `l` and the vector `v ≠ 0` by the same scalar. If `∑_x l(ρ(x⁻¹) v) ρ(x) v = v`,
where `x` runs over `G ⧸ H`, then the trace of `g ↦ l(ρ(g⁻¹) v)` on `ρ` is `μ(H ⧸ Z)`. -/
theorem traceDistributionMod_matrixCoefficientMod_self
    (hEnd : Surjective (algebraMap k (ρ.IntertwiningMap ρ))) (H : OpenSubgroup G)
    (hZ : Subgroup.center G ≤ H)
    (hH : IsCompact
      (Subgroup.quotientOpenSubgroup (Subgroup.center G) H : Set (G ⧸ Subgroup.center G)))
    (l : ρ.dual.smoothVectors.toSubmodule) {v : V} (hv0 : v ≠ 0)
    (hlv : ∀ h ∈ H, ∃ a : k, (∀ w, (l : Dual k V) (ρ h w) = a * (l : Dual k V) w) ∧ ρ h v = a • v)
    (hv : ∑ᶠ x : G ⧸ (H : Subgroup G), (l : Dual k V) (ρ x.out⁻¹ v) • ρ x.out v = v) :
    ρ.traceDistributionMod hρ hG (ρ.matrixCoefficientMod hρ l v) μ =
      μ ((Subgroup.quotientOpenSubgroup (Subgroup.center G) H).toCompactOpens hH) := by
  obtain ⟨c, hc⟩ := exists_integratedActionMod_matrixCoefficientMod_eq_smulRight hρ μ hEnd l
  rw [traceDistributionMod_apply, ρ.smoothTrace_eq_of_coe_eq_smulRight hG _ (hc v)]
  refine smul_left_injective k hv0 ?_
  simpa [hc] using integratedActionMod_matrixCoefficientMod_apply_eq_smul ρ hρ μ H hZ hH l hlv hv

end Field

section CompactQuotient

variable {k G V W : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace (G ⧸ Subgroup.center G)]
  [AddCommGroup V] [Module k V] {ω : Subgroup.center G →* kˣ} (ρ : Representation k G V)
  [ρ.IsSmooth] [FiniteDimensional k V]
  (hρ : ∀ (z : Subgroup.center G) v, ρ z v = ω z • v) (hG : HasCofinalUnitProOrder k G)
  (μ : HaarMeasureWithValues k (G ⧸ Subgroup.center G))

/-- The function `g ↦ tr ρ(g⁻¹)` for a smooth finite-dimensional representation `ρ` with central
character `ω` of a group that is compact modulo its centre, as a test function with central
character `ω⁻¹`. -/
noncomputable def characterMod : compactlySupportedMod ω⁻¹ :=
  ∑ i, ρ.matrixCoefficientMod hρ
    ⟨(finBasis k V).coord i, by rw [ρ.smoothVectors_dual_eq_top]; trivial⟩
    (finBasis k V i)

/-- The value of the test function at `g` is `tr ρ(g⁻¹)`. -/
@[simp]
theorem characterMod_apply (g : G) :
    (ρ.characterMod hρ : LocallyConstant G k) g = LinearMap.trace k V (ρ g⁻¹) := by
  rw [LinearMap.trace_eq_matrix_trace k (finBasis k V)]
  simp [characterMod, Matrix.trace, LinearMap.toMatrix_apply]

variable [T2Space (G ⧸ Subgroup.center G)]

/-- If every intertwining map from `ρ` to `σ` is zero, for instance if they are irreducible and not
equivalent, then the test function `g ↦ tr ρ(g⁻¹)` has trace zero on `σ`. -/
theorem traceDistributionMod_characterMod_eq_zero [AddCommGroup W] [Module k W]
    {σ : Representation k G W} [σ.IsSmooth]
    [σ.HasFiniteProjectiveInvariants] (hσ : ∀ (z : Subgroup.center G) w, σ z w = ω z • w)
    [Subsingleton (ρ.IntertwiningMap σ)] :
    σ.traceDistributionMod hσ hG (ρ.characterMod hρ) μ = 0 := by
  simp [characterMod, traceDistributionMod_matrixCoefficientMod_eq_zero hρ hG μ hσ]

omit [T2Space (G ⧸ Subgroup.center G)] in
/-- The orbital integral of `x ↦ tr ρ(x⁻¹)` at `g` is the total volume of `G ⧸ Z` times
`tr ρ(g⁻¹)`. -/
theorem integral_orbitalIntegrand_characterMod (g : G)
    (hg : Tendsto (fun x : G ↦ ((x⁻¹ * g * x : G) : G ⧸ Subgroup.center G))
      (Filter.comap ((↑) : G → G ⧸ Subgroup.center G) (cocompact (G ⧸ Subgroup.center G)))
      (cocompact (G ⧸ Subgroup.center G))) :
    μ.integral (compactlySupportedMod.orbitalIntegrand g hg (ρ.characterMod hρ)) =
      μ ⊤ * LinearMap.trace k V (ρ g⁻¹) := by
  rw [μ.integral_eq_apply_top_smul (m := LinearMap.trace k V (ρ g⁻¹)) fun q ↦ ?_, smul_eq_mul]
  induction q using QuotientGroup.induction_on with | H x
  rw [compactlySupportedMod.orbitalIntegrand_apply_mk, characterMod_apply,
    show (x⁻¹ * g * x)⁻¹ = x⁻¹ * (g⁻¹ * x) by group, map_mul, LinearMap.trace_mul_comm, ← map_mul]
  simp

/-- **The trace of the character on its own representation.** If `ρ` is not zero and its
endomorphisms are scalars, then the trace of the test function `g ↦ tr ρ(g⁻¹)` on `ρ` is the total
volume of `G ⧸ Z`. -/
theorem traceDistributionMod_characterMod_self [Nontrivial V]
    (hEnd : Surjective (algebraMap k (ρ.IntertwiningMap ρ))) :
    ρ.traceDistributionMod hρ hG (ρ.characterMod hρ) μ = μ ⊤ := by
  let b := finBasis k V
  choose c hc using fun l : ρ.dual.smoothVectors.toSubmodule ↦
    exists_integratedActionMod_matrixCoefficientMod_eq_smulRight hρ μ hEnd l
  have htr (l : ρ.dual.smoothVectors.toSubmodule) (v : V) :
      ρ.traceDistributionMod hρ hG (ρ.matrixCoefficientMod hρ l v) μ = c l v := by
    rw [traceDistributionMod_apply]
    exact ρ.smoothTrace_eq_of_coe_eq_smulRight hG _ (hc l v)
  let l (i) : ρ.dual.smoothVectors.toSubmodule :=
    ⟨b.coord i, by rw [ρ.smoothVectors_dual_eq_top]; trivial⟩
  -- The trace is `∑ i, c (l i) (b i)`. For `m v = 1` the summand is `m (ρ(f) (b i))`, where
  -- `f` is the coefficient of `l i` and `v`. The sum of the integrands is the constant `m v`.
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨m, hm⟩ := Projective.exists_dual_eq_one k hv
  calc ρ.traceDistributionMod hρ hG (ρ.characterMod hρ) μ
      = ∑ i, m (μ.integratedActionMod ρ hρ (ρ.matrixCoefficientMod hρ (l i) v) (b i)) := by
        rw [characterMod, map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [htr, hc, hm, l, b]
    _ = μ ⊤ := by
        simp only [integratedActionMod_apply, ← CompactOpensAddContent.integral_comp_comm]
        rw [← map_sum, μ.integral_eq_apply_top_smul (m := (1 : k)) fun q ↦ ?_, smul_eq_mul, mul_one]
        induction q using QuotientGroup.induction_on with | H x
        have h : ∑ i, b.repr (ρ x⁻¹ v) i • ρ x (b i) = v := by
          simp_rw [← map_smul, ← map_sum, b.sum_repr, self_inv_apply]
        conv_rhs => rw [← hm, ← h]
        simp [orbitIntegrandMod_apply_mk, l]

end CompactQuotient

end Representation
