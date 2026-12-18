/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
public import TauCeti.RingTheory.Perfectoid.Tilt
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Integer

/-!
# Mathlib's tilt of a field as compatible sequences

Let `K` be a complete nontrivially normed field with an ultrametric norm in which the prime `p`
is topologically nilpotent, so that its valuation ring `O_K = 𝒪[K]` is `p`-adically complete.
Mathlib defines the tilt of `K` as the fraction field
`Tilt K v O_K hv p = Frac(PreTilt O_K p)` of the perfection of `O_K ⧸ p`, for the valuation
`v = NormedField.valuation` of the norm. Tau Ceti's `tiltField p K` is the tilt as the field of
compatible sequences `(xₙ)ₙ` in `K`, `xₙ₊₁ ^ p = xₙ`, with termwise multiplication, the addition
`(x + y)ₙ = lim_m (xₙ₊ₘ + yₙ₊ₘ) ^ p ^ m` (`uniformTilt.coeff_add`) and the norm `‖x‖ = ‖x₀‖`.

The valuation ring of `tiltField p K` is `PreTilt O_K p` (`tiltField.integerEquivPreTilt`), so the
two fraction fields are isomorphic (`tiltField.equivMathlibTilt`). Under this isomorphism the
`n`-th term of the sequence attached to `x ∈ Tilt K v O_K hv p` is `(x ^ (1 / p ^ n))♯`, where
`♯ : Frac(PreTilt O_K p) → K`, `a / b ↦ a♯ / b♯`, is the extension `PreTilt.untiltFraction` of
Mathlib's untilt `PreTilt.untilt`. So `x ↦ ((x ^ (1 / p ^ n))♯)ₙ` is a bijection from Mathlib's
tilt onto the compatible sequences in `K`, carrying multiplication to the termwise product and
addition to the limit sum. In particular the sharp map `x ↦ x₀` of `tiltField p K` is
`PreTilt.untiltFraction`, and the norm of the tilt is `‖x♯‖`. No perfectoid hypothesis is needed.

## Main definitions

* `TauCeti.Perfectoid.tiltField.equivMathlibTilt p K`: the ring isomorphism
  `tiltField p K ≃+* Tilt K NormedField.valuation 𝒪[K] _ p`, extending
  `tiltField.integerEquivPreTilt` to fraction fields.

## Main results

* `TauCeti.Perfectoid.tiltField.equivMathlibTilt_coe`,
  `TauCeti.Perfectoid.tiltField.equivMathlibTilt_symm_algebraMap`: on valuation rings, the
  isomorphism is `tiltField.integerEquivPreTilt`.
* `TauCeti.Perfectoid.tiltField.coeff_zero_equivMathlibTilt_symm`: the sharp map of the tilt is
  `PreTilt.untiltFraction`.
* `TauCeti.Perfectoid.tiltField.coeff_equivMathlibTilt_symm`: the `n`-th term of the sequence
  attached to `x` is `(x ^ (1 / p ^ n))♯`; for `x ∈ PreTilt O_K p` it is
  `PreTilt.untilt (x ^ (1 / p ^ n))` (`tiltField.coeff_equivMathlibTilt_symm_algebraMap`).
* `TauCeti.Perfectoid.tiltField.norm_equivMathlibTilt_symm`: the norm of the tilt is `‖x♯‖`.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), Lemma 3.4.
* J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de corps locaux;
  applications*, Ann. Sci. ÉNS (4) 16 (1983), §4.1.
-/

public section

open scoped NormedField Valued

/-- If `p` is topologically nilpotent in the nonarchimedean field `K`, then `‖p‖ < 1`, so `p` does
not have valuation one; this is the hypothesis of Mathlib's `Tilt K NormedField.valuation 𝒪[K] _ p`.
-/
instance NormedField.fact_valuation_natCast_ne_one {p : ℕ} {K : Type*} [NormedField K]
    [IsUltrametricDist K] [Fact (IsTopologicallyNilpotent (p : K))] :
    Fact (NormedField.valuation (p : K) ≠ 1) :=
  ⟨fun h ↦ (Valued.integer.norm_natCast_lt_one (p := p) (K := K)).ne <| by
    simpa using congrArg ((↑) : NNReal → ℝ) h⟩

namespace TauCeti.Perfectoid.tiltField

variable (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [Fact (IsTopologicallyNilpotent (p : K))]

/-- **The tilt of a field is Mathlib's tilt.** The tilt `tiltField p K` of compatible sequences is
isomorphic to Mathlib's tilt `Tilt K v O_K hv p = Frac(PreTilt O_K p)` of `K` for the valuation
`v = NormedField.valuation` of the norm, as the fraction fields of the isomorphic rings
`𝒪[tiltField p K] ≃+* PreTilt O_K p` (`tiltField.integerEquivPreTilt`). -/
noncomputable def equivMathlibTilt : tiltField p K ≃+*
    Tilt K NormedField.valuation 𝒪[K] (Valuation.integer.integers _) p :=
  IsFractionRing.ringEquivOfRingEquiv (integerEquivPreTilt p K)

variable {p K}

/-- On the valuation ring of `tiltField p K`, the isomorphism with Mathlib's tilt is
`tiltField.integerEquivPreTilt`. -/
@[simp]
theorem equivMathlibTilt_coe (y : 𝒪[tiltField p K]) :
    equivMathlibTilt p K y = algebraMap _ _ (integerEquivPreTilt p K y) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ y

/-- The inverse of the isomorphism with Mathlib's tilt maps `PreTilt O_K p` onto the valuation
ring of `tiltField p K` by the inverse of `tiltField.integerEquivPreTilt`. -/
@[simp]
theorem equivMathlibTilt_symm_algebraMap (x : PreTilt 𝒪[K] p) :
    (equivMathlibTilt p K).symm (algebraMap _ _ x) = (integerEquivPreTilt p K).symm x := by
  rw [RingEquiv.symm_apply_eq, equivMathlibTilt_coe, RingEquiv.apply_symm_apply]

/-- **The sharp map is the untilt.** The zeroth term `x♯` of the sequence attached to an element
`x` of Mathlib's tilt is `PreTilt.untiltFraction x`, the value `a♯ / b♯` at `x = a / b` with
`a, b ∈ PreTilt O_K p`. -/
@[simp]
theorem coeff_zero_equivMathlibTilt_symm
    (x : Tilt K NormedField.valuation 𝒪[K] (Valuation.integer.integers _) p) :
    uniformTilt.coeff p K 0 (WithAbs.ofAbs ((equivMathlibTilt p K).symm x)) =
      PreTilt.untiltFraction 𝒪[K] p _ K x := by
  -- both sides are multiplicative, preserve zero and agree on `PreTilt O_K p`
  let sharp : uniformTilt p K →*₀ K :=
    { uniformTilt.coeff p K 0 with map_zero' := uniformTilt.coeff_zero 0 }
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := PreTilt 𝒪[K] p) x
  have hsharp (z : PreTilt 𝒪[K] p) :
      sharp (WithAbs.ofAbs ((equivMathlibTilt p K).symm (algebraMap _ _ z))) = z.untilt := by
    simp [sharp]
  -- the goal is `sharp` applied to `x`, by definition of `sharp`
  change sharp _ = _
  rw [map_div₀, WithAbs.ofAbs_div, map_div₀, hsharp, hsharp, map_div₀,
    PreTilt.untiltFraction_algebraMap, PreTilt.untiltFraction_algebraMap,
    Algebra.algebraMap_ofSubsemiring_apply, Algebra.algebraMap_ofSubsemiring_apply]

/-- **Mathlib's tilt as compatible sequences.** The `n`-th term of the sequence attached to an
element `x` of Mathlib's tilt is `(x ^ (1 / p ^ n))♯`. -/
theorem coeff_equivMathlibTilt_symm
    (x : Tilt K NormedField.valuation 𝒪[K] (Valuation.integer.integers _) p) (n : ℕ) :
    uniformTilt.coeff p K n (WithAbs.ofAbs ((equivMathlibTilt p K).symm x)) =
      PreTilt.untiltFraction 𝒪[K] p _ K ((frobeniusEquiv _ p).symm^[n] x) := by
  -- `x` is the `p ^ n`-th power of its `p ^ n`-th root `y`, and `(y ^ p ^ n)ₙ = y₀ = y♯`
  set y := (frobeniusEquiv _ p).symm^[n] x
  have hx : x = y ^ p ^ n := (iterate_frobeniusEquiv_symm_pow_p_pow _ _ x n).symm
  have h := uniformTilt.coeff_pow_p_pow (WithAbs.ofAbs ((equivMathlibTilt p K).symm y)) 0 n
  rw [zero_add] at h
  rw [hx, map_pow, WithAbs.ofAbs_pow, map_pow, h, coeff_zero_equivMathlibTilt_symm]

/-- The `n`-th term of the sequence attached to an element `x` of `PreTilt O_K p` is the untilt
`(x ^ (1 / p ^ n))♯` of its `p ^ n`-th root. -/
theorem coeff_equivMathlibTilt_symm_algebraMap (x : PreTilt 𝒪[K] p) (n : ℕ) :
    uniformTilt.coeff p K n (WithAbs.ofAbs ((equivMathlibTilt p K).symm (algebraMap _ _ x))) =
      (((frobeniusEquiv (PreTilt 𝒪[K] p) p).symm^[n] x).untilt : K) := by
  rw [coeff_equivMathlibTilt_symm, ← RingHom.map_iterate_frobeniusEquiv_symm,
    PreTilt.untiltFraction_algebraMap, Algebra.algebraMap_ofSubsemiring_apply]

/-- The norm of the tilt, transported to Mathlib's tilt, is `‖x♯‖`. -/
theorem norm_equivMathlibTilt_symm
    (x : Tilt K NormedField.valuation 𝒪[K] (Valuation.integer.integers _) p) :
    ‖(equivMathlibTilt p K).symm x‖ = ‖PreTilt.untiltFraction 𝒪[K] p _ K x‖ := by
  rw [norm_def, WithAbs.equiv_apply, coeff_zero_equivMathlibTilt_symm]

end TauCeti.Perfectoid.tiltField
