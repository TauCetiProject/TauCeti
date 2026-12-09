/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.CongruenceModule.Basic
public import TauCeti.RingTheory.FittingIdeal.Cotangent
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.Length

/-!
# Cotangent spaces and congruence ideals

Let `O` be a commutative ring, `T` a commutative `O`-algebra and `δ : T →ₐ[O] O` an augmentation
with finitely generated kernel `I`. The zeroth Fitting ideal over `O` of the cotangent space
`I ⧸ I²` lies in the congruence ideal `η_δ = δ (Ann_T I)`
(`AlgHom.fittingIdeal_cotangent_ker_zero_le_congruenceIdeal`). Indeed the Fitting ideals of
`I ⧸ I²` are the images under `δ` of those of `I` (`AlgHom.fittingIdeal_cotangent_ker_eq_map`),
and the zeroth Fitting ideal of `I` annihilates `I`.

Over a discrete valuation ring `O` this gives **Wiles' inequality**
`length_O (O ⧸ η_δ) ≤ length_O (I ⧸ I²)`
(`AlgHom.length_quotient_congruenceIdeal_le_length_cotangent_ker`), with lengths in `ℕ∞`. If
`R →ₐ[O] T` is surjective and `ε = δ ∘ r`, then `ker ε ⧸ (ker ε)²` maps onto `I ⧸ I²`, so its
length bounds `length_O (O ⧸ η_δ)` as well
(`AlgHom.length_quotient_congruenceIdeal_le_length_cotangent_ker_of_surjective`). This is the
inequality of the numerical criterion of Wiles, Lenstra, and de Smit, Rubin and Schoof. In that
criterion `R` and `T` are complete Noetherian local `O`-algebras, `T` is finite and flat over `O`
and `η_δ ≠ 0`, and the equality case characterizes isomorphisms `R ≅ T` of complete intersections;
that equality case is not proved here. The inequality itself needs no hypothesis on `R` and none
on `T` beyond the finite generation of `ker δ`. When `η_δ = 0` it says that the cotangent spaces
have infinite length.

Finite generation of `ker δ` cannot be dropped. For the monoid algebra `T = O[x^q : q ∈ ℚ, q ≥ 0]`
and the augmentation `δ` sending each `x^q` with `q > 0` to `0`, the kernel `I` satisfies `I = I²`,
so `I ⧸ I² = 0`, while `Ann_T I = 0` because `T` is a domain, so `O ⧸ η_δ = O` has infinite
length.

## Main results

* `AlgHom.fittingIdeal_cotangent_ker_zero_le_congruenceIdeal`: `Fitt₀(I ⧸ I²) ≤ η_δ`.
* `AlgHom.length_quotient_congruenceIdeal_le_length_cotangent_ker`: Wiles' inequality
  `length (O ⧸ η_δ) ≤ length (I ⧸ I²)` over a discrete valuation ring.
* `AlgHom.length_quotient_congruenceIdeal_le_length_cotangent_ker_of_surjective`: the same bound
  for the cotangent space of `R` at `ε = δ ∘ r`, for any surjection `r : R →ₐ[O] T`.

## References

* B. de Smit, K. Rubin and R. Schoof, *Criteria for complete intersections*, in *Modular forms and
  Fermat's Last Theorem*, Springer (1997), Criterion I and §3.
* H. Lenstra, *Complete intersections and Gorenstein rings*, in *Elliptic curves, modular forms
  and Fermat's Last Theorem*, International Press (1995).
* A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. 141 (1995),
  Appendix.
-/

public section

open Module TauCeti

namespace AlgHom

variable {O T : Type*} [CommRing O] [CommRing T] [Algebra O T] (δ : T →ₐ[O] O)

/-- **The zeroth Fitting ideal of the cotangent space lies in the congruence ideal.** For an
augmentation `δ : T →ₐ[O] O` with finitely generated kernel `I`, `Fitt₀(I ⧸ I²) ≤ δ (Ann_T I)`. -/
theorem fittingIdeal_cotangent_ker_zero_le_congruenceIdeal [Module.Finite T (RingHom.ker δ)] :
    fittingIdeal O (RingHom.ker δ).Cotangent 0 ≤ δ.congruenceIdeal := by
  rw [δ.fittingIdeal_cotangent_ker_eq_map, congruenceIdeal_def]
  exact Ideal.map_mono fittingIdeal_zero_le_annihilator

variable [IsDomain O] [IsDiscreteValuationRing O]

/-- **Wiles' inequality.** For an augmentation `δ : T →ₐ[O] O` over a discrete valuation ring,
with finitely generated kernel `I`, the congruence module `O ⧸ η_δ` has length at most that of the
cotangent space `I ⧸ I²`. Both lengths are in `ℕ∞`. -/
theorem length_quotient_congruenceIdeal_le_length_cotangent_ker [Module.Finite T (RingHom.ker δ)] :
    length O (O ⧸ δ.congruenceIdeal) ≤ length O (RingHom.ker δ).Cotangent := by
  cases h : length O (RingHom.ker δ).Cotangent with
  | top => exact le_top
  | coe n =>
    -- A module of finite length is finitely generated.
    have : Module.Finite O (RingHom.ker δ).Cotangent :=
      have := isFiniteLength_iff_isNoetherian_isArtinian.1
        (length_ne_top_iff.1 (h ▸ ENat.natCast_ne_top n))
      inferInstance
    exact h ▸ length_quotient_le_length_of_fittingIdeal_zero_le
      δ.fittingIdeal_cotangent_ker_zero_le_congruenceIdeal

/-- **The inequality of the numerical criterion.** Let `r : R →ₐ[O] T` be a surjection of
`O`-algebras over a discrete valuation ring, with augmentations `ε : R →ₐ[O] O` and
`δ : T →ₐ[O] O` such that `δ ∘ r = ε`, and suppose that `ker δ` is finitely generated. Then the
congruence module `O ⧸ η_δ` of `T` has length at most that of the cotangent space
`ker ε ⧸ (ker ε)²` of `R`. -/
theorem length_quotient_congruenceIdeal_le_length_cotangent_ker_of_surjective
    [Module.Finite T (RingHom.ker δ)] {R : Type*} [CommRing R] [Algebra O R] {ε : R →ₐ[O] O}
    (r : R →ₐ[O] T) (hr : Function.Surjective r) (hε : δ.comp r = ε) :
    length O (O ⧸ δ.congruenceIdeal) ≤ length O (RingHom.ker ε).Cotangent := by
  subst hε
  refine δ.length_quotient_congruenceIdeal_le_length_cotangent_ker.trans
    (length_le_of_surjective
      (g := Ideal.mapCotangent _ _ r fun _ hx ↦ by simpa [RingHom.mem_ker] using hx) ?_)
  intro y
  obtain ⟨⟨t, ht⟩, rfl⟩ := (RingHom.ker δ).toCotangent_surjective y
  obtain ⟨x, rfl⟩ := hr t
  exact ⟨(RingHom.ker (δ.comp r)).toCotangent ⟨x, ht⟩, Ideal.mapCotangent_toCotangent ..⟩

end AlgHom
