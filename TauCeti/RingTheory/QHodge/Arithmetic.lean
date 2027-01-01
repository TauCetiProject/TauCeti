/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QHodge.Glue
public import TauCeti.RingTheory.QHodge.Pi
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.Patching.ArithmeticSquare

/-!
# Gluing naive `q`-Hodge filtrations along the arithmetic square

Let `D` be a ring with a filtration `F`, and for every prime number `p` let `D_p` be a `D`-algebra
with a filtration `F_p`, for example the `p`-completion of `D`. Suppose that each `D_p` has a
comparison datum `Q_p → D_p`, `c_p : Q_p → K_p⟦X⟧` as in `TauCeti.QHodge.IsRationalComparison`. This
file shows that if all the naive filtrations of the `Q_p` are `q`-deformations of the `F_p`, then
the filtration glued from them is a `q`-deformation of `F`. This requires that the arithmetic square
of `D` is exact (see `TauCeti.exactSquare_pi_primes`), that the filtrations are saturated and that
`(F_p)ⁿ ⊆ Fⁿ + p (F_p)ⁿ`; the full list of hypotheses is given in
`TauCeti.QHodge.map_naiveFiltration_glue_primes`.

By `TauCeti.RingTheory.QHodge.Glue` it is enough to treat the product of the `D_p`. The
rationalization `K' = (∏ D_p) ⊗ ℚ` is smaller than the product of the `K_p = D_p ⊗ ℚ`, so the
product of the maps `c_p` need not take values in `K'⟦X⟧`. It does if for each `k` the coefficients
of `X ^ k` in all the `c_p x` have a common denominator, independent of `p`
(`TauCeti.HasCoeffwiseUniformDenominators`): see
`TauCeti.HasCoeffwiseUniformDenominators.existsUnique_map_comp_eq`. Then `∏ Q_p` is a comparison
datum for `∏ D_p` and, if the `F_p` are saturated, its naive filtration is the product of the naive
filtrations of the `Q_p`. These two statements are proved in `TauCeti.RingTheory.QHodge.Pi`.

The rational corner cannot be omitted: for `D = ℤ` and `F¹ = 0`, gluing gives `ℤ⟦X⟧` with the
`X`-adic filtration, but the product of the local rings `ℤ_p⟦X⟧` reduces to `∏ ℤ_p`. See
`TauCeti.Examples.RingTheory.QHodge.ArithmeticGlue`.

## Main results

* `TauCeti.QHodge.map_naiveFiltration_glue_primes`: the glued filtration is a `q`-deformation if
  all the local ones are, for an exact arithmetic square and saturated filtrations with
  `(F_p)ⁿ ⊆ Fⁿ + p (F_p)ⁿ`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Construction 4.28 and
  Theorem 4.29.
-/

public section

open PowerSeries

namespace TauCeti.QHodge

variable {D K K' : Type*} {Q E Kₚ : Nat.Primes → Type*} [CommRing D] [CommRing K] [CommRing K']
  [∀ p, CommRing (Q p)] [∀ p, CommRing (E p)] [∀ p, CommRing (Kₚ p)] [Algebra D K]
  [∀ p, Algebra D (E p)] [∀ p, Algebra (E p) (Kₚ p)] [Algebra (∀ p, E p) K'] [Algebra K K']
  [Algebra D K'] [IsScalarTower D K K'] [IsScalarTower D (∀ p, E p) K']
  [IsLocalization (Algebra.algebraMapSubmonoid D (nonZeroDivisors ℤ)) K]
  [IsLocalization (Algebra.algebraMapSubmonoid (∀ p, E p) (nonZeroDivisors ℤ)) K']
  {h : ∀ p, Q p} {π : ∀ p, Q p →+* E p} {c : ∀ p, Q p →+* (Kₚ p)⟦X⟧} {φ : ∀ p, K' →+* Kₚ p}
  {c' : (∀ p, Q p) →+* K'⟦X⟧} {F : AlgFiltration D} {F' : ∀ p, AlgFiltration (E p)}

/-- **The global filtration is a `q`-deformation if all the local ones are.** Let the arithmetic
square formed by `D`, `∏ E p`, `K` and `K'` be exact (`exactSquare_pi_primes` is a criterion), let
`F` and `F' p` be saturated filtrations of `D` and `E p` such that `F` maps into `F' p` and
`(F' p)ⁿ ⊆ Fⁿ + p (F' p)ⁿ`, and let `Q p → E p` be comparison data inducing a comparison map `c'` of
`∏ Q p`, as they do if they have coefficientwise uniform denominators
(`HasCoeffwiseUniformDenominators.existsUnique_map_comp_eq`). Let `K'` embed into `∏ Kₚ p`,
compatibly with `∏ E p`, let all primes `ℓ ≠ p` be invertible in `E p`, and let `Q p` be
`h p`-adically precomplete. If the naive filtration of each `Q p` maps onto `F' p`, then the
naive filtration of the ring glued from `∏ Q p` and `K⟦X⟧` maps onto `F`. -/
theorem map_naiveFiltration_glue_primes [∀ p, IsPrecomplete (Ideal.span {h p}) (Q p)]
    (S : ExactSquare D (∀ p, E p) K K')
    (H : ∀ p, IsRationalComparison (h p) (π p) (c p))
    (hφ : Function.Injective (RingHom.pi φ))
    (hφE : ∀ p d, φ p (algebraMap (∀ p, E p) K' d) = algebraMap (E p) (Kₚ p) (d p))
    (hc' : ∀ p, (PowerSeries.map (φ p)).comp c' = (c p).comp (Pi.evalRingHom Q p))
    (hF : (F.map (algebraMap D K)).comap (algebraMap D K) = F)
    (hF' : ∀ p, ((F' p).map (algebraMap (E p) (Kₚ p))).comap (algebraMap (E p) (Kₚ p)) = F' p)
    (hu : ∀ p ℓ : Nat.Primes, ℓ ≠ p → IsUnit ((ℓ : ℕ) : E p))
    (hFF' : ∀ p n, F.ideal n ≤ ((F' p).ideal n).comap (algebraMap D (E p)))
    (hsum : ∀ p n, ∀ y ∈ (F' p).ideal n, ∃ x ∈ F.ideal n, ∃ z ∈ (F' p).ideal n,
      algebraMap D (E p) x + (p : ℕ) * z = y)
    (hπ : ∀ p, (naiveFiltration (F' p) (c p)).map (π p) = F' p) :
    (naiveFiltration F (c'.pullbackSnd (PowerSeries.map (algebraMap K K')))).map
      ((isRationalComparison_pi H hφ hφE hc').glueProj S) = F := by
  have := IsPrecomplete.pi_span_singleton h
  refine (isRationalComparison_pi H hφ hφE hc').map_naiveFiltration_glue S hF
    (F' := .pi F') (fun n d hd ↦ ?_) (fun n z hz ↦ ?_)
    (map_naiveFiltration_pi (Algebra.algebraMapSubmonoid _ (nonZeroDivisors ℤ))
      (fun p ↦ (H p).surjective) hF' hφE hc' hπ)
  · simpa [AlgFiltration.mem_pi_ideal, -AlgFiltration.pi_ideal] using fun p ↦ hFF' p n hd
  · rw [AlgFiltration.pi_ideal] at hz ⊢
    exact exists_algebraMap_add_algebraMap_eq_of_primes hu (hFF' · n) (hsum · n) hz

end TauCeti.QHodge
