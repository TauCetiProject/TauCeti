/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QHodge.Glue
public import TauCeti.RingTheory.Patching.ArithmeticSquare
import TauCeti.Algebra.Algebra.Hom.Pi
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.FilteredAlgebra.Localization
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Gluing naive `q`-Hodge filtrations along the arithmetic square

Let `D` be a ring with a filtration `F`, and for every prime number `p` let `D_p` be a `D`-algebra
with a filtration `F_p`, for example the `p`-completion of `D`. Suppose that each `D_p` has a
comparison datum `Q_p → D_p`, `c_p : Q_p → K_p⟦X⟧` as in `TauCeti.QHodge.IsRationalComparison`. This
file shows that if all the naive filtrations of the `Q_p` are `q`-deformations of the `F_p`, then
the filtration glued from them is a `q`-deformation of `F`. This requires that the filtrations are
saturated and that `(F_p)ⁿ ⊆ Fⁿ + p (F_p)ⁿ`; the full list of hypotheses is given in
`TauCeti.QHodge.map_naiveFiltration_glue_primes`.

By `TauCeti.RingTheory.QHodge.Glue` it is enough to treat the product of the `D_p`. The
rationalization `K' = (∏ D_p) ⊗ ℚ` is smaller than the product of the `K_p = D_p ⊗ ℚ`, so the
product of the maps `c_p` need not take values in `K'⟦X⟧`. It does if for each `k` the coefficients
of `X ^ k` in all the `c_p x` have a common denominator, independent of `p`
(`TauCeti.QHodge.HasCoeffwiseUniformDenominators`). Then `∏ Q_p` is a comparison datum for `∏ D_p`
and, if the `F_p` are saturated, its naive filtration is the product of the naive filtrations of the
`Q_p`. These two statements hold for any index set.

The rational corner cannot be omitted: for `D = ℤ` and `F¹ = 0`, gluing gives `ℤ⟦X⟧` with the
`X`-adic filtration, but the product of the local rings `ℤ_p⟦X⟧` reduces to `∏ ℤ_p`. See
`TauCeti.Examples.RingTheory.QHodge.ArithmeticGlue`.

## Main definitions

* `TauCeti.QHodge.HasCoeffwiseUniformDenominators`: in each degree, one common denominator for
  the coefficients of a family of comparison maps.

## Main results

* `TauCeti.QHodge.existsUnique_map_comp_eq_comp_evalRingHom`: the comparison map of a product.
* `TauCeti.QHodge.isRationalComparison_pi`: products of comparison data.
* `TauCeti.QHodge.naiveFiltration_pi`: the naive filtration of a product.
* `TauCeti.QHodge.map_naiveFiltration_glue_primes`: the glued filtration is a `q`-deformation if
  all the local ones are, for saturated filtrations with `(F_p)ⁿ ⊆ Fⁿ + p (F_p)ⁿ`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Construction 4.28 and
  Theorem 4.29.
-/

public section

open PowerSeries

namespace TauCeti.QHodge

variable {ι : Type*} {Q D K : ι → Type*} [∀ i, CommRing (Q i)] [∀ i, CommRing (D i)]
  [∀ i, CommRing (K i)] [∀ i, Algebra (D i) (K i)] {K' : Type*} [CommRing K']
  [Algebra (∀ i, D i) K'] {h : ∀ i, Q i} {π : ∀ i, Q i →+* D i} {c : ∀ i, Q i →+* (K i)⟦X⟧}
  {F : ∀ i, AlgFiltration (D i)} {φ : ∀ i, K' →+* K i}

/-- A family of comparison maps `c i : Q i → (K i)⟦X⟧` has *coefficientwise uniform denominators* in
a `∏ D i`-algebra `K'` if for every `k` there is an `s ∈ ∏ D i` which is invertible in `K'`, such
that the products of `s i` with the coefficients of `X ^ k` in all series `c i x` come from `D i`.
The denominator `s` is uniform in `i` and `x` but may depend on `k`. For one map and for powers of
one element this is `TauCeti.HasCoeffwiseBoundedDenominators`. -/
def HasCoeffwiseUniformDenominators (D : ι → Type*) [∀ i, CommRing (D i)]
    [∀ i, Algebra (D i) (K i)] (K' : Type*) [CommRing K'] [Algebra (∀ i, D i) K']
    (c : ∀ i, Q i →+* (K i)⟦X⟧) : Prop :=
  ∀ k, ∃ s : ∀ i, D i, IsUnit (algebraMap (∀ i, D i) K' s) ∧
    ∀ i x, algebraMap (D i) (K i) (s i) * coeff k (c i x) ∈ (algebraMap (D i) (K i)).range

theorem hasCoeffwiseUniformDenominators_iff : HasCoeffwiseUniformDenominators D K' c ↔
    ∀ k, ∃ s : ∀ i, D i, IsUnit (algebraMap (∀ i, D i) K' s) ∧
      ∀ i x, algebraMap (D i) (K i) (s i) * coeff k (c i x) ∈ (algebraMap (D i) (K i)).range :=
  (Iff.rfl)

/-- **The comparison map of a product.** Suppose that `K'` embeds into `∏ K i`, compatibly with
`∏ D i`. If the `c i` have coefficientwise uniform denominators in `K'`, then there is a unique
homomorphism `∏ Q i → K'⟦X⟧` which induces all of them. -/
theorem existsUnique_map_comp_eq_comp_evalRingHom (hφ : Function.Injective (RingHom.pi φ))
    (hφD : ∀ i d, φ i (algebraMap (∀ i, D i) K' d) = algebraMap (D i) (K i) (d i))
    (hc : HasCoeffwiseUniformDenominators D K' c) :
    ∃! c' : (∀ i, Q i) →+* K'⟦X⟧,
      ∀ i, (PowerSeries.map (φ i)).comp c' = (c i).comp (Pi.evalRingHom Q i) := by
  have hlift (x : ∀ i, Q i) : ∃ f, ∀ i, PowerSeries.map (φ i) f = c i (x i) := by
    choose s hs hsc using hc
    choose d hd using fun k i ↦ hsc k i (x i)
    refine ⟨.mk fun k ↦ ↑(hs k).unit⁻¹ * algebraMap _ K' (d k), fun i ↦ ?_⟩
    ext k
    refine (((hs k).map (φ i)).mul_right_inj).1 ?_
    have := congr(φ i $((hs k).mul_val_inv))
    simp only [map_mul, map_one] at this
    simp only [coeff_map, coeff_mk, map_mul, ← mul_assoc, this]
    simp [hφD, hd]
  -- as functions, `f i` is `PowerSeries.map (φ i)` and `g i x` is `c i (x i)`
  let f (i : ι) : K'⟦X⟧ →ₐ[ℤ] (K i)⟦X⟧ := PowerSeries.mapAlgHom (φ i).toIntAlgHom
  let g (i : ι) : (∀ i, Q i) →ₐ[ℤ] (K i)⟦X⟧ :=
    { (c i).comp (Pi.evalRingHom Q i) with commutes' := by simp }
  obtain ⟨e, he⟩ := AlgHom.exists_forall_comp_eq_of_injective_pi (π := f) (φ := g)
    (injective_pi_map hφ) hlift
  refine ⟨e, fun i ↦ RingHom.ext fun x ↦ congr($(he i) x), fun e' he' ↦ RingHom.ext fun x ↦ ?_⟩
  exact injective_pi_map hφ (funext fun i ↦ congr($(he' i) x).trans congr($(he i) x).symm)

variable {c' : (∀ i, Q i) →+* K'⟦X⟧}

/-- **Products of comparison data.** If each `Q i → D i`, `c i : Q i → (K i)⟦X⟧` is a comparison
datum and `c' : ∏ Q i → K'⟦X⟧` induces the `c i`, where `K'` embeds into `∏ K i` compatibly with
`∏ D i`, then `∏ Q i → ∏ D i` and `c'` form a comparison datum. -/
theorem isRationalComparison_pi (H : ∀ i, IsRationalComparison (h i) (π i) (c i))
    (hφ : Function.Injective (RingHom.pi φ))
    (hφD : ∀ i d, φ i (algebraMap (∀ i, D i) K' d) = algebraMap (D i) (K i) (d i))
    (hc' : ∀ i, (PowerSeries.map (φ i)).comp c' = (c i).comp (Pi.evalRingHom Q i)) :
    IsRationalComparison h (RingHom.pi fun i ↦ (π i).comp (Pi.evalRingHom Q i)) c' where
  surjective := .piMap fun i ↦ (H i).surjective
  ker_eq := by
    ext x
    rw [← Ideal.pi_span, Ideal.mem_pi]
    simp [RingHom.mem_ker, funext_iff, ← (H _).ker_eq]
  map_self := injective_pi_map hφ <| funext fun i ↦ by
    simpa [(H i).map_self] using congr($(hc' i) h)
  constantCoeff_apply x := hφ <| funext fun i ↦ by
    have := congr(constantCoeff ($(hc' i) x))
    simpa [hφD, (H i).constantCoeff_apply, constantCoeff_map] using this

/-- **The naive filtration of a product is the product of the naive filtrations**, if the `F i` are
saturated, `K'` is a localization of `∏ D i` and `c'` induces the `c i`. -/
theorem naiveFiltration_pi (M : Submonoid (∀ i, D i)) [IsLocalization M K']
    (hF : ∀ i, ((F i).map (algebraMap (D i) (K i))).comap (algebraMap (D i) (K i)) = F i)
    (hφD : ∀ i d, φ i (algebraMap (∀ i, D i) K' d) = algebraMap (D i) (K i) (d i))
    (hc' : ∀ i, (PowerSeries.map (φ i)).comp c' = (c i).comp (Pi.evalRingHom Q i)) :
    naiveFiltration (.pi F) c' = .pi fun i ↦ naiveFiltration (F i) (c i) := by
  ext n x
  rw [AlgFiltration.pi_ideal, Ideal.mem_pi]
  refine ⟨fun hx i ↦ naiveFiltration_ideal_le_comap (fQ := Pi.evalRingHom Q i)
    (fD := Pi.evalRingHom D i) (RingHom.ext (hφD i)) (hc' i) (fun n d hd ↦ ?_) n hx, fun hx ↦ ?_⟩
  · rw [AlgFiltration.pi_ideal, Ideal.mem_pi] at hd
    exact hd i
  · rw [mem_naiveFiltration_ideal]
    intro k
    rw [AlgFiltration.pi_ideal, IsLocalization.mem_map_algebraMap_iff M]
    obtain ⟨⟨d, s⟩, hds⟩ := IsLocalization.surj M (coeff k (c' x))
    refine ⟨⟨⟨d, (Ideal.mem_pi _ _).2 fun i ↦ ?_⟩, s⟩, hds⟩
    have hdi := congr(φ i $hds)
    have hci := congr(coeff k ($(hc' i) x))
    simp only [RingHom.comp_apply, coeff_map, Pi.evalRingHom_apply] at hci
    rw [map_mul, hφD, hφD, hci] at hdi
    rw [← AlgFiltration.algebraMap_mem_map_ideal_iff (hF i), ← hdi]
    exact Ideal.mul_mem_right _ _ (mem_naiveFiltration_ideal.1 (hx i) k)

/-- If the naive filtration of each `Q i` maps onto `F i`, then, in the situation of
`naiveFiltration_pi`, the naive filtration of `∏ Q i` maps onto the product of the `F i`. -/
theorem map_naiveFiltration_pi (M : Submonoid (∀ i, D i)) [IsLocalization M K']
    (H : ∀ i, IsRationalComparison (h i) (π i) (c i))
    (hF : ∀ i, ((F i).map (algebraMap (D i) (K i))).comap (algebraMap (D i) (K i)) = F i)
    (hφD : ∀ i d, φ i (algebraMap (∀ i, D i) K' d) = algebraMap (D i) (K i) (d i))
    (hc' : ∀ i, (PowerSeries.map (φ i)).comp c' = (c i).comp (Pi.evalRingHom Q i))
    (hπ : ∀ i, (naiveFiltration (F i) (c i)).map (π i) = F i) :
    (naiveFiltration (.pi F) c').map (RingHom.pi fun i ↦ (π i).comp (Pi.evalRingHom Q i)) =
      .pi F := by
  ext n d
  have hsurj : Function.Surjective (RingHom.pi fun i ↦ (π i).comp (Pi.evalRingHom Q i)) :=
    .piMap fun i ↦ (H i).surjective
  rw [naiveFiltration_pi M hF hφD hc', AlgFiltration.map_ideal,
    Ideal.mem_map_iff_of_surjective _ hsurj]
  have key (i : ι) (y : D i) : y ∈ (F i).ideal n ↔
      ∃ x ∈ (naiveFiltration (F i) (c i)).ideal n, π i x = y := by
    rw [← Ideal.mem_map_iff_of_surjective _ (H i).surjective, ← AlgFiltration.map_ideal, hπ]
  simp only [AlgFiltration.pi_ideal, Ideal.mem_pi, key, Classical.skolem, funext_iff]
  exact exists_congr fun x ↦ forall_and.symm

section Primes

variable {D K K' : Type*} {Q E Kₚ : Nat.Primes → Type*} [CommRing D] [CommRing K] [CommRing K']
  [∀ p, CommRing (Q p)] [∀ p, CommRing (E p)] [∀ p, CommRing (Kₚ p)] [Algebra D K]
  [∀ p, Algebra D (E p)] [∀ p, Algebra (E p) (Kₚ p)] [Algebra (∀ p, E p) K'] [Algebra K K']
  [Algebra D K'] [IsScalarTower D K K'] [IsScalarTower D (∀ p, E p) K']
  [IsLocalization (Algebra.algebraMapSubmonoid D (nonZeroDivisors ℤ)) K]
  [IsLocalization (Algebra.algebraMapSubmonoid (∀ p, E p) (nonZeroDivisors ℤ)) K']
  {h : ∀ p, Q p} {π : ∀ p, Q p →+* E p} {c : ∀ p, Q p →+* (Kₚ p)⟦X⟧} {φ : ∀ p, K' →+* Kₚ p}
  {c' : (∀ p, Q p) →+* K'⟦X⟧} {F : AlgFiltration D} {F' : ∀ p, AlgFiltration (E p)}

/-- **The global filtration is a `q`-deformation if all the local ones are.** Let `D`, `∏ E p`, `K`
and `K'` form the arithmetic square of `D`, let `F` and `F' p` be saturated filtrations of `D` and
`E p` such that `F` maps into `F' p` and `(F' p)ⁿ ⊆ Fⁿ + p (F' p)ⁿ`, and let `Q p → E p` be
comparison data inducing a comparison map `c'` of `∏ Q p`, as they do if they have coefficientwise
uniform denominators (`existsUnique_map_comp_eq_comp_evalRingHom`). Let `K'` embed into `∏ Kₚ p`,
compatibly with `∏ E p`, let all primes `ℓ ≠ p` be invertible in `E p`, and let `Q p` be
`h p`-adically precomplete. If the naive filtration of each `Q p` maps onto `F' p`, then the naive
filtration of the ring glued from `∏ Q p` and `K⟦X⟧` maps onto `F`. -/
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
    (map_naiveFiltration_pi (Algebra.algebraMapSubmonoid _ (nonZeroDivisors ℤ)) H hF' hφE hc' hπ)
  · simpa [Ideal.mem_pi] using fun p ↦ hFF' p n hd
  · rw [AlgFiltration.pi_ideal] at hz ⊢
    exact exists_algebraMap_add_algebraMap_eq_of_primes hu (hFF' · n) (hsum · n) hz

end Primes

end TauCeti.QHodge
