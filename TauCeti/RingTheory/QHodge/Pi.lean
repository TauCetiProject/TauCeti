/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.RingTheory.QHodge.NaiveFiltration
import TauCeti.RingTheory.FilteredAlgebra.Localization
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Products of comparison data and of naive `q`-Hodge filtrations

Let `Q i → D i`, `c i : Q i → (K i)⟦X⟧` be a family of comparison data as in
`TauCeti.QHodge.IsRationalComparison`, for an arbitrary index set. Let `K'` be a `∏ D i`-algebra
which embeds into `∏ K i` compatibly with `∏ D i`, for example `(∏ ℤ_p) ⊗ ℚ` in `∏ ℚ_p`. In general
it is smaller than `∏ K i`, so the product of the `c i` need not take values in `K'⟦X⟧`. It does if
the `c i` have coefficientwise uniform denominators
(`TauCeti.HasCoeffwiseUniformDenominators.existsUnique_map_comp_eq`).

This file shows that `∏ Q i` is then a comparison datum for `∏ D i`. For saturated filtrations `F i`
of the `D i` and a localization `K'` of `∏ D i`, its naive filtration is the product of the naive
filtrations of the `Q i`. This is used to glue `q`-Hodge filtrations over all primes in
`TauCeti.RingTheory.QHodge.Arithmetic`.

## Main results

* `TauCeti.QHodge.isRationalComparison_pi`: products of comparison data.
* `TauCeti.QHodge.naiveFiltration_pi`: the naive filtration of a product.
* `TauCeti.QHodge.map_naiveFiltration_pi`: the naive filtration of a product maps onto the product
  of the `F i` if the factors have this property.
-/

public section

open PowerSeries

namespace TauCeti.QHodge

variable {ι : Type*} {Q D K : ι → Type*} [∀ i, CommRing (Q i)] [∀ i, CommRing (D i)]
  [∀ i, CommRing (K i)] [∀ i, Algebra (D i) (K i)] {K' : Type*} [CommRing K']
  [Algebra (∀ i, D i) K'] {h : ∀ i, Q i} {π : ∀ i, Q i →+* D i} {c : ∀ i, Q i →+* (K i)⟦X⟧}
  {F : ∀ i, AlgFiltration (D i)} {φ : ∀ i, K' →+* K i}
  {c' : (∀ i, Q i) →+* K'⟦X⟧}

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
saturated, `K'` is a localization of `∏ D i` with maps `K' → K i` compatible with `∏ D i → D i`, and
`c'` induces the `c i`. -/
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

/-- In the situation of `naiveFiltration_pi`, suppose that the maps `π i : Q i → D i` are surjective
and that the naive filtration of each `Q i` maps onto `F i`. Then the naive filtration of `∏ Q i`
maps onto the product of the `F i`. -/
theorem map_naiveFiltration_pi (M : Submonoid (∀ i, D i)) [IsLocalization M K']
    (hsurj : ∀ i, Function.Surjective (π i))
    (hF : ∀ i, ((F i).map (algebraMap (D i) (K i))).comap (algebraMap (D i) (K i)) = F i)
    (hφD : ∀ i d, φ i (algebraMap (∀ i, D i) K' d) = algebraMap (D i) (K i) (d i))
    (hc' : ∀ i, (PowerSeries.map (φ i)).comp c' = (c i).comp (Pi.evalRingHom Q i))
    (hπ : ∀ i, (naiveFiltration (F i) (c i)).map (π i) = F i) :
    (naiveFiltration (.pi F) c').map (RingHom.pi fun i ↦ (π i).comp (Pi.evalRingHom Q i)) =
      .pi F := by
  ext n d
  have hpi : Function.Surjective (RingHom.pi fun i ↦ (π i).comp (Pi.evalRingHom Q i)) :=
    .piMap hsurj
  rw [naiveFiltration_pi M hF hφD hc', AlgFiltration.map_ideal,
    Ideal.mem_map_iff_of_surjective _ hpi]
  have key (i : ι) (y : D i) : y ∈ (F i).ideal n ↔
      ∃ x ∈ (naiveFiltration (F i) (c i)).ideal n, π i x = y := by
    rw [← Ideal.mem_map_iff_of_surjective _ (hsurj i), ← AlgFiltration.map_ideal, hπ]
  simp only [AlgFiltration.pi_ideal, Ideal.mem_pi, key, Classical.skolem, funext_iff,
    RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply]
  exact exists_congr fun x ↦ forall_and.symm

end TauCeti.QHodge
