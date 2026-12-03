/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Infinitesimal lifting criterion for étale coordinates

For a commutative ring `k`, a `k`-algebra `R`, and `x : ι → R`, we characterize formal étaleness
and étaleness of `MvPolynomial.aeval (R := k) x : k[X_i] →+* R` via unique square-zero lifting with
prescribed lifts of `x i` (`RingHom.existsUnique_algHom_of_formallyEtale_aeval`,
`RingHom.formallyEtale_aeval_iff`, `RingHom.etale_aeval_iff`), together with uniqueness modulo
nilpotent kernels (`RingHom.algHom_ext_of_formallyUnramified_aeval`) and scalar-shift invariance
(`RingHom.formallyEtale_aeval_add_algebraMap`, `RingHom.etale_aeval_add_algebraMap`).

## Attribution

Adapted from `New.Variety.etale_polyEval_iff`, `New.Variety.EtaleChart.lift_unique`, and
`New.Variety.EtaleChart.etale_polyEval_coordinate_add_ite` in
`grh/src/Lib/General/Geometry/EtaleCharts.lean` of grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to arbitrary `ι`, nilpotent kernels, and arbitrary scalar shifts.
-/

public section

universe u v w

namespace RingHom

open MvPolynomial

variable {k : Type u} [CommRing k] {R : Type v} [CommRing R] [Algebra k R]
  {ι : Type w} {x : ι → R}

/-- If `MvPolynomial.aeval x` is formally unramified, two `k`-algebra maps `R →ₐ[k] B` agreeing
modulo a nilpotent kernel and on every `x i` are equal. -/
theorem algHom_ext_of_formallyUnramified_aeval
    (hx : (aeval (R := k) x).toRingHom.FormallyUnramified)
    {A B : Type*} [Ring A] [CommRing B] [Algebra k A] [Algebra k B]
    {π : B →ₐ[k] A} (hπ_nil : IsNilpotent (ker π.toRingHom))
    {s t : R →ₐ[k] B} (h_comp : π.comp s = π.comp t)
    (h_coord : ∀ i : ι, s (x i) = t (x i)) : s = t := by
  let : Algebra (MvPolynomial ι k) R := (aeval (R := k) x).toRingHom.toAlgebra
  have : Algebra.FormallyUnramified (MvPolynomial ι k) R := formallyUnramified_algebraMap.1 hx
  let : Algebra (MvPolynomial ι k) B := (aeval (R := k) fun i ↦ t (x i)).toRingHom.toAlgebra
  have hcomm (u : R →ₐ[k] B) (hu : ∀ i, u (x i) = t (x i)) (p : MvPolynomial ι k) :
      u (algebraMap (MvPolynomial ι k) R p) = algebraMap (MvPolynomial ι k) B p := by
    rw [algebraMap_toAlgebra, algebraMap_toAlgebra]
    exact AlgHom.congr_fun (MvPolynomial.algHom_ext (f := u.comp (aeval (R := k) x))
      (g := aeval (R := k) fun i ↦ t (x i)) fun i ↦ by simp [hu i]) p
  exact AlgHom.ext fun r ↦ AlgHom.congr_fun (Algebra.FormallyUnramified.ext' π.toRingHom hπ_nil
    { s.toRingHom with commutes' := hcomm s h_coord }
    { t.toRingHom with commutes' := hcomm t fun _ ↦ rfl } fun r ↦ AlgHom.congr_fun h_comp r) r

/-- If `MvPolynomial.aeval x` is formally étale, every `k`-algebra map `R →ₐ[k] A` lifts uniquely
along any surjection `B →ₐ[k] A` with nilpotent kernel once lifts of `x i` are prescribed. -/
theorem existsUnique_algHom_of_formallyEtale_aeval
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale)
    {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {π : B →ₐ[k] A} (hπ_surj : Function.Surjective π) (hπ_nil : IsNilpotent (ker π.toRingHom))
    (ζ : R →ₐ[k] A) (b : ι → B) (hb : ∀ i : ι, π (b i) = ζ (x i)) :
    ∃! s : R →ₐ[k] B, π.comp s = ζ ∧ ∀ i : ι, s (x i) = b i := by
  let : Algebra (MvPolynomial ι k) R := (aeval (R := k) x).toRingHom.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial ι k) R := formallyEtale_algebraMap.1 hx
  let : Algebra (MvPolynomial ι k) B := (aeval (R := k) b).toRingHom.toAlgebra
  let : Algebra (MvPolynomial ι k) A := (π.toRingHom.comp (algebraMap _ B)).toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) R := .of_algebraMap_eq fun c ↦ (aeval_C x c).symm
  have : IsScalarTower k (MvPolynomial ι k) B := .of_algebraMap_eq fun c ↦ (aeval_C b c).symm
  let π' : B →ₐ[MvPolynomial ι k] A := { π.toRingHom with commutes' := fun _ ↦ rfl }
  have hζcomm (p : MvPolynomial ι k) :
      ζ (algebraMap (MvPolynomial ι k) R p) = algebraMap (MvPolynomial ι k) A p := by
    rw [algebraMap_toAlgebra, algebraMap_toAlgebra, comp_apply, algebraMap_toAlgebra]
    exact AlgHom.congr_fun (MvPolynomial.algHom_ext (f := ζ.comp (aeval (R := k) x))
      (g := π.comp (aeval (R := k) b)) fun i ↦ by simp [hb i]) p
  let ζ' : R →ₐ[MvPolynomial ι k] A := { ζ.toRingHom with commutes' := hζcomm }
  let s := Algebra.FormallySmooth.liftOfSurjective ζ' π' hπ_surj hπ_nil
  have hs_comp : π.comp (s.restrictScalars k) = ζ := AlgHom.ext fun r ↦
    Algebra.FormallySmooth.liftOfSurjective_apply ζ' π' hπ_surj hπ_nil r
  have hs_coord (i : ι) : s.restrictScalars k (x i) = b i := by
    simpa [algebraMap_toAlgebra] using s.commutes (X i)
  refine ⟨s.restrictScalars k, ⟨hs_comp, hs_coord⟩, fun t ⟨ht_comp, ht_coord⟩ ↦
    algHom_ext_of_formallyUnramified_aeval (formallyUnramified_algebraMap.2 inferInstance) hπ_nil
      (ht_comp.trans hs_comp.symm) fun i ↦ (ht_coord i).trans (hs_coord i).symm⟩

/-- `MvPolynomial.aeval x` is formally étale iff every `k`-algebra map lifts uniquely along
square-zero extensions with prescribed lifts of `x i`. -/
theorem formallyEtale_aeval_iff :
    (aeval (R := k) x).toRingHom.FormallyEtale ↔
      ∀ ⦃A B : Type (max u v w)⦄ [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
        (π : B →ₐ[k] A), Function.Surjective π → ker π.toRingHom ^ 2 = ⊥ →
        ∀ (ζ : R →ₐ[k] A) (b : ι → B), (∀ i : ι, π (b i) = ζ (x i)) →
          ∃! s : R →ₐ[k] B, π.comp s = ζ ∧ ∀ i : ι, s (x i) = b i := by
  refine ⟨fun hx _ _ _ _ _ _ _ hsurj hsq ζ b hb ↦
    existsUnique_algHom_of_formallyEtale_aeval hx hsurj ⟨2, hsq⟩ ζ b hb, fun h_lift ↦ ?_⟩
  let : Algebra (MvPolynomial ι k) R := (aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) R := .of_algebraMap_eq fun c ↦ (aeval_C x c).symm
  suffices Algebra.FormallyEtale (MvPolynomial ι k) R from formallyEtale_algebraMap.2 this
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro B _ _ I hI; rw [Function.bijective_iff_existsUnique]; intro ζ
  let : Algebra k B := ((algebraMap (MvPolynomial ι k) B).comp C).toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) B := .of_algebraMap_eq fun _ ↦ rfl
  have hsq : ker (Ideal.Quotient.mkₐ k I).toRingHom ^ 2 = ⊥ := by simp [hI]
  have hvar (i : ι) : Ideal.Quotient.mkₐ k I (algebraMap (MvPolynomial ι k) B (X i)) = ζ (x i) := by
    simpa [algebraMap_toAlgebra] using (ζ.commutes (X i)).symm
  obtain ⟨s, ⟨hs, hsx⟩, huniq⟩ := h_lift (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
    hsq (ζ.restrictScalars k) (fun i ↦ algebraMap (MvPolynomial ι k) B (X i)) hvar
  have hcomm (p : MvPolynomial ι k) :
      s (algebraMap (MvPolynomial ι k) R p) = algebraMap (MvPolynomial ι k) B p := by
    rw [algebraMap_toAlgebra]
    exact AlgHom.congr_fun (MvPolynomial.algHom_ext (f := s.comp (aeval (R := k) x))
      (g := IsScalarTower.toAlgHom k (MvPolynomial ι k) B) fun i ↦ by simp [hsx i]) p
  refine ⟨{ s.toRingHom with commutes' := hcomm }, AlgHom.ext fun r ↦ AlgHom.congr_fun hs r,
    fun t ht ↦ AlgHom.restrictScalars_injective k <| huniq (t.restrictScalars k)
      ⟨AlgHom.ext fun r ↦ AlgHom.congr_fun ht r, fun i ↦ by
        simpa [algebraMap_toAlgebra] using t.commutes (X i)⟩⟩

/-- Over a Noetherian ring `k`, for a finite-type `k`-algebra `R`, `MvPolynomial.aeval x` is étale
iff every `k`-algebra map lifts uniquely along square-zero extensions with prescribed lifts. -/
theorem etale_aeval_iff [IsNoetherianRing k] [Algebra.FiniteType k R] :
    (aeval (R := k) x).toRingHom.Etale ↔
      ∀ ⦃A B : Type (max u v w)⦄ [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
        (π : B →ₐ[k] A), Function.Surjective π → ker π.toRingHom ^ 2 = ⊥ →
        ∀ (ζ : R →ₐ[k] A) (b : ι → B), (∀ i : ι, π (b i) = ζ (x i)) →
          ∃! s : R →ₐ[k] B, π.comp s = ζ ∧ ∀ i : ι, s (x i) = b i := by
  let : Algebra (MvPolynomial ι k) R := (aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) R := .of_algebraMap_eq fun c ↦ (aeval_C x c).symm
  rw [← formallyEtale_aeval_iff]
  refine ⟨fun hx ↦ formallyEtale_algebraMap.2 (etale_algebraMap.1 hx).formallyEtale, fun hx ↦ ?_⟩
  have : Algebra.FormallyEtale (MvPolynomial ι k) R := formallyEtale_algebraMap.1 hx
  have : Algebra.FinitePresentation (MvPolynomial ι k) R := by
    by_cases hR : Subsingleton R
    · exact .of_surjective (f := Algebra.ofId _ R) (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
        (by rw [ker_eq_top_of_subsingleton]; exact Ideal.fg_top _)
    · have := not_subsingleton_iff_nontrivial.mp hR
      have : _root_.Finite ι := Module.Finite.finite_basis <|
        ((KaehlerDifferential.mvPolynomialBasis k ι).baseChange R).map
          (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial ι k) R)
      exact Algebra.FinitePresentation.of_finiteType.1 (.of_restrictScalars_finiteType k _ R)
  exact etale_algebraMap.2 ⟨inferInstance, inferInstance⟩

/-- Shifting formally étale coordinates `x : ι → R` by scalars `c : ι → k` yields formally étale
coordinates. -/
theorem formallyEtale_aeval_add_algebraMap (hx : (aeval (R := k) x).toRingHom.FormallyEtale)
    (c : ι → k) :
    (aeval (R := k) fun i ↦ x i + algebraMap k R (c i)).toRingHom.FormallyEtale := by
  refine formallyEtale_aeval_iff.2 fun A B _ _ _ _ π hsurj hsq ζ b hb ↦ ?_
  simpa [map_add, AlgHom.commutes, eq_sub_iff_add_eq] using
    existsUnique_algHom_of_formallyEtale_aeval hx hsurj ⟨2, hsq⟩ ζ
      (fun i ↦ b i - algebraMap k B (c i)) fun i ↦ by
        rw [map_sub, hb i, AlgHom.commutes, map_add, AlgHom.commutes, add_sub_cancel_right]

/-- Shifting étale coordinates `x : ι → R` by scalars `c : ι → k` yields étale coordinates. -/
theorem etale_aeval_add_algebraMap (hx : (aeval (R := k) x).toRingHom.Etale) (c : ι → k) :
    (aeval (R := k) fun i ↦ x i + algebraMap k R (c i)).toRingHom.Etale := by
  let e : MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k := AlgEquiv.ofAlgHom
    (aeval fun i ↦ X i + C (c i)) (aeval fun i ↦ X i - C (c i))
    (MvPolynomial.algHom_ext fun i ↦ by simp) (MvPolynomial.algHom_ext fun i ↦ by simp)
  have heq : (aeval (R := k) fun i ↦ x i + algebraMap k R (c i)).toRingHom =
      (aeval (R := k) x).toRingHom.comp e.toRingHom := congrArg AlgHom.toRingHom <|
    MvPolynomial.algHom_ext (g := (aeval (R := k) x).comp e.toAlgHom) fun i ↦ by simp [e]
  have ⟨hfe, hfp⟩ : (aeval (R := k) x).toRingHom.FormallyEtale ∧
      (aeval (R := k) x).toRingHom.FinitePresentation := by
    let : Algebra (MvPolynomial ι k) R := (aeval (R := k) x).toRingHom.toAlgebra
    have := etale_algebraMap.1 hx
    exact ⟨formallyEtale_algebraMap.2 inferInstance, finitePresentation_algebraMap.2 inferInstance⟩
  let : Algebra (MvPolynomial ι k) R :=
    (aeval (R := k) fun i ↦ x i + algebraMap k R (c i)).toRingHom.toAlgebra
  exact etale_algebraMap.2 ⟨formallyEtale_algebraMap.1 (formallyEtale_aeval_add_algebraMap hfe c),
    finitePresentation_algebraMap.1 <| by
      rw [algebraMap_toAlgebra, heq]; exact hfp.comp (FinitePresentation.of_bijective e.bijective)⟩

end RingHom
