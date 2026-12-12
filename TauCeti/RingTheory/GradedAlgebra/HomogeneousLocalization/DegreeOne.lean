/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Degree-one generators of homogeneous localization

If the degree-one part generates the graded algebra over the coefficients, then on
the standard chart for a degree-one denominator `t`, the fractions `r / t` with
`r` of degree one generate the chart ring. Algebra maps from this ring can thus be
compared on those normalized fractions.
-/

public section

open MvPolynomial HomogeneousLocalization

namespace HomogeneousLocalization.Away

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A generating family of degree-one elements gives generators of the chart ring by dividing
each member by the distinguished chart denominator. -/
theorem adjoin_range_mk_one_eq_top {I : Type*} (s : I → 𝒜 1)
    (hgen : Algebra.adjoin R (Set.range fun i ↦ (s i : A)) = ⊤) (t : I) :
    Algebra.adjoin R
      (Set.range fun r ↦ Away.mk 𝒜 (s t).property 1 (s r) (by simp)) = ⊤ := by
  let e : I → A := fun i ↦ s i
  let F : homogeneousSubmodule I R →+*ᵍ 𝒜 :=
    ⟨(aeval e).toRingHom, fun {n p} hp ↦ by
      have hw : p.IsWeightedHomogeneous (1 : I → ℕ) n := hp
      -- The bundled graded homomorphism has underlying map `aeval e`.
      change aeval e p ∈ 𝒜 n
      exact hw.aeval_mem (fun r ↦ (s r).property)⟩
  have hsurj : Function.Surjective F := by
    -- Surjectivity can be checked on the algebra homomorphism before bundling the grading.
    change Function.Surjective (aeval e)
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    exact hgen
  have ht : F (X t) = (s t : A) := aeval_X e t
  have hXt : X t ∈ homogeneousSubmodule I R 1 := X_mem_homogeneousSubmodule t
  let mapF : Away (homogeneousSubmodule I R) (X t) →ₐ[R] Away 𝒜 (F (X t)) := {
    toRingHom := Away.map F (X t)
    commutes' r := by
      -- Read the chart algebra map through the ring homomorphism on fractions.
      change Away.map F (X t) (algebraMap R _ r) = _
      rw [← Away.mk_zero_eq_algebraMap hXt r, Away.map_mk]
      have hcoef : F (algebraMap R _ r) = algebraMap R A r := (aeval e).commutes r
      simp only [hcoef, Away.mk_zero_eq_algebraMap] }
  let g := (Away.equivOfEq (R := R) 𝒜 ht).toAlgHom.comp mapF
  have hg : Function.Surjective g :=
    (Away.equivOfEq (R := R) 𝒜 ht).surjective.comp (Away.map_surjective hsurj hXt)
  have hratio (r : I) : g (TauCeti.MvPolynomial.awayXRatio t r) =
      Away.mk 𝒜 (s t).property 1 (s r) (by simp) := by
    have hr : F (X r) = (s r : A) := aeval_X e r
    simp only [g, AlgHom.comp_apply, mapF, AlgHom.coe_mk, TauCeti.MvPolynomial.awayXRatio_def,
      Away.map_mk, AlgEquiv.coe_toAlgHom, Away.equivOfEq_mk, hr]
  have hrange : Set.range (fun r ↦ Away.mk 𝒜 (s t).property 1 (s r) (by simp)) =
      g '' Set.range (TauCeti.MvPolynomial.awayXRatio t) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hratio).symm
  rw [hrange, ← AlgHom.map_adjoin, TauCeti.MvPolynomial.adjoin_range_awayXRatio,
    Algebra.map_top, (AlgHom.range_eq_top g).mpr hg]

end HomogeneousLocalization.Away
