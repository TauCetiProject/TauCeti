/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.RingTheory.Unramified.LocalStructure
public import TauCeti.RingTheory.Etale.StandardEtale.Normal
public import TauCeti.RingTheory.Kaehler.Fiber
public import TauCeti.RingTheory.Unramified.Differentials
public import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

/-!
# Smoothness away from an element, from unramified maps to affine space

Let `B` be an algebra of finite type over a ring `R`, and `B → k` a point with values in a field.
If the fibre `k ⊗[B] Ω[B⁄R]` of the differentials at that point has dimension at most `d`, then `d`
elements `z` of `B` make `B` unramified at the point over the polynomial ring `R[X₁, …, X_d]`
(`X i ↦ z i`), so that after inverting some `f` nonzero at the point, `B[1/f]` receives a
surjection from a standard étale `R[X₁, …, X_d]`-algebra
(`Algebra.exists_hasStandardEtaleSurjectionOn_of_finrank_tensor_kaehlerDifferential_le`). If
moreover `R` is integrally closed and `R[X₁, …, X_d]` embeds into a domain `V` through `B[1/f]`, a
further localisation is standard smooth of relative dimension `d` over `R`
(`Algebra.exists_isStandardSmoothOfRelativeDimension_away`).

## Main results

* `Algebra.exists_hasStandardEtaleSurjectionOn_of_finrank_tensor_kaehlerDifferential_le`,
  `Algebra.exists_isStandardSmoothOfRelativeDimension_away`: the two statements above.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/SmoothnessCriterion.lean`
(`New.Variety.exists_isStandardSmoothOfRelativeDimension_away`,
`New.Variety.exists_standardEtale_away_of_finrank_cotangent_le`).
-/

public section

open TensorProduct KaehlerDifferential IsLocalization.Away Localization

namespace Algebra

attribute [local instance] RingHom.ker_isPrime in
/-- If `B` is of finite type over `R` and the fibre `k ⊗[B] Ω[B⁄R]` of the differentials at a point
with values in a field `k` has dimension at most `d`, then for some `z : Fin d → B` and some `f : B`
nonzero at the point, `B[1/f]` receives a surjection from a standard étale algebra over
`R[X₁, …, X_d]`, which acts on `B` by `X i ↦ z i`. -/
theorem exists_hasStandardEtaleSurjectionOn_of_finrank_tensor_kaehlerDifferential_le {d : ℕ}
    {R B k : Type*} [CommRing R] [CommRing B] [Field k] [Algebra R B] [Algebra B k]
    [Algebra.FiniteType R B]
    (h_cot : Module.finrank k (k ⊗[B] Ω[B⁄R]) ≤ d) :
    ∃ (z : Fin d → B) (f : B), algebraMap B k f ≠ 0 ∧
      letI : Algebra (MvPolynomial (Fin d) R) B := (MvPolynomial.aeval z).toRingHom.toAlgebra
      ∃ (C : StandardEtalePair (MvPolynomial (Fin d) R))
        (π : C.Ring →ₐ[MvPolynomial (Fin d) R] Away f), Function.Surjective π := by
  obtain ⟨z, z_span⟩ := KaehlerDifferential.exists_span_range_tmul_D_eq_top_of_finrank_le h_cot
  let : Algebra (MvPolynomial (Fin d) R) B := (MvPolynomial.aeval z).toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial (Fin d) R) B :=
    .of_algebraMap_eq fun r ↦ (MvPolynomial.aeval z).commutes r |>.symm
  have : FiniteType (MvPolynomial (Fin d) R) B :=
    .of_restrictScalars_finiteType R (MvPolynomial (Fin d) R) B
  have unram : IsUnramifiedAt (MvPolynomial (Fin d) R) (RingHom.ker (algebraMap B k)) :=
    isUnramifiedAt_of_span_range_tmul_D_eq_top (R := R) MvPolynomial.X
      (by simpa [RingHom.algebraMap_toAlgebra] using z_span)
  obtain ⟨f, hf, C, π, hπ⟩ := unram.exists_hasStandardEtaleSurjectionOn
  exact ⟨z, f, hf, C, π, hπ⟩

/-- Let `R` be integrally closed, and let `S` be a quotient of a standard étale algebra over the
polynomial ring `R[X₁, …, X_d]`, with a map to a domain `V` in which `R[X₁, …, X_d]` embeds. Then
`S` is standard smooth of relative dimension `d` over `R` after inverting some `g` whose image in
`V` is a unit. -/
theorem exists_isStandardSmoothOfRelativeDimension_away {R S V : Type*} {d : ℕ}
    [CommRing R] [IsIntegrallyClosed R] [CommRing S] [CommRing V] [IsDomain V]
    [Algebra R S] [Algebra (MvPolynomial (Fin d) R) S] [IsScalarTower R (MvPolynomial (Fin d) R) S]
    [Algebra (MvPolynomial (Fin d) R) V] [Algebra S V] [IsScalarTower (MvPolynomial (Fin d) R) S V]
    (h_inj : Function.Injective (algebraMap (MvPolynomial (Fin d) R) V))
    (C : StandardEtalePair (MvPolynomial (Fin d) R)) (π : C.Ring →ₐ[MvPolynomial (Fin d) R] S)
    (hπ : Function.Surjective π) :
    ∃ g : S, IsUnit (algebraMap S V g) ∧
      Algebra.IsStandardSmoothOfRelativeDimension d R (Away g) := by
  have : IsDomain R := (h_inj.comp (MvPolynomial.C_injective (Fin d) R)).isDomain
    ((algebraMap (MvPolynomial (Fin d) R) V).comp MvPolynomial.C)
  have : FaithfulSMul (MvPolynomial (Fin d) R) V :=
    (faithfulSMul_iff_algebraMap_injective _ V).2 h_inj
  obtain ⟨g, g_unit, g_etale⟩ := exists_etale_away_of_faithfulSMul (V := V) C π hπ
  rw [Etale.iff_isStandardSmoothOfRelativeDimension_zero] at g_etale
  refine ⟨g, g_unit, ?_⟩
  simpa using IsStandardSmoothOfRelativeDimension.trans d 0 R (MvPolynomial (Fin d) R) (Away g)

end Algebra
