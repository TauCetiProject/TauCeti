/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.LinearFrobenius

/-!
# Functoriality of `B_max`-admissibility

Let `ρ` be a representation of a monoid `Γ` on a `ℤ_ℓ`-module `V`, read in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`
through `j : Γ →* Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. The conditions on `ρ` over `B_max` are potential and full
`B_max`-admissibility, the linear Frobenius of a pair `(s, m)` and the polynomials killing it.

* Both kinds of admissibility pass to equivariant quotients, and all the conditions pass along an
  equivariant linear equivalence `V ≃ W`. Except for full admissibility, equivariance is only
  needed for the `g` with `j g` near `1`, and at `s` where a pair `(s, m)` is involved.
* Pulling back along `φ : Γ' →* Γ` does not change the conditions that only see the `g` with `j g`
  near `1`, if the range of `φ` contains all such `g`: for instance `φ` is surjective, or the
  inclusion of the inverse image of an open subgroup. Full admissibility does not change if `φ` is
  surjective.

These are the operations by which the local conditions of Galois representations are moved between
isomorphic representations, between conjugate places and between the absolute Galois groups of two
fields.

## Main results

* `TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.of_surjective`,
  `TauCeti.GaloisRep.IsMaxAdmissible.of_surjective`: admissibility of quotients.
* `TauCeti.GaloisRep.IsLinearFrob.of_linearEquiv`, `TauCeti.GaloisRep.IsKilledBy.of_linearEquiv`:
  invariance under equivariant linear equivalences.
* `TauCeti.GaloisRep.isMaxAdmissible_comp_iff`,
  `TauCeti.GaloisRep.isPotentiallyMaxAdmissible_comp_iff`,
  `TauCeti.GaloisRep.isLinearFrob_comp_iff` and `TauCeti.GaloisRep.isKilledBy_comp_iff`:
  invariance under pulling back along a homomorphism.

## References

Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
(Apache 2.0, descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC):

* `isMaxAdmissible_comp_iff` and `isPotentiallyMaxAdmissible_comp_iff` from
  `New.Period.isAdmissible_comp_iff`, `New.Period.map_nearOne` and
  `New.Period.IsPotentiallyCrystalline.comp`, and the two `of_surjective` theorems from
  `New.Period.IsAdmissible.periodTensorMap_mem_span_fixedPeriods`, in
  `src/Lib/PadicHodge/Crystalline/Basic.lean`;
* `IsLinearFrob.of_linearEquiv` and `IsKilledBy.of_linearEquiv` from
  `New.Period.baseChange_linearFrob` and `New.Period.IsKilledBy.of_jointly_injective` in
  `src/Lib/PadicHodge/Crystalline/Regularity.lean`;
* `potentialPeriods_comp` and `isLinearFrob_comp_iff` from
  `New.Lift.KummerChart.linearFrob_comp_subtype` in
  `src/New/Congruences/Lifting/CupOrthogonalityBounds.lean`.

The source restricts to subgroups or homomorphisms with open image and assumes that `j` is
injective where it compares the potential periods of `ρ` and `ρ ∘ φ`; the condition on the range of
`φ` here, and `isKilledBy_comp_iff`, are not in it.
-/

public section

noncomputable section

namespace TauCeti.GaloisRep

open Perfectoid TensorProduct Topology Filter Polynomial
open scoped TauCeti.Perfectoid.ACris

variable {ℓ : ℕ} [Fact ℓ.Prime] {Γ V W : Type*} [Monoid Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]
  [AddCommGroup W] [Module ℤ_[ℓ] W] {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)}
  {ρ : Representation ℤ_[ℓ] Γ V} {ρ' : Representation ℤ_[ℓ] Γ W}

/-- Potential `B_max`-admissibility passes to quotients: it is carried along a surjective linear map
that is equivariant for the `g` with `j g` near `1`. -/
theorem IsPotentiallyMaxAdmissible.of_surjective (h : IsPotentiallyMaxAdmissible j ρ)
    (f : V →ₗ[ℤ_[ℓ]] W) (hf : ∀ᶠ g in (𝓝 1).comap j, ∀ v, f (ρ g v) = ρ' g (f v))
    (hsurj : Function.Surjective f) : IsPotentiallyMaxAdmissible j ρ' := by
  rw [isPotentiallyMaxAdmissible_iff_span_eq_top] at h ⊢
  rw [eq_top_iff, ← LinearMap.range_eq_top.2 (f.baseChange_surjective (BMax ℓ) hsurj),
    LinearMap.range_eq_map, ← h, Submodule.map_span]
  exact Submodule.span_mono (Set.image_subset_iff.2 fun _ hd ↦
    baseChange_mem_potentialPeriods hf hd)

/-- `B_max`-admissibility passes to quotients: it is carried along an equivariant surjective linear
map. -/
theorem IsMaxAdmissible.of_surjective (h : IsMaxAdmissible j ρ) (f : V →ₗ[ℤ_[ℓ]] W)
    (hf : ∀ g v, f (ρ g v) = ρ' g (f v)) (hsurj : Function.Surjective f) :
    IsMaxAdmissible j ρ' := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  exact (Perfectoid.maxAdmissible_iff_periodComparison_surjective _
    (PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period
      (isPrimitiveRootSystem_periodRootSystem ℓ)) j (ρ := ρ')).2
    (Representation.periodComparison_surjective_of_surjective (BMax ℓ) ℤ_[ℓ] f hf hsurj
      ((Perfectoid.maxAdmissible_iff_periodComparison_surjective _
        (PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period
          (isPrimitiveRootSystem_periodRootSystem ℓ)) j (ρ := ρ)).1 h))

section Equiv

variable (e : V ≃ₗ[ℤ_[ℓ]] W) (he : ∀ᶠ g in (𝓝 1).comap j, ∀ v, e (ρ g v) = ρ' g (e v))
  {s : Γ} (hs : ∀ v, e (ρ s v) = ρ' s (e v)) {m : ℕ}
include he hs

/-- A linear equivalence that is equivariant at `s` and for the `g` with `j g` near `1` carries a
linear Frobenius of `(s, m)` to its conjugate. -/
theorem IsLinearFrob.of_linearEquiv {β : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V)}
    (hβ : IsLinearFrob j ρ s m β) :
    IsLinearFrob j ρ' s m ((e : V →ₗ[ℤ_[ℓ]] W).baseChange (BMax ℓ) ∘ₗ β ∘ₗ
      (e.symm : W →ₗ[ℤ_[ℓ]] V).baseChange (BMax ℓ)) := by
  refine isLinearFrob_iff.2 fun d hd ↦ ?_
  have hd' := baseChange_mem_potentialPeriods (f := (e.symm : W →ₗ[ℤ_[ℓ]] V))
    (he.mono fun _ hg ↦ Function.Semiconj.inverse_left hg e.left_inv e.right_inv) hd
  rw [LinearMap.comp_apply, LinearMap.comp_apply, isLinearFrob_iff.1 hβ _ hd',
    baseChange_map_frobGal_apply (f := (e : V →ₗ[ℤ_[ℓ]] W)) hs,
    ← LinearMap.comp_apply ((e : V →ₗ[ℤ_[ℓ]] W).baseChange (BMax ℓ)),
    ← LinearMap.baseChange_comp]
  simp

/-- A linear equivalence that commutes with the coefficients `R` and is equivariant at `s` and for
the `g` with `j g` near `1` preserves the polynomials over `R` killing `(s, m)`. -/
theorem IsKilledBy.of_linearEquiv {R : Type*} [Semiring R] [Module R V] [SMulCommClass R ℤ_[ℓ] V]
    [Module R W] [SMulCommClass R ℤ_[ℓ] W] (hR : ∀ (a : R) v, e (a • v) = a • e v) {P : R[X]}
    (h : IsKilledBy j ρ s m P) : IsKilledBy j ρ' s m P := by
  obtain ⟨hpot, β, hβ, hP⟩ := isKilledBy_iff_exists.1 h
  refine isKilledBy_iff_exists.2
    ⟨hpot.of_surjective (e : V →ₗ[ℤ_[ℓ]] W) he e.surjective, _, hβ.of_linearEquiv e he hs, ?_⟩
  -- Conjugation by the base change of `e` is a ring homomorphism that carries `β` to its conjugate
  -- and the action of `R` on `V` to that on `W`.
  let φ : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V) →+* Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] W) :=
    (e.baseChange ℤ_[ℓ] (BMax ℓ) V W).conjRingEquiv
  have hφ (γ : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V)) :
      φ γ = (e : V →ₗ[ℤ_[ℓ]] W).baseChange (BMax ℓ) ∘ₗ γ ∘ₗ
        (e.symm : W →ₗ[ℤ_[ℓ]] V).baseChange (BMax ℓ) := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [φ, RingHom.coe_coe, LinearEquiv.conjRingEquiv_apply_apply,
      ← LinearEquiv.baseChange_symm, ← LinearEquiv.coe_baseChange, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
  have hcoeff : φ.comp (baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) R V) =
      baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) R W := by
    ext1 a
    rw [RingHom.comp_apply, hφ, baseChangeToModuleEnd_apply, baseChangeToModuleEnd_apply,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    congr 1
    ext w
    simp [hR]
  rw [← hφ, ← hcoeff, ← Polynomial.hom_eval₂, hP, map_zero]

end Equiv

section Comp

variable {Γ' : Type*} [Monoid Γ'] {φ : Γ' →* Γ}

/-- Along a surjective `φ`, `B_max`-admissibility does not change. -/
theorem isMaxAdmissible_comp_iff (hφ : Function.Surjective φ) :
    IsMaxAdmissible (j.comp φ) (ρ.comp φ) ↔ IsMaxAdmissible j ρ := by
  unfold IsMaxAdmissible
  rw [Perfectoid.maxAdmissible_iff_maxAdmissibleAlong_top,
    Perfectoid.maxAdmissible_iff_maxAdmissibleAlong_top, Perfectoid.maxAdmissibleAlong_comp_iff,
    Filter.map_top, Set.range_eq_univ.2 hφ, Filter.principal_univ]

variable (hφ : Set.range φ ∈ (𝓝 1).comap j)
include hφ

/-- If the range of `φ` contains the `g` with `j g` near `1`, pulling back along `φ` does not change
the potential periods. -/
theorem potentialPeriods_comp :
    potentialPeriods (j.comp φ) (ρ.comp φ) = potentialPeriods j ρ := by
  unfold potentialPeriods
  rw [Perfectoid.dPcris_def, Perfectoid.dPcris_def, Perfectoid.maxPeriodsAlong_comp,
    MonoidHom.coe_comp, ← Filter.comap_comap, Filter.map_comap_of_mem hφ]

/-- If the range of `φ` contains the `g` with `j g` near `1`, pulling back along `φ` does not change
potential `B_max`-admissibility. -/
theorem isPotentiallyMaxAdmissible_comp_iff :
    IsPotentiallyMaxAdmissible (j.comp φ) (ρ.comp φ) ↔ IsPotentiallyMaxAdmissible j ρ := by
  rw [isPotentiallyMaxAdmissible_iff_span_eq_top, isPotentiallyMaxAdmissible_iff_span_eq_top,
    potentialPeriods_comp hφ]

/-- If the range of `φ` contains the `g` with `j g` near `1`, the linear Frobenius condition at `s`
for the pullback along `φ` is that at `φ s`. -/
theorem isLinearFrob_comp_iff {s : Γ'} {m : ℕ} {β : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V)} :
    IsLinearFrob (j.comp φ) (ρ.comp φ) s m β ↔ IsLinearFrob j ρ (φ s) m β := by
  rw [isLinearFrob_iff, isLinearFrob_iff, potentialPeriods_comp hφ, MonoidHom.comp_apply,
    MonoidHom.comp_apply]

/-- If the range of `φ` contains the `g` with `j g` near `1`, a polynomial kills `(s, m)` for the
pullback along `φ` exactly when it kills `(φ s, m)`. -/
theorem isKilledBy_comp_iff {R : Type*} [Semiring R] [Module R V] [SMulCommClass R ℤ_[ℓ] V]
    {s : Γ'} {m : ℕ} {P : R[X]} :
    IsKilledBy (j.comp φ) (ρ.comp φ) s m P ↔ IsKilledBy j ρ (φ s) m P := by
  simp only [isKilledBy_iff_exists, isPotentiallyMaxAdmissible_comp_iff hφ,
    isLinearFrob_comp_iff hφ]

end Comp

end TauCeti.GaloisRep
