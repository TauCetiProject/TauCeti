/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.LinearFrobenius

/-!
# Functoriality of `B_max`-admissibility

Let `ρ` be a representation of a group `Γ` on a `ℤ_ℓ`-module `V`, read in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`
through `j : Γ →* Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. The conditions on `ρ` over `B_max` (potential and full
`B_max`-admissibility, the linear Frobenius of a pair `(s, m)` and the polynomials killing it) do
not change under an equivariant linear equivalence `V ≃ W`, nor under pulling back along a
surjective homomorphism `φ : Γ' →* Γ`. These are the two operations by which the local conditions
of Galois representations are moved between isomorphic representations, between conjugate places
and between the absolute Galois groups of two fields.

## Main results

* `TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.of_linearEquiv`,
  `TauCeti.GaloisRep.IsMaxAdmissible.of_linearEquiv`,
  `TauCeti.GaloisRep.IsLinearFrob.of_linearEquiv` and
  `TauCeti.GaloisRep.IsKilledBy.of_linearEquiv`: invariance under equivariant linear
  equivalences.
* `TauCeti.GaloisRep.isMaxAdmissible_comp_iff`,
  `TauCeti.GaloisRep.isPotentiallyMaxAdmissible_comp_iff`,
  `TauCeti.GaloisRep.isLinearFrob_comp_iff` and `TauCeti.GaloisRep.isKilledBy_comp_iff`:
  invariance under pulling back along a surjective homomorphism.
-/

public section

noncomputable section

namespace TauCeti.GaloisRep

open Perfectoid TensorProduct Topology Filter Polynomial
open scoped TauCeti.Perfectoid.ACris

variable {ℓ : ℕ} [Fact ℓ.Prime] {Γ V W : Type*} [Group Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]
  [AddCommGroup W] [Module ℤ_[ℓ] W] {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)}
  {ρ : Representation ℤ_[ℓ] Γ V} {ρ' : Representation ℤ_[ℓ] Γ W}

section Equiv

variable (e : V ≃ₗ[ℤ_[ℓ]] W)

private theorem baseChange_surjective :
    Function.Surjective ((e : V →ₗ[ℤ_[ℓ]] W).baseChange (BMax ℓ)) := fun x ↦
  ⟨(e.symm : W →ₗ[ℤ_[ℓ]] V).baseChange (BMax ℓ) x, by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    simp⟩

variable (he : ∀ g v, e (ρ g v) = ρ' g (e v))
include he

private theorem symm_apply_comm (g : Γ) (w : W) : e.symm (ρ' g w) = ρ g (e.symm w) := by
  rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]

private theorem baseChange_map_frobGal_apply' (s : Γ) (n : ℕ) (d : BMax ℓ ⊗[ℤ_[ℓ]] V) :
    (e : V →ₗ[ℤ_[ℓ]] W).baseChange (BMax ℓ)
        (TensorProduct.map (frobGal ℓ n (j s)).toLinearMap (ρ s) d) =
      TensorProduct.map (frobGal ℓ n (j s)).toLinearMap (ρ' s)
        ((e : V →ₗ[ℤ_[ℓ]] W).baseChange (BMax ℓ) d) := by
  induction d using TensorProduct.inductionOn with
  | tmul b v => simp only [TensorProduct.map_tmul, LinearMap.baseChange_tmul,
      LinearEquiv.coe_toLinearMap, he]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An equivariant linear equivalence preserves potential `B_max`-admissibility. -/
theorem IsPotentiallyMaxAdmissible.of_linearEquiv (h : IsPotentiallyMaxAdmissible j ρ) :
    IsPotentiallyMaxAdmissible j ρ' := by
  -- `IsPotentiallyMaxAdmissible` unfolds to the span of the potential periods
  replace h := isPotentiallyMaxAdmissible_iff_span_eq_top.1 h
  refine isPotentiallyMaxAdmissible_iff_span_eq_top.2 (eq_top_iff.2 fun x _ ↦ ?_)
  obtain ⟨y, rfl⟩ := baseChange_surjective e x
  have hy : y ∈ Submodule.span (BMax ℓ) (potentialPeriods j ρ : Set _) := h ▸ trivial
  have := Submodule.mem_map_of_mem (f := (e : V →ₗ[ℤ_[ℓ]] W).baseChange (BMax ℓ)) hy
  rw [Submodule.map_span] at this
  exact Submodule.span_mono (by
    rintro _ ⟨d, hd, rfl⟩
    exact baseChange_mem_potentialPeriods (.of_forall he) hd) this

/-- An equivariant linear equivalence preserves `B_max`-admissibility. -/
theorem IsMaxAdmissible.of_linearEquiv (h : IsMaxAdmissible j ρ) : IsMaxAdmissible j ρ' := by
  rw [isMaxAdmissible_iff_span_eq_top] at h ⊢
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨y, rfl⟩ := baseChange_surjective e x
  have hy : y ∈ Submodule.span (BMax ℓ) {x : BMax ℓ ⊗[ℤ_[ℓ]] V |
      ∀ g, TensorProduct.map (frobGal ℓ 0 (j g)).toLinearMap (ρ g) x = x} := h ▸ trivial
  have := Submodule.mem_map_of_mem (f := (e : V →ₗ[ℤ_[ℓ]] W).baseChange (BMax ℓ)) hy
  rw [Submodule.map_span] at this
  exact Submodule.span_mono (by
    rintro _ ⟨d, hd, rfl⟩ g
    rw [← baseChange_map_frobGal_apply' e he, hd g]) this

/-- An equivariant linear equivalence carries a linear Frobenius to its conjugate. -/
theorem IsLinearFrob.of_linearEquiv {s : Γ} {m : ℕ}
    {β : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V)} (hβ : IsLinearFrob j ρ s m β) :
    IsLinearFrob j ρ' s m ((e : V →ₗ[ℤ_[ℓ]] W).baseChange (BMax ℓ) ∘ₗ β ∘ₗ
      (e.symm : W →ₗ[ℤ_[ℓ]] V).baseChange (BMax ℓ)) := by
  refine isLinearFrob_iff.2 fun d hd ↦ ?_
  have hd' := baseChange_mem_potentialPeriods (f := (e.symm : W →ₗ[ℤ_[ℓ]] V))
    (.of_forall fun g w ↦ symm_apply_comm e he g w) hd
  rw [LinearMap.comp_apply, LinearMap.comp_apply, isLinearFrob_iff.1 hβ _ hd',
    baseChange_map_frobGal_apply' e he,
    ← LinearMap.comp_apply ((e : V →ₗ[ℤ_[ℓ]] W).baseChange (BMax ℓ)),
    ← LinearMap.baseChange_comp]
  simp

end Equiv

section Coefficients

variable {R : Type*} [CommRing R] [Algebra ℤ_[ℓ] R] [Module R V] [IsScalarTower ℤ_[ℓ] R V]
  [Module R W] [IsScalarTower ℤ_[ℓ] R W]
  (e : V ≃ₗ[R] W) (he : ∀ g v, e (ρ g v) = ρ' g (e v))
include he

/-- An equivariant `R`-linear equivalence preserves the polynomials over `R` killing `(s, m)`. -/
theorem IsKilledBy.of_linearEquiv {s : Γ} {m : ℕ} {P : R[X]} (h : IsKilledBy j ρ s m P) :
    IsKilledBy j ρ' s m P := by
  let e' : V ≃ₗ[ℤ_[ℓ]] W := e.restrictScalars ℤ_[ℓ]
  have he' : ∀ g v, e' (ρ g v) = ρ' g (e' v) := he
  obtain ⟨hpot, β, hβ, hP⟩ := isKilledBy_iff_exists.1 h
  refine isKilledBy_iff_exists.2 ⟨hpot.of_linearEquiv e' he', _, hβ.of_linearEquiv e' he', ?_⟩
  let f : BMax ℓ ⊗[ℤ_[ℓ]] V →ₗ[BMax ℓ] BMax ℓ ⊗[ℤ_[ℓ]] W :=
    (e' : V →ₗ[ℤ_[ℓ]] W).baseChange (BMax ℓ)
  let f' : BMax ℓ ⊗[ℤ_[ℓ]] W →ₗ[BMax ℓ] BMax ℓ ⊗[ℤ_[ℓ]] V :=
    (e'.symm : W →ₗ[ℤ_[ℓ]] V).baseChange (BMax ℓ)
  let E : (BMax ℓ ⊗[ℤ_[ℓ]] V) ≃ₗ[BMax ℓ] (BMax ℓ ⊗[ℤ_[ℓ]] W) :=
    LinearEquiv.ofLinearMap f f' (by
      rw [← LinearMap.baseChange_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id])
      (by rw [← LinearMap.baseChange_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id])
  have hconj (γ : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V)) (x : BMax ℓ ⊗[ℤ_[ℓ]] W) :
      LinearEquiv.conjRingEquiv E γ x = f (γ (f' x)) := rfl
  let φ : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V) →+* Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] W) :=
    (LinearEquiv.conjRingEquiv E).toRingHom
  have hcoeff : φ.comp (baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) R V) =
      baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) R W := by
    refine RingHom.ext fun a ↦ LinearMap.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul b w =>
      rw [RingHom.comp_apply]
      change LinearEquiv.conjRingEquiv E _ _ = _
      simp only [hconj, f, f', LinearMap.baseChange_tmul, baseChangeToModuleEnd_apply,
        DistribSMul.toLinearMap_apply]
      congr 1
      change e (a • e.symm w) = a • w
      rw [map_smul, LinearEquiv.apply_symm_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have key := Polynomial.hom_eval₂ (R := R) (S := Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V))
    (T := Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] W)) P (baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) R V) φ β
  rw [hP, map_zero, hcoeff] at key
  exact key.symm

end Coefficients

section Comp

variable {Γ' : Type*} [Group Γ'] {φ : Γ' →* Γ}

/-- Along a surjective `φ`, eventually near `1` through `j ∘ φ` means eventually near `1` through
`j`. -/
theorem eventually_comap_comp_iff (hφ : Function.Surjective φ) {p : Γ → Prop} :
    (∀ᶠ g in (𝓝 1).comap (j.comp φ), p (φ g)) ↔ ∀ᶠ g in (𝓝 1).comap j, p g := by
  rw [MonoidHom.coe_comp, ← Filter.comap_comap, ← Filter.eventually_map,
    Filter.map_comap_of_surjective hφ]

/-- Along a surjective `φ`, the potential periods do not change. -/
theorem potentialPeriods_comp (hφ : Function.Surjective φ) :
    potentialPeriods (j.comp φ) (ρ.comp φ) = potentialPeriods j ρ := by
  ext x
  rw [mem_potentialPeriods_iff, mem_potentialPeriods_iff, ← eventually_comap_comp_iff hφ]
  rfl

/-- Along a surjective `φ`, `B_max`-admissibility does not change. -/
theorem isMaxAdmissible_comp_iff (hφ : Function.Surjective φ) :
    IsMaxAdmissible (j.comp φ) (ρ.comp φ) ↔ IsMaxAdmissible j ρ := by
  unfold IsMaxAdmissible
  rw [Perfectoid.maxAdmissible_iff_maxAdmissibleAlong_top,
    Perfectoid.maxAdmissible_iff_maxAdmissibleAlong_top, Perfectoid.maxAdmissibleAlong_comp_iff,
    Filter.map_top, Set.range_eq_univ.2 hφ, Filter.principal_univ]

/-- Along a surjective `φ`, potential `B_max`-admissibility does not change. -/
theorem isPotentiallyMaxAdmissible_comp_iff (hφ : Function.Surjective φ) :
    IsPotentiallyMaxAdmissible (j.comp φ) (ρ.comp φ) ↔ IsPotentiallyMaxAdmissible j ρ := by
  unfold IsPotentiallyMaxAdmissible
  rw [Perfectoid.potentiallyMaxAdmissible_iff_maxAdmissibleAlong,
    Perfectoid.potentiallyMaxAdmissible_iff_maxAdmissibleAlong,
    Perfectoid.maxAdmissibleAlong_comp_iff, MonoidHom.coe_comp, ← Filter.comap_comap,
    Filter.map_comap_of_surjective hφ]

/-- Along a surjective `φ`, the linear Frobenius condition at `s` is that at `φ s`. -/
theorem isLinearFrob_comp_iff (hφ : Function.Surjective φ) {s : Γ'} {m : ℕ}
    {β : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V)} :
    IsLinearFrob (j.comp φ) (ρ.comp φ) s m β ↔ IsLinearFrob j ρ (φ s) m β := by
  rw [isLinearFrob_iff, isLinearFrob_iff, potentialPeriods_comp hφ, MonoidHom.comp_apply,
    MonoidHom.comp_apply]

/-- Along a surjective `φ`, a polynomial kills `(s, m)` exactly when it kills `(φ s, m)`. -/
theorem isKilledBy_comp_iff {R : Type*} [CommRing R] [Algebra ℤ_[ℓ] R] [Module R V]
    [IsScalarTower ℤ_[ℓ] R V] (hφ : Function.Surjective φ) {s : Γ'} {m : ℕ} {P : Polynomial R} :
    IsKilledBy (j.comp φ) (ρ.comp φ) s m P ↔ IsKilledBy j ρ (φ s) m P := by
  rw [isKilledBy_iff_exists, isKilledBy_iff_exists, isPotentiallyMaxAdmissible_comp_iff hφ]
  exact Iff.rfl.and (exists_congr fun β ↦ (isLinearFrob_comp_iff hφ).and Iff.rfl)

end Comp

end TauCeti.GaloisRep
