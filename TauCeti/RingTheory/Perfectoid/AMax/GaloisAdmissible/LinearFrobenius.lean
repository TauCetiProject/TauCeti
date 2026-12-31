/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.SMul
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Basic

/-!
# The linear Frobenius on potential periods

Let `ρ` be a representation of `Γ` on a `ℤ_ℓ`-module `V`, read in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` through `j`. For
`s ∈ Γ` and `m : ℕ`, the operator `φ ^ m (j s) ⊗ ρ s` of `B_max ⊗ V` is only semilinear over
`B_max`. The linear Frobenius of `(s, m)` is the `B_max`-linear endomorphism with the same values on
the potential periods. For a Weil pair `(j s, m)` it plays the part of the operator of `s` in the
Weil–Deligne representation.

## Main definitions

* `TauCeti.GaloisRep.IsLinearFrob j ρ s m β`: the `B_max`-linear endomorphism `β` of `B_max ⊗ V`
  agrees with `φ ^ m (j s) ⊗ ρ s` on the potential periods.
* `TauCeti.GaloisRep.linearFrob j ρ s m`: a chosen one, when one exists.
* `TauCeti.GaloisRep.IsKilledBy j ρ s m P`: `ρ` is potentially `B_max`-admissible, `linearFrob` is
  a linear Frobenius of `(s, m)`, and `P` vanishes at it.

## Main results

* `TauCeti.GaloisRep.IsLinearFrob.eq`: there is at most one linear Frobenius of `(s, m)` if `ρ` is
  potentially `B_max`-admissible.
* `TauCeti.GaloisRep.baseChange_map_frobGal_apply`: a map equivariant at `s` intertwines
  `φ ^ n (j s) ⊗ ρ s` on the base changes to `B_max`.
* `TauCeti.GaloisRep.IsLinearFrob.baseChange_apply`: maps out of a potentially `B_max`-admissible
  representation that are equivariant at `s` and near `1` intertwine the linear Frobenius operators.
* `TauCeti.GaloisRep.IsLinearFrob.mul`, `TauCeti.GaloisRep.IsLinearFrob.pow`: for `Γ` a group,
  linear Frobenius operators compose along `(s, m) * (t, n) = (s * t, m + n)`.
* `TauCeti.GaloisRep.isKilledBy_iff_exists`: `IsKilledBy` without the choice of `linearFrob`.

## References

Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
(Apache 2.0, descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC):

* `linearFrob`, `IsKilledBy` and `baseChange_mem_potentialPeriods` from `New.Period.linearFrob`,
  `New.Period.IsKilledBy` and `New.Period.fixedPeriods.periodTensorMap_mem` in
  `src/Lib/PadicHodge/Crystalline/Basic.lean`;
* `map_frobGal_mem_potentialPeriods`, `IsLinearFrob.mul`, `IsLinearFrob.pow` and
  `IsLinearFrob.baseChange_apply` from `New.Period.tensorAction_mem_Dpcris`,
  `New.Period.linearFrob_mul`, `New.Period.linearFrob_pow` and `New.Period.baseChange_linearFrob`
  in `src/Lib/PadicHodge/Crystalline/Regularity.lean`. The source states the last three for its
  chosen `linearFrob` and Weil pairs, where it proves existence; here they are about any operators
  satisfying `IsLinearFrob`, with no Weil pair hypothesis.
-/

public section

noncomputable section

namespace TauCeti.GaloisRep

open Perfectoid TensorProduct Topology Filter
open scoped TauCeti.Perfectoid.ACris

variable {ℓ : ℕ} [Fact ℓ.Prime] {Γ V : Type*} [Monoid Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]

/-- `β` **is a linear Frobenius** of `(s, m)`: it is a `B_max`-linear endomorphism of `B_max ⊗ V`
that agrees with `φ ^ m (j s) ⊗ ρ s` on the potential periods. -/
def IsLinearFrob (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) (ρ : Representation ℤ_[ℓ] Γ V)
    (s : Γ) (m : ℕ) (β : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V)) : Prop :=
  ∀ d ∈ potentialPeriods j ρ, β d =
    TensorProduct.map (frobGal ℓ m (j s)).toLinearMap (ρ s) d

/-- The **linear Frobenius** of `(s, m)`: a chosen `B_max`-linear endomorphism of `B_max ⊗ V` that
agrees with `φ ^ m (j s) ⊗ ρ s` on the potential periods, when one exists; without one it has no
meaning, so statements about it, such as `IsKilledBy`, include the agreement `IsLinearFrob`. There
is at most one when `ρ` is potentially `B_max`-admissible (`IsLinearFrob.eq`). -/
def linearFrob (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) (ρ : Representation ℤ_[ℓ] Γ V)
    (s : Γ) (m : ℕ) : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V) :=
  Classical.epsilon (IsLinearFrob j ρ s m)

variable {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ρ : Representation ℤ_[ℓ] Γ V}
  {s : Γ} {m : ℕ} {β β' : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V)}

/-- A linear Frobenius acts on the potential periods as `φ ^ m (j s) ⊗ ρ s`. -/
theorem isLinearFrob_iff : IsLinearFrob j ρ s m β ↔ ∀ d ∈ potentialPeriods j ρ, β d =
    TensorProduct.map (frobGal ℓ m (j s)).toLinearMap (ρ s) d :=
  Iff.rfl

/-- If a linear Frobenius of `(s, m)` exists, then `linearFrob j ρ s m` is one. -/
theorem IsLinearFrob.linearFrob (hβ : IsLinearFrob j ρ s m β) :
    IsLinearFrob j ρ s m (linearFrob j ρ s m) :=
  Classical.epsilon_spec ⟨β, hβ⟩

/-- If `ρ` is potentially `B_max`-admissible, there is at most one linear Frobenius of `(s, m)`. -/
theorem IsLinearFrob.eq (h : IsPotentiallyMaxAdmissible j ρ) (hβ : IsLinearFrob j ρ s m β)
    (hβ' : IsLinearFrob j ρ s m β') : β = β' :=
  LinearMap.ext_on (isPotentiallyMaxAdmissible_iff_span_eq_top.1 h) fun d hd ↦
    (hβ d hd).trans (hβ' d hd).symm

section Naturality

variable {W : Type*} [AddCommGroup W] [Module ℤ_[ℓ] W] {ρ' : Representation ℤ_[ℓ] Γ W}
  {f : V →ₗ[ℤ_[ℓ]] W}

/-- An equivariant map `f : V → W` intertwines `frobGal ℓ n (j s) ⊗ ρ s` and
`frobGal ℓ n (j s) ⊗ ρ' s` on the base changes to `B_max`. -/
theorem baseChange_map_frobGal_apply (hf : ∀ v, f (ρ s v) = ρ' s (f v)) (n : ℕ)
    (d : BMax ℓ ⊗[ℤ_[ℓ]] V) :
    f.baseChange (BMax ℓ) (TensorProduct.map (frobGal ℓ n (j s)).toLinearMap (ρ s) d) =
      TensorProduct.map (frobGal ℓ n (j s)).toLinearMap (ρ' s) (f.baseChange (BMax ℓ) d) := by
  have h : f ∘ₗ ρ s = ρ' s ∘ₗ f := LinearMap.ext hf
  simp only [LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_map, LinearMap.map_lTensor, h]

/-- A map `f : V → W` that is equivariant for the `g` with `j g` near `1` carries potential
periods of `V` to potential periods of `W`. -/
theorem baseChange_mem_potentialPeriods
    (hf : ∀ᶠ g in (𝓝 1).comap j, ∀ v, f (ρ g v) = ρ' g (f v))
    {d : BMax ℓ ⊗[ℤ_[ℓ]] V} (hd : d ∈ potentialPeriods j ρ) :
    f.baseChange (BMax ℓ) d ∈ potentialPeriods j ρ' := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  -- Potential periods are the period invariants along `(𝓝 1).comap j` for `bMaxAction j`.
  have hd' := (Perfectoid.mem_dPcris_iff _ (PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period
    (isPrimitiveRootSystem_periodRootSystem ℓ)) j).1 hd
  exact (Perfectoid.mem_dPcris_iff _ (PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period
    (isPrimitiveRootSystem_periodRootSystem ℓ)) j).2 <|
    (ρ'.mem_periodInvariantsFilter_iff (E := ℤ_[ℓ]) _).1 <|
      Representation.baseChange_mem_periodInvariantsFilter hf
        ((ρ.mem_periodInvariantsFilter_iff _).2 hd')

/-- **The linear Frobenius is natural**: if `V` is potentially `B_max`-admissible, a map
`f : V → W` that is equivariant at `s` and for the `g` with `j g` near `1` intertwines a linear
Frobenius of `(s, m)` on `V` with one on `W`. -/
theorem IsLinearFrob.baseChange_apply (hβ : IsLinearFrob j ρ s m β)
    {β' : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] W)} (hβ' : IsLinearFrob j ρ' s m β')
    (h : IsPotentiallyMaxAdmissible j ρ)
    (hf : ∀ᶠ g in (𝓝 1).comap j, ∀ v, f (ρ g v) = ρ' g (f v))
    (hfs : ∀ v, f (ρ s v) = ρ' s (f v)) (x : BMax ℓ ⊗[ℤ_[ℓ]] V) :
    f.baseChange (BMax ℓ) (β x) = β' (f.baseChange (BMax ℓ) x) := by
  refine LinearMap.congr_fun (f := f.baseChange (BMax ℓ) ∘ₗ β) (g := β' ∘ₗ f.baseChange (BMax ℓ))
    (LinearMap.ext_on (isPotentiallyMaxAdmissible_iff_span_eq_top.1 h) fun d hd ↦ ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hβ d hd,
    hβ' _ (baseChange_mem_potentialPeriods hf hd), baseChange_map_frobGal_apply hfs]

end Naturality

variable (j ρ) in
/-- The identity is a linear Frobenius of `(1, 0)`. -/
theorem isLinearFrob_one : IsLinearFrob j ρ 1 0 1 := fun d _ ↦ by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  rw [← periodAction_bMaxAction_apply, Representation.periodAction_one_apply, one_apply_eq_self]

section Group

variable {G : Type*} [Group G]

/-- For `t` in a group, `φ ^ n (j t) ⊗ ρ t` preserves the potential periods: it conjugates the
open subgroups near `1` into each other. -/
theorem map_frobGal_mem_potentialPeriods {j : G →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)}
    {ρ : Representation ℤ_[ℓ] G V} (t : G) (n : ℕ) {d : BMax ℓ ⊗[ℤ_[ℓ]] V}
    (hd : d ∈ potentialPeriods j ρ) :
    TensorProduct.map (frobGal ℓ n (j t)).toLinearMap (ρ t) d ∈ potentialPeriods j ρ := by
  rw [mem_potentialPeriods_iff] at hd ⊢
  -- Conjugation by `t` maps `(𝓝 1).comap j` to itself.
  have hconj : Tendsto (fun g ↦ t⁻¹ * g * t) ((𝓝 1).comap j) ((𝓝 1).comap j) := by
    have hc : Tendsto (fun x ↦ (j t)⁻¹ * x * j t) (𝓝 1) (𝓝 1) := by
      exact (by fun_prop : Continuous fun x : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ ↦
        (j t)⁻¹ * x * j t).tendsto' 1 1 (by simp)
    have hj : j ∘ (fun g ↦ t⁻¹ * g * t) = (fun x ↦ (j t)⁻¹ * x * j t) ∘ j := by
      ext1 g; simp
    exact tendsto_comap_iff.2 (hj ▸ hc.comp tendsto_comap)
  filter_upwards [hconj.eventually hd] with g hg
  calc TensorProduct.map (frobGal ℓ 0 (j g)).toLinearMap (ρ g)
        (TensorProduct.map (frobGal ℓ n (j t)).toLinearMap (ρ t) d)
      = TensorProduct.map (frobGal ℓ n (j t)).toLinearMap (ρ t)
          (TensorProduct.map (frobGal ℓ 0 (j (t⁻¹ * g * t))).toLinearMap (ρ (t⁻¹ * g * t)) d) := by
        rw [map_frobGal_map_frobGal, map_frobGal_map_frobGal, ← Module.End.mul_eq_comp,
          ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, ← map_mul, ← map_mul, zero_add,
          add_zero, show t * (t⁻¹ * g * t) = g * t by group]
    _ = _ := by rw [hg]

/-- Linear Frobenius operators compose: if `β` is one of `(s, m)` and `β'` one of `(t, n)`, then
`β * β'` is one of `(s * t, m + n)`. -/
theorem IsLinearFrob.mul {j : G →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)}
    {ρ : Representation ℤ_[ℓ] G V} {s t : G} {m n : ℕ}
    {β β' : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V)} (hβ : IsLinearFrob j ρ s m β)
    (hβ' : IsLinearFrob j ρ t n β') : IsLinearFrob j ρ (s * t) (m + n) (β * β') := fun d hd ↦ by
  rw [mul_apply_eq_comp, hβ' d hd, hβ _ (map_frobGal_mem_potentialPeriods t n hd),
    map_frobGal_map_frobGal, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]

/-- Powers of a linear Frobenius: if `β` is one of `(s, m)`, then `β ^ k` is one of
`(s ^ k, m * k)`. -/
theorem IsLinearFrob.pow {j : G →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)}
    {ρ : Representation ℤ_[ℓ] G V} {s : G} {m : ℕ}
    {β : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V)} (hβ : IsLinearFrob j ρ s m β) (k : ℕ) :
    IsLinearFrob j ρ (s ^ k) (m * k) (β ^ k) := by
  induction k with
  | zero => rw [pow_zero, mul_zero, pow_zero]; exact isLinearFrob_one j ρ
  | succ k ih => rw [pow_succ, mul_add, mul_one, pow_succ]; exact ih.mul hβ

end Group

variable {R : Type*} [Semiring R] [Module R V] [SMulCommClass R ℤ_[ℓ] V]

/-- The polynomial `P` over `R` **kills** `(s, m)`: `ρ` is potentially `B_max`-admissible, the
linear Frobenius exists, and `P`, evaluated at it with coefficients acting through `V`, vanishes on
`B_max ⊗ V`. -/
def IsKilledBy (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) (ρ : Representation ℤ_[ℓ] Γ V)
    (s : Γ) (m : ℕ) (P : Polynomial R) : Prop :=
  IsPotentiallyMaxAdmissible j ρ ∧ IsLinearFrob j ρ s m (linearFrob j ρ s m) ∧
    P.eval₂ (baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) R V) (linearFrob j ρ s m) = 0

variable {P : Polynomial R}

/-- If `P` kills `(s, m)`, then `ρ` is potentially `B_max`-admissible. -/
theorem IsKilledBy.isPotentiallyMaxAdmissible (h : IsKilledBy j ρ s m P) :
    IsPotentiallyMaxAdmissible j ρ :=
  h.1

/-- If `P` kills `(s, m)`, then `linearFrob j ρ s m` is a linear Frobenius of `(s, m)`. -/
theorem IsKilledBy.isLinearFrob (h : IsKilledBy j ρ s m P) :
    IsLinearFrob j ρ s m (linearFrob j ρ s m) :=
  h.2.1

/-- If `P` kills `(s, m)`, then `P` vanishes at `linearFrob j ρ s m`. -/
theorem IsKilledBy.eval₂_eq_zero (h : IsKilledBy j ρ s m P) :
    P.eval₂ (baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) R V) (linearFrob j ρ s m) = 0 :=
  h.2.2

/-- `P` kills `(s, m)` if `ρ` is potentially `B_max`-admissible and `P` vanishes at a linear
Frobenius of `(s, m)`. -/
theorem IsLinearFrob.isKilledBy (hβ : IsLinearFrob j ρ s m β)
    (h : IsPotentiallyMaxAdmissible j ρ)
    (hP : P.eval₂ (baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) R V) β = 0) :
    IsKilledBy j ρ s m P :=
  And.intro h (And.intro hβ.linearFrob
    ((congrArg (P.eval₂ (baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) R V))
      (hβ.linearFrob.eq h hβ)).trans hP))

/-- `P` kills `(s, m)` if and only if `ρ` is potentially `B_max`-admissible and `P` vanishes at some
linear Frobenius of `(s, m)`. -/
theorem isKilledBy_iff_exists :
    IsKilledBy j ρ s m P ↔ IsPotentiallyMaxAdmissible j ρ ∧
      ∃ β, IsLinearFrob j ρ s m β ∧ P.eval₂ (baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) R V) β = 0 :=
  Iff.intro
    (fun h ↦ And.intro h.isPotentiallyMaxAdmissible
      (Exists.intro (linearFrob j ρ s m) (And.intro h.isLinearFrob h.eval₂_eq_zero)))
    (fun h ↦ h.2.elim fun _ hβ ↦ hβ.1.isKilledBy h.1 hβ.2)

/-- A polynomial that vanishes at `1`, such as `X - 1`, kills `(1, 0)` for every potentially
`B_max`-admissible representation. -/
theorem IsPotentiallyMaxAdmissible.isKilledBy_one (h : IsPotentiallyMaxAdmissible j ρ)
    (hP : P.eval 1 = 0) : IsKilledBy j ρ 1 0 P :=
  (isLinearFrob_one j ρ).isKilledBy h (by rw [Polynomial.eval₂_at_one, hP, map_zero])

end TauCeti.GaloisRep
