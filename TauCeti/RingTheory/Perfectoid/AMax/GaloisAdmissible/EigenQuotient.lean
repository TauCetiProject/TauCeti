/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.EigenQuotient
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Functoriality

import TauCeti.LinearAlgebra.Span.Range
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Frobenius polynomial relations on eigenquotients

Let the maps of an eigenfamily into `Q` span `Q` over the coefficient ring `L`. Suppose the source
representations are potentially `B_max`-admissible and there are linear Frobenius operators at a
common pair on the sources and target. A relation between the base changes of the operators
`T i s` and powers of source Frobenius gives a polynomial killing target Frobenius, with `T i s`
replaced by the eigenvalue `θ s`. This produces the polynomial relation on the eigenquotient from
relations on its source representations.

## Main results

* `TauCeti.IsEigenFamily.isKilledBy_of_isLinearFrob`: transfer of Frobenius polynomial relations
  through an eigenfamily whose images span the target.
* `TauCeti.IsEigenQuotient.isKilledBy_of_isLinearFrob`: transfer to an eigenquotient.

## References

* Adapted from `New.Variety.IsEigenQuotient.isKilledBy` in `src/Lib/Shimura/Eigenspace.lean` at
  `72fead102f663d5c7a407964a13dc0cf9d977207` of https://github.com/lsernau/grh-lean.
-/

public section

noncomputable section

namespace TauCeti

open GaloisRep Perfectoid TensorProduct Polynomial _root_.Module Filter
open scoped TauCeti.Perfectoid.ACris TauCeti.GaloisRep.PeriodBase

variable {p : ℕ} [Fact p.Prime] {Γ ι S κ K L : Type*} [Monoid Γ]
  [CommSemiring K] [CommRing L] [Algebra ℤ_[p] K] [Algebra K L] [Algebra ℤ_[p] L]
  [IsScalarTower ℤ_[p] K L] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℤ_[p] (V i)] [∀ i, Module K (V i)] [∀ i, IsScalarTower ℤ_[p] K (V i)]
  {Q : Type*} [AddCommGroup Q] [Module ℤ_[p] Q] [Module K Q] [Module L Q]
  [IsScalarTower K L Q] [IsScalarTower ℤ_[p] L Q]
  {ρ : ∀ i, Representation K Γ (V i)} {r : Representation L Γ Q}
  {T : ∀ i, S → End K (V i)} {θ : S → L} {F : ∀ i, V i →ₗ[K] Q}
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {g : Γ} {f : ℕ}
  {β : ∀ i, End (BMax p) (BMax p ⊗[ℤ_[p]] V i)} {βQ : End (BMax p) (BMax p ⊗[ℤ_[p]] Q)}
  {indices : Finset κ} {m : κ → ℤ} {t : κ → S} {d : κ → ℕ}
  (hρ : ∀ i, IsPotentiallyMaxAdmissible j ((ρ i).restrictScalars ℤ_[p]))
  (hβ : ∀ i, IsLinearFrob j ((ρ i).restrictScalars ℤ_[p]) g f (β i))
  (hβQ : IsLinearFrob j (r.restrictScalars ℤ_[p]) g f βQ)
  (hrel : ∀ i, ∑ k ∈ indices,
    (m k • ((T i (t k)).restrictScalars ℤ_[p])).baseChange (BMax p) * β i ^ d k = 0)

include hρ hβ hβQ hrel

/-- Suppose a spanning eigenfamily has potentially `B_max`-admissible sources and linear
Frobenius at a common pair `(g, f)` on its sources and target. If the signed weighted sum
`∑ k ∈ indices, m k • T i (t k) * β i ^ d k` vanishes on each source after base change to `B_max`,
then `∑ k ∈ indices, C ((m k : L) * θ (t k)) * X ^ d k` kills `(g, f)` on the target. -/
theorem IsEigenFamily.isKilledBy_of_isLinearFrob (h : IsEigenFamily ρ T θ r F)
    (hspan : Submodule.span L (Set.range fun x : Σ i, V i ↦ F x.1 x.2) = ⊤) :
    IsKilledBy j (r.restrictScalars ℤ_[p]) g f
      (∑ k ∈ indices, C ((m k : L) * θ (t k)) * X ^ d k) := by
  have : IsScalarTower ℤ_[p] K Q := IsScalarTower.to₁₂₄ ℤ_[p] K L Q
  let maps (c : L) (i : ι) : V i →ₗ[ℤ_[p]] Q := (c • F i).restrictScalars ℤ_[p]
  have hequiv (c : L) (i : ι) (s : Γ) (x : V i) :
      maps c i ((ρ i).restrictScalars ℤ_[p] s x) = r.restrictScalars ℤ_[p] s (maps c i x) := by
    simp only [maps, Representation.restrictScalars_apply, LinearMap.restrictScalars_apply,
      LinearMap.smul_apply, h.map_apply, map_smul]
  have htensor (c : L) (i : ι) (x : V i) :
      (maps c i).baseChange (BMax p) (1 ⊗ₜ[ℤ_[p]] x) =
        (1 : BMax p) ⊗ₜ[ℤ_[p]] (c • F i x) := by
    simp only [LinearMap.baseChange_tmul, maps, LinearMap.restrictScalars_apply,
      LinearMap.smul_apply]
  have hspanR := Submodule.span_range_smul_eq_top_of_span_range_eq_top (R := ℤ_[p])
    (S := L) (fun i (x : V i) ↦ F i x) hspan
  have hQ := IsPotentiallyMaxAdmissible.of_span_range_eq_top (ρ' := r.restrictScalars ℤ_[p])
    (fun a : L × ι ↦ maps a.1 a.2) (fun a ↦ hρ a.2)
    (fun a ↦ Eventually.of_forall (hequiv a.1 a.2)) (by
      rw [← Set.range_sigma_eq_iUnion_range
        (fun x : Σ a : L × ι, V a.2 ↦ maps x.1.1 x.1.2 x.2)]
      simpa only [maps, LinearMap.restrictScalars_apply, LinearMap.smul_apply] using hspanR)
  refine hβQ.isKilledBy hQ (LinearMap.ext_on_range (span_one_tmul_eq_top (A := BMax p) hspanR) ?_)
  rintro ⟨⟨c, i⟩, x⟩
  have hcoeff (k : κ) (y : BMax p ⊗[ℤ_[p]] V i) :
      baseChangeToModuleEnd ℤ_[p] (BMax p) L Q ((m k : L) * θ (t k))
          ((maps c i).baseChange (BMax p) y) =
        (maps c i).baseChange (BMax p)
          ((m k • ((T i (t k)).restrictScalars ℤ_[p])).baseChange (BMax p) y) := by
    have hm : DistribSMul.toLinearMap ℤ_[p] Q ((m k : L) * θ (t k)) ∘ₗ maps c i =
        maps c i ∘ₗ (m k • ((T i (t k)).restrictScalars ℤ_[p])) := by
      ext z
      simp only [maps, LinearMap.comp_apply, DistribSMul.toLinearMap_apply,
        LinearMap.restrictScalars_apply, LinearMap.smul_apply, map_zsmul, h.map_eigen,
        mul_smul, Int.cast_smul_eq_zsmul, smul_comm c (θ (t k))]
    simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply, baseChangeToModuleEnd_apply]
      using LinearMap.congr_fun (congrArg (LinearMap.baseChange (BMax p)) hm) y
  have hcomm : Function.Semiconj ((maps c i).baseChange (BMax p)) (β i) βQ :=
    (hβ i).baseChange_apply hβQ (hρ i) (Eventually.of_forall (hequiv c i)) (hequiv c i g)
  have hfrob (n : ℕ) (y : BMax p ⊗[ℤ_[p]] V i) := hcomm.iterate_right n y
  have hrel_apply := LinearMap.congr_fun (hrel i) ((1 : BMax p) ⊗ₜ[ℤ_[p]] x)
  rw [LinearMap.zero_apply] at hrel_apply
  simp only [← htensor c i x, LinearMap.zero_apply]
  rw [← map_zero ((maps c i).baseChange (BMax p)), ← hrel_apply]
  simp only [eval₂_finsetSum, C_mul_X_pow_eq_monomial, eval₂_monomial, LinearMap.sum_apply,
    mul_apply_eq_comp, pow_apply_eq_iterate, ← hfrob, hcoeff, map_sum]

/-- Suppose the sources of an eigenquotient are potentially `B_max`-admissible and the sources and
quotient have linear Frobenius at a common pair `(g, f)`. If the signed weighted sum
`∑ k ∈ indices, m k • T i (t k) * β i ^ d k` vanishes on each source after base change to `B_max`,
then `∑ k ∈ indices, C ((m k : L) * θ (t k)) * X ^ d k` kills `(g, f)` on the eigenquotient. -/
theorem IsEigenQuotient.isKilledBy_of_isLinearFrob (h : IsEigenQuotient ρ T θ r F) :
    IsKilledBy j (r.restrictScalars ℤ_[p]) g f
      (∑ k ∈ indices, C ((m k : L) * θ (t k)) * X ^ d k) :=
  h.toIsEigenFamily.isKilledBy_of_isLinearFrob hρ hβ hβQ hrel h.span_range_sigma_eq_top

end TauCeti
