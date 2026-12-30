/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.EigenQuotient
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.LinearFrobenius
import TauCeti.LinearAlgebra.Span.Range
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.TensorProduct.Retraction
import TauCeti.RepresentationTheory.PeriodRing.Filter.Subrepresentation
import TauCeti.RingTheory.Perfectoid.AMax.BDeRham.FixedRatio

/-!
# Functoriality of `B_max`-admissibility

Let `ρ` be a representation of a monoid `Γ` on a `ℤ_ℓ`-module `V`, read in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`
through `j : Γ →* Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. The conditions on `ρ` over `B_max` are potential and full
`B_max`-admissibility, the linear Frobenius of a pair `(s, m)` and the polynomials killing it.

* Both kinds of admissibility pass to equivariant quotients, and all the conditions pass along an
  equivariant linear equivalence `V ≃ W`. Except for full admissibility, equivariance is only
  needed for the `g` with `j g` near `1`, and at `s` where a pair `(s, m)` is involved.
* If the range of `j` is a neighbourhood of `1`, potential admissibility and the polynomials killing
  `(s, m)` pass to subrepresentations, and more generally along finitely many jointly injective
  maps, under the same equivariance. This rests on the fact that an element of the fraction field of
  `B_max` that is fixed near `1` lies in `B_max`.
* Pulling back along `φ : Γ' →* Γ` does not change the conditions that only see the `g` with `j g`
  near `1`, if the range of `φ` contains all such `g`: for instance `φ` is surjective, or the
  inclusion of the inverse image of an open subgroup. Full admissibility does not change if `φ` is
  surjective.

These are the operations by which the local conditions of Galois representations are moved between
isomorphic representations, between conjugate places and between the absolute Galois groups of two
fields.

## Main results

* `TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.of_span_range_eq_top`: potential admissibility
  descends along jointly spanning maps equivariant near `1`.
* `TauCeti.IsEigenFamily.isKilledBy_of_isLinearFrob`,
  `TauCeti.IsEigenQuotient.isKilledBy_of_isLinearFrob`: Frobenius polynomial transfer.
* `TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.of_surjective`,
  `TauCeti.GaloisRep.IsMaxAdmissible.of_surjective`: admissibility of quotients.
* `TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.of_jointly_injective`,
  `TauCeti.GaloisRep.IsKilledBy.of_jointly_injective`: potential admissibility and killing
  polynomials of subrepresentations of finite products, if the range of `j` is a neighbourhood of
  `1`, with the cases of one map `TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.of_injective` and
  `TauCeti.GaloisRep.IsKilledBy.of_injective`.
* `TauCeti.GaloisRep.IsLinearFrob.of_linearEquiv`, `TauCeti.GaloisRep.IsKilledBy.of_linearEquiv`:
  invariance under equivariant linear equivalences.
* `TauCeti.GaloisRep.isMaxAdmissible_comp_iff`,
  `TauCeti.GaloisRep.isPotentiallyMaxAdmissible_comp_iff`,
  `TauCeti.GaloisRep.isLinearFrob_comp_iff` and `TauCeti.GaloisRep.isKilledBy_comp_iff`:
  invariance under pulling back along a homomorphism.

## References

* Adapted from `New.Variety.IsEigenQuotient.isKilledBy` in `src/Lib/Shimura/Eigenspace.lean` at
  `72fead102f663d5c7a407964a13dc0cf9d977207` of https://github.com/lsernau/grh-lean.

Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
(Apache 2.0, descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC):

* `isMaxAdmissible_comp_iff` and `isPotentiallyMaxAdmissible_comp_iff` from
  `New.Period.isAdmissible_comp_iff`, `New.Period.map_nearOne` and
  `New.Period.IsPotentiallyCrystalline.comp`, and the two `of_surjective` theorems, through
  `TauCeti.Perfectoid.MaxAdmissibleAlong.of_surjective`, from
  `New.Period.IsAdmissible.periodTensorMap_mem_span_fixedPeriods`, in
  `src/Lib/PadicHodge/Crystalline/Basic.lean`;
* `IsPotentiallyMaxAdmissible.of_jointly_injective` from
  `New.Period.IsAdmissible.of_jointly_injective`, and `IsLinearFrob.of_leftInverse_pi`,
  `IsLinearFrob.of_linearEquiv`, `IsKilledBy.of_jointly_injective` and
  `IsKilledBy.of_linearEquiv` from
  `New.Period.baseChange_linearFrob` and `New.Period.IsKilledBy.of_jointly_injective`, in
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

/-- If the `f i` from potentially `B_max`-admissible representations span the target and are
  equivariant near `1`, the target is potentially `B_max`-admissible. -/
theorem IsPotentiallyMaxAdmissible.of_span_range_eq_top {ι : Type*} {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℤ_[ℓ] (U i)] {σ : ∀ i, Representation ℤ_[ℓ] Γ (U i)}
    (f : ∀ i, U i →ₗ[ℤ_[ℓ]] W) (h : ∀ i, IsPotentiallyMaxAdmissible j (σ i))
    (hf : ∀ i, ∀ᶠ g in (𝓝 1).comap j, ∀ v, f i (σ i g v) = ρ' g (f i v))
    (hspan : Submodule.span ℤ_[ℓ] (Set.range fun x : Σ i, U i ↦ f x.1 x.2) = ⊤) :
    IsPotentiallyMaxAdmissible j ρ' := by
  rw [isPotentiallyMaxAdmissible_iff_span_eq_top, eq_top_iff,
    ← TauCeti.span_one_tmul_eq_top (A := BMax ℓ) hspan, Submodule.span_le]
  rintro _ ⟨⟨i, x⟩, rfl⟩
  simp only [SetLike.mem_coe, ← LinearMap.baseChange_tmul (f i) (1 : BMax ℓ) x]
  apply Submodule.mapsTo_span (f := (f i).baseChange (BMax ℓ))
    (fun _ hx ↦ baseChange_mem_potentialPeriods (hf i) hx)
  rw [isPotentiallyMaxAdmissible_iff_span_eq_top.1 (h i)]
  exact Submodule.mem_top

/-- Potential `B_max`-admissibility passes to quotients: it is carried along a surjective linear map
that is equivariant for the `g` with `j g` near `1`. -/
theorem IsPotentiallyMaxAdmissible.of_surjective (h : IsPotentiallyMaxAdmissible j ρ)
    (f : V →ₗ[ℤ_[ℓ]] W) (hf : ∀ᶠ g in (𝓝 1).comap j, ∀ v, f (ρ g v) = ρ' g (f v))
    (hsurj : Function.Surjective f) : IsPotentiallyMaxAdmissible j ρ' := by
  apply IsPotentiallyMaxAdmissible.of_span_range_eq_top (ι := Unit) (fun _ ↦ f)
    (fun _ ↦ h) (fun _ ↦ hf)
  simp only [Set.range_sigma_eq_iUnion_range, Set.iUnion_const, Set.range_eq_univ.2 hsurj,
    Submodule.span_univ]

/-- `B_max`-admissibility passes to quotients: it is carried along an equivariant surjective linear
map. -/
theorem IsMaxAdmissible.of_surjective (h : IsMaxAdmissible j ρ) (f : V →ₗ[ℤ_[ℓ]] W)
    (hf : ∀ g v, f (ρ g v) = ρ' g (f v)) (hsurj : Function.Surjective f) :
    IsMaxAdmissible j ρ' :=
  (Perfectoid.maxAdmissible_iff_maxAdmissibleAlong_top _ _ j).2 <|
    ((Perfectoid.maxAdmissible_iff_maxAdmissibleAlong_top _ _ j).1 h).of_surjective f
      (.of_forall hf) hsurj

section Injective

/-- If the range of `j` is a neighbourhood of `1`, an element `b / c` of the fraction field of
`B_max` that is fixed by all `g` with `j g` near `1` lies in `B_max`. -/
theorem dvd_of_eventually_smul_mul_eq (hj : Set.range j ∈ 𝓝 1) {b c : BMax ℓ} (hc : c ≠ 0)
    (h : letI := bMaxAction j; ∀ᶠ g in (𝓝 1).comap j, (g • b) * c = b * (g • c)) : c ∣ b := by
  refine PadicComplexInt.dvd_of_eventually_mul_mapMonoidHom_eq
    (isPrimitiveRootSystem_periodRootSystem ℓ) hc ?_
  rw [← Filter.map_comap_of_mem hj, Filter.eventually_map]
  refine h.mono fun g hg ↦ ?_
  simp only [bMaxAction_smul_def, bMaxGaloisAction_apply] at hg
  rw [mul_comm, hg, mul_comm]

section Family

variable {κ : Type*} {W : κ → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℤ_[ℓ] (W i)]
  {τ : ∀ i, Representation ℤ_[ℓ] Γ (W i)} {f : ∀ i, V →ₗ[ℤ_[ℓ]] W i}

/-- Potential `B_max`-admissibility passes to subrepresentations of finite products: if the range of
`j` is a neighbourhood of `1`, it is carried back along finitely many jointly injective linear maps
that are equivariant for the `g` with `j g` near `1`. -/
theorem IsPotentiallyMaxAdmissible.of_jointly_injective [Finite κ] (hj : Set.range j ∈ 𝓝 1)
    (h : ∀ i, IsPotentiallyMaxAdmissible j (τ i))
    (hf : ∀ i, ∀ᶠ g in (𝓝 1).comap j, ∀ v, f i (ρ g v) = τ i g (f i v))
    (hinj : Function.Injective (LinearMap.pi f)) : IsPotentiallyMaxAdmissible j ρ := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  have : IsDomain (BMax ℓ) := BMaxAwayPeriod.isDomain (NeZero.ne (ℓ : 𝓞_ℂ_[ℓ]))
    (PadicComplexInt.ker_fontaineTheta_eq_span_xi (isPrimitiveRootSystem_periodRootSystem ℓ))
  exact (isPotentiallyMaxAdmissible_iff_periodComparisonFilter_surjective j ρ).2 <|
    Representation.periodComparisonFilter_surjective_of_jointly_injective ℚ_[ℓ]
      (fun _ _ hc ↦ dvd_of_eventually_smul_mul_eq hj hc) f hf hinj fun i ↦
      (isPotentiallyMaxAdmissible_iff_periodComparisonFilter_surjective j (τ i)).1 (h i)

variable (hf : ∀ i, ∀ᶠ g in (𝓝 1).comap j, ∀ v, f i (ρ g v) = τ i g (f i v))
  {s : Γ} (hfs : ∀ i v, f i (ρ s v) = τ i s (f i v)) {m : ℕ}
include hf hfs

/-- Let the maps `f i : V → W i` be equivariant at `s` and for the `g` with `j g` near `1`, and let
`Ψ` be a left inverse of the product of their scalar extensions to `B_max`. Then linear Frobenius
operators `β i` of `(s, m)` on the `W i` give the linear Frobenius `Ψ ∘ (β i ∘ f i)ᵢ` on `V`. -/
theorem IsLinearFrob.of_leftInverse_pi
    {Ψ : (∀ i, BMax ℓ ⊗[ℤ_[ℓ]] W i) →ₗ[BMax ℓ] BMax ℓ ⊗[ℤ_[ℓ]] V}
    (hΨ : Function.LeftInverse Ψ (LinearMap.pi fun i ↦ (f i).baseChange (BMax ℓ)))
    {β : ∀ i, Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] W i)}
    (hβ : ∀ i, IsLinearFrob j (τ i) s m (β i)) :
    IsLinearFrob j ρ s m (Ψ ∘ₗ LinearMap.pi fun i ↦ β i ∘ₗ (f i).baseChange (BMax ℓ)) := by
  refine isLinearFrob_iff.2 fun d hd ↦ ?_
  rw [LinearMap.comp_apply]
  refine (congrArg Ψ (funext fun i ↦ ?_)).trans (hΨ _)
  rw [LinearMap.pi_apply, LinearMap.pi_apply, LinearMap.comp_apply,
    isLinearFrob_iff.1 (hβ i) _ (baseChange_mem_potentialPeriods (hf i) hd),
    ← baseChange_map_frobGal_apply (hfs i)]

/-- Let `ρ` be potentially `B_max`-admissible and let `f i : V → W i` be finitely many jointly
injective linear maps, semilinear along `φ i : R → R' i` for the coefficients, and equivariant at
`s` and for the `g` with `j g` near `1`. If the image of a polynomial `P` over `R` under each `φ i`
kills `(s, m)` on `W i`, then `P` kills `(s, m)` on `V`. -/
theorem IsKilledBy.of_jointly_injective_of_isPotentiallyMaxAdmissible [Finite κ] {R : Type*}
    [Semiring R] [Module R V] [SMulCommClass R ℤ_[ℓ] V] {R' : κ → Type*} [∀ i, Semiring (R' i)]
    [∀ i, Module (R' i) (W i)] [∀ i, SMulCommClass (R' i) ℤ_[ℓ] (W i)] (φ : ∀ i, R →+* R' i)
    (hR : ∀ i (a : R) v, f i (a • v) = φ i a • f i v) (hinj : Function.Injective (LinearMap.pi f))
    (hρ : IsPotentiallyMaxAdmissible j ρ) {P : R[X]}
    (h : ∀ i, IsKilledBy j (τ i) s m (P.map (φ i))) : IsKilledBy j ρ s m P := by
  obtain ⟨Ψ, hΨ⟩ := exists_leftInverse_pi_baseChange_of_flat ℚ_[ℓ] (A := BMax ℓ) f hinj
  have hβ := IsLinearFrob.of_leftInverse_pi hf hfs hΨ fun i ↦ (h i).isLinearFrob
  refine hβ.isKilledBy hρ (eval₂_eq_zero_of_trivial_common_kernel P
    (fun i ↦ (f i).baseChange (BMax ℓ))
    (fun x hx ↦ hΨ.injective (by ext1 i; simpa using hx i))
    (fun i ↦ LinearMap.ext (hβ.baseChange_apply (h i).isLinearFrob hρ (hf i) (hfs i)))
    (fun i a ↦ ?_) fun i ↦ (h i).eval₂_eq_zero)
  rw [baseChangeToModuleEnd_apply, baseChangeToModuleEnd_apply, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_comp]
  congr 1
  ext v
  simp [hR]

/-- Let the range of `j` be a neighbourhood of `1`, and let `f i : V → W i` be finitely many jointly
injective linear maps, semilinear along `φ i : R → R' i` for the coefficients, and equivariant at
`s` and for the `g` with `j g` near `1`. If the image of a polynomial `P` over `R` under each `φ i`
kills `(s, m)` on `W i`, then `P` kills `(s, m)` on `V`. -/
theorem IsKilledBy.of_jointly_injective [Finite κ] {R : Type*} [Semiring R] [Module R V]
    [SMulCommClass R ℤ_[ℓ] V] {R' : κ → Type*} [∀ i, Semiring (R' i)] [∀ i, Module (R' i) (W i)]
    [∀ i, SMulCommClass (R' i) ℤ_[ℓ] (W i)] (φ : ∀ i, R →+* R' i)
    (hR : ∀ i (a : R) v, f i (a • v) = φ i a • f i v) (hinj : Function.Injective (LinearMap.pi f))
    (hj : Set.range j ∈ 𝓝 1) {P : R[X]} (h : ∀ i, IsKilledBy j (τ i) s m (P.map (φ i))) :
    IsKilledBy j ρ s m P :=
  .of_jointly_injective_of_isPotentiallyMaxAdmissible hf hfs φ hR hinj
    (.of_jointly_injective hj (fun i ↦ (h i).isPotentiallyMaxAdmissible) hf hinj) h

end Family

variable {f : V →ₗ[ℤ_[ℓ]] W}

/-- Potential `B_max`-admissibility passes to subrepresentations: if the range of `j` is a
neighbourhood of `1`, it is carried back along an injective linear map that is equivariant for the
`g` with `j g` near `1`. -/
theorem IsPotentiallyMaxAdmissible.of_injective (hj : Set.range j ∈ 𝓝 1)
    (h : IsPotentiallyMaxAdmissible j ρ')
    (hf : ∀ᶠ g in (𝓝 1).comap j, ∀ v, f (ρ g v) = ρ' g (f v)) (hinj : Function.Injective f) :
    IsPotentiallyMaxAdmissible j ρ :=
  .of_jointly_injective (κ := Unit) hj (fun _ ↦ h) (fun _ ↦ hf) fun _ _ hxy ↦
    hinj (by simpa using congrFun hxy ())

variable (hf : ∀ᶠ g in (𝓝 1).comap j, ∀ v, f (ρ g v) = ρ' g (f v))
  {s : Γ} (hfs : ∀ v, f (ρ s v) = ρ' s (f v)) {m : ℕ}
include hf hfs

/-- Let `f : V → W` be equivariant at `s` and for the `g` with `j g` near `1`, and let `Ψ` be a left
inverse of its scalar extension to `B_max`. Then a linear Frobenius `β` of `(s, m)` on `W` gives
the linear Frobenius `Ψ ∘ β ∘ f` on `V`. -/
theorem IsLinearFrob.of_leftInverse {Ψ : BMax ℓ ⊗[ℤ_[ℓ]] W →ₗ[BMax ℓ] BMax ℓ ⊗[ℤ_[ℓ]] V}
    (hΨ : Function.LeftInverse Ψ (f.baseChange (BMax ℓ)))
    {β : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] W)} (hβ : IsLinearFrob j ρ' s m β) :
    IsLinearFrob j ρ s m (Ψ ∘ₗ β ∘ₗ f.baseChange (BMax ℓ)) := by
  have h := IsLinearFrob.of_leftInverse_pi (κ := Unit) (W := fun _ ↦ W) (τ := fun _ ↦ ρ')
    (f := fun _ ↦ f) (Ψ := Ψ ∘ₗ LinearMap.proj ()) (fun _ ↦ hf) (fun _ ↦ hfs)
    (fun x ↦ by simpa using hΨ x) fun _ ↦ hβ
  rwa [LinearMap.comp_assoc, LinearMap.proj_pi] at h

/-- Let `ρ` be potentially `B_max`-admissible and let `f : V → W` be an injective linear map that
commutes with the coefficients `R` and is equivariant at `s` and for the `g` with `j g` near `1`.
Then a polynomial over `R` that kills `(s, m)` on `W` kills it on `V`. -/
theorem IsKilledBy.of_injective_of_isPotentiallyMaxAdmissible {R : Type*} [Semiring R] [Module R V]
    [SMulCommClass R ℤ_[ℓ] V] [Module R W] [SMulCommClass R ℤ_[ℓ] W]
    (hR : ∀ (a : R) v, f (a • v) = a • f v) (hinj : Function.Injective f)
    (hρ : IsPotentiallyMaxAdmissible j ρ) {P : R[X]} (h : IsKilledBy j ρ' s m P) :
    IsKilledBy j ρ s m P :=
  .of_jointly_injective_of_isPotentiallyMaxAdmissible (κ := Unit) (fun _ ↦ hf) (fun _ ↦ hfs)
    (fun _ ↦ RingHom.id R) (fun _ ↦ hR)
    (fun _ _ hxy ↦ hinj (by simpa using congrFun hxy ())) hρ
    fun _ ↦ by rwa [Polynomial.map_id]

/-- Let the range of `j` be a neighbourhood of `1`. An injective linear map that commutes with the
coefficients `R` and is equivariant at `s` and for the `g` with `j g` near `1` carries back the
polynomials over `R` killing `(s, m)`. -/
theorem IsKilledBy.of_injective {R : Type*} [Semiring R] [Module R V] [SMulCommClass R ℤ_[ℓ] V]
    [Module R W] [SMulCommClass R ℤ_[ℓ] W] (hR : ∀ (a : R) v, f (a • v) = a • f v)
    (hinj : Function.Injective f) (hj : Set.range j ∈ 𝓝 1) {P : R[X]}
    (h : IsKilledBy j ρ' s m P) : IsKilledBy j ρ s m P :=
  h.of_injective_of_isPotentiallyMaxAdmissible hf hfs hR hinj
    (h.isPotentiallyMaxAdmissible.of_injective hj hf hinj)

end Injective

section Equiv

variable (e : V ≃ₗ[ℤ_[ℓ]] W) (he : ∀ᶠ g in (𝓝 1).comap j, ∀ v, e (ρ g v) = ρ' g (e v))
  {s : Γ} (hs : ∀ v, e (ρ s v) = ρ' s (e v)) {m : ℕ}
include he hs

/-- A linear equivalence that is equivariant at `s` and for the `g` with `j g` near `1` carries a
linear Frobenius of `(s, m)` to its conjugate. -/
theorem IsLinearFrob.of_linearEquiv {β : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V)}
    (hβ : IsLinearFrob j ρ s m β) :
    IsLinearFrob j ρ' s m ((e : V →ₗ[ℤ_[ℓ]] W).baseChange (BMax ℓ) ∘ₗ β ∘ₗ
      (e.symm : W →ₗ[ℤ_[ℓ]] V).baseChange (BMax ℓ)) :=
  hβ.of_leftInverse (f := (e.symm : W →ₗ[ℤ_[ℓ]] V))
    (he.mono fun _ hg ↦ Function.Semiconj.inverse_left hg e.left_inv e.right_inv)
    (Function.Semiconj.inverse_left hs e.left_inv e.right_inv) fun x ↦ by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      simp

/-- A linear equivalence that commutes with the coefficients `R` and is equivariant at `s` and for
the `g` with `j g` near `1` preserves the polynomials over `R` killing `(s, m)`. -/
theorem IsKilledBy.of_linearEquiv {R : Type*} [Semiring R] [Module R V] [SMulCommClass R ℤ_[ℓ] V]
    [Module R W] [SMulCommClass R ℤ_[ℓ] W] (hR : ∀ (a : R) v, e (a • v) = a • e v) {P : R[X]}
    (h : IsKilledBy j ρ s m P) : IsKilledBy j ρ' s m P :=
  h.of_injective_of_isPotentiallyMaxAdmissible (f := (e.symm : W →ₗ[ℤ_[ℓ]] V))
    (he.mono fun _ hg ↦ Function.Semiconj.inverse_left hg e.left_inv e.right_inv)
    (Function.Semiconj.inverse_left hs e.left_inv e.right_inv)
    (fun a ↦ Function.Semiconj.inverse_left (hR a) e.left_inv e.right_inv) e.symm.injective
    (h.isPotentiallyMaxAdmissible.of_surjective (e : V →ₗ[ℤ_[ℓ]] W) he e.surjective)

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

namespace TauCeti

open GaloisRep Perfectoid TensorProduct Polynomial _root_.Module Filter
open scoped TauCeti.Perfectoid.ACris

variable {p : ℕ} [Fact p.Prime] {Γ ι S κ : Type*} [Monoid Γ] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℤ_[p] (V i)] [∀ i, Module ℚ_[p] (V i)]
  [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (V i)]
  {Q : Type*} [AddCommGroup Q] [Module ℤ_[p] Q] [Module ℚ_[p] Q] [Module (PadicAlgCl p) Q]
  [IsScalarTower ℚ_[p] (PadicAlgCl p) Q]
  [IsScalarTower ℤ_[p] (PadicAlgCl p) Q]
  {ρ : ∀ i, Representation ℚ_[p] Γ (V i)} {r : Representation (PadicAlgCl p) Γ Q}
  {T : ∀ i, S → End ℚ_[p] (V i)} {θ : S → PadicAlgCl p} {F : ∀ i, V i →ₗ[ℚ_[p]] Q}
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {g : Γ} {f : ℕ}
  {β : ∀ i, End (BMax p) (BMax p ⊗[ℤ_[p]] V i)} {βQ : End (BMax p) (BMax p ⊗[ℤ_[p]] Q)}
  {indices : Finset κ} {m : κ → ℤ} {t : κ → S} {d : κ → ℕ}
  (hρ : ∀ i, IsPotentiallyMaxAdmissible j ((ρ i).restrictScalars ℤ_[p]))
  (hβ : ∀ i, IsLinearFrob j ((ρ i).restrictScalars ℤ_[p]) g f (β i))
  (hβQ : IsLinearFrob j (r.restrictScalars ℤ_[p]) g f βQ)
  (hrel : ∀ i, ∑ k ∈ indices,
    (m k • ((T i (t k)).restrictScalars ℤ_[p])).baseChange (BMax p) * β i ^ d k = 0)

include hρ hβ hβQ hrel

/-- For a spanning eigenfamily from potentially `B_max`-admissible sources with linear Frobenius
on the sources and target at a common pair, a vanishing weighted sum of the `T i (t k)` composed
with Frobenius powers gives a polynomial killing target Frobenius. -/
theorem IsEigenFamily.isKilledBy_of_isLinearFrob (h : IsEigenFamily ρ T θ r F)
    (hspan : Submodule.span (PadicAlgCl p) (Set.range fun x : Σ i, V i ↦ F x.1 x.2) = ⊤) :
    IsKilledBy j (r.restrictScalars ℤ_[p]) g f
      (∑ k ∈ indices, C ((m k : PadicAlgCl p) * θ (t k)) * X ^ d k) := by
  have : IsScalarTower ℤ_[p] ℚ_[p] Q := IsScalarTower.to₁₂₄ ℤ_[p] ℚ_[p] (PadicAlgCl p) Q
  let maps (c : PadicAlgCl p) (i : ι) : V i →ₗ[ℤ_[p]] Q := (c • F i).restrictScalars ℤ_[p]
  have hequiv (c : PadicAlgCl p) (i : ι) (s : Γ) (x : V i) :
      maps c i ((ρ i).restrictScalars ℤ_[p] s x) = r.restrictScalars ℤ_[p] s (maps c i x) := by
    simp only [maps, Representation.restrictScalars_apply, LinearMap.restrictScalars_apply,
      LinearMap.smul_apply, h.map_apply, map_smul]
  have htensor (c : PadicAlgCl p) (i : ι) (x : V i) :
      (maps c i).baseChange (BMax p) (1 ⊗ₜ[ℤ_[p]] x) =
        (1 : BMax p) ⊗ₜ[ℤ_[p]] (c • F i x) := by
    simp only [LinearMap.baseChange_tmul, maps, LinearMap.restrictScalars_apply,
      LinearMap.smul_apply]
  have hspanR := Submodule.span_range_smul_eq_top_of_span_range_eq_top (R := ℤ_[p])
    (S := PadicAlgCl p) (fun i (x : V i) ↦ F i x) hspan
  have hQ := IsPotentiallyMaxAdmissible.of_span_range_eq_top (ρ' := r.restrictScalars ℤ_[p])
    (fun a : PadicAlgCl p × ι ↦ maps a.1 a.2) (fun a ↦ hρ a.2)
    (fun a ↦ Eventually.of_forall (hequiv a.1 a.2)) (by
      simpa only [maps, LinearMap.restrictScalars_apply, LinearMap.smul_apply] using hspanR)
  refine hβQ.isKilledBy hQ (LinearMap.ext_on_range (span_one_tmul_eq_top (A := BMax p) hspanR) ?_)
  rintro ⟨⟨c, i⟩, x⟩
  have hcoeff (k : κ) (y : BMax p ⊗[ℤ_[p]] V i) :
      baseChangeToModuleEnd ℤ_[p] (BMax p) (PadicAlgCl p) Q ((m k : PadicAlgCl p) * θ (t k))
          ((maps c i).baseChange (BMax p) y) =
        (maps c i).baseChange (BMax p)
          ((m k • ((T i (t k)).restrictScalars ℤ_[p])).baseChange (BMax p) y) := by
    have hm : DistribSMul.toLinearMap ℤ_[p] Q ((m k : PadicAlgCl p) * θ (t k)) ∘ₗ maps c i =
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


/-- If the sources of an eigenquotient are potentially `B_max`-admissible and both the sources and
the quotient have linear Frobenius at a common pair, a vanishing weighted sum of the source Hecke
operators composed with Frobenius powers gives a polynomial killing the quotient Frobenius. -/
theorem IsEigenQuotient.isKilledBy_of_isLinearFrob (h : IsEigenQuotient ρ T θ r F) :
    IsKilledBy j (r.restrictScalars ℤ_[p]) g f
      (∑ k ∈ indices, C ((m k : PadicAlgCl p) * θ (t k)) * X ^ d k) :=
  h.toIsEigenFamily.isKilledBy_of_isLinearFrob hρ hβ hβQ hrel h.span_range_sigma_eq_top

end TauCeti
