/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units

/-!
# Homomorphisms on the finite ideles as products of local factors

Let `θ` be a homomorphism with open kernel on the finite ideles `𝔸ᶠ[R, K]ˣ` of a Dedekind domain
`R` with fraction field `K`. Its kernel contains the integral units that are `1` at the places of
some finite set. Hence, if `θ` kills the local units at every place outside a finite set `S₀`,
`θ x` is the product over all places `v` of `θ` at the idele concentrated at `v` with
component `x_v`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.exists_finite_forall_map_eq_one`: an open kernel contains the
  integral units that are `1` on some finite set of places.
* `IsDedekindDomain.FiniteAdeleRing.map_eq_one_of_mem_integralUnits_of_isOpen_ker`: if `θ` also
  kills the local units outside `S`, it kills the integral units that are `1` on `S`.
* `IsDedekindDomain.FiniteAdeleRing.finprod_map_unitsOfAdicCompletion_unitsProj_of_finset`: the
  product formula `∏ᶠ v, θ (x_v) = θ x`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **An open kernel contains the integral units that are `1` near finitely many places.** If a
homomorphism `θ` on the finite ideles has open kernel, there is a finite set `I` of places such
that `θ` kills every integral unit whose components at the places of `I` are `1`. -/
theorem exists_finite_forall_map_eq_one {M : Type*} [MulOneClass M] {θ : 𝔸ᶠ[R, K]ˣ →* M}
    (hθ : IsOpen (θ.ker : Set 𝔸ᶠ[R, K]ˣ)) :
    ∃ I : Set (HeightOneSpectrum R), I.Finite ∧ ∀ z ∈ integralUnits R K,
      (∀ v ∈ I, unitsProj K v z = 1) → θ z = 1 := by
  -- In the restricted product of the `K_vˣ`, the kernel is a neighbourhood of `1`.
  let e := unitsContinuousMulEquiv R K
  let A : ∀ v : HeightOneSpectrum R, Set (v.adicCompletion K)ˣ :=
    fun v ↦ ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ)
  have hAopen (v : HeightOneSpectrum R) : IsOpen (A v) := isOpen_units_adicCompletionIntegers R K v
  let one' : ∀ v, A v := fun v ↦ ⟨1, one_mem _⟩
  have hone : RestrictedProduct.structureMap _ A Filter.cofinite one' = e 1 := by
    rw [map_one]
    rfl
  have hV : (e.symm ⁻¹' (θ.ker : Set 𝔸ᶠ[R, K]ˣ)) ∈
      nhds (RestrictedProduct.structureMap _ A Filter.cofinite one') := by
    rw [hone]
    exact (hθ.preimage e.symm.continuous).mem_nhds (by simp)
  rw [RestrictedProduct.nhds_eq_map_structureMap hAopen, Filter.mem_map, nhds_pi,
    Filter.mem_pi] at hV
  obtain ⟨I, hI, t, ht, hIt⟩ := hV
  refine ⟨I, hI, fun z hz hzI ↦ ?_⟩
  have hzA (v : HeightOneSpectrum R) : unitsProj K v z ∈ A v := by
    have h1 := mem_integralUnits_iff.mp hz v
    rw [← coe_unitsProj_apply] at h1
    refine (Submonoid.mem_units_iff _ _).mpr ⟨?_, ?_⟩
    · change _ ∈ v.adicCompletionIntegers K
      rw [mem_adicCompletionIntegers]
      exact h1.le
    · change _ ∈ v.adicCompletionIntegers K
      rw [mem_adicCompletionIntegers, Units.val_inv_eq_inv_val, map_inv₀, h1, inv_one]
  let w : ∀ v, A v := fun v ↦ ⟨unitsProj K v z, hzA v⟩
  have hw : w ∈ I.pi t := fun v hv ↦ by
    have : w v = one' v := Subtype.ext (hzI v hv)
    rw [this]
    exact mem_of_mem_nhds (ht v)
  have hez : e.symm (RestrictedProduct.structureMap _ A Filter.cofinite w) = z := by
    apply e.injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    ext1 v
    apply Units.ext
    rw [coe_unitsContinuousMulEquiv_apply, ← coe_unitsProj_apply]
    rfl
  have := hIt hw
  simp only [Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker] at this
  rwa [hez] at this

/-- A homomorphism with open kernel on the finite ideles that kills the local units at every place
outside `S` kills the everywhere-integral units whose components at `S` are `1`. -/
theorem map_eq_one_of_mem_integralUnits_of_isOpen_ker {M : Type*} [CommMonoid M]
    {θ : 𝔸ᶠ[R, K]ˣ →* M} (hθ : IsOpen (θ.ker : Set 𝔸ᶠ[R, K]ˣ)) {S : Set (HeightOneSpectrum R)}
    (hloc : ∀ v ∉ S, ∀ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = 1 →
      θ (unitsOfAdicCompletion K v u) = 1)
    {x : 𝔸ᶠ[R, K]ˣ} (hx : x ∈ integralUnits R K) (hxS : ∀ v ∈ S, unitsProj K v x = 1) :
    θ x = 1 := by
  classical
  obtain ⟨I, hI, hIθ⟩ := exists_finite_forall_map_eq_one hθ
  -- Split off the components of `x` at the places of `I` outside `S`.
  set y : 𝔸ᶠ[R, K]ˣ := ∏ v ∈ hI.toFinset.filter (· ∉ S), unitsOfAdicCompletion K v (unitsProj K v x)
  have hy : θ y = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun v hv ↦ hloc v (Finset.mem_filter.mp hv).2 _ ?_
    rw [coe_unitsProj_apply]
    exact mem_integralUnits_iff.mp hx v
  set z := y⁻¹ * x with hz
  have hzI (v : HeightOneSpectrum R) (hv : v ∈ I) : unitsProj K v z = 1 := by
    rw [hz, map_mul, map_inv, unitsProj_prod_unitsOfAdicCompletion]
    by_cases hvS : v ∈ S
    · simp [hvS, hxS v hvS]
    · simp [hvS, hI.mem_toFinset.mpr hv]
  have hzv : z ∈ integralUnits R K := mem_integralUnits_iff.mpr fun v ↦ by
    rw [← coe_unitsProj_apply, hz, map_mul, map_inv, unitsProj_prod_unitsOfAdicCompletion]
    split_ifs <;> simp [mem_integralUnits_iff.mp hx v]
  have hxyz : x = y * z := by rw [hz, mul_inv_cancel_left]
  rw [hxyz, map_mul, hy, hIθ z hzv hzI, one_mul]

/-- **A homomorphism on the finite ideles is the product of its local factors**, when it kills the
local units outside a finite set `S₀` of places. -/
theorem finprod_map_unitsOfAdicCompletion_unitsProj_of_finset {M : Type*} [CommGroup M]
    {θ : 𝔸ᶠ[R, K]ˣ →* M} (hθ : IsOpen (θ.ker : Set 𝔸ᶠ[R, K]ˣ)) (S₀ : Finset (HeightOneSpectrum R))
    (hloc : ∀ v ∉ S₀, ∀ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = 1 →
      θ (unitsOfAdicCompletion K v u) = 1) (x : 𝔸ᶠ[R, K]ˣ) :
    ∏ᶠ v, θ (unitsOfAdicCompletion K v (unitsProj K v x)) = θ x := by
  classical
  have hfin := eventually_valued_coe_units_apply_eq_one x
  set S := S₀ ∪ (Filter.eventually_cofinite.mp hfin).toFinset
  have hS (v) : v ∈ S ↔ v ∈ S₀ ∨ Valued.v ((x : 𝔸ᶠ[R, K]) v) ≠ 1 := by simp [S]
  have hsupp : Function.mulSupport
      (fun v ↦ θ (unitsOfAdicCompletion K v (unitsProj K v x))) ⊆ S := by
    intro v hv
    by_contra h
    rw [Finset.mem_coe, hS, not_or, not_not] at h
    exact hv (hloc v h.1 _ (by rw [coe_unitsProj_apply]; exact h.2))
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, ← map_prod]
  set y := ∏ v ∈ S, unitsOfAdicCompletion K v (unitsProj K v x)
  have hyx : θ (y⁻¹ * x) = 1 := by
    refine map_eq_one_of_mem_integralUnits_of_isOpen_ker hθ (S := S)
      (fun v hv u hu ↦ hloc v (fun h ↦ hv ((hS v).mpr (Or.inl h))) u hu)
      (mem_integralUnits_iff.mpr fun v ↦ ?_) fun v hv ↦ ?_
    · rw [← coe_unitsProj_apply, map_mul, map_inv, unitsProj_prod_unitsOfAdicCompletion]
      split_ifs with hv
      · simp
      · have h := mt (hS v).mpr hv
        rw [not_or, not_not] at h
        simpa [coe_unitsProj_apply] using h.2
    · rw [map_mul, map_inv, unitsProj_prod_unitsOfAdicCompletion]
      simp [Finset.mem_coe.mp hv]
  rw [map_mul, map_inv, inv_mul_eq_one] at hyx
  exact hyx

end IsDedekindDomain.FiniteAdeleRing
