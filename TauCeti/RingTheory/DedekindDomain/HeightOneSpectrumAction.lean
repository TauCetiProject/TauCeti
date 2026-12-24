/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Invariant.Basic

/-!
# Group actions on the height-one spectrum

A group `G` acting on a commutative ring `R` by ring automorphisms acts on its height-one spectrum,
the nonzero prime ideals of `R` (the finite places, when `R` is a Dedekind domain):
`σ • w` is the place whose ideal is the pointwise image `σ • w.asIdeal`, which is the preimage of
`w.asIdeal` under `σ⁻¹`. This file defines the action, available in the `Pointwise` scope like
Mathlib's pointwise action on ideals and on valuation subrings, and records its basic properties.

* The stabilizer of a place is the stabilizer of its ideal, Mathlib's decomposition group
  `MulAction.stabilizer G w.asIdeal`.
* Contraction to `A` is unchanged by the action when `R` is an `A`-algebra on which `G` acts
  `A`-linearly. When moreover `G` is finite and `A` is its ring of invariants (for instance
  `Gal(L/K)` acting on `𝓞 L` over `𝓞 K`), the orbit of a place is exactly the set of places with
  the same contraction.

## Main declarations

* `IsDedekindDomain.HeightOneSpectrum.pointwiseMulAction`: the action of `G` on the places of `R`.
* `IsDedekindDomain.HeightOneSpectrum.asIdeal_smul`, `asIdeal_smul_eq_comap`: its effect on ideals.
* `IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv_toRingEquiv`,
  `image_equivOfRingEquiv_toRingEquiv`: the action of `σ` is Mathlib's transport
  `equivOfRingEquiv` along the ring automorphism `MulSemiringAction.toRingEquiv G R σ`.
* `IsDedekindDomain.HeightOneSpectrum.stabilizer_eq_stabilizer_asIdeal`: stabilizers.
* `IsDedekindDomain.HeightOneSpectrum.multiplicity_smul`: the multiplicity of `w` in `σ • I` is
  the multiplicity of `σ⁻¹ • w` in `I`.
* `IsDedekindDomain.HeightOneSpectrum.under_smul`: contraction is invariant.
* `IsDedekindDomain.HeightOneSpectrum.mem_orbit_iff_under_asIdeal_eq`,
  `IsDedekindDomain.HeightOneSpectrum.mem_orbit_iff_under_eq`,
  `IsDedekindDomain.HeightOneSpectrum.setOf_under_asIdeal_eq_eq_orbit`,
  `IsDedekindDomain.HeightOneSpectrum.setOf_under_eq_eq_orbit`: orbits are the fibres of
  contraction.
* `IsDedekindDomain.HeightOneSpectrum.eq_of_inv_pow_smul_mem`,
  `IsDedekindDomain.HeightOneSpectrum.exists_inv_pow_smul_mem`: for `σ` generating `G` and a set
  `V` of places meeting each fibre once, on which `G` acts freely, every place above a place below
  `V` is `σ ^ i` of a place of `V` for exactly one `i < orderOf σ`.

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter I, §9.
* `setOf_under_asIdeal_eq_eq_orbit` and `setOf_under_eq_eq_orbit` follow the earlier Tau Ceti
  formalization by @weiwensangsang in Tau Ceti PR #53318.
-/

public section

open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R]

variable {G : Type*} [Group G] [MulSemiringAction G R]

/-- A group acting on a commutative ring by ring automorphisms acts on its height-one spectrum,
by the pointwise action on ideals. This is available as an instance in the `Pointwise` scope. -/
@[instance_reducible]
def pointwiseMulAction : MulAction G (HeightOneSpectrum R) where
  smul σ w := ⟨σ • w.asIdeal, inferInstance, fun h ↦ w.ne_bot <| by
    rw [← inv_smul_smul σ w.asIdeal, h]
    exact Ideal.smul_bot σ⁻¹⟩
  one_smul w := HeightOneSpectrum.ext (one_smul G w.asIdeal)
  mul_smul σ τ w := HeightOneSpectrum.ext (mul_smul σ τ w.asIdeal)

scoped[Pointwise] attribute [instance] IsDedekindDomain.HeightOneSpectrum.pointwiseMulAction

@[simp]
theorem asIdeal_smul (σ : G) (w : HeightOneSpectrum R) : (σ • w).asIdeal = σ • w.asIdeal := by
  rfl

/-- The ideal of `σ • w` is the preimage of the ideal of `w` under `σ⁻¹`. -/
theorem asIdeal_smul_eq_comap (σ : G) (w : HeightOneSpectrum R) :
    (σ • w).asIdeal = w.asIdeal.comap (MulSemiringAction.toRingHom G R σ⁻¹) :=
  Ideal.pointwise_smul_eq_comap w.asIdeal

/-- Acting on a height-one prime does not change which natural numbers it contains. -/
theorem natCast_mem_smul_iff (w : HeightOneSpectrum R) (σ : G) (n : ℕ) :
    (n : R) ∈ (σ • w).asIdeal ↔ (n : R) ∈ w.asIdeal := by
  simp only [asIdeal_smul_eq_comap, Ideal.mem_comap, map_natCast]

/-- Transporting a place along the ring automorphism `MulSemiringAction.toRingEquiv G R σ` is
acting on it by `σ`. -/
theorem equivOfRingEquiv_toRingEquiv (σ : G) (w : HeightOneSpectrum R) :
    equivOfRingEquiv (MulSemiringAction.toRingEquiv G R σ) w = σ • w := by
  have hσ : (((MulSemiringAction.toRingEquiv G R σ).symm : R ≃+* R) : R →+* R) =
      MulSemiringAction.toRingHom G R σ⁻¹ :=
    RingHom.ext fun x ↦ by
      rw [RingHom.coe_coe, MulSemiringAction.toRingEquiv_apply_symm_apply,
        MulSemiringAction.toRingHom_apply]
  refine HeightOneSpectrum.ext ?_
  -- `simp only`, not `rw`: Mathlib's `equivOfRingEquiv_apply` carries a surjectivity proof whose
  -- type mentions the coercion being rewritten, so `rw` cannot abstract it
  simp only [equivOfRingEquiv_apply, comap_asIdeal, asIdeal_smul_eq_comap, hσ]

/-- Transporting a set of places along `MulSemiringAction.toRingEquiv G R σ` is the pointwise
action of `σ` on the set. -/
theorem image_equivOfRingEquiv_toRingEquiv (σ : G) (S : Set (HeightOneSpectrum R)) :
    equivOfRingEquiv (MulSemiringAction.toRingEquiv G R σ) '' S = σ • S := by
  rw [← Set.image_smul]
  exact Set.image_congr fun w _ ↦ equivOfRingEquiv_toRingEquiv σ w

/-- The stabilizer of a place is the stabilizer of its ideal. -/
theorem stabilizer_eq_stabilizer_asIdeal (w : HeightOneSpectrum R) :
    MulAction.stabilizer G w = MulAction.stabilizer G w.asIdeal := by
  ext σ
  simp [HeightOneSpectrum.ext_iff]

/-- The multiplicity of the place `w` in the ideal `σ • I` is the multiplicity of `σ⁻¹ • w`
in `I`. -/
theorem multiplicity_smul (σ : G) (w : HeightOneSpectrum R) (I : Ideal R) :
    multiplicity w.asIdeal (σ • I) = multiplicity (σ⁻¹ • w).asIdeal I := by
  simpa using multiplicity_map_eq (MulDistribMulAction.toMulEquiv (Ideal R) σ)
    (a := (σ⁻¹ • w).asIdeal) (b := I)

variable {A : Type*} [CommRing A] [Algebra A R]

/-- For a finite group `G` acting on `R` with invariants `A`, two places of `R` lie in one orbit
exactly when their ideals have the same contraction to `A`. -/
theorem mem_orbit_iff_under_asIdeal_eq [Finite G] [SMulCommClass G A R]
    [Algebra.IsInvariant A R G] {w w' : HeightOneSpectrum R} :
    w' ∈ MulAction.orbit G w ↔ w'.asIdeal.under A = w.asIdeal.under A := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨σ, rfl⟩
    simp
  · obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A R G w.asIdeal w'.asIdeal h.symm
    exact ⟨σ, HeightOneSpectrum.ext hσ.symm⟩

/-- For a finite group `G` acting on `R` with invariants `A`, the nonzero prime ideals of `R` with
the same contraction to `A` as `w.asIdeal` form the orbit of `w` (the finite places above a finite
place, when `R = 𝓞 L` and `A = 𝓞 K` for an extension `L / K` of number fields). -/
theorem setOf_under_asIdeal_eq_eq_orbit [Finite G] [SMulCommClass G A R]
    [Algebra.IsInvariant A R G] (w : HeightOneSpectrum R) :
    {w' : HeightOneSpectrum R | w'.asIdeal.under A = w.asIdeal.under A} = MulAction.orbit G w :=
  Set.ext fun _ ↦ (mem_orbit_iff_under_asIdeal_eq (A := A) (G := G)).symm

section IsDomain

variable [IsDomain A] [IsDomain R] [Algebra.IsIntegral A R]

/-- A group acting on `R` over `A` does not change the contraction `HeightOneSpectrum.under` of a
place to `A`. -/
@[simp]
theorem under_smul [SMulCommClass G A R] (σ : G) (w : HeightOneSpectrum R) :
    (σ • w).under A = w.under A :=
  HeightOneSpectrum.ext (Ideal.under_smul A w.asIdeal σ)

/-- For a finite group `G` acting on a domain `R` with invariants `A`, two places of `R` lie in one
orbit exactly when they have the same contraction `HeightOneSpectrum.under` to `A`. -/
theorem mem_orbit_iff_under_eq [Finite G] [SMulCommClass G A R] [Algebra.IsInvariant A R G]
    {w w' : HeightOneSpectrum R} :
    w' ∈ MulAction.orbit G w ↔ w'.under A = w.under A := by
  rw [mem_orbit_iff_under_asIdeal_eq (A := A), HeightOneSpectrum.ext_iff, under_asIdeal,
    under_asIdeal]

/-- For a finite group `G` acting on a domain `R` with invariants `A`, the nonzero primes of `R`
with the same contraction `HeightOneSpectrum.under` to `A` as `w` form the orbit of `w`. -/
theorem setOf_under_eq_eq_orbit [Finite G] [SMulCommClass G A R] [Algebra.IsInvariant A R G]
    (w : HeightOneSpectrum R) :
    {w' : HeightOneSpectrum R | w'.under A = w.under A} = MulAction.orbit G w :=
  Set.ext fun _ ↦ (mem_orbit_iff_under_eq (A := A) (G := G)).symm

/-- Let `G` act freely on a set `V` of places of `R` that meets each fibre of `under A` at most
once. Then for `σ : G`, at most one `σ ^ i` with `i < orderOf σ` carries a place of `V` to `u`. -/
theorem eq_of_inv_pow_smul_mem [SMulCommClass G A R] {σ : G} {V : Set (HeightOneSpectrum R)}
    (hV_inj : Set.InjOn (under A) V) (h_free : ∀ v ∈ V, ∀ τ : G, τ • v = v → τ = 1)
    {u : HeightOneSpectrum R} {i j : ℕ} (hi : i < orderOf σ) (hj : j < orderOf σ)
    (hui : (σ ^ i)⁻¹ • u ∈ V) (huj : (σ ^ j)⁻¹ • u ∈ V) : i = j := by
  have h_eq : (σ ^ i)⁻¹ • u = (σ ^ j)⁻¹ • u := hV_inj hui huj (by rw [under_smul, under_smul])
  have h1 : ((σ ^ j)⁻¹ * σ ^ i) • ((σ ^ i)⁻¹ • u) = (σ ^ i)⁻¹ • u := by
    rw [mul_smul, smul_inv_smul, h_eq]
  have h2 := h_free _ hui _ h1
  rw [inv_mul_eq_one, pow_inj_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  exact h2.symm

/-- Let a finite group `G` act on a domain `R` with invariants `A`, and let `σ` generate `G`. Then
every place of `R` above a place below `V` is `σ ^ i` of a place of `V`, for some `i` below the
order of `σ`. -/
theorem exists_inv_pow_smul_mem [Finite G] [SMulCommClass G A R] [Algebra.IsInvariant A R G]
    {σ : G} (hgen : ∀ τ : G, τ ∈ Subgroup.zpowers σ) {V : Set (HeightOneSpectrum R)}
    {u : HeightOneSpectrum R} (hu : u.under A ∈ under A '' V) :
    ∃ i < orderOf σ, (σ ^ i)⁻¹ • u ∈ V := by
  obtain ⟨v, hv, hvu⟩ := hu
  obtain ⟨τ, hτ⟩ :=
    MulAction.mem_orbit_iff.1 ((mem_orbit_iff_under_eq (A := A) (G := G)).2 hvu.symm)
  obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hgen τ))
  refine ⟨i % orderOf σ, Nat.mod_lt _ (orderOf_pos σ), ?_⟩
  rw [pow_mod_orderOf, hi, ← hτ, inv_smul_smul]
  exact hv

end IsDomain

end IsDedekindDomain.HeightOneSpectrum
