/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Subst.Subring

/-!
# Subrings of multivariate power series in a family of generators

Let `𝒪` be a subring of a commutative ring `K` and let `a : σ → MvPowerSeries τ K` be a family
that can be substituted. The **substitution subring** `MvPowerSeries.substSubring 𝒪 a ha`
(written informally as `𝒪⟦a⟧`) is the image of `MvPowerSeries σ 𝒪` under
`G ↦ (G.map 𝒪.subtype).subst a`: the series `G(a_1, …, a_k)` with coefficients of `G` in `𝒪`. It is
the multivariate analogue of `PowerSeries.substSubring`.

* `MvPowerSeries.C_mem_substSubring`, `MvPowerSeries.smul_mem_substSubring`: `𝒪⟦a⟧` contains the
  constants from `𝒪` and is closed under multiplication by them.
* `MvPowerSeries.constantCoeff_mem_of_mem_substSubring`: if every `a i` has constant term zero,
  every element of `𝒪⟦a⟧` has constant term in `𝒪`.
* `MvPowerSeries.exists_mul_eq_one_of_mem_substSubring`: an element of `𝒪⟦a⟧` whose constant term
  is a unit of `𝒪` is invertible in `𝒪⟦a⟧`.
* `MvPowerSeries.powerSeries_subst_mem_substSubring`: if `a i = y(L)` for a one-variable series `y`
  and some `L`, then `v(L) ∈ 𝒪⟦a⟧` for every `v ∈ 𝒪⟦y⟧`.
* `MvPowerSeries.hasSubst_subst_X`: for `y` without constant term, the family `y(X_i)` over a
  finite index type can be substituted.

## References

* Ported from `New.CMLattice.multiSeriesRing`, `New.CMLattice.mem_multiSeriesRing_iff`,
  `New.CMLattice.C_mem_multiSeriesRing`, `New.CMLattice.smul_mem_multiSeriesRing`,
  `New.CMLattice.norm_constantCoeff_le_of_mem_multiSeriesRing`,
  `New.CMLattice.exists_mul_eq_one_of_mem_multiSeriesRing` and
  `New.CMLattice.subst_mem_multiSeriesRing` in `src/Lib/CM/Integrality/LogTheta.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), generalized from the series `y(μ_i z)` of a
  CM lattice over the integers of `ℂ_p` to any substitutable family over any subring.
-/

public section

namespace MvPowerSeries

variable {σ τ K : Type*} [CommRing K] {𝒪 : Subring K} {a : σ → MvPowerSeries τ K}

/-- The subring `𝒪⟦a⟧` of the series `G(a)` with `G` a power series in the variables `σ` with
coefficients in `𝒪`, for a family `a` of power series that can be substituted. -/
noncomputable def substSubring (𝒪 : Subring K) (a : σ → MvPowerSeries τ K) (ha : HasSubst a) :
    Subring (MvPowerSeries τ K) :=
  ((substAlgHom ha).toRingHom.comp (map 𝒪.subtype)).range

/-- Unfolding lemma for `MvPowerSeries.substSubring`. -/
theorem substSubring_def (𝒪 : Subring K) (a : σ → MvPowerSeries τ K) (ha : HasSubst a) :
    substSubring 𝒪 a ha = ((substAlgHom ha).toRingHom.comp (map 𝒪.subtype)).range :=
  (rfl)

/-- Membership in `MvPowerSeries.substSubring 𝒪 a ha`. -/
theorem mem_substSubring_iff {ha : HasSubst a} {f : MvPowerSeries τ K} :
    f ∈ substSubring 𝒪 a ha ↔ ∃ G : MvPowerSeries σ 𝒪, (G.map 𝒪.subtype).subst a = f := by
  simp [substSubring_def, coe_substAlgHom]

/-- Each generator `a i` belongs to `MvPowerSeries.substSubring 𝒪 a ha`. -/
theorem apply_mem_substSubring (𝒪 : Subring K) (ha : HasSubst a) (i : σ) :
    a i ∈ substSubring 𝒪 a ha :=
  mem_substSubring_iff.2 ⟨X i, by rw [map_X, subst_X ha]⟩

/-- A constant series `C c` with `c ∈ 𝒪` belongs to `MvPowerSeries.substSubring 𝒪 a ha`. -/
theorem C_mem_substSubring {ha : HasSubst a} {c : K} (hc : c ∈ 𝒪) :
    C c ∈ substSubring 𝒪 a ha :=
  mem_substSubring_iff.2 ⟨C ⟨c, hc⟩, by rw [map_C, subst_C, Subring.subtype_apply]⟩

/-- `MvPowerSeries.substSubring 𝒪 a ha` is closed under multiplication by elements of `𝒪`. -/
theorem smul_mem_substSubring {ha : HasSubst a} {c : K} (hc : c ∈ 𝒪) {f : MvPowerSeries τ K}
    (hf : f ∈ substSubring 𝒪 a ha) : c • f ∈ substSubring 𝒪 a ha := by
  rw [smul_eq_C_mul]
  exact mul_mem (C_mem_substSubring hc) hf

/-- Substituting a family `a` of series without constant term into `G` with coefficients in `𝒪`
keeps the constant term. -/
@[simp]
theorem constantCoeff_map_subtype_subst (ha : HasSubst a) (ha₀ : ∀ i, constantCoeff (a i) = 0)
    (G : MvPowerSeries σ 𝒪) :
    constantCoeff ((G.map 𝒪.subtype).subst a) = constantCoeff G := by
  -- `G` minus its constant term stays without constant term after the substitution
  have h := constantCoeff_subst_eq_zero ha ha₀
    (f := G.map 𝒪.subtype - C (constantCoeff (G.map 𝒪.subtype))) (by simp)
  rwa [subst_sub ha, subst_C, map_sub, constantCoeff_C, sub_eq_zero, constantCoeff_map] at h

/-- If every generator has constant term zero, every element of `MvPowerSeries.substSubring 𝒪 a ha`
has constant term in `𝒪`. -/
theorem constantCoeff_mem_of_mem_substSubring {ha : HasSubst a}
    (ha₀ : ∀ i, constantCoeff (a i) = 0) {f : MvPowerSeries τ K} (hf : f ∈ substSubring 𝒪 a ha) :
    constantCoeff f ∈ 𝒪 := by
  obtain ⟨G, rfl⟩ := mem_substSubring_iff.1 hf
  rw [constantCoeff_map_subtype_subst ha ha₀]
  exact (constantCoeff G).property

/-- If every generator has constant term zero, a constant series `C c` belongs to
`MvPowerSeries.substSubring 𝒪 a ha` exactly when `c ∈ 𝒪`. -/
@[simp]
theorem C_mem_substSubring_iff {ha : HasSubst a} (ha₀ : ∀ i, constantCoeff (a i) = 0) {c : K} :
    C c ∈ substSubring 𝒪 a ha ↔ c ∈ 𝒪 :=
  ⟨fun h ↦ by simpa using constantCoeff_mem_of_mem_substSubring ha₀ h, C_mem_substSubring⟩

/-- **Unit criterion in `𝒪⟦a⟧`.** If every generator has constant term zero and `f ∈ 𝒪⟦a⟧` has
constant term equal to a unit of `𝒪`, then `f` is invertible in `𝒪⟦a⟧`. -/
theorem exists_mul_eq_one_of_mem_substSubring {ha : HasSubst a}
    (ha₀ : ∀ i, constantCoeff (a i) = 0) {f : MvPowerSeries τ K} (hf : f ∈ substSubring 𝒪 a ha)
    {u : 𝒪ˣ} (hu : (u : K) = constantCoeff f) :
    ∃ s ∈ substSubring 𝒪 a ha, f * s = 1 := by
  obtain ⟨G, rfl⟩ := mem_substSubring_iff.1 hf
  have hconst : constantCoeff G = (u : 𝒪) :=
    Subtype.ext ((constantCoeff_map_subtype_subst ha ha₀ G).symm.trans hu.symm)
  obtain ⟨G', hG'⟩ := (isUnit_iff_constantCoeff.2 (hconst ▸ u.isUnit) : IsUnit G).exists_right_inv
  refine ⟨(G'.map 𝒪.subtype).subst a, mem_substSubring_iff.2 ⟨G', rfl⟩, ?_⟩
  rw [← coe_substAlgHom ha, ← map_mul, ← map_mul, hG', map_one, map_one]

/-- If the generator `a i` is `y(L)` for a one-variable series `y` without constant term, then
`v(L) ∈ 𝒪⟦a⟧` for every `v ∈ 𝒪⟦y⟧`. -/
theorem powerSeries_subst_mem_substSubring {ha : HasSubst a} {y : PowerSeries K}
    {hy₀ : PowerSeries.constantCoeff y = 0} {v : PowerSeries K}
    (hv : v ∈ PowerSeries.substSubring 𝒪 y hy₀) {L : MvPowerSeries τ K}
    (hL : PowerSeries.HasSubst L) {i : σ} (hi : a i = y.subst L) :
    v.subst L ∈ substSubring 𝒪 a ha := by
  -- If `v = g(y)` with `g` over `𝒪`, then `v(L) = g(a i)` is `g(X i)` evaluated at `a`.
  obtain ⟨g, rfl⟩ := PowerSeries.mem_substSubring_iff.1 hv
  refine mem_substSubring_iff.2 ⟨g.subst (X i), ?_⟩
  rw [PowerSeries.map_subst (PowerSeries.HasSubst.X i), map_X, PowerSeries.subst_def,
    subst_comp_subst_apply (PowerSeries.HasSubst.X i).const ha, subst_X ha, hi,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hy₀) hL]
  exact (PowerSeries.subst_def _ _).symm

/-- For a one-variable series `y` without constant term and a finite index type `σ`, the family
`y(X_i)` can be substituted. -/
theorem hasSubst_subst_X [Finite σ] {y : PowerSeries K} (hy₀ : PowerSeries.constantCoeff y = 0) :
    HasSubst fun i : σ ↦ y.subst (X i : MvPowerSeries σ K) :=
  hasSubst_of_constantCoeff_zero fun i ↦
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) y hy₀

end MvPowerSeries
