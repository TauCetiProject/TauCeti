/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Lattice.Hom
import TauCeti.RingTheory.Ideal.Quotient.Index

/-!
# Maps equivariant modulo a lattice

Let `O` be a domain with fraction field `K` all of whose quotients by nonzero ideals are finite, and
let `ρ` and `σ` be representations over `K` of a monoid on `V` and `W`, with full `O`-lattices
`P ⊆ V` and `Q ⊆ W`. A `K`-linear map `f : W → V` is equivariant on `Q` modulo `P` when
`ρ g (f w) - f (σ g w) ∈ P` for all `g` and all `w ∈ Q`. Such an `f` is the sum of an equivariant
map, a map taking `Q` into `P`, and one of finitely many maps
(`Representation.exists_finite_forall_exists_intertwiningMap_sub_sub_mem`). The lattices need not be
stable.

In terms of cohomology, for stable `P` and `Q` this bounds the extensions of `Q` by `P` which split
over `K`; see `TauCeti.RepresentationTheory.Lattice.Extension`.
-/

public section

open Module Submodule

namespace Representation

variable {O K G V W : Type*} [CommRing O] [Field K] [Algebra O K] [Monoid G]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
  [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W]

/-- **Maps equivariant modulo a lattice.** Let `P ⊆ V` and `Q ⊆ W` be full lattices. The `K`-linear
maps `f : W → V` which are equivariant on `Q` modulo `P` are the sums of an equivariant map, a map
taking `Q` into `P`, and one of finitely many maps. -/
theorem exists_finite_forall_exists_intertwiningMap_sub_sub_mem [IsFractionRing O K]
    [Ring.HasFiniteQuotients O] (ρ : Representation K G V) (σ : Representation K G W)
    (P : Submodule O V) (Q : Submodule O W) [P.IsFullLattice K] [Q.IsFullLattice K] :
    ∃ T : Set (W →ₗ[K] V), T.Finite ∧ ∀ f : W →ₗ[K] V,
      (∀ g, ∀ w ∈ Q, ρ g (f w) - f (σ g w) ∈ P) →
        ∃ a : σ.IntertwiningMap ρ, ∃ t ∈ T, ∀ w ∈ Q, f w - a w - t w ∈ P := by
  have : FiniteDimensional K V := IsFullLattice.finiteDimensional K P
  have : FiniteDimensional K W := IsFullLattice.finiteDimensional K Q
  -- the lattice `H` of integral maps and the obstructions `φ g` to equivariance
  let H : Submodule O (W →ₗ[K] V) :=
    (Q.compatibleMaps P).comap (LinearMap.restrictScalarsₗ O K W V O)
  have : H.IsFullLattice K := isFullLattice_comap_compatibleMaps Q P (nonZeroDivisors O)
  have hH (f : W →ₗ[K] V) : f ∈ H ↔ ∀ w ∈ Q, f w ∈ P := by
    simp only [H, mem_comap, LinearMap.restrictScalarsₗ_apply, mem_compatibleMaps,
      IsMemLE.le_iff_mem_imp_mem, LinearMap.restrictScalars_apply]
  let φ (g : G) : (W →ₗ[K] V) →ₗ[K] W →ₗ[K] V :=
    LinearMap.compRight K (ρ g) - LinearMap.lcomp K V (σ g)
  have hφ (g : G) (f : W →ₗ[K] V) (w : W) : φ g f w = ρ g (f w) - f (σ g w) := by simp [φ]
  obtain ⟨r, hr, hdenom⟩ := H.exists_ne_zero_forall_smul_sub_mem
    IsFullLattice.span_eq_top φ (IsLattice.fg K H)
  have hrK : algebraMap O K r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 hr
  have hinv (f : W →ₗ[K] V) : (algebraMap O K r)⁻¹ • r • f = f := by
    rw [← algebraMap_smul K r f, inv_smul_smul₀ hrK]
  -- the finitely many maps are representatives of `H / r H`, divided by `r`
  have := IsDomain.of_faithfulSMul O K
  have : Finite (O ⧸ Ideal.span {r}) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.span_singleton_eq_bot.not.2 hr)
  obtain ⟨T, -, hT, hrep⟩ :=
    H.exists_finite_subset_forall_sub_mem_smul (IsLattice.fg K H) (Ideal.span {r})
  refine ⟨((algebraMap O K r)⁻¹ • ·) '' T, hT.image _, fun f hf ↦ ?_⟩
  obtain ⟨u, hu, hfu⟩ := hdenom f fun g ↦ (hH _).2 fun w hw ↦ by
    simpa only [hφ] using hf g w hw
  obtain ⟨t, ht, hrt⟩ := hrep _ hfu
  rw [ideal_span_singleton_smul] at hrt
  obtain ⟨h, hh, hrh⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hrt
  have hsum : f - (algebraMap O K r)⁻¹ • u - (algebraMap O K r)⁻¹ • t = h := by
    rw [← hinv h, hrh, smul_sub, smul_sub, hinv]
  refine ⟨⟨(algebraMap O K r)⁻¹ • u, fun g ↦ LinearMap.ext fun w ↦ ?_⟩, _, ⟨t, ht, rfl⟩,
    fun w hw ↦ ?_⟩
  · have := LinearMap.congr_fun (hu g) w
    rw [hφ, LinearMap.zero_apply, sub_eq_zero] at this
    simp [this]
  · simpa only [← hsum, LinearMap.sub_apply, ← IntertwiningMap.toLinearMap_apply] using
      (hH h).1 hh w hw

end Representation
