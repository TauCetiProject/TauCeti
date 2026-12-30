/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.RepresentationTheory.Smooth.Jacquet.Contraction
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Vanishing Jacquet modules and orbits modulo the centre

Let `ρ` be a smooth representation of a topological group `G` on `V`. For a subgroup `H` of `G`, let
`V(H)` be the span of the vectors `h w - w` with `h ∈ H`, so that `V / V(H)` is the space of
coinvariants. This file proves the part of Harish-Chandra's theorem on cuspidal representations that
uses only the following consequences of the Cartan decomposition.

* `G = K₀ T K₀` for a compact subgroup `K₀` and a set `T`. For a reductive `p`-adic group, `T` is
  the set of dominant elements of a maximal split torus.
* There are finitely many `aᵢ` such that, for every `k`, the elements of `T` that lie in no `T aᵢᵏ`
  are contained in the product of a compact set and the centre. For a reductive group, the `aᵢ` are
  given by the fundamental coweights.

Let `Nᵢ` be a subgroup that the elements `t aᵢᵏ` contract to `1` for large `k`, uniformly in
`t ∈ T`, such as the unipotent radical of the maximal standard parabolic subgroup attached to `aᵢ`.
If `V(Nᵢ) = V` for all `i`, then for every open subgroup `K` and every `v ∈ V` the vector `ρ(g) v`
lies in `V(K)` for all `g` outside the product of a compact set and the centre. Every linear map
that is constant on `K`-orbits, such as a `K`-invariant linear form or the averaging projector onto
`V^K`, vanishes on `V(K)`.

## Main results

* `Representation.exists_isCompact_forall_apply_mem_coinvariantsKer`: if all the coinvariants
  `V_{Nᵢ}` vanish, then `ρ(g) v ∈ V(K)` for `g` outside a set that is compact modulo the centre.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter II, §1.3, Theorem 11, pp. 34–37.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Representation

variable {A G V ι : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module A V] {ρ : Representation A G V} [IsSmooth ρ]

/-- **Vanishing Jacquet modules and orbits modulo the centre.** Let `K₀` be a compact subgroup and
`T` a set with `G = K₀ T K₀`. Let `aᵢ` be finitely many elements such that, for every `k`, the
elements of `T` outside all the `T aᵢᵏ` lie in the product of a compact set and the centre. Let `Nᵢ`
be subgroups each of whose elements is contracted to `1` by `t aᵢᵏ` as `k → ∞`, uniformly in
`t ∈ T`. If all the coinvariants `V_{Nᵢ}` are zero, then for every open subgroup `K` and every
vector `v` there is a compact set `C` such that `ρ(g) v` lies in the span of the vectors `k w - w`
with `k ∈ K` for all `g ∉ C * Z(G)`. -/
theorem exists_isCompact_forall_apply_mem_coinvariantsKer [Finite ι] {K₀ : Subgroup G}
    (hK₀ : IsCompact (K₀ : Set G)) {T : Set G}
    (hG : ∀ g : G, ∃ k ∈ K₀, ∃ t ∈ T, ∃ k' ∈ K₀, g = k * t * k') {a : ι → G} {N : ι → Subgroup G}
    (haN : ∀ i, ∀ n ∈ N i, ∀ U ∈ 𝓝 (1 : G), ∀ᶠ k : ℕ in atTop, ∀ t ∈ T,
      t * a i ^ k * n * (t * a i ^ k)⁻¹ ∈ U)
    (hC : ∀ k : ℕ, ∃ C : Set G, IsCompact C ∧
      ∀ t ∈ T, (∀ i, ∀ s ∈ T, t ≠ s * a i ^ k) → t ∈ C * (Subgroup.center G : Set G))
    (hN : ∀ i, Coinvariants.ker (ρ.comp (N i).subtype) = ⊤) (K : OpenSubgroup G) (v : V) :
    ∃ C : Set G, IsCompact C ∧ ∀ g ∉ C * (Subgroup.center G : Set G),
      ρ g v ∈ Coinvariants.ker (ρ.comp K.toSubgroup.subtype) := by
  -- The vectors `ρ(k) v` with `k ∈ K₀` are finitely many.
  have hfin : ((fun g ↦ ρ g v) '' (K₀ : Set G)).Finite :=
    (ρ.isLocallyConstant_orbit v).finite_image_of_isCompact hK₀
  -- Since `K₀` is compact, some neighbourhood `U` of `1` satisfies `k U k⁻¹ ⊆ K` for all `k ∈ K₀`.
  have hU : ∀ᶠ x in 𝓝 (1 : G), ∀ k ∈ (K₀ : Set G), k * x * k⁻¹ ∈ K :=
    hK₀.eventually_forall_of_forall_eventually fun k _ ↦
      (by fun_prop : Continuous fun p : G × G ↦ p.2 * p.1 * p.2⁻¹).continuousAt.preimage_mem_nhds
        (by simpa using K.mem_nhds_one)
  -- So one exponent `k` works for all the vectors `ρ(k₂) v` and for all `aᵢ`.
  have hev : ∀ᶠ k : ℕ in atTop, ∀ i, ∀ w ∈ (fun g ↦ ρ g v) '' (K₀ : Set G),
      ∀ x ∈ (K₀ : Set G) ×ˢ T, ρ (x.1 * (x.2 * a i ^ k)) w ∈
        Coinvariants.ker (ρ.comp K.toSubgroup.subtype) := by
    refine eventually_all.2 fun i ↦ (eventually_all_finite hfin).2 fun w _ ↦
      eventually_prod_principal_iff.1 (eventually_apply_mem_coinvariantsKer (N := N i)
        (g := fun x : ℕ × G × G ↦ x.2.1 * (x.2.2 * a i ^ x.1))
        (fun n hn ↦ eventually_prod_principal_iff.2 ?_) (hN i ▸ Submodule.mem_top))
    filter_upwards [haN i n hn _ hU] with k hk x hx
    simpa only [_root_.mul_inv_rev, mul_assoc, OpenSubgroup.mem_toSubgroup] using
      hk x.2 hx.2 x.1 hx.1
  obtain ⟨k, hk⟩ := hev.exists
  obtain ⟨C, hCc, hC⟩ := hC k
  refine ⟨K₀ * C * K₀, (hK₀.mul hCc).mul hK₀, fun g ↦ not_imp_comm.1 fun hg ↦ ?_⟩
  obtain ⟨k₁, hk₁, t, ht, k₂, hk₂, rfl⟩ := hG g
  -- If `ρ(k₁ t k₂) v` is not in `V(K)`, then `t` lies in no `T aᵢᵏ`.
  obtain ⟨c, hc, z, hz, rfl⟩ := hC t ht fun i s hs hst ↦ hg <| by
    rw [map_mul, mul_apply_eq_comp, hst]
    exact hk i _ (mem_image_of_mem _ hk₂) (k₁, s) ⟨hk₁, hs⟩
  refine ⟨k₁ * c * k₂, mul_mem_mul (mul_mem_mul hk₁ hc) hk₂, z, hz, ?_⟩
  simp only [mul_assoc, Subgroup.mem_center_iff.1 hz k₂]

end Representation
