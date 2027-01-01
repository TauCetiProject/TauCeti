/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Cosets
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Vanishing Jacquet modules and orbits modulo a normal subgroup

Let `ρ` be a representation of a topological group `G` on `V`. For a subgroup `H` of `G`, let `V(H)`
be the span of the vectors `h w - w` with `h ∈ H`, so that `V / V(H)` is the space of coinvariants.
This file proves the part of Harish-Chandra's theorem on cuspidal representations that uses only the
following consequences of the Cartan decomposition. They are stated modulo a normal subgroup `Z` of
`G`, which is the centre in that theorem.

* `G = K₀ T K₀` for a compact set `K₀` and a set `T`. For `GLₙ` over a nonarchimedean local field
  with uniformizer `ϖ`, one can take the integral matrices with integral inverse for `K₀` and the
  matrices `diag(ϖ^(a₁), …, ϖ^(aₙ))` with `a₁ ≥ ⋯ ≥ aₙ` for `T`.
* There are finitely many `aᵢ` such that, for every `k`, the elements of `T` that lie in no `T aᵢᵏ`
  are contained in the product of a compact set and `Z`. For `GLₙ` and its centre `Z` these are the
  matrices `diag(ϖ, …, ϖ, 1, …, 1)`.

Let `Nᵢ` be a subgroup that the elements `t aᵢᵏ` contract to `1` for large `k`, uniformly in
`t ∈ T`, such as the unipotent radical of the maximal standard parabolic subgroup attached to `aᵢ`.
Let `v` be a smooth vector such that `ρ(g) v ∈ V(Nᵢ)` for all `g ∈ K₀` and all `i`. Then for every
open subgroup `K` the vector `ρ(g) v` lies in `V(K)` for all `g` outside the product of a compact
set and `Z`. If `ρ` is smooth and all the coinvariants `V_{Nᵢ}` vanish, this applies to every
vector. Every linear map that is constant on `K`-orbits, such as a `K`-invariant linear form or the
averaging projector onto `V^K`, vanishes on `V(K)`.

## Main results

* `Representation.exists_isCompact_forall_apply_mem_coinvariantsKer`: if the vectors `ρ(g) v` with
  `g ∈ K₀` vanish in all the coinvariants `V_{Nᵢ}`, then `ρ(g) v ∈ V(K)` for `g` outside a set that
  is compact modulo the normal subgroup `Z`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter II, §1.3, Theorem 11, pp. 34–37.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Representation

variable {A G V ι : Type*} [CommRing A] [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup V] [Module A V] {ρ : Representation A G V}

/-- **Vanishing Jacquet modules and orbits modulo a normal subgroup.** Let `K₀` be a compact set and
`T` a set with `G = K₀ T K₀`, and let `Z` be a normal subgroup, for instance the centre. Let `aᵢ` be
finitely many elements such that, for every `k`, the elements of `T` outside all the `T aᵢᵏ` lie in
the product of a compact set and `Z`. Let `Nᵢ` be subgroups each of whose elements is contracted to
`1` by `t aᵢᵏ` as `k → ∞`, uniformly in `t ∈ T`. Let `v` be a smooth vector such that all the
vectors `ρ(g) v` with `g ∈ K₀` are zero in all the coinvariants `V_{Nᵢ}`. Then for every open
subgroup `K` there is a compact set `C` such that `ρ(g) v` lies in the span of the vectors `k w - w`
with `k ∈ K` for all `g ∉ C * Z`. -/
theorem exists_isCompact_forall_apply_mem_coinvariantsKer [Finite ι] {K₀ T : Set G}
    (hK₀ : IsCompact K₀) (hG : K₀ * T * K₀ = univ) {a : ι → G} {N : ι → Subgroup G}
    {Z : Subgroup G} [Z.Normal]
    (haN : ∀ i, ∀ n ∈ N i, ∀ U ∈ 𝓝 (1 : G), ∀ᶠ k : ℕ in atTop, ∀ t ∈ T,
      t * a i ^ k * n * (t * a i ^ k)⁻¹ ∈ U)
    (hC : ∀ k : ℕ, ∃ C : Set G, IsCompact C ∧
      ∀ t ∈ T, (∀ i, ∀ s ∈ T, t ≠ s * a i ^ k) → t ∈ C * (Z : Set G))
    {v : V} (hv : v ∈ ρ.smoothVectors)
    (hN : ∀ i, ∀ g ∈ K₀, ρ g v ∈ Coinvariants.ker (ρ.comp (N i).subtype)) (K : OpenSubgroup G) :
    ∃ C : Set G, IsCompact C ∧ ∀ g ∉ C * (Z : Set G),
      ρ g v ∈ Coinvariants.ker (ρ.comp K.toSubgroup.subtype) := by
  -- The vectors `ρ(k) v` with `k ∈ K₀` are finitely many.
  have hfin : ((fun g ↦ ρ g v) '' K₀).Finite := by
    simpa only [Function.comp_def, Subrepresentation.coe_toRepresentation_apply] using
      ((ρ.smoothVectors.toRepresentation.isLocallyConstant_orbit ⟨v, hv⟩).comp
        Subtype.val).finite_image_of_isCompact hK₀
  -- Since `K₀` is compact, some neighbourhood `U` of `1` satisfies `k U k⁻¹ ⊆ K` for all `k ∈ K₀`.
  -- Here `k u k⁻¹ ∈ K` means `(k u)⁻¹ K = k⁻¹ K`, and `g ↦ g⁻¹ K` is locally constant.
  obtain ⟨U, hUo, hU, hUK⟩ := (K.isLocallyConstant_mk_inv.comp_continuous
    continuous_mul).exists_isOpen_forall_mem_eq hK₀ 1
  -- So one exponent `k` works for all the vectors `ρ(k₂) v` and for all `aᵢ`.
  have hev : ∀ᶠ k : ℕ in atTop, ∀ i, ∀ w ∈ (fun g ↦ ρ g v) '' K₀, ∀ x ∈ K₀ ×ˢ T,
      ρ (x.1 * (x.2 * a i ^ k)) w ∈ Coinvariants.ker (ρ.comp K.toSubgroup.subtype) := by
    refine eventually_all.2 fun i ↦ (eventually_all_finite hfin).2 <| forall_mem_image.2
      fun k₂ hk₂ ↦ eventually_prod_principal_iff.1 (eventually_apply_mem_coinvariantsKer (N := N i)
        (g := fun x : ℕ × G × G ↦ x.2.1 * (x.2.2 * a i ^ x.1))
        (fun n hn ↦ eventually_prod_principal_iff.2 ?_) (hN i k₂ hk₂))
    filter_upwards [haN i n hn _ (hUo.mem_nhds hU)] with k hk x hx
    simpa [QuotientGroup.eq, mul_assoc] using hUK _ (hk x.2 hx.2) x.1 hx.1
  obtain ⟨k, hk⟩ := hev.exists
  obtain ⟨C, hCc, hC⟩ := hC k
  refine ⟨K₀ * C * K₀, (hK₀.mul hCc).mul hK₀, fun g ↦ not_imp_comm.1 fun hg ↦ ?_⟩
  obtain ⟨_, ⟨k₁, hk₁, t, ht, rfl⟩, k₂, hk₂, rfl⟩ := hG.symm ▸ mem_univ g
  -- If `ρ(k₁ t k₂) v` is not in `V(K)`, then `t` lies in no `T aᵢᵏ`.
  obtain ⟨c, hc, z, hz, rfl⟩ := hC t ht fun i s hs hst ↦ hg <| by
    rw [map_mul, mul_apply_eq_comp, hst]
    exact hk i _ (mem_image_of_mem _ hk₂) (k₁, s) ⟨hk₁, hs⟩
  exact ⟨k₁ * c * k₂, mul_mem_mul (mul_mem_mul hk₁ hc) hk₂, k₂⁻¹ * z * k₂,
    Subgroup.Normal.conj_mem' ‹_› z hz k₂, by group⟩

end Representation
