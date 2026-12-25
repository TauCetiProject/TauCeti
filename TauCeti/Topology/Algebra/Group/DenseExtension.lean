/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Homomorphisms from a dense domain, and powers in procyclic groups

A homomorphism `φ : D →* J` to an abstract group, defined on a group `D` with a dense homomorphism
`ι : D →* G` into a topological group, factors through a homomorphism `G →* J` with open kernel as
soon as `φ` is trivial on the preimage of a neighbourhood of `1`. We also show that in a compact
commutative group with a dense cyclic subgroup, the `n`-th powers form an open subgroup.

## Main results

* `TauCeti.exists_isOpen_ker_comp_eq_of_denseRange`: the extension of `φ` along `ι`.
* `TauCeti.eq_of_comp_eq_of_denseRange`: it is unique among homomorphisms with open kernel.
* `TauCeti.isOpen_range_powMonoidHom_of_topologicalClosure_zpowers_eq_top`: the `n`-th powers of a
  compact procyclic group are open, for `n ≠ 0`.
-/

public section

open Topology

namespace TauCeti

variable {D G J : Type*} [Group D] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group J]

/-- Two homomorphisms with open kernels that agree on a dense image are equal. -/
theorem eq_of_comp_eq_of_denseRange {ι : D →* G} (hι : DenseRange ι) {Φ Ψ : G →* J}
    (hΦ : IsOpen (Φ.ker : Set G)) (hΨ : IsOpen (Ψ.ker : Set G)) (h : Φ.comp ι = Ψ.comp ι) :
    Φ = Ψ := by
  ext g
  have hopen : IsOpen ((fun x ↦ g⁻¹ * x) ⁻¹' ((Φ.ker : Set G) ∩ Ψ.ker)) :=
    (hΦ.inter hΨ).preimage (continuous_const_mul g⁻¹)
  obtain ⟨d, hd⟩ := hι.exists_mem_open hopen ⟨g, by simp⟩
  have hΦd : Φ g = Φ (ι d) := by
    simpa [inv_mul_eq_one] using MonoidHom.mem_ker.1 hd.1
  have hΨd : Ψ g = Ψ (ι d) := by
    simpa [inv_mul_eq_one] using MonoidHom.mem_ker.1 hd.2
  rw [hΦd, hΨd]
  exact DFunLike.congr_fun h d

/-- **Extension from a dense domain.** Let `ι : D →* G` have dense image and let `φ : D →* J` be
trivial on the preimage of a neighbourhood `U` of `1`. Then `φ = Φ ∘ ι` for a homomorphism
`Φ : G →* J` with open kernel. -/
theorem exists_isOpen_ker_comp_eq_of_denseRange {ι : D →* G} (hι : DenseRange ι) (φ : D →* J)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) (h : ∀ d, ι d ∈ U → φ d = 1) :
    ∃ Φ : G →* J, IsOpen (Φ.ker : Set G) ∧ Φ.comp ι = φ := by
  have hcont : Continuous fun p : G × G ↦ p.1⁻¹ * p.2 := continuous_fst.inv.mul continuous_snd
  have hU' : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' U ∈ 𝓝 ((1 : G), (1 : G)) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := mem_nhds_prod_iff.1 hU'
  obtain ⟨V, hVsub, hVopen, h1V⟩ := mem_nhds_iff.1 (Filter.inter_mem hV₁ hV₂)
  -- Two elements of `D` close to the same point of `G` have the same value.
  have key (g : G) (d d' : D) (hd : g⁻¹ * ι d ∈ V) (hd' : g⁻¹ * ι d' ∈ V) : φ d = φ d' := by
    have hmem : (g⁻¹ * ι d)⁻¹ * (g⁻¹ * ι d') ∈ U :=
      hV (Set.mk_mem_prod (hVsub hd).1 (hVsub hd').2)
    have h1 := h (d⁻¹ * d') (by simpa [mul_assoc] using hmem)
    rwa [map_mul, map_inv, inv_mul_eq_one] at h1
  have hex (g : G) : ∃ d, g⁻¹ * ι d ∈ V :=
    hι.exists_mem_open (hVopen.preimage (continuous_const_mul g⁻¹)) ⟨g, by simpa using h1V⟩
  choose s hs using hex
  have hmul (g g' : G) : φ (s (g * g')) = φ (s g) * φ (s g') := by
    let W : Set (G × G) := {p | (g * g')⁻¹ * (p.1 * p.2) ∈ V ∧ g⁻¹ * p.1 ∈ V ∧ g'⁻¹ * p.2 ∈ V}
    have hW : IsOpen W :=
      (hVopen.preimage (continuous_const.mul (continuous_fst.mul continuous_snd))).inter
        ((hVopen.preimage (continuous_const.mul continuous_fst)).inter
          (hVopen.preimage (continuous_const.mul continuous_snd)))
    obtain ⟨⟨d, d'⟩, h12, h1, h2⟩ := (hι.prodMap hι).exists_mem_open hW
      ⟨(g, g'), by simp [W, h1V]⟩
    rw [key (g * g') (s (g * g')) (d * d') (hs _) (by simpa using h12), map_mul,
      key g d (s g) h1 (hs g), key g' d' (s g') h2 (hs g')]
  let Φ : G →* J := MonoidHom.mk' (fun g ↦ φ (s g)) hmul
  refine ⟨Φ, ?_, MonoidHom.ext fun d ↦ key (ι d) (s (ι d)) d (hs _) (by simpa using h1V)⟩
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hinv : (fun g : G ↦ g⁻¹) ⁻¹' V ∈ 𝓝 (1 : G) :=
    continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hVopen.mem_nhds h1V)
  refine Filter.mem_of_superset hinv fun g hg ↦ ?_
  have : φ (s g) = φ 1 := key g (s g) 1 (hs g) (by simpa using hg)
  exact MonoidHom.mem_ker.2 (this.trans (map_one φ))

/-- **Powers in a compact procyclic group.** If a compact commutative group has a dense cyclic
subgroup, its `n`-th powers form an open subgroup for every `n ≠ 0`. -/
theorem isOpen_range_powMonoidHom_of_topologicalClosure_zpowers_eq_top {A : Type*} [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A] {g : A}
    (hg : (Subgroup.zpowers g).topologicalClosure = ⊤) {n : ℕ} (hn : n ≠ 0) :
    IsOpen ((powMonoidHom n : A →* A).range : Set A) := by
  let S := (powMonoidHom n : A →* A).range
  have hS : IsClosed (S : Set A) := (isCompact_range (continuous_pow n)).isClosed
  have hcover : (⋃ r ∈ Finset.range n, (fun x ↦ g ^ r * x) '' (S : Set A)) = Set.univ := by
    have hclosed : IsClosed (⋃ r ∈ Finset.range n, (fun x ↦ g ^ r * x) '' (S : Set A)) :=
      isClosed_biUnion_finset fun r _ ↦ (Homeomorph.mulLeft (g ^ r)).isClosedMap _ hS
    have hsub : (Subgroup.zpowers g : Set A) ⊆
        ⋃ r ∈ Finset.range n, (fun x ↦ g ^ r * x) '' (S : Set A) := by
      rintro _ ⟨m, rfl⟩
      have h0 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hn)
      have hlt : m % (n : ℤ) < n := Int.emod_lt_of_pos _ (by exact_mod_cast Nat.pos_of_ne_zero hn)
      refine Set.mem_biUnion (x := (m % (n : ℤ)).toNat) (Finset.mem_range.2 (by omega))
        ⟨(g ^ (m / (n : ℤ))) ^ n, ⟨_, rfl⟩, ?_⟩
      simp only [← zpow_natCast, ← zpow_mul, ← zpow_add, Int.toNat_of_nonneg h0]
      rw [Int.emod_add_ediv_mul]
    refine Set.eq_univ_of_univ_subset ?_
    have htop : closure (Subgroup.zpowers g : Set A) = Set.univ := by
      rw [← Subgroup.topologicalClosure_coe, hg, Subgroup.coe_top]
    exact htop ▸ closure_minimal hsub hclosed
  have : Finite (A ⧸ S) := by
    refine Finite.of_surjective (fun r : Fin n ↦ (QuotientGroup.mk (g ^ (r : ℕ)) : A ⧸ S)) ?_
    intro y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    have ha : a ∈ ⋃ r ∈ Finset.range n, (fun x ↦ g ^ r * x) '' (S : Set A) :=
      hcover ▸ Set.mem_univ a
    obtain ⟨r, hr, x, hx, rfl⟩ := Set.mem_iUnion₂.1 ha
    exact ⟨⟨r, Finset.mem_range.1 hr⟩, QuotientGroup.eq.2 (by simpa using hx)⟩
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex S hS

end TauCeti
