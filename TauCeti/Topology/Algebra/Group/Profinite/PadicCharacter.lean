/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.NumberTheory.Padics.PrincipalUnits

import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.NumberTheory.Padics.ProcyclicSubgroups
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Generators modulo the kernel of `ℓ`-adic characters of compact groups

An element `γ : Γ` **generates `Γ` modulo the kernel** of a homomorphism `κ : Γ →* A`
(`MonoidHom.IsGeneratorModKer κ γ`) when every closed subgroup of `Γ` containing `γ` and `κ.ker` is
`⊤`. For a continuous homomorphism `κ : Γ →* A` from a compact group `Γ` into a Hausdorff
topological group `A`, any `γ : Γ` whose image `κ γ` topologically generates `κ.range` generates
`Γ` modulo `κ.ker` (`MonoidHom.isGeneratorModKer_of_topologicalClosure_zpowers_eq_range`).

Specializing to continuous `ℓ`-adic characters `κ : Γ →* ℤ_[ℓ]ˣ`, such a generator `γ` always
exists when `ℓ` is odd, and for `ℓ = 2` whenever `(-1 : ℤ_[2]ˣ) ∉ κ.range` or
`κ.range ⊓ U^(2) = ⊥` (`MonoidHom.exists_isGeneratorModKer`). Consequently, every element factors
as `h * q` with `h ∈ κ.ker` and `q ∈ (Subgroup.zpowers γ).topologicalClosure` (when `Γ` is a
compact topological group with closed `κ.ker`), and `(κ γ ^ a : ℤ_[ℓ]) - 1` divides
`(κ g ^ a : ℤ_[ℓ]) - 1` for every `a : ℕ` and `g : Γ`.

This is used in Selmer-module and Galois-representation arguments to control the image of an
`ℓ`-adic character by a single topological generator modulo its kernel.

## Main definitions

* `MonoidHom.IsGeneratorModKer`: `γ : Γ` generates `Γ` modulo `κ.ker` if every closed subgroup
  containing `γ` and `κ.ker` is `⊤`.

## Main results

* `MonoidHom.isGeneratorModKer_iff`, `MonoidHom.IsGeneratorModKer.eq_top`,
  `MonoidHom.IsGeneratorModKer.inv_iff`: characteristic, elimination, and inversion lemmas.
* `MonoidHom.IsGeneratorModKer.exists_mul_eq`, `MonoidHom.IsGeneratorModKer.pow_sub_one_dvd`:
  factorization modulo the kernel and divisibility of `(κ g ^ a) - 1` by `(κ γ ^ a) - 1`.
* `MonoidHom.isGeneratorModKer_of_topologicalClosure_zpowers_eq_range`: for a continuous
  homomorphism `κ : Γ →* A` from a compact group `Γ` into a Hausdorff topological group `A`,
  topological generation of `κ.range` by `κ γ` implies `κ.IsGeneratorModKer γ`.
* `MonoidHom.exists_isGeneratorModKer`: existence of a generator modulo `κ.ker` for a continuous
  character `κ : Γ →* ℤ_[ℓ]ˣ` of a compact group `Γ` (under the sharp procyclicity condition when
  `ℓ = 2`).

## Provenance

Adapted from `MonoidHom.IsGeneratorModKer` and `New.Selmer.exists_isGeneratorModKer` in
`src/Lib/General/Topology.lean` of `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized to arbitrary Hausdorff target groups and the sharp
2-adic condition via TauCeti's `TauCeti.exists_topologicalClosure_zpowers_eq_iff_of_isClosed`,
`PadicInt.unitsToZModPow`, and Mathlib's `ZMod.isCyclic_units_of_prime_pow`.
-/

public section

open Filter PadicInt Subgroup Units ZMod

namespace MonoidHom

/-- An element `γ : Γ` generates `Γ` modulo the kernel of `κ : Γ →* A` when the only closed
subgroup of `Γ` containing `γ` and `κ.ker` is `⊤`. -/
def IsGeneratorModKer {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A]
    (κ : Γ →* A) (γ : Γ) : Prop :=
  ∀ S : Subgroup Γ, IsClosed (S : Set Γ) → κ.ker ≤ S → γ ∈ S → S = ⊤

/-- Characteristic unfolding of `MonoidHom.IsGeneratorModKer`. -/
theorem isGeneratorModKer_iff {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A]
    {κ : Γ →* A} {γ : Γ} :
    κ.IsGeneratorModKer γ ↔
      ∀ S : Subgroup Γ, IsClosed (S : Set Γ) → κ.ker ≤ S → γ ∈ S → S = ⊤ :=
  Iff.rfl

namespace IsGeneratorModKer

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A]

/-- If `γ` generates `Γ` modulo `κ.ker`, then every closed subgroup containing `γ` and `κ.ker` is
`⊤`. -/
theorem eq_top {κ : Γ →* A} {γ : Γ} (hγ : κ.IsGeneratorModKer γ) {S : Subgroup Γ}
    (hS : IsClosed (S : Set Γ)) (hker : κ.ker ≤ S) (hmem : γ ∈ S) : S = ⊤ :=
  hγ S hS hker hmem

/-- `γ⁻¹` generates `Γ` modulo `κ.ker` if and only if `γ` does. -/
@[simp]
theorem inv_iff {κ : Γ →* A} {γ : Γ} : κ.IsGeneratorModKer γ⁻¹ ↔ κ.IsGeneratorModKer γ :=
  ⟨fun h S hS hker hmem ↦ h S hS hker (inv_mem_iff.mpr hmem),
    fun h S hS hker hmem ↦ h S hS hker (inv_mem_iff.mp hmem)⟩

/-- If `γ` generates a compact topological group `Γ` modulo the closed kernel of `κ`, then every
`g : Γ` factors as `h * q` with `h ∈ κ.ker` and `q ∈ (zpowers γ).topologicalClosure`. -/
theorem exists_mul_eq [IsTopologicalGroup Γ] [CompactSpace Γ] {κ : Γ →* A} {γ : Γ}
    (hγ : κ.IsGeneratorModKer γ) (hker : IsClosed (κ.ker : Set Γ)) (g : Γ) :
    ∃ h ∈ κ.ker, ∃ q ∈ (zpowers γ).topologicalClosure, h * q = g := by
  have hclosed : IsClosed (↑(κ.ker ⊔ (zpowers γ).topologicalClosure) : Set Γ) := by
    simpa [Subgroup.normal_mul] using
      hker.mul_right_of_isCompact (Subgroup.isClosed_topologicalClosure _).isCompact
  have htop : κ.ker ⊔ (zpowers γ).topologicalClosure = ⊤ :=
    hγ _ hclosed le_sup_left (mem_sup_right (le_topologicalClosure _ (mem_zpowers γ)))
  exact Subgroup.mem_sup_of_normal_left.mp (htop.ge (mem_top g))

/-- If `γ` generates `Γ` modulo the kernel of a continuous character `κ : Γ →* ℤ_[ℓ]ˣ`, then
`(κ γ ^ a : ℤ_[ℓ]) - 1` divides `(κ g ^ a : ℤ_[ℓ]) - 1` for every `a : ℕ` and `g : Γ`. -/
theorem pow_sub_one_dvd {ℓ : ℕ} [Fact ℓ.Prime] {κ : Γ →* ℤ_[ℓ]ˣ} {γ : Γ}
    (hγ : κ.IsGeneratorModKer γ) (hκ : Continuous κ) (a : ℕ) (g : Γ) :
    (κ γ ^ a : ℤ_[ℓ]) - 1 ∣ (κ g ^ a : ℤ_[ℓ]) - 1 := by
  let d : ℤ_[ℓ] := (κ γ ^ a : ℤ_[ℓ]) - 1
  let I : Ideal ℤ_[ℓ] := Ideal.span {d}
  let S : Subgroup Γ := ((Units.map (Ideal.Quotient.mk I).toMonoidHom).comp (κ ^ a)).ker
  have hmem_S (x : Γ) : x ∈ S ↔ (κ x ^ a : ℤ_[ℓ]) - 1 ∈ I := by
    simp [S, Units.ext_iff, ← Ideal.Quotient.eq]
  have hI_closed : IsClosed (I : Set ℤ_[ℓ]) := by
    have hset : (I : Set ℤ_[ℓ]) = (fun r : ℤ_[ℓ] ↦ r * d) '' Set.univ := by
      ext y
      simp only [SetLike.mem_coe, I, Ideal.mem_span_singleton, Set.mem_image, Set.mem_univ,
        true_and, dvd_iff_exists_eq_mul_left, eq_comm]
    rw [hset]
    exact (isCompact_univ.image (continuous_mul_const d)).isClosed
  have hS_closed : IsClosed (S : Set Γ) := by
    rw [show (S : Set Γ) = (fun x ↦ (κ x ^ a : ℤ_[ℓ]) - 1) ⁻¹' (I : Set ℤ_[ℓ]) from
      Set.ext hmem_S]
    exact hI_closed.preimage ((Units.continuous_val.comp (hκ.pow a)).sub continuous_const)
  have hker_le : κ.ker ≤ S := fun x hx ↦ by simp [hmem_S, MonoidHom.mem_ker.mp hx]
  have htop : S = ⊤ := hγ S hS_closed hker_le ((hmem_S γ).mpr (Ideal.mem_span_singleton_self d))
  exact Ideal.mem_span_singleton.mp ((hmem_S g).mp (htop.ge (mem_top g)))

end IsGeneratorModKer

/-- For a continuous homomorphism `κ : Γ →* A` from a compact group `Γ` into a Hausdorff
topological group `A`, any `γ : Γ` whose image `κ γ` topologically generates `κ.range` generates
`Γ` modulo `κ.ker`. -/
theorem isGeneratorModKer_of_topologicalClosure_zpowers_eq_range
    {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
    (κ : Γ →* A) (hκ : Continuous κ) {γ : Γ}
    (hγ : (Subgroup.zpowers (κ γ)).topologicalClosure = κ.range) :
    κ.IsGeneratorModKer γ := by
  intro S hS_closed hS_ker hγS
  have hmap_closed : IsClosed ((S.map κ : Subgroup A) : Set A) :=
    (hS_closed.isCompact.image hκ).isClosed
  have hle : κ.range ≤ S.map κ :=
    hγ ▸ Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.mpr ⟨γ, hγS, rfl⟩) hmap_closed
  refine (eq_top_iff' S).mpr fun g ↦ ?_
  obtain ⟨s, hs, hseq⟩ := hle ⟨g, rfl⟩
  have hker : s⁻¹ * g ∈ S := hS_ker (by simp [hseq])
  simpa using S.mul_mem hs hker

/-- A sequence in `ℤ_[ℓ]` agreeing with `a` modulo `ℓ ^ k` at step `k` converges to `a`. -/
private theorem tendsto_of_forall_toZModPow_eq {ℓ : ℕ} [Fact ℓ.Prime] {f : ℕ → ℤ_[ℓ]} {a : ℤ_[ℓ]}
    (h : ∀ k, toZModPow k (f k) = toZModPow k a) :
    Tendsto f atTop (nhds a) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨j, hj⟩ := PadicInt.exists_pow_neg_lt ℓ hε
  refine ⟨j, fun k hjk ↦ ((PadicInt.dist_le_pow_iff_toZModPow_eq j).mpr ?_).trans_lt hj⟩
  rw [← PadicInt.cast_toZModPow j k hjk, h k, PadicInt.cast_toZModPow j k hjk]

/-- For an odd prime `ℓ`, every compact subgroup of `ℤ_[ℓ]ˣ` is topologically generated by a single
element, since its reduction modulo every `ℓ ^ k` is cyclic. -/
private theorem exists_topologicalClosure_zpowers_eq_of_isCompact_of_ne_two
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {A : Subgroup ℤ_[ℓ]ˣ}
    (hA : IsCompact (A : Set ℤ_[ℓ]ˣ)) :
    ∃ u : ℤ_[ℓ]ˣ, (Subgroup.zpowers u).topologicalClosure = A := by
  have hexists_gen (k : ℕ) : ∃ u ∈ A, ∀ a ∈ A,
      ∃ n : ℤ, PadicInt.unitsToZModPow k u ^ n = PadicInt.unitsToZModPow k a := by
    have : IsCyclic (ZMod (ℓ ^ k))ˣ := ZMod.isCyclic_units_of_prime_pow ℓ Fact.out hℓ k
    obtain ⟨⟨_, u, hu, rfl⟩, hgen⟩ :=
      (inferInstance : IsCyclic (A.map (PadicInt.unitsToZModPow k).toMonoidHom)).exists_generator
    exact ⟨u, hu, fun a ha ↦
      (mem_zpowers_iff.mp (hgen ⟨_, a, ha, rfl⟩)).imp fun n hn ↦ Subtype.ext_iff.mp hn⟩
  choose u hu_mem hu_gen using hexists_gen
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : A, ClusterPt u₀ (atTop.map (fun k ↦ (⟨u k, hu_mem k⟩ : A))) :=
    exists_clusterPt_of_compactSpace _
  refine ⟨u₀, le_antisymm
    (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr u₀.property) hA.isClosed)
    fun a ha ↦ ?_⟩
  have happrox (k : ℕ) : ∃ n : ℤ,
      PadicInt.unitsToZModPow k ((u₀ : ℤ_[ℓ]ˣ) ^ n) = PadicInt.unitsToZModPow k a := by
    let W : Set A := (PadicInt.unitsToZModPow k ∘ Subtype.val) ⁻¹' {PadicInt.unitsToZModPow k u₀}
    have hW_open : IsOpen W :=
      (isOpen_discrete _).preimage
        ((PadicInt.unitsToZModPow k).continuous.comp continuous_subtypeVal)
    obtain ⟨m, hkm, hm⟩ := frequently_atTop.mp (hu₀.frequently (hW_open.mem_nhds rfl)) k
    obtain ⟨n, hn⟩ := hu_gen m a ha
    refine ⟨n, ?_⟩
    have hred := congrArg (ZMod.unitsMap (pow_dvd_pow ℓ hkm)) hn
    have hmu : PadicInt.unitsToZModPow k (u m) = PadicInt.unitsToZModPow k u₀ := hm
    simpa [map_zpow, hmu] using hred
  choose n hn using happrox
  have htend : Tendsto (fun k ↦ (u₀ : ℤ_[ℓ]ˣ) ^ n k) atTop (nhds a) := by
    rw [Units.isInducing_embedProduct.tendsto_nhds_iff, Prod.tendsto_iff]
    refine ⟨tendsto_of_forall_toZModPow_eq fun k ↦ by
        change toZModPow k (((u₀ : ℤ_[ℓ]ˣ) ^ n k : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = toZModPow k (a : ℤ_[ℓ])
        rw [← PadicInt.coe_unitsToZModPow_apply, ← PadicInt.coe_unitsToZModPow_apply, hn k],
      MulOpposite.continuous_op.continuousAt.tendsto.comp
        (tendsto_of_forall_toZModPow_eq fun k ↦ ?_)⟩
    change toZModPow k (((((u₀ : ℤ_[ℓ]ˣ) ^ n k)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) =
      toZModPow k ((a⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
    rw [← PadicInt.coe_unitsToZModPow_apply, ← PadicInt.coe_unitsToZModPow_apply,
      map_inv, map_inv, hn k]
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦ mem_zpowers_iff.mpr ⟨n k, rfl⟩)

/-- **Existence of a generator modulo the kernel of an `ℓ`-adic character of a compact group.**
A continuous character `κ : Γ →* ℤ_[ℓ]ˣ` from a compact group `Γ` admits `γ : Γ` such that every
closed subgroup containing `γ` and `κ.ker` is `⊤`, unconditionally for odd `ℓ` and whenever
`-1 ∉ κ.range` or `κ.range ⊓ U^(2) = ⊥` for `ℓ = 2`. -/
theorem exists_isGeneratorModKer {ℓ : ℕ} {Γ : Type*} [Fact ℓ.Prime] [Group Γ]
    [TopologicalSpace Γ] [CompactSpace Γ] (κ : Γ →* ℤ_[ℓ]ˣ) (hκ : Continuous κ)
    (hκ_two : ℓ = 2 → (-1 : ℤ_[ℓ]ˣ) ∉ κ.range ∨ κ.range ⊓ TauCeti.unitsPrincipal ℓ 2 = ⊥) :
    ∃ γ : Γ, κ.IsGeneratorModKer γ := by
  have hrange_compact : IsCompact (κ.range : Set ℤ_[ℓ]ˣ) := by
    simpa [MonoidHom.coe_range] using isCompact_univ.image hκ
  have hex : ∃ u : ℤ_[ℓ]ˣ, (Subgroup.zpowers u).topologicalClosure = κ.range := by
    obtain hℓ | rfl := ne_or_eq ℓ 2
    · exact exists_topologicalClosure_zpowers_eq_of_isCompact_of_ne_two hℓ hrange_compact
    · exact (TauCeti.exists_topologicalClosure_zpowers_eq_iff_of_isClosed
        hrange_compact.isClosed).mpr (hκ_two rfl)
  obtain ⟨u, hu⟩ := hex
  obtain ⟨γ, hγ⟩ : u ∈ κ.range := hu ▸ Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers u)
  exact ⟨γ, κ.isGeneratorModKer_of_topologicalClosure_zpowers_eq_range hκ (hγ.symm ▸ hu)⟩

end MonoidHom
