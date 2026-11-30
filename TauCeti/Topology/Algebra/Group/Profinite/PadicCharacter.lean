/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Group.Basic

import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Monoid.Defs
import TauCeti.RingTheory.ZMod.UnitsTwoPow

/-!
# Procyclic images of `ℓ`-adic characters of compact groups

A continuous character `κ : Γ →* ℤ_[ℓ]ˣ` of a compact group `Γ` whose image avoids `-1` when
`ℓ = 2` has procyclic image: there is an element `γ : Γ` such that every open subgroup containing
`γ` and `κ.ker` is all of `Γ` (`TauCeti.exists_procyclic_generator`).

In fact, `γ` generates `Γ` modulo `κ.ker` in the closed-subgroup sense
(`MonoidHom.IsGeneratorModKer`, `TauCeti.exists_isGeneratorModKer`): every closed subgroup
containing `γ` and `κ.ker` is `⊤`, every element factors as `h * q` with `h ∈ κ.ker` and
`q ∈ (Subgroup.zpowers γ).topologicalClosure` (when `Γ` is a compact topological group with closed
`κ.ker`), and `(κ γ ^ a : ℤ_[ℓ]) - 1` divides `(κ g ^ a : ℤ_[ℓ]) - 1` for every `a : ℕ` and
`g : Γ`.

This is used in Selmer-module and Galois-representation arguments to control the image of an
`ℓ`-adic character by a single topological generator modulo its kernel.

## Main definitions

* `MonoidHom.IsGeneratorModKer`: `γ : Γ` generates `Γ` modulo `κ.ker` if every closed subgroup
  containing `γ` and `κ.ker` is `⊤`.

## Main results

* `TauCeti.exists_isCyclic_range_toZModPow`: a continuous character `κ : Γ →* ℤ_[ℓ]ˣ` avoiding `-1`
  when `ℓ = 2` admits a continuous character `μ` with `μ.ker ≤ κ.ker` whose image modulo every
  `ℓ ^ (k + 2)` is cyclic.
* `TauCeti.exists_procyclic_generator`: a continuous character `κ : Γ →* ℤ_[ℓ]ˣ` of a compact
  group `Γ` avoiding `-1` when `ℓ = 2` has procyclic image.
* `MonoidHom.IsGeneratorModKer.inv`, `MonoidHom.IsGeneratorModKer.exists_mul_eq`,
  `MonoidHom.IsGeneratorModKer.pow_sub_one_dvd`: closure under inversion, factorization modulo the
  kernel, and divisibility of `(κ g ^ a) - 1` by `(κ γ ^ a) - 1`.
* `TauCeti.exists_isGeneratorModKer`: existence of a generator modulo `κ.ker` for a compact
  group `Γ`.

## Provenance

Adapted from `New.Selmer.exists_isCyclic_range_toZModPow`, `New.Selmer.exists_procyclic_generator`,
`MonoidHom.IsGeneratorModKer`, and `New.Selmer.exists_isGeneratorModKer` in
`src/Lib/General/Topology.lean` of `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), expressed over TauCeti's `TauCeti.ZMod.unitsTwoPowEquiv` and
Mathlib's `ZMod.isCyclic_units_of_prime_pow`.
-/

public section

open Filter PadicInt Subgroup Units ZMod

/-- An element `γ : Γ` generates `Γ` modulo the kernel of `κ : Γ →* A` when the only closed
subgroup of `Γ` containing `γ` and `κ.ker` is `⊤`. -/
def MonoidHom.IsGeneratorModKer {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A]
    (κ : Γ →* A) (γ : Γ) : Prop :=
  ∀ S : Subgroup Γ, IsClosed (S : Set Γ) → κ.ker ≤ S → γ ∈ S → S = ⊤

namespace MonoidHom.IsGeneratorModKer

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A]

/-- If `γ` generates `Γ` modulo `κ.ker`, then so does `γ⁻¹`. -/
theorem inv {κ : Γ →* A} {γ : Γ} (hγ : κ.IsGeneratorModKer γ) : κ.IsGeneratorModKer γ⁻¹ :=
  fun S hS hker hmem ↦ hγ S hS hker (inv_mem_iff.mp hmem)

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

end MonoidHom.IsGeneratorModKer

namespace TauCeti

/-- A continuous character `κ : Γ →* ℤ_[ℓ]ˣ` whose image avoids `-1` when `ℓ = 2` admits a
continuous character `μ` with `μ.ker ≤ κ.ker` whose image modulo every `ℓ ^ (k + 2)` is cyclic:
`κ` itself for odd `ℓ`, and `κ ^ 2` for `ℓ = 2`. -/
theorem exists_isCyclic_range_toZModPow {ℓ : ℕ} {Γ : Type*} [Fact ℓ.Prime] [Group Γ]
    [TopologicalSpace Γ] (κ : Γ →* ℤ_[ℓ]ˣ) (hκ : Continuous κ)
    (hκ_neg : ℓ = 2 → ∀ g : Γ, κ g ≠ -1) :
    ∃ μ : Γ →* ℤ_[ℓ]ˣ,
      (∀ k : ℕ, IsCyclic ((Units.map
        (toZModPow (k + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (k + 2))).toMonoidHom).comp μ).range) ∧
      Continuous μ ∧ μ.ker ≤ κ.ker := by
  obtain hℓ | rfl := ne_or_eq ℓ 2
  · have (n : ℕ) : IsCyclic (ZMod (ℓ ^ n))ˣ := ZMod.isCyclic_units_of_prime_pow ℓ Fact.out hℓ n
    exact ⟨κ, fun _ ↦ inferInstance, hκ, le_rfl⟩
  refine ⟨κ ^ 2, fun k ↦ ?_, hκ.pow 2, fun g hg ↦ ?_⟩
  · -- Under `unitsTwoPowEquiv k`, every square lies in the cyclic subgroup generated by `5`.
    have hcyc : IsCyclic (Subgroup.zpowers (ZMod.unitFive (n := k + 2))) := inferInstance
    refine isCyclic_of_le (H' := Subgroup.zpowers (ZMod.unitFive (n := k + 2))) ?_
    rintro _ ⟨g, rfl⟩
    let u : (ZMod (2 ^ (k + 2)))ˣ :=
      Units.map (toZModPow (k + 2) : ℤ_[2] →+* ZMod (2 ^ (k + 2))).toMonoidHom (κ g)
    have hsq_eq : ((Units.map (toZModPow (k + 2) : ℤ_[2] →+* ZMod (2 ^ (k + 2))).toMonoidHom).comp
        (κ ^ 2)) g = u ^ 2 := by
      simp [u, map_pow]
    rw [hsq_eq]
    rcases hst : (TauCeti.ZMod.unitsTwoPowEquiv k u).toAdd with ⟨s, t⟩
    have h2s : (2 : ℕ) • s = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hu_eq : u = (TauCeti.ZMod.unitsTwoPowEquiv k).symm (Multiplicative.ofAdd (s, t)) := by
      rw [MulEquiv.eq_symm_apply, ← hst, ofAdd_toAdd]
    have hsq : u ^ 2 = (TauCeti.ZMod.unitsTwoPowEquiv k).symm
        (Multiplicative.ofAdd ((0 : ZMod 2), (2 : ℕ) • t)) := by
      rw [hu_eq, ← map_pow, ← ofAdd_nsmul, Prod.smul_mk, h2s]
    rw [hsq, TauCeti.ZMod.unitsTwoPowEquiv_symm_apply]
    simp only [ZMod.val_zero, pow_zero, one_mul]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  · -- `κ g ^ 2 = 1` gives `κ g = ±1`, and `hκ_neg` rules out `-1`.
    have hsq : (κ g : ℤ_[2]) ^ 2 = 1 := by
      have h1 : (κ ^ 2) g = 1 := MonoidHom.mem_ker.mp hg
      have h2 := congrArg Units.val h1
      simpa only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, Units.val_one] using h2
    have hne : (κ g : ℤ_[2]) ≠ -1 := fun h ↦ hκ_neg rfl g (Units.ext (by simpa using h))
    exact Units.val_eq_one.mp ((sq_eq_one_iff.mp hsq).resolve_right hne)

/-- **Procyclic image of an `ℓ`-adic character of a compact group.** A continuous homomorphism
`κ : Γ →* ℤ_[ℓ]ˣ` from a compact group `Γ` whose image avoids `-1` when `ℓ = 2` admits `γ : Γ`
such that every open subgroup of `Γ` containing `γ` and `κ.ker` is all of `Γ`. -/
theorem exists_procyclic_generator {ℓ : ℕ} {Γ : Type*} [Fact ℓ.Prime] [Group Γ]
    [TopologicalSpace Γ] [CompactSpace Γ] (κ : Γ →* ℤ_[ℓ]ˣ) (hκ : Continuous κ)
    (hκ_neg : ℓ = 2 → ∀ g : Γ, κ g ≠ -1) :
    ∃ γ : Γ, ∀ S : Subgroup Γ, κ.ker ≤ S → IsOpen (S : Set Γ) → γ ∈ S → ∀ g : Γ, g ∈ S := by
  let red (k : ℕ) : ℤ_[ℓ]ˣ →* (ZMod (ℓ ^ (k + 2)))ˣ :=
    Units.map (toZModPow (k + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (k + 2))).toMonoidHom
  obtain ⟨μ, hμ_cyc, hμ_cont, hμ_ker⟩ := exists_isCyclic_range_toZModPow κ hκ hκ_neg
  have hexists_gen (k : ℕ) : ∃ γ : Γ, ∀ g : Γ,
      ∃ n : ℤ, (red k).comp μ γ ^ n = (red k).comp μ g := by
    obtain ⟨⟨_, γ, rfl⟩, hγ⟩ := (hμ_cyc k).exists_generator
    exact ⟨γ, fun g ↦ (mem_zpowers_iff.mp (hγ ⟨_, g, rfl⟩)).imp fun n hn ↦ Subtype.ext_iff.mp hn⟩
  choose γ hγ using hexists_gen
  obtain ⟨δ, hδ⟩ : ∃ δ : Γ, ClusterPt δ (atTop.map γ) := exists_clusterPt_of_compactSpace _
  refine ⟨δ, fun S hS_ker hS_open hδS g ↦ ?_⟩
  have hnear : ∀ᶠ y : ℤ_[ℓ] in nhds 1, ∀ x ∈ (Units.val ∘ μ) ⁻¹' {y}, x ∈ S :=
    (Units.continuous_val.comp hμ_cont).isClosedMap.eventually_nhds_fiber 1 fun x hx ↦
      hS_open.mem_nhds (hS_ker (hμ_ker (Units.ext hx)))
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hnear
  have hlt1 : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε_pos hlt1
  have hj' : (ℓ : ℝ) ^ (-(j : ℤ)) < ε := by simpa [zpow_neg, inv_pow] using hj
  obtain ⟨k, hjk, hγS⟩ : ∃ k : ℕ, j ≤ k ∧ γ k ∈ S :=
    frequently_atTop.mp (hδ.frequently (hS_open.mem_nhds hδS)) j
  have hker_le : ((red k).comp μ).ker ≤ S := fun x hx ↦ by
    have hx1 : toZModPow (k + 2) (μ x : ℤ_[ℓ]) = 1 := by simpa [red, Units.ext_iff] using hx
    have hx_mem : (μ x : ℤ_[ℓ]) - 1 ∈ RingHom.ker (toZModPow j) := by
      simp [← PadicInt.cast_toZModPow j (k + 2) (le_add_right hjk), hx1]
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm] at hx_mem
    exact hε (hx_mem.trans_lt hj') x rfl
  obtain ⟨n, hn⟩ := hγ k g
  have hmem : (γ k ^ n)⁻¹ * g ∈ S := hker_le (by simp [-MonoidHom.coe_comp, hn])
  simpa using S.mul_mem (S.zpow_mem hγS n) hmem

/-- **Existence of a generator modulo the kernel of an `ℓ`-adic character of a compact group.**
A continuous character `κ : Γ →* ℤ_[ℓ]ˣ` from a compact group `Γ` whose image avoids `-1` when
`ℓ = 2` admits `γ : Γ` such that every closed subgroup containing `γ` and `κ.ker` is `⊤`. -/
theorem exists_isGeneratorModKer {ℓ : ℕ} {Γ : Type*} [Fact ℓ.Prime] [Group Γ]
    [TopologicalSpace Γ] [CompactSpace Γ] {κ : Γ →* ℤ_[ℓ]ˣ} (hκ : Continuous κ)
    (hκ_neg : ℓ = 2 → ∀ g : Γ, κ g ≠ -1) :
    ∃ γ : Γ, κ.IsGeneratorModKer γ := by
  obtain ⟨γ, hγ⟩ := exists_procyclic_generator κ hκ hκ_neg
  refine ⟨γ, fun S hS_closed hS_ker hγS ↦ (eq_top_iff' S).mpr fun g ↦ ?_⟩
  let red (k : ℕ) : ℤ_[ℓ]ˣ →* (ZMod (ℓ ^ k))ˣ :=
    Units.map (toZModPow k : ℤ_[ℓ] →+* ZMod (ℓ ^ k)).toMonoidHom
  have hexists_s (k : ℕ) : ∃ s ∈ S, toZModPow k (κ s : ℤ_[ℓ]) = toZModPow k (κ g : ℤ_[ℓ]) := by
    let U : Subgroup Γ := (S.map ((red k).comp κ)).comap ((red k).comp κ)
    have hU_open : IsOpen (U : Set Γ) := isOpen_iff_forall_mem_open.mpr fun x hx ↦ by
      refine ⟨(Units.val ∘ κ) ⁻¹' Metric.ball (κ x : ℤ_[ℓ]) ((ℓ : ℝ) ^ (-(k : ℤ))), fun z hz ↦ ?_,
        Metric.isOpen_ball.preimage (Units.continuous_val.comp hκ),
        Metric.mem_ball_self (zpow_pos (by exact_mod_cast (Fact.out : ℓ.Prime).pos) _)⟩
      have hmem : (κ z : ℤ_[ℓ]) - (κ x : ℤ_[ℓ]) ∈ RingHom.ker (toZModPow k) := by
        rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
        exact (Metric.mem_ball.mp hz).le
      rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
      obtain ⟨s, hs, hseq⟩ := hx
      exact ⟨s, hs, hseq.trans (Units.ext hmem.symm)⟩
    have hSU : S ≤ U := fun x hx ↦ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hseq⟩ := hγ U (hS_ker.trans hSU) hU_open (hSU hγS) g
    exact ⟨s, hs, congrArg Units.val hseq⟩
  choose s hs_mem hs_eq using hexists_s
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_closed.isCompact
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, ClusterPt s₀ (atTop.map (fun k ↦ (⟨s k, hs_mem k⟩ : S))) :=
    exists_clusterPt_of_compactSpace _
  have hcluster : ClusterPt (κ s₀ : ℤ_[ℓ]) (atTop.map (fun k ↦ (κ (s k) : ℤ_[ℓ]))) := by
    simpa [Filter.map_map, Function.comp_def] using
      hs₀.map (Units.continuous_val.comp (hκ.comp continuous_subtypeVal)).continuousAt tendsto_map
  have htend : Tendsto (fun k ↦ (κ (s k) : ℤ_[ℓ])) atTop (nhds (κ g : ℤ_[ℓ])) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt1 : (ℓ : ℝ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε hlt1
    refine ⟨j, fun k hjk ↦ ?_⟩
    have hmem : (κ (s k) : ℤ_[ℓ]) - (κ g : ℤ_[ℓ]) ∈ RingHom.ker (toZModPow j) := by
      simp [← PadicInt.cast_toZModPow j k hjk, hs_eq k]
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm] at hmem
    exact hmem.trans_lt (by simpa [zpow_neg, inv_pow] using hj)
  have hκ_eq : κ (s₀ : Γ) = κ g := Units.ext (eq_of_nhds_neBot (hcluster.mono htend))
  have hker : (s₀ : Γ)⁻¹ * g ∈ S := hS_ker (by simp [hκ_eq])
  simpa using S.mul_mem s₀.property hker

end TauCeti
