/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import TauCeti.GroupTheory.Index.Pi

/-!
# Finite ideles that are `n`-th powers at given places

Let `R` be a Dedekind domain with fraction field `K`, let `S` be a set of finite places of `R` and
let `n : ℕ`. The finite ideles whose coordinate at every place `v ∈ S` is an `n`-th power in the
completion `K_vˣ` form a subgroup `localPowerSubgroup K S n` of the finite ideles `𝔸ᶠ[R, K]ˣ`.
It is the intersection of the preimages of the subgroups `(K_vˣ)ⁿ` under the coordinate maps
`IsDedekindDomain.FiniteAdeleRing.unitsProj K v`, for `v ∈ S`.

For a finite set `S`, the coordinates at the places of `S` map the finite ideles onto
`∏_{v ∈ S} K_vˣ` (take the product of the finite ideles concentrated at single places), and
`localPowerSubgroup K S n` is the preimage of `∏_{v ∈ S} (K_vˣ)ⁿ`. Its index is therefore the
product of the local indices,

`[𝔸ᶠ[R, K]ˣ : localPowerSubgroup K S n] = ∏_{v ∈ S} #(K_vˣ ⧸ (K_vˣ)ⁿ)`,

with an infinite index or quotient read as `0`, as usual.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.localPowerSubgroup`: the finite ideles that are `n`-th powers
  at every place of `S`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.mem_localPowerSubgroup_iff`: its members.
* `IsDedekindDomain.FiniteAdeleRing.localPowerSubgroup_anti`: it shrinks as `S` grows.
* `IsDedekindDomain.FiniteAdeleRing.localPowerSubgroup_le_of_dvd`: for `m ∣ n`, the ideles that are
  `n`-th powers at `S` are `m`-th powers at `S`.
* `IsDedekindDomain.FiniteAdeleRing.index_localPowerSubgroup`: for finite `S`, its index is the
  product over `v ∈ S` of the numbers of `n`-th power classes of `K_vˣ`; the proof uses that the
  coordinates at the places of `S` are jointly surjective
  (`IsDedekindDomain.FiniteAdeleRing.pi_unitsProj_surjective`).
* `IsDedekindDomain.FiniteAdeleRing.index_integralUnits_inf_localPowerSubgroup_sup_dvd`: the
  principal finite ideles together with the everywhere-integral units that are `n`-th powers at `S`
  have index dividing `#Cl(R)` times the index of `localPowerSubgroup K S n`.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

open HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (K) in
/-- The finite ideles that are `n`-th powers at the places of `S`: those whose coordinate at
every `v ∈ S` lies in the subgroup `(K_vˣ)ⁿ` of `n`-th powers of the completion. -/
noncomputable def localPowerSubgroup (S : Set (HeightOneSpectrum R)) (n : ℕ) : Subgroup 𝔸ᶠ[R, K]ˣ :=
  ⨅ v ∈ S, (powMonoidHom n : (v.adicCompletion K)ˣ →* _).range.comap (unitsProj K v)

/-- A finite idele lies in `localPowerSubgroup K S n` exactly when its coordinate at every place
of `S` is an `n`-th power. -/
@[simp]
theorem mem_localPowerSubgroup_iff {S : Set (HeightOneSpectrum R)} {n : ℕ} {x : 𝔸ᶠ[R, K]ˣ} :
    x ∈ localPowerSubgroup K S n ↔
      ∀ v ∈ S, unitsProj K v x ∈ (powMonoidHom n : (v.adicCompletion K)ˣ →* _).range := by
  simp only [localPowerSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap]

/-- Being an `n`-th power at more places is a stronger condition. -/
theorem localPowerSubgroup_anti {S T : Set (HeightOneSpectrum R)} (h : S ⊆ T) (n : ℕ) :
    localPowerSubgroup K T n ≤ localPowerSubgroup K S n := fun _ hx ↦
  mem_localPowerSubgroup_iff.2 fun v hv ↦ mem_localPowerSubgroup_iff.1 hx v (h hv)

/-- For `m ∣ n`, a finite idele that is an `n`-th power at the places of `S` is an `m`-th power
there. -/
theorem localPowerSubgroup_le_of_dvd (S : Set (HeightOneSpectrum R)) {m n : ℕ} (h : m ∣ n) :
    localPowerSubgroup K S n ≤ localPowerSubgroup K S m := by
  obtain ⟨k, rfl⟩ := h
  intro x hx
  refine mem_localPowerSubgroup_iff.2 fun v hv ↦ ?_
  obtain ⟨y, hy⟩ := mem_localPowerSubgroup_iff.1 hx v hv
  exact ⟨y ^ k, by simp [← hy, ← pow_mul, mul_comm]⟩

/-- With no places imposed, every finite idele qualifies: `localPowerSubgroup K ∅ n = ⊤`. -/
@[simp]
theorem localPowerSubgroup_empty (n : ℕ) :
    localPowerSubgroup K (∅ : Set (HeightOneSpectrum R)) n = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_localPowerSubgroup_iff.2 fun _ hv ↦ absurd hv (Set.notMem_empty _)

/-- Every finite idele is a first power at every place. -/
@[simp]
theorem localPowerSubgroup_one (S : Set (HeightOneSpectrum R)) : localPowerSubgroup K S 1 = ⊤ :=
  eq_top_iff.2 fun x _ ↦ mem_localPowerSubgroup_iff.2 fun v _ ↦ ⟨unitsProj K v x, pow_one _⟩

/-- An `n`-th power of a finite idele is an `n`-th power at every place. -/
theorem range_powMonoidHom_le_localPowerSubgroup (S : Set (HeightOneSpectrum R)) (n : ℕ) :
    (powMonoidHom n : 𝔸ᶠ[R, K]ˣ →* _).range ≤ localPowerSubgroup K S n := by
  rintro _ ⟨y, rfl⟩
  exact mem_localPowerSubgroup_iff.2 fun v _ ↦ ⟨unitsProj K v y, (map_pow _ y n).symm⟩

/-- **The index of the finite ideles that are `n`-th powers at `S`.** For a finite set `S` of
places, the index of `localPowerSubgroup K S n` in the finite ideles is the product over `v ∈ S`
of the numbers `#(K_vˣ ⧸ (K_vˣ)ⁿ)` of `n`-th power classes of the completions (an infinite index
or quotient being read as `0`). -/
theorem index_localPowerSubgroup (S : Finset (HeightOneSpectrum R)) (n : ℕ) :
    (localPowerSubgroup K (S : Set (HeightOneSpectrum R)) n).index =
      ∏ v ∈ S,
        Nat.card ((v.adicCompletion K)ˣ ⧸ (powMonoidHom n : (v.adicCompletion K)ˣ →* _).range) := by
  have h : localPowerSubgroup K (S : Set (HeightOneSpectrum R)) n =
      (Subgroup.pi Set.univ fun v : S ↦
        (powMonoidHom n : (v.val.adicCompletion K)ˣ →* _).range).comap
        (MonoidHom.pi fun v : S ↦ unitsProj K v.val) := by
    ext x
    simp [Subgroup.mem_pi, MonoidHom.pi_apply]
  rw [h, Subgroup.index_comap_of_surjective _ (pi_unitsProj_surjective S),
    TauCeti.subgroup_index_pi_univ]
  simp only [Subgroup.index_eq_card]
  exact Finset.prod_coe_sort S fun v ↦
    Nat.card ((v.adicCompletion K)ˣ ⧸ (powMonoidHom n : (v.adicCompletion K)ˣ →* _).range)

/-- **The principal finite ideles and the integral units that are `n`-th powers at `S`.** The
subgroup of the finite ideles generated by the principal finite ideles and by the
everywhere-integral units that are `n`-th powers at the places of `S` has index dividing the order
of the ideal class group times the index of `localPowerSubgroup K S n`. Modulo the principal
finite ideles, the everywhere-integral units have index `#Cl(R)`
(`IsDedekindDomain.FiniteAdeleRing.quotientEquivClassGroup`), and inside them the ones that are
`n`-th powers at `S` have index dividing that of `localPowerSubgroup K S n`. -/
theorem index_integralUnits_inf_localPowerSubgroup_sup_dvd (S : Set (HeightOneSpectrum R))
    (n : ℕ) :
    ((integralUnits R K ⊓ localPowerSubgroup K S n) ⊔ (unitEmbedding R K).range).index ∣
      Nat.card (ClassGroup R) * (localPowerSubgroup K S n).index := by
  set U := integralUnits R K
  set L := localPowerSubgroup K S n
  set H := (U ⊓ L) ⊔ (unitEmbedding R K).range
  have hUH : U ⊔ H = U ⊔ (unitEmbedding R K).range :=
    le_antisymm (sup_le le_sup_left (sup_le_sup_right inf_le_left _))
      (sup_le_sup_left le_sup_right _)
  -- `[𝔸ᶠ : H] = [U ⊔ H : H] · [𝔸ᶠ : U ⊔ H]`, and `[U ⊔ H : H] = [U : U ⊓ H]`
  rw [← Subgroup.relIndex_mul_index (le_sup_right : H ≤ U ⊔ H), Subgroup.relIndex_sup_right, hUH,
    mul_comm]
  refine Nat.mul_dvd_mul ?_ ?_
  · rw [Subgroup.index, Nat.card_congr (quotientEquivClassGroup R K).toEquiv]
  · -- `[U : U ⊓ H]` divides `[U : U ⊓ L] = [U : L]`, which divides `[𝔸ᶠ : L]`
    refine (Subgroup.relIndex_dvd_of_le_left U (le_sup_left : U ⊓ L ≤ H)).trans ?_
    rw [Subgroup.inf_relIndex_left]
    exact Subgroup.relIndex_dvd_index_of_normal L U

end IsDedekindDomain.FiniteAdeleRing
