/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.PNat.Prime
public import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Data.Nat.GCD

/-!
# Level functions for open subgroups relative to a congruence basis

Given a family `Γ : ℕ+ → OpenSubgroup G` such that every open subgroup `U : OpenSubgroup G`
contains some `Γ n`, `OpenSubgroup.pnatLevel Γ hΓ U` is the least positive integer `N` with
`Γ N ≤ U`. When `Γ` is antitone under divisibility and satisfies `Γ (PNat.gcd m n) = Γ m ⊔ Γ n`
and `Γ 1 = ⊤`, this level characterizes containment (`Γ N ≤ U ↔ U.pnatLevel Γ hΓ ∣ N`),
identifies `⊤` as level `1`, reverses inclusion as divisibility, and sends intersections to LCMs
whenever `Γ (PNat.lcm m n) = Γ m ⊓ Γ n`.

For `ℕ`-indexed antitone families `K : ℕ → OpenSubgroup G` (such as `p`-power congruence kernels
in `GLₙ(ℤ_p)`), `OpenSubgroup.natLevel K hK U` picks the least exponent `k : ℕ` with `K k ≤ U`.

## Main definitions

* `OpenSubgroup.pnatLevel`, `OpenSubgroup.pnatLevelPNat`: the minimal positive `N` with
  `Γ N ≤ U`.
* `OpenSubgroup.natLevel`: the minimal `k : ℕ` with `K k ≤ U`.

## Main results

* `OpenSubgroup.apply_pnatLevel_le`, `OpenSubgroup.apply_le_iff_pnatLevel_dvd`,
  `OpenSubgroup.pnatLevel_top`, `OpenSubgroup.pnatLevel_eq_one_iff`,
  `OpenSubgroup.pnatLevel_dvd_of_le`, `OpenSubgroup.pnatLevel_inf`: characteristic laws for
  `OpenSubgroup.pnatLevel`.
* `OpenSubgroup.apply_natLevel_le`, `OpenSubgroup.apply_le_iff_natLevel_le`,
  `OpenSubgroup.natLevel_top`, `OpenSubgroup.natLevel_eq_zero_iff`: characteristic laws for
  `OpenSubgroup.natLevel`.
-/

public section

namespace OpenSubgroup

section PNatLevel

variable {G : Type*} [Group G] [TopologicalSpace G]

private theorem exists_nat_pos_le (Γ : ℕ+ → OpenSubgroup G)
    (hΓ : ∀ U : OpenSubgroup G, ∃ n : ℕ+, Γ n ≤ U) (U : OpenSubgroup G) :
    ∃ n : ℕ, ∃ h : 0 < n, Γ ⟨n, h⟩ ≤ U := by
  obtain ⟨n, hn⟩ := hΓ U
  exact ⟨n, n.pos, hn⟩

/-- The least positive integer `N` such that `Γ N ≤ U`, for a `ℕ+`-indexed family of open
subgroups `Γ` coinitial in `OpenSubgroup G`. -/
noncomputable def pnatLevel (Γ : ℕ+ → OpenSubgroup G)
    (hΓ : ∀ U : OpenSubgroup G, ∃ n : ℕ+, Γ n ≤ U) (U : OpenSubgroup G) : ℕ := by
  classical
  exact Nat.find (exists_nat_pos_le Γ hΓ U)

/-- `OpenSubgroup.pnatLevel` is always positive. -/
theorem pnatLevel_pos (Γ : ℕ+ → OpenSubgroup G)
    (hΓ : ∀ U : OpenSubgroup G, ∃ n : ℕ+, Γ n ≤ U) (U : OpenSubgroup G) :
    0 < U.pnatLevel Γ hΓ := by
  classical
  exact (Nat.find_spec (exists_nat_pos_le Γ hΓ U)).1

/-- `OpenSubgroup.pnatLevel` bundled as a positive natural number. -/
noncomputable def pnatLevelPNat (Γ : ℕ+ → OpenSubgroup G)
    (hΓ : ∀ U : OpenSubgroup G, ∃ n : ℕ+, Γ n ≤ U) (U : OpenSubgroup G) : ℕ+ :=
  ⟨U.pnatLevel Γ hΓ, U.pnatLevel_pos Γ hΓ⟩

@[simp]
theorem coe_pnatLevelPNat (Γ : ℕ+ → OpenSubgroup G)
    (hΓ : ∀ U : OpenSubgroup G, ∃ n : ℕ+, Γ n ≤ U) (U : OpenSubgroup G) :
    (U.pnatLevelPNat Γ hΓ : ℕ) = U.pnatLevel Γ hΓ :=
  (rfl)

/-- Every open subgroup `U` contains `Γ (U.pnatLevelPNat Γ hΓ)`. -/
theorem apply_pnatLevel_le (Γ : ℕ+ → OpenSubgroup G)
    (hΓ : ∀ U : OpenSubgroup G, ∃ n : ℕ+, Γ n ≤ U) (U : OpenSubgroup G) :
    Γ (U.pnatLevelPNat Γ hΓ) ≤ U := by
  classical
  exact (Nat.find_spec (exists_nat_pos_le Γ hΓ U)).2

/-- `Γ N ≤ U` if and only if `U.pnatLevel Γ hΓ` divides `N`, when `Γ` is antitone under
divisibility and turns `PNat.gcd` into joins. -/
theorem apply_le_iff_pnatLevel_dvd [IsTopologicalGroup G] {Γ : ℕ+ → OpenSubgroup G}
    {hΓ : ∀ U : OpenSubgroup G, ∃ n : ℕ+, Γ n ≤ U}
    (hdvd : ∀ {m n : ℕ+}, (m : ℕ) ∣ n → Γ n ≤ Γ m)
    (hgcd : ∀ m n : ℕ+, Γ (PNat.gcd m n) = Γ m ⊔ Γ n)
    {U : OpenSubgroup G} {N : ℕ+} :
    Γ N ≤ U ↔ U.pnatLevel Γ hΓ ∣ N := by
  classical
  refine ⟨fun hN ↦ Nat.find_dvd_of_gcd_closed (exists_nat_pos_le Γ hΓ U) (fun h ↦ h.1) ?_
      ⟨N.pos, hN⟩,
    fun hdiv ↦ (hdvd hdiv).trans (U.apply_pnatLevel_le Γ hΓ)⟩
  rintro m n ⟨hm, hGm⟩ ⟨hn, hGn⟩
  refine ⟨Nat.gcd_pos_of_pos_left n hm, ?_⟩
  have hsup : Γ ⟨m, hm⟩ ⊔ Γ ⟨n, hn⟩ ≤ U := sup_le hGm hGn
  rwa [← hgcd ⟨m, hm⟩ ⟨n, hn⟩] at hsup

/-- `U.pnatLevel Γ hΓ ≤ N` whenever `Γ N ≤ U`. -/
theorem pnatLevel_le_of_apply_le [IsTopologicalGroup G] {Γ : ℕ+ → OpenSubgroup G}
    {hΓ : ∀ U : OpenSubgroup G, ∃ n : ℕ+, Γ n ≤ U}
    (hdvd : ∀ {m n : ℕ+}, (m : ℕ) ∣ n → Γ n ≤ Γ m)
    (hgcd : ∀ m n : ℕ+, Γ (PNat.gcd m n) = Γ m ⊔ Γ n)
    {U : OpenSubgroup G} {N : ℕ+} (h : Γ N ≤ U) :
    U.pnatLevel Γ hΓ ≤ N :=
  Nat.le_of_dvd N.pos ((apply_le_iff_pnatLevel_dvd hdvd hgcd).mp h)

/-- The whole group `⊤` has level `1`. -/
theorem pnatLevel_top [IsTopologicalGroup G] {Γ : ℕ+ → OpenSubgroup G}
    {hΓ : ∀ U : OpenSubgroup G, ∃ n : ℕ+, Γ n ≤ U}
    (hdvd : ∀ {m n : ℕ+}, (m : ℕ) ∣ n → Γ n ≤ Γ m)
    (hgcd : ∀ m n : ℕ+, Γ (PNat.gcd m n) = Γ m ⊔ Γ n) :
    (⊤ : OpenSubgroup G).pnatLevel Γ hΓ = 1 :=
  Nat.dvd_one.mp ((apply_le_iff_pnatLevel_dvd hdvd hgcd (U := ⊤) (N := 1)).mp le_top)

/-- When `Γ 1 = ⊤`, an open subgroup has level `1` if and only if it is `⊤`. -/
theorem pnatLevel_eq_one_iff [IsTopologicalGroup G] {Γ : ℕ+ → OpenSubgroup G}
    {hΓ : ∀ U : OpenSubgroup G, ∃ n : ℕ+, Γ n ≤ U}
    (hdvd : ∀ {m n : ℕ+}, (m : ℕ) ∣ n → Γ n ≤ Γ m)
    (hgcd : ∀ m n : ℕ+, Γ (PNat.gcd m n) = Γ m ⊔ Γ n)
    (h1 : Γ 1 = ⊤) (U : OpenSubgroup G) :
    U.pnatLevel Γ hΓ = 1 ↔ U = ⊤ := by
  refine ⟨fun h ↦ eq_top_iff.mpr ?_, fun htop ↦ htop ▸ pnatLevel_top hdvd hgcd⟩
  rw [← h1]
  exact (apply_le_iff_pnatLevel_dvd hdvd hgcd).mpr (h ▸ one_dvd _)

/-- Inclusion reverses divisibility of levels: `U₁ ≤ U₂` implies
`U₂.pnatLevel Γ hΓ ∣ U₁.pnatLevel Γ hΓ`. -/
theorem pnatLevel_dvd_of_le [IsTopologicalGroup G] {Γ : ℕ+ → OpenSubgroup G}
    {hΓ : ∀ U : OpenSubgroup G, ∃ n : ℕ+, Γ n ≤ U}
    (hdvd : ∀ {m n : ℕ+}, (m : ℕ) ∣ n → Γ n ≤ Γ m)
    (hgcd : ∀ m n : ℕ+, Γ (PNat.gcd m n) = Γ m ⊔ Γ n)
    {U₁ U₂ : OpenSubgroup G} (h : U₁ ≤ U₂) :
    U₂.pnatLevel Γ hΓ ∣ U₁.pnatLevel Γ hΓ :=
  (apply_le_iff_pnatLevel_dvd hdvd hgcd).mp ((U₁.apply_pnatLevel_le Γ hΓ).trans h)

/-- The level of `Γ N` divides `N`. -/
theorem pnatLevel_apply_dvd [IsTopologicalGroup G] {Γ : ℕ+ → OpenSubgroup G}
    {hΓ : ∀ U : OpenSubgroup G, ∃ n : ℕ+, Γ n ≤ U}
    (hdvd : ∀ {m n : ℕ+}, (m : ℕ) ∣ n → Γ n ≤ Γ m)
    (hgcd : ∀ m n : ℕ+, Γ (PNat.gcd m n) = Γ m ⊔ Γ n) (N : ℕ+) :
    (Γ N).pnatLevel Γ hΓ ∣ N :=
  (apply_le_iff_pnatLevel_dvd hdvd hgcd (U := Γ N) (N := N)).mp le_rfl

/-- When `Γ` faithfully reflects divisibility, `Γ N` has level `N`. -/
theorem pnatLevel_apply_eq [IsTopologicalGroup G] {Γ : ℕ+ → OpenSubgroup G}
    {hΓ : ∀ U : OpenSubgroup G, ∃ n : ℕ+, Γ n ≤ U}
    (hdvd : ∀ {m n : ℕ+}, (m : ℕ) ∣ n → Γ n ≤ Γ m)
    (hgcd : ∀ m n : ℕ+, Γ (PNat.gcd m n) = Γ m ⊔ Γ n)
    (hiff : ∀ {m n : ℕ+}, Γ n ≤ Γ m ↔ (m : ℕ) ∣ n) (N : ℕ+) :
    (Γ N).pnatLevel Γ hΓ = N :=
  Nat.dvd_antisymm (pnatLevel_apply_dvd hdvd hgcd N)
    (hiff.mp ((Γ N).apply_pnatLevel_le Γ hΓ))

/-- When `Γ` turns `PNat.lcm` into intersections, the level of `U₁ ⊓ U₂` is the LCM of the
levels of `U₁` and `U₂`. -/
theorem pnatLevel_inf [IsTopologicalGroup G] {Γ : ℕ+ → OpenSubgroup G}
    {hΓ : ∀ U : OpenSubgroup G, ∃ n : ℕ+, Γ n ≤ U}
    (hdvd : ∀ {m n : ℕ+}, (m : ℕ) ∣ n → Γ n ≤ Γ m)
    (hgcd : ∀ m n : ℕ+, Γ (PNat.gcd m n) = Γ m ⊔ Γ n)
    (hlcm : ∀ m n : ℕ+, Γ (PNat.lcm m n) = Γ m ⊓ Γ n)
    (U₁ U₂ : OpenSubgroup G) :
    (U₁ ⊓ U₂).pnatLevel Γ hΓ = Nat.lcm (U₁.pnatLevel Γ hΓ) (U₂.pnatLevel Γ hΓ) := by
  have hL : Γ (PNat.lcm (U₁.pnatLevelPNat Γ hΓ) (U₂.pnatLevelPNat Γ hΓ)) ≤ U₁ ⊓ U₂ := by
    have hinf : Γ (U₁.pnatLevelPNat Γ hΓ) ⊓ Γ (U₂.pnatLevelPNat Γ hΓ) ≤ U₁ ⊓ U₂ :=
      inf_le_inf (U₁.apply_pnatLevel_le Γ hΓ) (U₂.apply_pnatLevel_le Γ hΓ)
    rwa [← hlcm (U₁.pnatLevelPNat Γ hΓ) (U₂.pnatLevelPNat Γ hΓ)] at hinf
  have hdiv : (U₁ ⊓ U₂).pnatLevel Γ hΓ ∣
      Nat.lcm (U₁.pnatLevel Γ hΓ) (U₂.pnatLevel Γ hΓ) := by
    simpa [PNat.lcm_coe] using (apply_le_iff_pnatLevel_dvd hdvd hgcd).mp hL
  exact Nat.dvd_antisymm hdiv
    (Nat.lcm_dvd (pnatLevel_dvd_of_le hdvd hgcd inf_le_left)
      (pnatLevel_dvd_of_le hdvd hgcd inf_le_right))

end PNatLevel

section NatLevel

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The least natural number `k` such that `K k ≤ U`, for a `ℕ`-indexed family of open
subgroups `K` coinitial in `OpenSubgroup G`. -/
noncomputable def natLevel (K : ℕ → OpenSubgroup G)
    (hK : ∀ U : OpenSubgroup G, ∃ k : ℕ, K k ≤ U) (U : OpenSubgroup G) : ℕ := by
  classical
  exact Nat.find (hK U)

/-- Every open subgroup `U` contains `K (U.natLevel K hK)`. -/
theorem apply_natLevel_le (K : ℕ → OpenSubgroup G)
    (hK : ∀ U : OpenSubgroup G, ∃ k : ℕ, K k ≤ U) (U : OpenSubgroup G) :
    K (U.natLevel K hK) ≤ U := by
  classical
  exact Nat.find_spec (hK U)

/-- `K k ≤ U` if and only if `U.natLevel K hK ≤ k`, when `K` is antitone. -/
theorem apply_le_iff_natLevel_le {K : ℕ → OpenSubgroup G}
    {hK : ∀ U : OpenSubgroup G, ∃ k : ℕ, K k ≤ U} (hanti : Antitone K)
    {U : OpenSubgroup G} {k : ℕ} :
    K k ≤ U ↔ U.natLevel K hK ≤ k := by
  classical
  exact ⟨fun hk ↦ Nat.find_min' (hK U) hk,
    fun hle ↦ (hanti hle).trans (U.apply_natLevel_le K hK)⟩

/-- `⊤` has `natLevel` equal to `0`. -/
theorem natLevel_top (K : ℕ → OpenSubgroup G)
    (hK : ∀ U : OpenSubgroup G, ∃ k : ℕ, K k ≤ U) :
    (⊤ : OpenSubgroup G).natLevel K hK = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (hK ⊤) le_top)

/-- When `K 0 = ⊤`, an open subgroup has `natLevel` equal to `0` if and only if it is `⊤`. -/
theorem natLevel_eq_zero_iff {K : ℕ → OpenSubgroup G}
    {hK : ∀ U : OpenSubgroup G, ∃ k : ℕ, K k ≤ U} (hanti : Antitone K) (h0 : K 0 = ⊤)
    (U : OpenSubgroup G) :
    U.natLevel K hK = 0 ↔ U = ⊤ := by
  refine ⟨fun h ↦ eq_top_iff.mpr ?_, fun htop ↦ htop ▸ natLevel_top K hK⟩
  rw [← h0]
  exact (apply_le_iff_natLevel_le hanti).mpr h.le

end NatLevel

end OpenSubgroup
