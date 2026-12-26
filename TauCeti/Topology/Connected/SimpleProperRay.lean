/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.ProperRay
public import TauCeti.Topology.Path.LoopCancellation
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Simple proper rays via the one-point compactification

In a locally compact, σ-compact Hausdorff, locally path-connected space without compact connected
components, every point starts an injective proper ray. We prove the compactified form: there is
an injective path `Path (p : OnePoint X) ∞` in the one-point compactification from `p` to the
point at infinity. The construction concatenates the locally finite subdivided rays of
`TauCeti.exists_locallyFinite_range_path` using the breakpoints `k / (k + 1) ∈ [0, 1]`, and then
applies `Path.exists_injective_path_range_subset` to remove loops while keeping the endpoints `p`
and `∞`.

## Main results

* `TauCeti.exists_injective_path_to_infty`: every point of such a space starts an injective path to
  the point at infinity of its one-point compactification.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped unitInterval OnePoint

namespace TauCeti

section Breakpoints

/-- Breakpoints `k / (k + 1)` accumulating at `1`. -/
private def brk (k : ℕ) : ℝ := (k : ℝ) / ((k : ℝ) + 1)

private def zeroI : I := ⟨0, by norm_num⟩

private def oneI : I := ⟨1, by norm_num⟩

private lemma brk_zero : brk 0 = (0 : ℝ) := by
  simp [brk]

private lemma brk_lt_one (k : ℕ) : brk k < (1 : ℝ) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [brk, div_lt_one hk]
  exact_mod_cast Nat.lt_succ_self k

private lemma brk_strictMono : StrictMono brk := by
  intro m n hmn
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [brk, brk, div_lt_div_iff₀ hm hn]
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  nlinarith

private lemma brk_tendsto : Tendsto brk atTop (𝓝 (1 : ℝ)) := by
  have h := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (1 : ℝ)
  exact h

private lemma exists_brk_gt {t : ℝ} (ht : t < (1 : ℝ)) : ∃ k : ℕ, t < brk (k + 1) := by
  have hmem : Ioi t ∈ 𝓝 (1 : ℝ) := isOpen_Ioi.mem_nhds ht
  have h := brk_tendsto.eventually hmem
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact ⟨N, by simpa using hN (N + 1) (Nat.le_succ N)⟩

end Breakpoints

section RayConstruction

variable {X : Type*} [TopologicalSpace X]

/-- The index of the subinterval `[brk k, brk (k + 1))` containing `t`, or `0` at `t = 1`. -/
private noncomputable def stepIndex (t : ℝ) : ℕ :=
  if h : t < (1 : ℝ) then Nat.find (exists_brk_gt h) else 0

private lemma stepIndex_eq_find {t : ℝ} (ht : t < (1 : ℝ)) :
    stepIndex t = Nat.find (exists_brk_gt ht) := by
  unfold stepIndex
  rw [dite_eq_left ht]

private lemma brk_stepIndex_lt {t : ℝ} (ht : t < (1 : ℝ)) :
    t < brk (stepIndex t + 1) := by
  rw [stepIndex_eq_find ht]
  exact Nat.find_spec (exists_brk_gt ht)

private lemma brk_stepIndex_le {t : ℝ} (h0 : (0 : ℝ) ≤ t) (ht : t < (1 : ℝ)) :
    brk (stepIndex t) ≤ t := by
  by_cases hk : stepIndex t = 0
  · rw [hk, brk_zero]
    exact h0
  · have hkpos : 0 < stepIndex t := Nat.pos_of_ne_zero hk
    have hnot : ¬ t < brk (stepIndex t) := by
      intro hlt
      have hp : t < brk ((stepIndex t - 1) + 1) := by
        simpa [Nat.sub_add_cancel hkpos] using hlt
      have hle : stepIndex t ≤ stepIndex t - 1 := by
        have hle' : Nat.find (exists_brk_gt ht) ≤ stepIndex t - 1 :=
          Nat.find_min' (exists_brk_gt ht) hp
        rwa [← stepIndex_eq_find ht] at hle'
      omega
    exact le_of_not_gt hnot

private lemma stepIndex_eq_of_mem {k : ℕ} {t : ℝ} (_h0 : (0 : ℝ) ≤ t)
    (hlo : brk k ≤ t) (hhi : t < brk (k + 1)) : stepIndex t = k := by
  have ht : t < (1 : ℝ) := lt_trans hhi (brk_lt_one (k + 1))
  have hspec := brk_stepIndex_lt ht
  have hle : stepIndex t ≤ k := by
    rw [stepIndex_eq_find ht]
    exact Nat.find_min' (exists_brk_gt ht) (by simpa using hhi)
  by_contra hne
  have hlt : stepIndex t < k := lt_of_le_of_ne hle hne
  have hsucc : stepIndex t + 1 ≤ k := Nat.succ_le_of_lt hlt
  have hmono : brk (stepIndex t + 1) ≤ brk k := brk_strictMono.monotone hsucc
  linarith

/-- The affine parameter of `t` in the `k`-th subinterval. -/
private def segAffine (k : ℕ) (t : ℝ) : ℝ :=
  (t - brk k) / (brk (k + 1) - brk k)

private lemma segAffine_denom_pos (k : ℕ) : 0 < brk (k + 1) - brk k := by
  have h := brk_strictMono (Nat.lt_succ_self k)
  linarith

private lemma segAffine_mem_Icc {k : ℕ} {t : ℝ} (hlo : brk k ≤ t) (hhi : t ≤ brk (k + 1)) :
    segAffine k t ∈ Icc (0 : ℝ) 1 := by
  have hden : 0 < brk (k + 1) - brk k := segAffine_denom_pos k
  refine ⟨?_, ?_⟩
  · rw [segAffine, div_nonneg_iff]
    left
    exact ⟨by linarith, hden.le⟩
  · rw [segAffine, div_le_one hden]
    linarith

/-- The continuous map from `I` to `I` sending `t` to the clamped affine parameter in the `k`-th
subinterval. -/
private def localParam (k : ℕ) (t : I) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (segAffine k (t : ℝ))

private lemma continuous_localParam (k : ℕ) : Continuous (localParam k) := by
  unfold localParam segAffine
  have h1 : Continuous (fun t : I => (t : ℝ) - brk k) :=
    continuous_subtypeVal.sub continuous_const
  have h2 : Continuous (fun t : I => ((t : ℝ) - brk k) / (brk (k + 1) - brk k)) :=
    h1.div_const _
  exact continuous_projIcc.comp h2

private lemma localParam_eq_of_mem {k : ℕ} {t : I} (hlo : brk k ≤ t) (hhi : t ≤ brk (k + 1)) :
    localParam k t = ⟨segAffine k t, segAffine_mem_Icc hlo hhi⟩ := by
  unfold localParam
  exact Set.projIcc_of_mem zero_le_one (segAffine_mem_Icc hlo hhi)

private lemma localParam_zero (k : ℕ) : localParam k 0 = zeroI := by
  have hbrk_nonneg : (0 : ℝ) ≤ brk k := by
    rw [brk]
    positivity
  have hle : segAffine k 0 ≤ (0 : ℝ) := by
    rw [segAffine, div_nonpos_iff]
    exact Or.inr ⟨by linarith, (segAffine_denom_pos k).le⟩
  have h := Set.projIcc_eq_left (a := (0 : ℝ)) (b := 1) (by norm_num) (x := segAffine k 0)
  change Set.projIcc (0 : ℝ) 1 zero_le_one (segAffine k 0) = zeroI
  rw [h.mpr hle]
  apply Subtype.ext
  rfl

private lemma localParam_one {k : ℕ} (t : I) (ht : (t : ℝ) = brk (k + 1)) :
    localParam k t = oneI := by
  have hlo : brk k ≤ (t : ℝ) := by
    rw [ht]
    exact (brk_strictMono (Nat.lt_succ_self k)).le
  have hhi : (t : ℝ) ≤ brk (k + 1) := by rw [ht]
  rw [localParam_eq_of_mem hlo hhi]
  apply Subtype.ext
  change segAffine k t = 1
  rw [segAffine, ht]
  exact div_self (segAffine_denom_pos k).ne'

private lemma localParam_succ_eq_zero {k : ℕ} (t : I) (ht : (t : ℝ) = brk (k + 1)) :
    localParam (k + 1) t = zeroI := by
  have hlo : brk (k + 1) ≤ (t : ℝ) := by rw [ht]
  have hhi : (t : ℝ) ≤ brk ((k + 1) + 1) := by
    rw [ht]
    exact (brk_strictMono (Nat.lt_succ_self (k + 1))).le
  rw [localParam_eq_of_mem hlo hhi]
  apply Subtype.ext
  change segAffine (k + 1) t = 0
  rw [segAffine, ht, sub_self, zero_div]

variable {z : ℕ → X} {q : ∀ k, Path (z k) (z (k + 1))}

/-- The `k`-th path, reparametrized on `I` and mapped to the one-point compactification. -/
private def piece (q : ∀ k, Path (z k) (z (k + 1))) (k : ℕ) (t : I) : OnePoint X :=
  ((q k) (localParam k t) : OnePoint X)

private lemma continuous_piece (q : ∀ k, Path (z k) (z (k + 1))) (k : ℕ) :
    Continuous (piece q k) :=
  OnePoint.continuous_coe.comp ((q k).continuous.comp (continuous_localParam k))

private lemma piece_succ_endpoint {k : ℕ} (t : I) (ht : (t : ℝ) = brk (k + 1)) :
    piece q (k + 1) t = piece q k t := by
  unfold piece
  rw [localParam_succ_eq_zero t ht, localParam_one t ht]
  have h1 : (q (k + 1)) zeroI = z (k + 1) := by
    simp [zeroI]
  have h2 : (q k) oneI = z (k + 1) := by
    simp [oneI]
  rw [h1, h2]

/-- The concatenated map to the one-point compactification, with `rayOnePoint 1 = ∞`. -/
private noncomputable def rayOnePoint (z : ℕ → X) (q : ∀ k, Path (z k) (z (k + 1)))
    (t : I) : OnePoint X :=
  if _h : (t : ℝ) < 1 then piece q (stepIndex (t : ℝ)) t else ∞

private lemma rayOnePoint_eq_piece_of_mem {k : ℕ} {t : I}
    (hlo : brk k ≤ (t : ℝ)) (hhi : (t : ℝ) ≤ brk (k + 1)) :
    rayOnePoint z q t = piece q k t := by
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_lt hhi (brk_lt_one (k + 1))
  rcases eq_or_lt_of_le hhi with hEq | hlt
  · have hstep : stepIndex (t : ℝ) = k + 1 := by
      refine stepIndex_eq_of_mem (k := k + 1) t.property.1 ?_ ?_
      · rw [hEq]
      · rw [hEq]
        exact brk_strictMono (Nat.lt_succ_self (k + 1))
    rw [rayOnePoint, dite_eq_left ht1, hstep]
    exact piece_succ_endpoint (q := q) t hEq
  · have hstep : stepIndex (t : ℝ) = k := stepIndex_eq_of_mem t.property.1 hlo hlt
    rw [rayOnePoint, dite_eq_left ht1, hstep]

private lemma isClosed_interval_I (k : ℕ) :
    IsClosed {t : I | brk k ≤ (t : ℝ) ∧ (t : ℝ) ≤ brk (k + 1)} := by
  have h := (isClosed_Icc (a := brk k) (b := brk (k + 1))).preimage
    (f := fun t : I => (t : ℝ)) continuous_subtypeVal
  convert h using 1
  ext t
  simp [Set.mem_Icc]

private lemma continuousOn_rayOnePoint_interval (k : ℕ) :
    ContinuousOn (rayOnePoint z q) {t : I | brk k ≤ (t : ℝ) ∧ (t : ℝ) ≤ brk (k + 1)} := by
  have hEq : EqOn (rayOnePoint z q) (piece q k)
      {t : I | brk k ≤ (t : ℝ) ∧ (t : ℝ) ≤ brk (k + 1)} :=
    fun t ht => rayOnePoint_eq_piece_of_mem ht.1 ht.2
  exact (continuous_piece q k).continuousOn.congr hEq

private lemma continuousAt_rayOnePoint_of_lt {t : I} (ht : (t : ℝ) < 1) :
    ContinuousAt (rayOnePoint z q) t := by
  have h0 : (0 : ℝ) ≤ t := t.property.1
  have hlo : brk (stepIndex (t : ℝ)) ≤ (t : ℝ) := brk_stepIndex_le h0 ht
  have hhi : (t : ℝ) < brk (stepIndex (t : ℝ) + 1) := brk_stepIndex_lt ht
  set k := stepIndex (t : ℝ)
  rcases lt_or_eq_of_le hlo with hgt | hEq
  · -- interior of the `k`-th interval
    let U : Set I := {s : I | brk k < (s : ℝ) ∧ (s : ℝ) < brk (k + 1)}
    have hUopen : IsOpen U := isOpen_Ioo.preimage continuous_subtypeVal
    have htU : t ∈ U := ⟨hgt, hhi⟩
    have hsub : U ⊆ {s : I | brk k ≤ (s : ℝ) ∧ (s : ℝ) ≤ brk (k + 1)} := by
      intro s hs
      exact ⟨hs.1.le, hs.2.le⟩
    exact (continuousOn_rayOnePoint_interval (z := z) (q := q) k).continuousAt
      (Filter.mem_of_superset (hUopen.mem_nhds htU) hsub)
  · -- at the breakpoint `t = brk k`
    by_cases hk : k = 0
    · have ht0 : t = 0 := by
        apply Subtype.ext
        change (t : ℝ) = 0
        rw [← hEq, hk, brk_zero]
      let U : Set I := {s : I | (s : ℝ) < brk 1}
      have hUopen : IsOpen U := isOpen_Iio.preimage continuous_subtypeVal
      have htU : t ∈ U := by
        rw [ht0]
        change (0 : ℝ) < brk 1
        norm_num [brk]
      have hsub : U ⊆ {s : I | brk 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ brk 1} := by
        intro s hs
        exact ⟨by simpa [brk_zero] using s.property.1, hs.le⟩
      exact (continuousOn_rayOnePoint_interval (z := z) (q := q) 0).continuousAt
        (Filter.mem_of_superset (hUopen.mem_nhds htU) hsub)
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hprev : brk (k - 1) < (t : ℝ) := by
        rw [← hEq]
        have hk' : k - 1 + 1 = k := Nat.sub_add_cancel (by omega : 1 ≤ k)
        simpa [hk'] using brk_strictMono (Nat.lt_succ_self (k - 1))
      have hnext : (t : ℝ) < brk (k + 1) := hhi
      let U : Set I := {s : I | brk (k - 1) < (s : ℝ) ∧ (s : ℝ) < brk (k + 1)}
      have hUopen : IsOpen U := isOpen_Ioo.preimage continuous_subtypeVal
      have htU : t ∈ U := ⟨hprev, hnext⟩
      have hsub : U ⊆ {s : I | brk (k - 1) ≤ (s : ℝ) ∧ (s : ℝ) ≤ brk ((k - 1) + 1)} ∪
          {s : I | brk k ≤ (s : ℝ) ∧ (s : ℝ) ≤ brk (k + 1)} := by
        intro s hs
        have hk' : k - 1 + 1 = k := Nat.sub_add_cancel (by omega : 1 ≤ k)
        rcases le_total (s : ℝ) (brk k) with hle | hge
        · left
          refine ⟨hs.1.le, ?_⟩
          rw [hk']
          exact hle
        · right
          exact ⟨hge, hs.2.le⟩
      have hcontUnion : ContinuousOn (rayOnePoint z q)
          ({s : I | brk (k - 1) ≤ (s : ℝ) ∧ (s : ℝ) ≤ brk ((k - 1) + 1)} ∪
            {s : I | brk k ≤ (s : ℝ) ∧ (s : ℝ) ≤ brk (k + 1)}) :=
        (continuousOn_rayOnePoint_interval (z := z) (q := q) (k - 1)).union_of_isClosed
          (continuousOn_rayOnePoint_interval (z := z) (q := q) k)
          (isClosed_interval_I (k - 1)) (isClosed_interval_I k)
      exact hcontUnion.continuousAt (Filter.mem_of_superset (hUopen.mem_nhds htU) hsub)

private lemma rayOnePoint_zero : rayOnePoint z q 0 = (z 0 : OnePoint X) := by
  rw [rayOnePoint_eq_piece_of_mem (k := 0) (t := 0)
    (by simp [brk_zero]) (by simp [brk])]
  unfold piece
  rw [localParam_zero]
  simp [zeroI]

private lemma rayOnePoint_one : rayOnePoint z q 1 = ∞ := by
  unfold rayOnePoint
  rw [dite_eq_right (by norm_num)]

private lemma continuousAt_rayOnePoint_one
    (hfin : LocallyFinite fun ik : Unit × ℕ => range (q ik.2)) :
    ContinuousAt (rayOnePoint z q) (1 : I) := by
  have hval : rayOnePoint z q (1 : I) = ∞ := rayOnePoint_one
  rw [ContinuousAt, hval]
  change map (rayOnePoint z q) (𝓝 (1 : I)) ≤ 𝓝 (∞ : OnePoint X)
  rw [OnePoint.le_nhds_infty]
  intro K _hKclosed hKcompact
  rw [Filter.mem_map]
  let F : Finset (Unit × ℕ) :=
    (LocallyFinite.finite_nonempty_inter_compact hfin hKcompact).toFinset
  let N : ℕ := F.sup fun ik : Unit × ℕ => ik.2
  have hN : ∀ k : ℕ, N < k → Disjoint (range (q k)) K := by
    intro k hk
    rw [Set.disjoint_left]
    intro y hyq hyK
    have hmem : ((), k) ∈ F := by
      change ((), k) ∈ (LocallyFinite.finite_nonempty_inter_compact hfin hKcompact).toFinset
      rw [Set.Finite.mem_toFinset]
      exact ⟨y, hyq, hyK⟩
    have hle : k ≤ N := Finset.le_sup (f := fun ik : Unit × ℕ => ik.2) hmem
    omega
  let U0 : Set I := {t : I | brk (N + 1) < (t : ℝ)}
  have hU0open : IsOpen U0 := isOpen_Ioi.preimage continuous_subtypeVal
  have h1mem : (1 : I) ∈ U0 := by
    change brk (N + 1) < ((1 : I) : ℝ)
    simpa using brk_lt_one (N + 1)
  have hsub : U0 ⊆ rayOnePoint z q ⁻¹' ((↑) '' Kᶜ ∪ {∞}) := by
    intro t ht
    change brk (N + 1) < (t : ℝ) at ht
    by_cases ht1 : (t : ℝ) < 1
    · have hstep_gt : N < stepIndex (t : ℝ) := by
        by_contra hnot
        have hle : stepIndex (t : ℝ) ≤ N := le_of_not_gt hnot
        have hsup : stepIndex (t : ℝ) + 1 ≤ N + 1 := Nat.succ_le_succ hle
        have hmono : brk (stepIndex (t : ℝ) + 1) ≤ brk (N + 1) :=
          brk_strictMono.monotone hsup
        have hlt := brk_stepIndex_lt ht1
        linarith
      have hval : rayOnePoint z q t = piece q (stepIndex (t : ℝ)) t := by
        unfold rayOnePoint
        rw [dite_eq_left ht1]
      change rayOnePoint z q t ∈ (↑) '' Kᶜ ∪ {∞}
      rw [hval]
      refine Or.inl ⟨(q (stepIndex (t : ℝ)) (localParam (stepIndex (t : ℝ)) t)), ?_, rfl⟩
      intro hmemK
      exact Set.disjoint_left.mp (hN (stepIndex (t : ℝ)) hstep_gt)
        ⟨localParam (stepIndex (t : ℝ)) t, rfl⟩ hmemK
    · have ht_eq : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht1))
      change rayOnePoint z q t ∈ ((↑) '' Kᶜ ∪ {∞})
      rw [ht_eq, rayOnePoint_one]
      exact Or.inr rfl
  exact Filter.mem_of_superset (hU0open.mem_nhds h1mem) hsub

private lemma continuous_rayOnePoint
    (hfin : LocallyFinite fun ik : Unit × ℕ => range (q ik.2)) :
    Continuous (rayOnePoint z q) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : (t : ℝ) < 1
  · exact continuousAt_rayOnePoint_of_lt ht
  · have ht_eq : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
    rw [ht_eq]
    exact continuousAt_rayOnePoint_one (z := z) (q := q) hfin

end RayConstruction

section Existence

variable {X : Type*} [TopologicalSpace X] [T2Space X] [WeaklyLocallyCompactSpace X]
  [LocallyPathConnectedSpace X] [SigmaCompactSpace X]

/-- **Simple proper rays.** Every point of a locally compact, σ-compact Hausdorff, locally
path-connected space with no compact connected component starts an injective path to the point at
infinity of its one-point compactification. Equivalently, it starts an injective proper ray. -/
theorem exists_injective_path_to_infty (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) (p : X) :
    ∃ γ : Path (p : OnePoint X) ∞, Function.Injective γ := by
  obtain ⟨z, q, hz0, hq⟩ :=
    exists_locallyFinite_range_path (X := X) hX (fun _ : Unit => p) (locallyFinite_of_finite _)
  let z' : ℕ → X := fun k => z () k
  let q' : ∀ k, Path (z' k) (z' (k + 1)) := fun k => q () k
  have hz0' : z' 0 = p := hz0 ()
  have hfin : LocallyFinite fun ik : Unit × ℕ => range (q' ik.2) := by
    simpa [q'] using hq
  have hcont : Continuous (rayOnePoint z' q') :=
    continuous_rayOnePoint (z := z') (q := q') hfin
  let γ : Path (p : OnePoint X) ∞ :=
    { toFun := rayOnePoint z' q'
      continuous_toFun := hcont
      source' := by
        rw [rayOnePoint_zero, hz0']
      target' := rayOnePoint_one }
  obtain ⟨δ, hδ, -⟩ := Path.exists_injective_path_range_subset γ (OnePoint.coe_ne_infty p)
  exact ⟨δ, hδ⟩

end Existence

end TauCeti
