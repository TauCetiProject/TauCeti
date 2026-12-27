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

private lemma brk_zero : brk 0 = (0 : ℝ) := by
  simp [brk]

private lemma brk_strictMono : StrictMono brk := by
  intro m n hmn
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [brk, brk, div_lt_div_iff₀ hm hn]
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  nlinarith

private lemma brk_lt_one (k : ℕ) : brk k < (1 : ℝ) := by
  have h : Tendsto brk atTop (𝓝 (1 : ℝ)) := tendsto_natCast_div_add_atTop (1 : ℝ)
  exact brk_strictMono.gt_of_tendsto h k

private lemma exists_brk_gt {t : ℝ} (ht : t < (1 : ℝ)) : ∃ k : ℕ, t < brk (k + 1) := by
  have hmem : Ioi t ∈ 𝓝 (1 : ℝ) := isOpen_Ioi.mem_nhds ht
  have h : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually hmem)
  exact ⟨N, by simpa [brk] using hN (N + 1) (Nat.le_succ N)⟩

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

private lemma stepIndex_eq_of_mem {k : ℕ} {t : ℝ}
    (hlo : brk k ≤ t) (hhi : t < brk (k + 1)) : stepIndex t = k := by
  have ht : t < (1 : ℝ) := lt_trans hhi (brk_lt_one (k + 1))
  rw [stepIndex_eq_find ht, Nat.find_eq_iff]
  refine ⟨by simpa using hhi, ?_⟩
  intro m hm hlt
  have hle : m + 1 ≤ k := by omega
  have hmono : brk (m + 1) ≤ brk k := brk_strictMono.monotone hle
  linarith

/-- The affine parameter of `t` in the `k`-th subinterval. -/
private def segAffine (k : ℕ) (t : ℝ) : ℝ :=
  (t - brk k) / (brk (k + 1) - brk k)

private lemma segAffine_denom_pos (k : ℕ) : 0 < brk (k + 1) - brk k := by
  have h := brk_strictMono (Nat.lt_succ_self k)
  linarith

private lemma continuous_segAffine (k : ℕ) : Continuous (fun t : I => segAffine k (t : ℝ)) := by
  unfold segAffine
  exact (continuous_subtypeVal.sub continuous_const).div_const _

private lemma segAffine_brk (k : ℕ) : segAffine k (brk k) = 0 := by
  simp [segAffine]

private lemma segAffine_brk_succ (k : ℕ) : segAffine k (brk (k + 1)) = 1 := by
  have hne : brk (k + 1) - brk k ≠ 0 := (segAffine_denom_pos k).ne'
  unfold segAffine
  field_simp [hne]

variable {z : ℕ → X} {q : ∀ k, Path (z k) (z (k + 1))}

/-- The `k`-th path, reparametrized on `I` by `Path.extend` and mapped to the one-point
compactification. -/
private def piece (q : ∀ k, Path (z k) (z (k + 1))) (k : ℕ) (t : I) : OnePoint X :=
  ((q k).extend (segAffine k (t : ℝ)) : OnePoint X)

private lemma continuous_piece (q : ∀ k, Path (z k) (z (k + 1))) (k : ℕ) :
    Continuous (piece q k) :=
  OnePoint.continuous_coe.comp ((q k).continuous_extend.comp (continuous_segAffine k))

private lemma piece_succ_endpoint {k : ℕ} (t : I) (ht : (t : ℝ) = brk (k + 1)) :
    piece q (k + 1) t = piece q k t := by
  unfold piece
  have h0 : segAffine (k + 1) (t : ℝ) = 0 := by rw [ht]; exact segAffine_brk (k + 1)
  have h1 : segAffine k (t : ℝ) = 1 := by rw [ht]; exact segAffine_brk_succ k
  rw [h0, h1, Path.extend_zero, Path.extend_one]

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
      refine stepIndex_eq_of_mem (k := k + 1) ?_ ?_
      · rw [hEq]
      · rw [hEq]
        exact brk_strictMono (Nat.lt_succ_self (k + 1))
    rw [rayOnePoint, dite_eq_left ht1, hstep]
    exact piece_succ_endpoint (q := q) t hEq
  · have hstep : stepIndex (t : ℝ) = k := stepIndex_eq_of_mem hlo hlt
    rw [rayOnePoint, dite_eq_left ht1, hstep]

private lemma continuousOn_rayOnePoint_interval (k : ℕ) :
    ContinuousOn (rayOnePoint z q) {t : I | brk k ≤ (t : ℝ) ∧ (t : ℝ) ≤ brk (k + 1)} := by
  have hEq : EqOn (rayOnePoint z q) (piece q k)
      {t : I | brk k ≤ (t : ℝ) ∧ (t : ℝ) ≤ brk (k + 1)} :=
    fun t ht => rayOnePoint_eq_piece_of_mem ht.1 ht.2
  exact (continuous_piece q k).continuousOn.congr hEq

private lemma continuousOn_rayOnePoint_Iic (k : ℕ) :
    ContinuousOn (rayOnePoint z q) {t : I | (t : ℝ) ≤ brk (k + 1)} := by
  induction k with
  | zero =>
      have hEq : EqOn (rayOnePoint z q) (piece q 0) {t : I | (t : ℝ) ≤ brk 1} := by
        intro t ht
        refine rayOnePoint_eq_piece_of_mem (k := 0) (t := t) ?_ ht
        simpa [brk_zero] using t.property.1
      exact (continuous_piece q 0).continuousOn.congr hEq
  | succ k ih =>
      have hclosed1 : IsClosed {t : I | (t : ℝ) ≤ brk (k + 1)} :=
        isClosed_Iic.preimage continuous_subtypeVal
      have hclosed2 : IsClosed {t : I | brk (k + 1) ≤ (t : ℝ) ∧ (t : ℝ) ≤ brk (k + 2)} :=
        isClosed_Icc.preimage continuous_subtypeVal
      have hcont2 : ContinuousOn (rayOnePoint z q)
          {t : I | brk (k + 1) ≤ (t : ℝ) ∧ (t : ℝ) ≤ brk (k + 2)} :=
        continuousOn_rayOnePoint_interval (z := z) (q := q) (k + 1)
      have hunion : ({t : I | (t : ℝ) ≤ brk (k + 2)} : Set I) =
          {t : I | (t : ℝ) ≤ brk (k + 1)} ∪
            {t : I | brk (k + 1) ≤ (t : ℝ) ∧ (t : ℝ) ≤ brk (k + 2)} := by
        have hle : brk (k + 1) ≤ brk (k + 2) :=
          (brk_strictMono (Nat.lt_succ_self (k + 1))).le
        have h := Set.Iic_union_Icc_eq_Iic (a := brk (k + 1)) (b := brk (k + 2)) hle
        have h' := congrArg (Set.preimage (fun t : I => (t : ℝ))) h
        rw [Set.preimage_union] at h'
        change ({t : I | (t : ℝ) ≤ brk (k + 1)} ∪
          {t : I | brk (k + 1) ≤ (t : ℝ) ∧ (t : ℝ) ≤ brk (k + 2)}) =
            {t : I | (t : ℝ) ≤ brk (k + 2)} at h'
        exact h'.symm
      rw [hunion]
      exact ih.union_of_isClosed hcont2 hclosed1 hclosed2

private lemma continuousAt_rayOnePoint_of_lt {t : I} (ht : (t : ℝ) < 1) :
    ContinuousAt (rayOnePoint z q) t := by
  obtain ⟨k, hk⟩ := exists_brk_gt ht
  have hopen : IsOpen {s : I | (s : ℝ) < brk (k + 1)} :=
    isOpen_Iio.preimage continuous_subtypeVal
  have hmem : {s : I | (s : ℝ) ≤ brk (k + 1)} ∈ 𝓝 t :=
    Filter.mem_of_superset (hopen.mem_nhds hk) (fun s hs => (le_of_lt hs : (s : ℝ) ≤ brk (k + 1)))
  exact (continuousOn_rayOnePoint_Iic (z := z) (q := q) k).continuousAt hmem

private lemma rayOnePoint_zero : rayOnePoint z q 0 = (z 0 : OnePoint X) := by
  rw [rayOnePoint_eq_piece_of_mem (k := 0) (t := 0)
    (by simp [brk_zero]) (by simp [brk])]
  unfold piece
  have h0 : segAffine 0 ((0 : I) : ℝ) = 0 := by
    simpa [brk_zero] using segAffine_brk 0
  rw [h0, Path.extend_zero]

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
  let F : Set (Unit × ℕ) := {ik | (range (q ik.2) ∩ K).Nonempty}
  have hFfin : F.Finite := hfin.finite_nonempty_inter_compact hKcompact
  have hbdd : BddAbove (Prod.snd '' F) := (hFfin.image Prod.snd).bddAbove
  obtain ⟨N, hNbound⟩ := hbdd
  have hN : ∀ k : ℕ, N < k → Disjoint (range (q k)) K := by
    intro k hk
    rw [Set.disjoint_left]
    intro y hyq hyK
    have hmem : k ∈ (Prod.snd '' F) := ⟨((), k), ⟨y, hyq, hyK⟩, rfl⟩
    exact (not_lt_of_ge (hNbound hmem)) hk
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
        rw [stepIndex_eq_find ht1, Nat.lt_find_iff]
        intro m hm hlt
        have hle : m + 1 ≤ N + 1 := by omega
        have hmono : brk (m + 1) ≤ brk (N + 1) := brk_strictMono.monotone hle
        linarith
      have hval : rayOnePoint z q t = piece q (stepIndex (t : ℝ)) t := by
        unfold rayOnePoint
        rw [dite_eq_left ht1]
      change rayOnePoint z q t ∈ (↑) '' Kᶜ ∪ {∞}
      rw [hval]
      unfold piece
      refine Or.inl ⟨(q (stepIndex (t : ℝ))).extend
        (segAffine (stepIndex (t : ℝ)) t), ?_, rfl⟩
      intro hmemK
      have hxrange : (q (stepIndex (t : ℝ))).extend
          (segAffine (stepIndex (t : ℝ)) t) ∈ range (q (stepIndex (t : ℝ))) := by
        rw [← Path.extend_range]
        exact ⟨_, rfl⟩
      exact Set.disjoint_left.mp (hN (stepIndex (t : ℝ)) hstep_gt) hxrange hmemK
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

