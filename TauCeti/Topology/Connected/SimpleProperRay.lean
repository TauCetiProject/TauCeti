/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.ProperRay
public import TauCeti.Topology.Path.LoopCancellation
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Simple proper rays via the one-point compactification

In a locally compact, σ-compact Hausdorff, locally path-connected space, every point whose
connected component is noncompact starts an injective proper ray. We prove the compactified form:
there is an injective path `Path (p : OnePoint X) ∞` in the one-point compactification from `p` to
the point at infinity. The construction concatenates the locally finite subdivided rays of
`TauCeti.exists_locallyFinite_range_path` using the breakpoints `k / (k + 1) ∈ [0, 1]`, and then
applies `Path.exists_injective_path_range_subset` to remove loops while keeping the endpoints `p`
and `∞`.

## Roadmap

This module supplies the embedded-ray input for `TauCetiRoadmap/ConformalMappingPartII/README.md`
§1.1 (surface exhaustion, Theorem 12). An injective proper ray from `p` supplies the cut used to
construct the boundary retraction and hence the exhaustion of the surface. The theorem is
import-closed over current main (no open uniformization PR is imported).

## Main results

* `TauCeti.exists_injective_path_to_infty`: every point with noncompact connected component starts
  an injective path to the point at infinity of its one-point compactification.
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
      refine (continuousOn_rayOnePoint_interval (z := z) (q := q) 0).mono ?_
      intro t ht
      refine ⟨?_, ht⟩
      simpa [brk_zero] using t.property.1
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
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro ht
          by_cases hle : (t : ℝ) ≤ brk (k + 1)
          · exact Or.inl hle
          · exact Or.inr ⟨le_of_lt (not_le.mp hle), ht⟩
        · rintro (h | h)
          · exact h.trans (brk_strictMono (Nat.lt_succ_self (k + 1))).le
          · exact h.2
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

/-- For a locally finite family of paths, only finitely many path ranges meet a given compact
set, so all sufficiently late ranges are disjoint from it. -/
private lemma exists_eventually_disjoint_compact
    (hfin : LocallyFinite fun ik : Unit × ℕ => range (q ik.2))
    {K : Set X} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ k : ℕ, N < k → Disjoint (range (q k)) K := by
  classical
  let F : Set (Unit × ℕ) := {ik | (range (q ik.2) ∩ K).Nonempty}
  have hFfin : F.Finite := hfin.finite_nonempty_inter_compact hK
  have hbdd : BddAbove (Prod.snd '' F) := (hFfin.image Prod.snd).bddAbove
  obtain ⟨N, hNbound⟩ := hbdd
  refine ⟨N, ?_⟩
  intro k hk
  rw [Set.disjoint_left]
  intro y hyq hyK
  have hmem : k ∈ (Prod.snd '' F) := ⟨((), k), ⟨y, hyq, hyK⟩, rfl⟩
  exact (not_lt_of_ge (hNbound hmem)) hk

private lemma continuousAt_rayOnePoint_one
    (hfin : LocallyFinite fun ik : Unit × ℕ => range (q ik.2)) :
    ContinuousAt (rayOnePoint z q) (1 : I) := by
  have hval : rayOnePoint z q (1 : I) = ∞ := rayOnePoint_one
  rw [ContinuousAt, hval]
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  intro K hK
  obtain ⟨N, hN⟩ := exists_eventually_disjoint_compact (z := z) (q := q) hfin hK.2
  let U0 : Set I := {t : I | brk (N + 1) < (t : ℝ)}
  have hU0open : IsOpen U0 := isOpen_Ioi.preimage continuous_subtypeVal
  have h1mem : (1 : I) ∈ U0 := by
    simpa [U0] using brk_lt_one (N + 1)
  have hsub : U0 ⊆ rayOnePoint z q ⁻¹' ((↑) '' Kᶜ ∪ {∞}) := by
    intro t ht
    rw [Set.mem_preimage]
    have ht' : brk (N + 1) < (t : ℝ) := ht
    by_cases ht1 : (t : ℝ) < 1
    · have hstep_gt : N < stepIndex (t : ℝ) := by
        by_contra hnot
        have hle : stepIndex (t : ℝ) ≤ N := le_of_not_gt hnot
        have hmono : brk (stepIndex (t : ℝ) + 1) ≤ brk (N + 1) :=
          brk_strictMono.monotone (Nat.succ_le_succ hle)
        have hbrk : (t : ℝ) < brk (stepIndex (t : ℝ) + 1) := brk_stepIndex_lt ht1
        linarith
      have hval' : rayOnePoint z q t = piece q (stepIndex (t : ℝ)) t := by
        unfold rayOnePoint
        rw [dite_eq_left ht1]
      rw [hval']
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

/-- **Simple proper rays (all components noncompact).** Auxiliary form of
`exists_injective_path_to_infty` when every connected component of `X` is noncompact. -/
private theorem exists_injective_path_to_infty_aux
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) (p : X) :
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

/-- **Simple proper rays.** Every point of a locally compact, σ-compact Hausdorff, locally
path-connected space whose connected component is noncompact starts an injective path to the
point at infinity of its one-point compactification. Equivalently, it starts an injective proper
ray. -/
theorem exists_injective_path_to_infty (p : X) (hp : ¬IsCompact (connectedComponent p)) :
    ∃ γ : Path (p : OnePoint X) ∞, Function.Injective γ := by
  classical
  let C : Set X := connectedComponent p
  have hCopen : IsOpen C := isOpen_connectedComponent
  have hCclosed : IsClosed C := isClosed_connectedComponent
  have : ConnectedSpace C :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := p))
  have : WeaklyLocallyCompactSpace C := hCclosed.weaklyLocallyCompactSpace
  have : LocallyPathConnectedSpace C := hCopen.locallyPathConnectedSpace
  have : SigmaCompactSpace C := hCclosed.sigmaCompactSpace
  have hX : ∀ x : C, ¬IsCompact (connectedComponent x) := by
    intro x hx
    have hcomp : connectedComponent x = (Set.univ : Set C) :=
      PreconnectedSpace.connectedComponent_eq_univ x
    rw [hcomp] at hx
    have hCcompact : IsCompact C := by
      simpa [Set.image_univ, Subtype.range_val] using hx.image continuous_subtypeVal
    exact hp hCcompact
  obtain ⟨γC, hγC⟩ :=
    exists_injective_path_to_infty_aux (X := C) hX ⟨p, mem_connectedComponent⟩
  have hproper : Tendsto (Subtype.val : C → X) (coclosedCompact C) (coclosedCompact X) := by
    rw [Filter.hasBasis_coclosedCompact.tendsto_right_iff]
    rintro K ⟨hKclosed, hKcompact⟩
    have hpre : IsCompact (Subtype.val ⁻¹' K : Set C) :=
      hCclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hKcompact
    have hpreclosed : IsClosed (Subtype.val ⁻¹' K : Set C) :=
      hKclosed.preimage continuous_subtypeVal
    refine Filter.mem_of_superset
      (hpre.compl_mem_coclosedCompact_of_isClosed hpreclosed) ?_
    intro x hx
    simpa [Set.mem_preimage, Set.mem_compl_iff] using hx
  have hcont_map : Continuous (OnePoint.map (Subtype.val : C → X)) :=
    OnePoint.continuous_map continuous_subtypeVal hproper
  have hmap_inj : Function.Injective (OnePoint.map (Subtype.val : C → X)) := by
    intro a b h
    induction a using OnePoint.rec with
    | infty =>
      induction b using OnePoint.rec with
      | infty => rfl
      | coe y =>
        simp [OnePoint.map_infty, OnePoint.map_some] at h
    | coe x =>
      induction b using OnePoint.rec with
      | infty =>
        simp [OnePoint.map_infty, OnePoint.map_some] at h
      | coe y =>
        have hxy : (x : X) = (y : X) :=
          OnePoint.coe_injective (by simpa [OnePoint.map_some] using h)
        exact congrArg (fun z : C => (z : OnePoint C)) (Subtype.ext hxy)
  let hx : (p : OnePoint X) =
      OnePoint.map (Subtype.val : C → X) (⟨p, mem_connectedComponent⟩ : C) := by
    simp
  let hy : (∞ : OnePoint X) = OnePoint.map (Subtype.val : C → X) (∞ : OnePoint C) := by
    simp
  let γX : Path (p : OnePoint X) ∞ := (γC.map hcont_map).cast hx hy
  refine ⟨γX, ?_⟩
  intro a b hab
  apply hγC
  apply hmap_inj
  have hcast : (γX : I → OnePoint X) = (γC.map hcont_map : I → OnePoint X) :=
    Path.cast_coe (γC.map hcont_map) hx hy
  have hab' : (γC.map hcont_map) a = (γC.map hcont_map) b := by
    simpa [hcast] using hab
  have hfun : ⇑(γC.map hcont_map) = fun t => OnePoint.map (Subtype.val : C → X) (γC t) :=
    Path.map_coe γC hcont_map
  rw [hfun] at hab'
  simpa using hab'

end Existence

end TauCeti

