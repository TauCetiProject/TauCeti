/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.PartitionOfUnity
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Topology.ContinuousMap.Glue.OpenClosure
import TauCeti.Topology.FiberBundle.GapTrivialization
import TauCeti.Topology.PartitionOfUnity.Shrink

/-!
# Numerable bundles with contractible fibre

A numerable fibre bundle with contractible model fibre is fibre homotopy equivalent to its base.
The inverse is a section, and its composite with the projection is homotopic to the identity
through maps that preserve every fibre.

The proof uses the countably many charts from `PartitionOfUnity.gapTrivialization`. In each chart a
cutoff extends the fibre contraction by the identity. At every base point some cutoff runs its
contraction all the way to its endpoint. The ordered composites stabilize locally, so they define
a continuous homotopy whose final map is constant on each fibre.

## References

* T. tom Dieck, *Algebraic Topology*, EMS, 2008, §13.3, Theorem 13.3.1, for the
  local-to-global theorem for fibre homotopy equivalences over a numerable cover.
-/

public section

noncomputable section

open Bundle ContinuousMap Filter Function Set Topology unitInterval

namespace FiberBundle

variable {B F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)]

/-- The weighted mean of the weights themselves gives a positive cutoff scale. -/
private def weightMean (ρ : PartitionOfUnity ℕ B) : C(B, ℝ) :=
  ⟨fun b ↦ ∑ᶠ n, ρ n b • ρ n b,
    ρ.continuous_finsum_smul fun n _ _ ↦ (ρ n).continuous.continuousAt⟩

private theorem weightMean_pos (ρ : PartitionOfUnity ℕ B) (b : B) : 0 < weightMean ρ b := by
  obtain ⟨n, hn⟩ := ρ.exists_pos (mem_univ b)
  exact finsum_pos (fun i ↦ mul_nonneg (ρ.nonneg i b) (ρ.nonneg i b))
    ⟨n, mul_pos hn hn⟩ ((ρ.locallyFinite.point_finite b).subset fun i hi ↦
      fun h ↦ hi (by simp [h]))

private theorem exists_weightMean_le (ρ : PartitionOfUnity ℕ B) (b : B) :
    ∃ n, weightMean ρ b ≤ ρ n b := by
  classical
  by_contra! h
  have ⟨n, hn⟩ := ρ.exists_pos (mem_univ b)
  let S := ρ.finsupport b
  have hsum : ∑ i ∈ S, ρ i b = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ (ρ.coe_finsupport b).superset]
    exact ρ.sum_eq_one (mem_univ b)
  have hmean : weightMean ρ b = ∑ i ∈ S, ρ i b * ρ i b := by
    exact finsum_eq_sum_of_support_subset _ (fun i hi ↦ (ρ.mem_finsupport b).2
      (fun hzero ↦ hi (by simp [hzero])))
  have hlt := Finset.sum_lt_sum
    (s := S) (f := fun i ↦ ρ i b * ρ i b) (g := fun i ↦ ρ i b * weightMean ρ b)
    (fun i _ ↦ mul_le_mul_of_nonneg_left (h i).le (ρ.nonneg i b))
    ⟨n, (ρ.mem_finsupport b).2 hn.ne', mul_lt_mul_of_pos_left (h n) hn⟩
  rw [← hmean, ← Finset.sum_mul, hsum, one_mul] at hlt
  exact lt_irrefl _ hlt

private def cutoffTime (ρ : PartitionOfUnity ℕ B) (n : ℕ) : C(I × B, I) :=
  ⟨fun z ↦ projIcc 0 1 zero_le_one ((z.1 : ℝ) * (ρ n z.2 / weightMean ρ z.2)),
    continuous_projIcc.comp (continuous_subtypeVal.comp continuous_fst |>.mul
      (((ρ n).continuous.comp continuous_snd).div
        ((weightMean ρ).continuous.comp continuous_snd) fun z ↦ (weightMean_pos ρ z.2).ne'))⟩

private theorem cutoffTime_eq_zero (ρ : PartitionOfUnity ℕ B) {n : ℕ} {t : I} {b : B}
    (h : t = 0 ∨ ρ n b = 0) : cutoffTime ρ n (t, b) = 0 := by
  rcases h with rfl | h
  · simp [cutoffTime]
  · simp [cutoffTime, h]

private theorem cutoffTime_one (ρ : PartitionOfUnity ℕ B) {n : ℕ} {b : B}
    (h : weightMean ρ b ≤ ρ n b) : cutoffTime ρ n (1, b) = 1 := by
  have hdiv : (1 : ℝ) ≤ ρ n b / weightMean ρ b :=
    (le_div_iff₀ (weightMean_pos ρ b)).2 (by simpa using h)
  apply Subtype.ext
  simp only [cutoffTime, ContinuousMap.coe_mk, Set.Icc.coe_one, one_mul,
    projIcc_of_right_le zero_le_one hdiv]

variable {c : F} (K : Homotopy (ContinuousMap.id F) (ContinuousMap.const F c))
  (ρ : PartitionOfUnity ℕ B) (e : ℕ → Trivialization F (π F E))
  (hρ : ρ.IsSubordinate fun n ↦ (e n).baseSet)

private def contractInChart (n : ℕ) :
    C(I × ((π F E) ⁻¹' (e n).baseSet), TotalSpace F E) :=
  let chart := (e n).preimageHomeomorph subset_rfl
  ⟨fun z ↦ (chart.symm ((chart z.2).1,
      K (cutoffTime ρ n (z.1, z.2.val.proj), (chart z.2).2))).val, by
    have hbase : Continuous fun z : I × ((π F E) ⁻¹' (e n).baseSet) ↦ z.2.val.proj :=
      continuous_subtypeVal.comp (chart.continuous.comp continuous_snd).fst |>.congr
        (fun z ↦ by simp [chart])
    exact continuous_subtypeVal.comp (chart.symm.continuous.comp
      ((chart.continuous.comp continuous_snd).fst.prodMk
        (K.continuous.comp ((cutoffTime ρ n).continuous.comp
          (continuous_fst.prodMk hbase) |>.prodMk (chart.continuous.comp continuous_snd).snd))))⟩

private theorem contractInChart_eq_self {n : ℕ} {t : I}
    (x : (π F E) ⁻¹' (e n).baseSet) (h : t = 0 ∨ ρ n x.val.proj = 0) :
    contractInChart K ρ e n (t, x) = x.val := by
  dsimp only [contractInChart, ContinuousMap.coe_mk]
  rw [cutoffTime_eq_zero ρ h, K.apply_zero, ContinuousMap.id_apply, Prod.mk.eta,
    Homeomorph.symm_apply_apply]

private theorem proj_contractInChart {n : ℕ} (t : I) (x : (π F E) ⁻¹' (e n).baseSet) :
    (contractInChart K ρ e n (t, x)).proj = x.val.proj := by
  let chart := (e n).preimageHomeomorph subset_rfl
  let y := ((chart x).1, K (cutoffTime ρ n (t, x.val.proj), (chart x).2))
  calc
    (contractInChart K ρ e n (t, x)).proj = (chart (chart.symm y)).1.val := by
      rw [Bundle.Trivialization.preimageHomeomorph_apply]
      rfl
    _ = x.val.proj := by
      rw [chart.apply_symm_apply]
      simp [chart, y]

private theorem contractInChart_one_eq {n : ℕ} {x y : (π F E) ⁻¹' (e n).baseSet}
    (hxy : x.val.proj = y.val.proj) (h : weightMean ρ x.val.proj ≤ ρ n x.val.proj) :
    contractInChart K ρ e n (1, x) = contractInChart K ρ e n (1, y) := by
  have hy := h
  rw [hxy] at hy
  simp only [contractInChart, ContinuousMap.coe_mk, cutoffTime_one ρ h, cutoffTime_one ρ hy,
    K.apply_one, ContinuousMap.const_apply]
  have hbase :
      ((e n).preimageHomeomorph subset_rfl x).1 =
        ((e n).preimageHomeomorph subset_rfl y).1 := Subtype.ext (by simpa using hxy)
  rw [hbase]

private def contractStep [∀ n x, Decidable (x ∈ (π F E) ⁻¹' (e n).baseSet)] (n : ℕ)
    (hp : Continuous (π F E)) : C(I × TotalSpace F E, TotalSpace F E) :=
  ⟨fun z ↦ if hz : z.2 ∈ (π F E) ⁻¹' (e n).baseSet then
    contractInChart K ρ e n (z.1, ⟨z.2, hz⟩) else z.2,
    TauCeti.continuous_prod_dite_of_closure_subset ((e n).open_baseSet.preimage hp)
      ((hp.closure_preimage_subset (support (ρ n))).trans (preimage_mono (hρ n)))
      (contractInChart K ρ e n) ⟨Prod.snd, continuous_snd⟩
      fun _ x hx ↦ contractInChart_eq_self K ρ e x (.inr (not_not.mp hx))⟩

private theorem contractStep_eq_self [∀ n x, Decidable (x ∈ (π F E) ⁻¹' (e n).baseSet)]
    (hp : Continuous (π F E)) {n : ℕ} {t : I} {x : TotalSpace F E}
    (h : t = 0 ∨ ρ n x.proj = 0) : contractStep K ρ e hρ n hp (t, x) = x := by
  by_cases hx : x ∈ (π F E) ⁻¹' (e n).baseSet
  · simpa only [contractStep, ContinuousMap.coe_mk, dite_eq_left hx] using
      contractInChart_eq_self K ρ e ⟨x, hx⟩ h
  · simp [contractStep, hx]

private theorem proj_contractStep [∀ n x, Decidable (x ∈ (π F E) ⁻¹' (e n).baseSet)]
    (hp : Continuous (π F E)) (n : ℕ) (t : I) (x : TotalSpace F E) :
    (contractStep K ρ e hρ n hp (t, x)).proj = x.proj := by
  by_cases hx : x ∈ (π F E) ⁻¹' (e n).baseSet
  · simpa only [contractStep, ContinuousMap.coe_mk, dite_eq_left hx] using
      proj_contractInChart K ρ e t ⟨x, hx⟩
  · simp [contractStep, hx]

private theorem contractStep_one_eq [∀ n x, Decidable (x ∈ (π F E) ⁻¹' (e n).baseSet)]
    (hp : Continuous (π F E)) {n : ℕ} {x y : TotalSpace F E} (hxy : x.proj = y.proj)
    (h : weightMean ρ x.proj ≤ ρ n x.proj) :
    contractStep K ρ e hρ n hp (1, x) = contractStep K ρ e hρ n hp (1, y) := by
  have hx : x ∈ (π F E) ⁻¹' (e n).baseSet :=
    hρ n (subset_tsupport _ ((weightMean_pos ρ x.proj).trans_le h).ne')
  have hy : y ∈ (π F E) ⁻¹' (e n).baseSet := by
    simpa only [mem_preimage, ← hxy] using hx
  simpa only [contractStep, ContinuousMap.coe_mk, dite_eq_left hx, dite_eq_left hy] using
    contractInChart_one_eq K ρ e (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hxy h

include K ρ e hρ in
private theorem exists_fiberwiseContraction (hp : Continuous (π F E)) :
    ∃ H : C(I × TotalSpace F E, TotalSpace F E),
      (∀ t x, (H (t, x)).proj = x.proj) ∧
      (∀ x, H (0, x) = x) ∧
      (∀ {x y}, x.proj = y.proj → H (1, x) = H (1, y)) := by
  classical
  let step := fun n ↦ contractStep K ρ e hρ n hp
  let steps : ℕ → C(I × TotalSpace F E, TotalSpace F E) :=
    fun n ↦ Nat.rec ContinuousMap.snd (fun n g ↦ (step n).comp (ContinuousMap.fst.prodMk g)) n
  have hsucc (n : ℕ) (t : I) (x : TotalSpace F E) :
      steps (n + 1) (t, x) = step n (t, steps n (t, x)) := rfl
  have hproj (n : ℕ) (t : I) (x : TotalSpace F E) :
      (steps n (t, x)).proj = x.proj := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hsucc, proj_contractStep, ih]
  have hzero (n : ℕ) (x : TotalSpace F E) : steps n (0, x) = x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hsucc, contractStep_eq_self K ρ e hρ hp (.inl rfl), ih]
  have hstable (t : I) (x : TotalSpace F E) {N m : ℕ} (hNm : N ≤ m)
      (hN : ∀ i ≥ N, ρ i x.proj = 0) : steps m (t, x) = steps N (t, x) := by
    induction m, hNm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [hsucc, contractStep_eq_self K ρ e hρ hp (.inr (by rw [hproj]; exact hN m hm)), ih]
  let stop (b : B) := (ρ.finsupport b).sup id + 1
  have hstop (b : B) (n : ℕ) (hn : stop b ≤ n) : ρ n b = 0 := by
    by_contra h
    exact (Nat.not_lt_of_ge hn) (Nat.lt_succ_of_le (Finset.le_sup (f := id)
      ((ρ.mem_finsupport b).2 h)))
  let H : I × TotalSpace F E → TotalSpace F E := fun z ↦ steps (stop z.2.proj) z
  have hcont : Continuous H := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    obtain ⟨J, hJ⟩ := ρ.locallyFinite.exists_finset_support z.2.proj
    refine (steps (J.sup id + 1)).continuous.continuousAt.congr ?_
    filter_upwards [((hp.comp continuous_snd).continuousAt.eventually hJ)] with w hw
    exact hstable w.1 w.2 (N := stop w.2.proj)
      (Nat.succ_le_succ (Finset.sup_mono (fun i hi ↦ hw ((ρ.mem_finsupport _).1 hi))))
      (hstop w.2.proj)
  refine ⟨⟨H, hcont⟩, fun t x ↦ hproj (stop x.proj) t x, fun x ↦ hzero (stop x.proj) x, ?_⟩
  intro x y hxy
  obtain ⟨n, hn⟩ := exists_weightMean_le ρ x.proj
  have hnstop : n + 1 ≤ stop x.proj := Nat.succ_le_succ (Finset.le_sup (f := id)
    ((ρ.mem_finsupport x.proj).2 ((weightMean_pos ρ x.proj).trans_le hn).ne'))
  have hEq (m : ℕ) (hm : n + 1 ≤ m) : steps m (1, x) = steps m (1, y) := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [hsucc, hsucc]
      exact contractStep_one_eq K ρ e hρ hp
        (by rw [hproj, hproj, hxy]) (by rwa [hproj])
    | succ m _ ih => rw [hsucc, hsucc, ih]
  simpa only [ContinuousMap.coe_mk, H, ← hxy] using hEq _ hnstop

variable [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [ContractibleSpace F]

/-- **Dold's theorem for numerable fibre bundles.** The projection of a fibre bundle with a
contractible model fibre and a numerable trivializing cover admits a fibre homotopy equivalence
to the identity of the base. In particular the inverse is an actual section. -/
def fiberHomotopyEquivOfContractibleFiber {ι : Type*}
    (e : ι → Trivialization F (π F E)) (ρ : PartitionOfUnity ι B)
    (hρ : ∀ i, support (ρ i) ⊆ (e i).baseSet) :
    TauCeti.FiberHomotopyEquiv
      (⟨π F E, FiberBundle.continuous_proj F E⟩ : C(TotalSpace F E, B)) (.id B) := by
  classical
  let hp := FiberBundle.continuous_proj F E
  let p : C(TotalSpace F E, B) := ⟨π F E, hp⟩
  let c := (id_nullhomotopic F).choose
  let K := (id_nullhomotopic F).choose_spec.some
  letI : Nonempty F := ⟨c⟩
  let q := FiberBundle.isQuotientMap_proj F E
  letI (b : B) : Nonempty (E b) :=
    let ⟨x, hx⟩ := q.surjective b
    ⟨hx ▸ x.snd⟩
  -- Countabilize the cover, then move the closed supports inside the new chart domains.
  let η := ρ.shrink
  let e' := η.gapTrivialization e (PartitionOfUnity.isSubordinate_shrink hρ)
  let μ := η.gapPartition.shrink
  have hμ : μ.IsSubordinate fun n ↦ (e' n).baseSet :=
    PartitionOfUnity.isSubordinate_shrink (fun n b hb ↦ by
      rw [PartitionOfUnity.gapTrivialization_baseSet]
      exact lt_of_le_of_ne (η.gapPartition.nonneg n b) hb.symm)
  let contraction := exists_fiberwiseContraction K μ e' hμ hp
  let H := contraction.choose
  have hproj := contraction.choose_spec.1
  have hzero := contraction.choose_spec.2.1
  have hone {x y : TotalSpace F E} (hxy : x.proj = y.proj) : H (1, x) = H (1, y) :=
    contraction.choose_spec.2.2 hxy
  let sFun : B → TotalSpace F E := fun b ↦ H (1, surjInv q.surjective b)
  have hscomp (x : TotalSpace F E) : sFun x.proj = H (1, x) :=
    hone (rightInverse_surjInv q.surjective x.proj)
  let s : C(B, TotalSpace F E) :=
    ⟨sFun, q.continuous_iff.2 <|
      (H.continuous.comp (continuous_const.prodMk continuous_id)).congr fun x ↦ (hscomp x).symm⟩
  have hs : p.comp s = .id B := ContinuousMap.ext fun b ↦
    (hproj 1 (surjInv q.surjective b)).trans (rightInverse_surjInv q.surjective b)
  let h : HomotopyWith (.id _) (s.comp p) (fun f ↦ p.comp f = p) :=
    { toHomotopy :=
        { toContinuousMap := H
          map_zero_left := hzero
          map_one_left := fun x ↦ (hscomp x).symm }
      prop' := fun t ↦ ContinuousMap.ext (hproj t) }
  let hbase : HomotopyWith (.id B) (.id B) (fun f ↦ (ContinuousMap.id B).comp f = .id B) :=
    HomotopyWith.refl _ (ContinuousMap.comp_id _)
  exact
    { toFun := p
      invFun := s
      comp_toFun := ContinuousMap.id_comp p
      comp_invFun := hs
      left_inv := ⟨h.symm⟩
      right_inv := ⟨hbase.cast hs.symm rfl⟩ }

/-- The forward map in Dold's fibre homotopy equivalence is the bundle projection. -/
@[simp]
theorem fiberHomotopyEquivOfContractibleFiber_toFun {ι : Type*}
    (e : ι → Trivialization F (π F E)) (ρ : PartitionOfUnity ι B)
    (hρ : ∀ i, support (ρ i) ⊆ (e i).baseSet) :
    (fiberHomotopyEquivOfContractibleFiber e ρ hρ).toFun =
      (⟨π F E, FiberBundle.continuous_proj F E⟩ : C(TotalSpace F E, B)) := by
  unfold fiberHomotopyEquivOfContractibleFiber
  rfl

end FiberBundle
