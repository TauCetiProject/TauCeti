/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Data.Fin.StrictAnti

/-!
# Covers of bounded multiplicity at large scales

For asymptotic dimension one can bound either the number of cover members meeting each
closed ball or the number through each point, provided in the latter case that each closed
ball lies in a member. We prove the equivalence for uniformly bounded covers at all scales
and give the quantitative conversions at a single scale.

The key step, `Metric.exists_separated_refinement_of_closedBall_subset`, produces
colours without increasing the diameter bound. At each point, record the members containing
the closed ball of radius `k * r`. Some consecutive records agree, since at most `m` members
contain the point and at least one contains the ball of radius `m * r`. Use the index of
agreement as a colour and the record itself to distinguish patches of that colour.

## References

* G. Bell, *Asymptotic dimension*, Office Hour 11 in Clay and Margalit (eds.),
  *Office Hours with a Geometric Group Theorist* (2017), Exercise 9 (a)–(c).
* G. Bell and A. Dranishnikov, *Asymptotic dimension* (2008), §3.
-/

public section

open Set
open scoped NNReal

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {𝒰 : Set (Set X)} {m : ℕ} {r D : ℝ≥0}

/-- If distinct patches of the same colour are separated by more than `2 * r`, each
closed ball of radius `r` meets at most `Fintype.card ι` patches across all colours. -/
theorem encard_nonempty_inter_closedBall_le_of_pairwise_lt_dist {ι : Type*} [Fintype ι]
    {𝒱 : ι → Set (Set X)}
    (hsep : ∀ i, (𝒱 i).Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, (r : ℝ) + r < dist x y)
    (x : X) :
    {U ∈ ⋃ i, 𝒱 i | (U ∩ closedBall x r).Nonempty}.encard ≤ Fintype.card ι := by
  let F (i : ι) := {U ∈ 𝒱 i | (U ∩ closedBall x r).Nonempty}
  have hcard (i : ι) : (F i).encard ≤ 1 := by
    refine encard_le_one_iff.mpr ?_
    rintro U V ⟨hU, a, ha, hax⟩ ⟨hV, b, hb, hbx⟩
    by_contra hne
    exact (hsep i hU hV hne a ha b hb).not_ge
      ((dist_triangle_right a b x).trans (add_le_add hax hbx))
  calc
    _ = (⋃ i, F i).encard :=
      congrArg encard (iUnion_inter {U | (U ∩ closedBall x r).Nonempty} 𝒱)
    _ ≤ ∑ i, (F i).encard := encard_iUnion_le_of_fintype F
    _ ≤ ∑ _i : ι, (1 : ℕ∞) := Finset.sum_le_sum fun i _ ↦ hcard i
    _ = _ := by simp

/-- The union of uniformly bounded families covering the space, with separation greater
than twice the radius within each family, retains the diameter bound and has ball
multiplicity at most the number of families. -/
theorem bounded_cover_iUnion_of_pairwise_lt_dist {ι : Type*} [Fintype ι]
    {𝒱 : ι → Set (Set X)}
    (hcov : (⋃ i, ⋃₀ 𝒱 i) = univ)
    (hdiam : ∀ i, ∀ U ∈ 𝒱 i, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D)
    (hsep : ∀ i, (𝒱 i).Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, ↑(r + r) < dist x y) :
    ⋃₀ (⋃ i, 𝒱 i) = univ ∧
      (∀ U ∈ ⋃ i, 𝒱 i, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
      ∀ x : X, {U ∈ ⋃ i, 𝒱 i | (U ∩ closedBall x r).Nonempty}.encard ≤ Fintype.card ι := by
  refine ⟨(sUnion_iUnion 𝒱).trans hcov, ?_, ?_⟩
  · intro U hU
    obtain ⟨i, hi⟩ := mem_iUnion.mp hU
    exact hdiam i U hi
  · simp only [NNReal.coe_add] at hsep
    exact encard_nonempty_inter_closedBall_le_of_pairwise_lt_dist hsep

/-- If each closed ball of radius `r` meets at most `m` members of a cover with diameter
bound `D`, there is a cover with point multiplicity at most `m` and diameter bound `D + 2 * r`
such that every closed ball of radius `r` lies in a member. -/
theorem exists_closedBall_subset_cover_of_encard_nonempty_inter_le
    (hcov : ⋃₀ 𝒰 = univ)
    (hdiam : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D)
    (hm : ∀ x : X, {U ∈ 𝒰 | (U ∩ closedBall x r).Nonempty}.encard ≤ m) :
    ∃ 𝒱 : Set (Set X),
      (∀ V ∈ 𝒱, ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ (D : ℝ) + (r + r)) ∧
      (∀ x : X, {V ∈ 𝒱 | x ∈ V}.encard ≤ m) ∧
      ∀ x : X, ∃ V ∈ 𝒱, closedBall x r ⊆ V := by
  let enlarge (U : Set X) := {x | (U ∩ closedBall x r).Nonempty}
  refine ⟨enlarge '' 𝒰, ?_, ?_, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩ x ⟨a, ha, hax⟩ y ⟨b, hb, hby⟩
    exact (dist_triangle4_left a b x y).trans
      (add_le_add (hdiam U hU a ha b hb) (add_le_add hax hby))
  · intro x
    refine le_trans (encard_mono ?_) ((encard_image_le enlarge _).trans (hm x))
    exact (Set.image_inter_preimage enlarge 𝒰 {V | x ∈ V}).ge
  · intro x
    obtain ⟨U, hU, hx⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x : x ∈ ⋃₀ 𝒰)
    exact ⟨_, mem_image_of_mem enlarge hU, fun y hy ↦ ⟨x, hx, mem_closedBall_comm.mp hy⟩⟩

private def carriers (𝒰 : Set (Set X)) (r : ℝ≥0) (x : X) (k : ℕ) :=
  {U ∈ 𝒰 | closedBall x (k * (r : ℝ)) ⊆ U}

private theorem exists_eq_carriers_succ {x : X}
    (hm : {U ∈ 𝒰 | x ∈ U}.encard ≤ m)
    (hball : ∃ U ∈ 𝒰, closedBall x (m * (r : ℝ)) ⊆ U) :
    ∃ i : Fin m, (carriers 𝒰 r x i).Nonempty ∧
      carriers 𝒰 r x i = carriers 𝒰 r x (i.val + 1) := by
  let F := carriers 𝒰 r x
  have anti : Antitone F := fun _ _ h _ hU ↦
    ⟨hU.1, (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr h) r.coe_nonneg)).trans hU.2⟩
  have hzero : (F 0).encard ≤ m := by
    refine (encard_mono ?_).trans hm
    exact fun _ hU ↦ ⟨hU.1, hU.2 (mem_closedBall_self (by positivity))⟩
  obtain ⟨hfin, hle⟩ := encard_le_coe_iff_finite_ncard_le.mp hzero
  have finite (k : ℕ) := hfin.subset (anti (Nat.zero_le k))
  have hlast : (F m).Nonempty := hball
  suffices ∃ i : Fin m, F i = F (i.val + 1) by
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hlast.mono (anti i.isLt.le), hi⟩
  by_contra! hne
  -- A strict drop at every step would exhaust the initial record.
  have hanti : StrictAnti (fun i : Fin (m + 1) ↦ (F i.val).ncard) := by
    refine Fin.strictAnti_iff_succ_lt.mpr fun i ↦ ?_
    simp only [Fin.val_succ, Fin.val_castSucc]
    exact ncard_lt_ncard
      (ssubset_of_subset_of_ne (anti i.val.le_succ) (hne i).symm) (finite i)
  have drop : (F m).ncard + m ≤ (F 0).ncard := by
    simpa using hanti.add_sub_le_nat (Fin.zero_le (Fin.last m))
  have hpos : 0 < (F m).ncard := hlast.ncard_pos (finite m)
  omega

/-- If at most `m` members contain any point and every closed ball of radius `m * r`
lies in a member, there is a refinement in `m` colours. Distinct patches of one colour
are more than `r` apart. No boundedness of the original cover is required. -/
theorem exists_separated_refinement_of_closedBall_subset
    (hm : ∀ x : X, {U ∈ 𝒰 | x ∈ U}.encard ≤ m)
    (hball : ∀ x : X, ∃ U ∈ 𝒰, closedBall x (m * (r : ℝ)) ⊆ U) :
    ∃ 𝒱 : Fin m → Set (Set X), (⋃ i, ⋃₀ 𝒱 i) = univ ∧
      (∀ i, ∀ V ∈ 𝒱 i, ∃ U ∈ 𝒰, V ⊆ U) ∧
      ∀ i, (𝒱 i).Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, (r : ℝ) < dist x y := by
  let F := carriers 𝒰 r
  let patch (i : Fin m) (S : Set (Set X)) :=
    {x | F x i = S ∧ F x (i.val + 1) = S}
  refine ⟨fun i ↦ patch i '' {S | S.Nonempty ∧ S ⊆ 𝒰}, eq_univ_of_forall fun x ↦ ?_, ?_, ?_⟩
  · obtain ⟨i, hne, hi⟩ := exists_eq_carriers_succ (hm x) (hball x)
    refine mem_iUnion.mpr ⟨i, mem_sUnion.mpr ⟨patch i (F x i), ?_, rfl, hi.symm⟩⟩
    exact mem_image_of_mem (patch i) ⟨hne, fun _ h ↦ h.1⟩
  · rintro i _ ⟨S, ⟨⟨U, hU⟩, hS⟩, rfl⟩
    refine ⟨U, hS hU, fun x hx ↦ ?_⟩
    have hxU : U ∈ F x i := hx.1.symm ▸ hU
    exact hxU.2 (mem_closedBall_self (by positivity))
  · have step (i : Fin m) {x y : X} (h : dist x y ≤ r) :
        F y (i.val + 1) ⊆ F x i := by
      intro U hU
      refine ⟨hU.1, (closedBall_subset_closedBall' ?_).trans hU.2⟩
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add le_rfl h
    rintro i _ ⟨S, _, rfl⟩ _ ⟨T, _, rfl⟩ hne x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    by_contra! h
    have h₁ := step i h
    have h₂ := step i (dist_comm x y ▸ h : dist y x ≤ r)
    rw [hy', hx] at h₁
    rw [hx', hy] at h₂
    exact hne (congrArg (patch i) (Subset.antisymm h₂ h₁))

/-- A cover with diameter bound `D`, point multiplicity at most `m` and Lebesgue number
at least `m * r` yields a cover in `m` colours with the same diameter bound and separation
greater than `r` within each colour. -/
theorem exists_bounded_separated_cover_of_closedBall_subset
    (hdiam : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D)
    (hm : ∀ x : X, {U ∈ 𝒰 | x ∈ U}.encard ≤ m)
    (hball : ∀ x : X, ∃ U ∈ 𝒰, closedBall x (m * (r : ℝ)) ⊆ U) :
    ∃ 𝒱 : Fin m → Set (Set X), (⋃ i, ⋃₀ 𝒱 i) = univ ∧
      (∀ i, ∀ V ∈ 𝒱 i, ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ D) ∧
      ∀ i, (𝒱 i).Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, (r : ℝ) < dist x y := by
  obtain ⟨𝒱, hcov, href, hsep⟩ := exists_separated_refinement_of_closedBall_subset hm hball
  refine ⟨𝒱, hcov, ?_, hsep⟩
  intro i V hV x hx y hy
  obtain ⟨U, hU, hsub⟩ := href i V hV
  exact hdiam U hU x (hsub hx) y (hsub hy)

/-- Uniformly bounded covers of ball multiplicity at most `m` at every scale exist iff
there are uniformly bounded covers of point multiplicity at most `m` with arbitrarily
large Lebesgue numbers. Both conditions use closed balls. -/
theorem exists_cover_encard_nonempty_inter_le_iff_exists_closedBall_subset_cover :
    (∀ r : ℝ≥0, ∃ (D : ℝ≥0) (𝒰 : Set (Set X)), ⋃₀ 𝒰 = univ ∧
      (∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
      ∀ x : X, {U ∈ 𝒰 | (U ∩ closedBall x r).Nonempty}.encard ≤ m) ↔
    ∀ r : ℝ≥0, ∃ (D : ℝ≥0) (𝒰 : Set (Set X)),
      (∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
      (∀ x : X, {U ∈ 𝒰 | x ∈ U}.encard ≤ m) ∧
      ∀ x : X, ∃ U ∈ 𝒰, closedBall x r ⊆ U := by
  constructor
  · intro h r
    obtain ⟨D, 𝒰, hcov, hdiam, hm⟩ := h r
    refine ⟨D + (r + r), ?_⟩
    simp only [NNReal.coe_add]
    exact exists_closedBall_subset_cover_of_encard_nonempty_inter_le hcov hdiam hm
  · intro h r
    obtain ⟨D, 𝒰, hdiam, hm, hball⟩ := h (m * (r + r))
    obtain ⟨𝒱, hcov, hdiam', hsep⟩ :=
      exists_bounded_separated_cover_of_closedBall_subset (r := r + r) hdiam hm
        (by simpa using hball)
    refine ⟨D, ⋃ i, 𝒱 i, ?_⟩
    simpa only [Fintype.card_fin] using
      bounded_cover_iUnion_of_pairwise_lt_dist (r := r) hcov hdiam' hsep

end Metric
