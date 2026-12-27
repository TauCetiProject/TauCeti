/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.Topology.MetricSpace.AsymptoticDimension.Basic

/-!
# The Kolmogorov form of asymptotic dimension

A space of asymptotic dimension at most `n` is covered, at every scale `r`, by `n + 1` sets of
dimension zero at scale `r`. With more sets one can ask for more: for every finite index type `ι`
with more than `n` elements there are sets `s i` of dimension zero at scale `r` such that every
point is missed by at most `n` of them, and so lies in at least `Nat.card ι - n` of them. This is
the large-scale analogue of a theorem of Kolmogorov and Ostrand on covering dimension. It is the
form in which asymptotic dimension is subadditive under products: the numbers of missed sets
add up.

## Main statements

* `Metric.AsdimLE.exists_encard_notMem_le`: if `X` has asymptotic dimension at most `n`, then for
  every finite `ι` and every scale there are sets `s i`, `i : ι`, of dimension zero at that scale
  such that every point is missed by at most `n` of them.
* `Metric.asdimLE_iff_encard_notMem_le`: for each single `ι` with more than `n` elements, this
  characterizes asymptotic dimension at most `n`.
* `Metric.asdimLE_iff_card_le_encard_mem_add`: the same in terms of uniformly bounded families of
  pairwise `r`-disjoint sets.

## References

* N. Brodskiy, J. Dydak, M. Levin and A. Mitra, *A Hurewicz theorem for the Assouad–Nagata
  dimension*, J. London Math. Soc. 77 (2008), 741–756, §2.
-/

public section

open Set Relation
open scoped NNReal

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {r : ℝ≥0} {n : ℕ} {ι : Type*} [Finite ι]

/-- Let `s i` be more than `n` sets of dimension zero at scale `r` such that every point is missed
by at most `n` of them, and let `t i` contain the closed `r`-neighbourhood of `s i`. The points
missed by at least `n` of the sets `t i` form a set of dimension zero at scale `r`: which sets
`s i` contain the point is constant along the chains at scale `r` in it. -/
private theorem hasDimZeroAtScale_setOf_le_encard_notMem {s t : ι → Set X}
    (hn : n < Nat.card ι) (hs : ∀ i, HasDimZeroAtScale (s i) r)
    (hst : ∀ i, ∀ x ∈ s i, closedBall x r ⊆ t i) (hcard : ∀ x, {i | x ∉ s i}.encard ≤ n) :
    HasDimZeroAtScale {x | n ≤ {i | x ∉ t i}.encard} r := by
  -- Within the set, a step of length at most `r` does not change the missed indices.
  have hstep {a b : X} (hb : n ≤ {i | b ∉ t i}.encard) (hab : dist a b ≤ r) :
      {i | b ∉ t i} = {i | a ∉ s i} :=
    (toFinite _).eq_of_subset_of_encard_le
      (fun i hi ha ↦ hi (hst i a ha (mem_closedBall'.2 hab))) ((hcard a).trans hb)
  have hself {a : X} (ha : n ≤ {i | a ∉ t i}.encard) : {i | a ∉ t i} = {i | a ∉ s i} :=
    hstep ha (by simp)
  choose D hD using fun i ↦ hasDimZeroAtScale_iff_reflTransGen.1 (hs i)
  obtain ⟨C, hC⟩ := (finite_range D).bddAbove
  refine hasDimZeroAtScale_iff_reflTransGen.2 ⟨C, fun x _ y hy hxy ↦ ?_⟩
  clear hy
  obtain ⟨i, hi⟩ : ∃ i, x ∈ s i := by
    by_contra! h
    have hx := hcard x
    rw [eq_univ_of_forall (s := {i | x ∉ s i}) h, encard_univ, ENat.card_eq_coe_natCard] at hx
    exact hn.not_ge (by exact_mod_cast hx)
  -- So a chain that starts in `s i` stays in `s i`.
  suffices h : ReflTransGen (fun a b ↦ a ∈ s i ∧ b ∈ s i ∧ dist a b ≤ r) x y ∧ y ∈ s i from
    (hD i x hi y h.2 h.1).trans (NNReal.coe_le_coe.2 (hC (mem_range_self i)))
  induction hxy with
  | refl => exact ⟨.refl, hi⟩
  | @tail b c _ hbc ih =>
    obtain ⟨-, hc, hbc⟩ := hbc
    have hci : c ∈ s i := by
      have := (hself hc).symm.trans (hstep hc hbc)
      by_contra hci
      exact (this ▸ hci : i ∈ {i | b ∉ s i}) ih.2
    exact ⟨ih.1.tail ⟨ih.2, hci, hbc⟩, hci⟩

/-- One more set can be added to `m > n` sets of dimension zero at scale `r + 2 * r` without
increasing the bound `n` on the number of sets missing a point, if the scale drops to `r`. The old
sets are enlarged to their closed `r`-neighbourhoods, and the new set consists of the points
missed by `n` of these. -/
private theorem exists_fin_succ_encard_notMem_le {m : ℕ} (hm : n < m) {s : Fin m → Set X}
    (hs : ∀ i, HasDimZeroAtScale (s i) (r + 2 * r)) (hcard : ∀ x, {i | x ∉ s i}.encard ≤ n) :
    ∃ u : Fin (m + 1) → Set X,
      (∀ i, HasDimZeroAtScale (u i) r) ∧ ∀ x, {i | x ∉ u i}.encard ≤ n := by
  let t (i : Fin m) : Set X := ⋃ x ∈ s i, closedBall x r
  have hst (i : Fin m) (x : X) (hx : x ∈ s i) : closedBall x r ⊆ t i :=
    subset_biUnion_of_mem (u := fun x ↦ closedBall x (r : ℝ)) hx
  let u : Fin (m + 1) → Set X := Fin.cons {x | n ≤ {i | x ∉ t i}.encard} t
  have h0 : HasDimZeroAtScale (u 0) r := hasDimZeroAtScale_setOf_le_encard_notMem
    (by simpa using hm) (fun i ↦ (hs i).anti le_self_add) hst hcard
  refine ⟨u, Fin.cases h0 fun i ↦ (hs i).biUnion_closedBall, fun x ↦ ?_⟩
  by_cases hx : n ≤ {i | x ∉ t i}.encard
  · -- The new set contains `x`, so the sets missing `x` are among the old ones.
    have hsub : {i | x ∉ u i} ⊆ Fin.succ '' {i | x ∉ s i} :=
      Fin.cases (fun hxu ↦ absurd hx hxu) fun i hi ↦ mem_image_of_mem _ fun hxi ↦
        hi (hst i x hxi (mem_closedBall_self r.coe_nonneg))
    exact (encard_le_encard hsub).trans ((encard_image_le _ _).trans (hcard x))
  · -- Fewer than `n` of the enlarged sets miss `x`, and the new set adds at most one.
    have hsub : {i | x ∉ u i} ⊆ insert 0 (Fin.succ '' {i | x ∉ t i}) :=
      Fin.cases (fun _ ↦ mem_insert _ _) fun i hi ↦ mem_insert_of_mem _ (mem_image_of_mem _ hi)
    calc
      _ ≤ _ := encard_le_encard hsub
      _ ≤ (Fin.succ '' {i | x ∉ t i}).encard + 1 := encard_insert_le _ _
      _ ≤ {i | x ∉ t i}.encard + 1 := by gcongr; exact encard_image_le _ _
      _ ≤ n := Order.add_one_le_of_lt (not_le.1 hx)

/-- In a space of asymptotic dimension at most `n` there are, for every finite index type `ι` and
every scale, sets `s i`, `i : ι`, of dimension zero at that scale such that every point is missed
by at most `n` of them. -/
theorem AsdimLE.exists_encard_notMem_le (h : AsdimLE X n) (ι : Type*) [Finite ι] (r : ℝ≥0) :
    ∃ s : ι → Set X, (∀ i, HasDimZeroAtScale (s i) r) ∧ ∀ x, {i | x ∉ s i}.encard ≤ n := by
  -- It suffices to treat the index types `Fin m`.
  suffices H : ∀ m, ∃ s : Fin m → Set X,
      (∀ i, HasDimZeroAtScale (s i) r) ∧ ∀ x, {i | x ∉ s i}.encard ≤ n by
    obtain ⟨s, hs, hcard⟩ := H (Nat.card ι)
    let e := Finite.equivFin ι
    exact ⟨s ∘ e, fun i ↦ hs _, fun x ↦
      (encard_preimage_of_bijective e.bijective {i | x ∉ s i}).trans_le (hcard x)⟩
  intro m
  obtain hm | hm := le_or_gt m n
  · -- With at most `n` sets the empty ones will do.
    refine ⟨fun _ ↦ ∅, fun _ ↦ hasDimZeroAtScale_empty r, fun x ↦ encard_le_card.trans ?_⟩
    simpa using hm
  -- Otherwise start from the definition and add one set at a time, reducing the scale.
  induction m, hm using Nat.le_induction generalizing r with
  | base =>
    obtain ⟨s, hs, hr⟩ := asdimLE_iff.1 h r
    refine ⟨s, hr, fun x ↦ ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hs ▸ mem_univ x)
    refine ENat.lt_add_one_iff (ENat.natCast_ne_top n) |>.1 ?_
    simpa using (toFinite {i | x ∉ s i}).encard_lt_card
      ((ne_univ_iff_exists_notMem _).2 ⟨j, not_not.2 hj⟩)
  | succ m hm ih =>
    obtain ⟨s, hs, hcard⟩ := ih (r + 2 * r)
    exact exists_fin_succ_encard_notMem_le hm hs hcard

/-- **Kolmogorov form.** Let `ι` be a finite type with more than `n` elements. A space has
asymptotic dimension at most `n` if and only if at every scale there are sets `s i`, `i : ι`, of
dimension zero at that scale such that every point is missed by at most `n` of them. For
`ι = Fin (n + 1)` this is the definition. -/
theorem asdimLE_iff_encard_notMem_le (hn : n < Nat.card ι) :
    AsdimLE X n ↔ ∀ r : ℝ≥0, ∃ s : ι → Set X,
      (∀ i, HasDimZeroAtScale (s i) r) ∧ ∀ x, {i | x ∉ s i}.encard ≤ n := by
  refine ⟨fun h r ↦ h.exists_encard_notMem_le ι r, fun h ↦ asdimLE_iff.2 fun r ↦ ?_⟩
  obtain ⟨s, hs, hcard⟩ := h r
  -- Any `n + 1` of the sets cover the space.
  let e : Fin (n + 1) ↪ ι := (Fin.castLEEmb hn).trans (Finite.equivFin ι).symm.toEmbedding
  refine ⟨s ∘ e, eq_univ_of_forall fun x ↦ ?_, fun i ↦ hs _⟩
  by_contra hx
  have hsub : range e ⊆ {i | x ∉ s i} := by
    rintro _ ⟨j, rfl⟩ hj
    exact hx (mem_iUnion.2 ⟨j, hj⟩)
  have := (encard_le_encard hsub).trans (hcard x)
  rw [← image_univ, e.injective.encard_image, encard_univ, ENat.card_eq_coe_natCard,
    Nat.card_fin] at this
  exact absurd (Nat.cast_le.1 this) (by omega)

/-- **Kolmogorov form, for families.** Let `ι` be a finite type with more than `n` elements. A
space has asymptotic dimension at most `n` if and only if at every scale `r` there are uniformly
bounded families `𝒰 i`, `i : ι`, each of them consisting of pairwise `r`-disjoint sets, such that
every point lies in members of at least `Nat.card ι - n` of the families. -/
theorem asdimLE_iff_card_le_encard_mem_add (hn : n < Nat.card ι) :
    AsdimLE X n ↔ ∀ r : ℝ≥0, ∃ (D : ℝ≥0) (𝒰 : ι → Set (Set X)),
      (∀ i, ∀ U ∈ 𝒰 i, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
      (∀ i, (𝒰 i).Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, (r : ℝ) < dist x y) ∧
      ∀ x, (Nat.card ι : ℕ∞) ≤ {i | x ∈ ⋃₀ 𝒰 i}.encard + n := by
  have key (s : ι → Set X) (x : X) :
      {i | x ∉ s i}.encard ≤ n ↔ (Nat.card ι : ℕ∞) ≤ {i | x ∈ s i}.encard + n := by
    rw [← ENat.card_eq_coe_natCard, ← encard_add_encard_compl {i | x ∈ s i}]
    exact (ENat.add_le_add_iff_left (toFinite _).encard_lt_top.ne).symm
  simp_rw [asdimLE_iff_encard_notMem_le hn, forall_hasDimZeroAtScale_iff]
  refine forall_congr' fun r ↦ ⟨?_, ?_⟩
  · rintro ⟨s, ⟨D, 𝒰, hsub, hD, hdisj⟩, hcard⟩
    refine ⟨D, 𝒰, hD, hdisj, fun x ↦ (key _ x).1 ((encard_le_encard ?_).trans (hcard x))⟩
    exact fun i hi hx ↦ hi (hsub i hx)
  · rintro ⟨D, 𝒰, hD, hdisj, hcard⟩
    exact ⟨fun i ↦ ⋃₀ 𝒰 i, ⟨D, 𝒰, fun _ ↦ Subset.rfl, hD, hdisj⟩, fun x ↦ (key _ x).2 (hcard x)⟩

end Metric
