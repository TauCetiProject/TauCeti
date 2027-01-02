/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.GroupTheory.GroupAction.SubMulAction
public import TauCeti.RepresentationTheory.Induction.Mackey.Topology
import TauCeti.Topology.LocallyClosed

/-!
# Initial unions of a finite list of orbits on a coset space

Let `H` and `Q` be subgroups of a group `G`, and `s₀, …, sₖ₋₁` elements of `G`. This file studies
the union of the orbits of the cosets `s₀ H, …, sₙ₋₁ H` under `Q`, a `Q`-stable subset of `G ⧸ H`
(`TauCeti.mackeyOrbitUnion`). If the `sᵢ` represent every double coset in `Q \ G / H` exactly once,
these subsets increase from `∅` to `G ⧸ H`, and each of them has one orbit more than the one before.

If `G` is a topological group and `Q` has finitely many orbits on `G ⧸ H`, all of them locally
closed, the representatives can be chosen so that all the unions are open
(`TauCeti.exists_isOpen_mackeyOrbitUnion`). This is the numbering of the orbits that defines the
Mackey filtration of a compactly induced representation.

## Main definitions

* `TauCeti.mackeyOrbitUnion`: the union of the orbits of the first `n` cosets.

## Main results

* `TauCeti.range_mackeyCoset_eq_sdiff`: the orbit of `sᵢ H` is the difference of two consecutive
  unions.
* `TauCeti.exists_isOpen_mackeyOrbitUnion`: the existence of a numbering with open unions, and
  `TauCeti.exists_equiv_isOpen_mackeyOrbitUnion`, the same for given representatives.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §5.1–5.2, pp. 459–460.
-/

public section

open Set Function

namespace TauCeti

variable {G : Type*} [Group G] {H Q : Subgroup G} {k : ℕ}

variable (H Q) in
/-- The union of the orbits of the cosets `s₀ H, …, sₙ₋₁ H` under `Q`, as a `Q`-stable subset of
`G ⧸ H`. For `n ≥ k` it is the union of all the listed orbits. -/
def mackeyOrbitUnion (s : Fin k → G) (n : ℕ) : SubMulAction Q (G ⧸ H) where
  carrier := ⋃ (j : Fin k) (_ : (j : ℕ) < n), range (mackeyCoset (s j) H Q)
  smul_mem' q t ht := by
    obtain ⟨j, hj, u, rfl⟩ := mem_iUnion₂.1 ht
    exact mem_iUnion₂.2 ⟨j, hj, q • u, mackeyCoset_smul (s j) H Q q u⟩

variable {s : Fin k → G} {n : ℕ}

theorem coe_mackeyOrbitUnion : (mackeyOrbitUnion H Q s n : Set (G ⧸ H)) =
    ⋃ (j : Fin k) (_ : (j : ℕ) < n), range (mackeyCoset (s j) H Q) :=
  (rfl)

@[simp]
theorem mem_mackeyOrbitUnion {t : G ⧸ H} : t ∈ mackeyOrbitUnion H Q s n ↔
    ∃ j : Fin k, (j : ℕ) < n ∧ t ∈ range (mackeyCoset (s j) H Q) := by
  rw [← SetLike.mem_coe, coe_mackeyOrbitUnion]
  simp only [mem_iUnion, exists_prop]

variable (H Q s) in
/-- The unions of the first `n` orbits increase with `n`. -/
theorem monotone_mackeyOrbitUnion : Monotone (mackeyOrbitUnion H Q s) := fun _ _ hmn _ ht ↦
  let ⟨j, hj, h⟩ := mem_mackeyOrbitUnion.1 ht
  mem_mackeyOrbitUnion.2 ⟨j, hj.trans_le hmn, h⟩

variable (H Q s) in
/-- The union of the first `0` orbits is empty. -/
@[simp]
theorem coe_mackeyOrbitUnion_zero : (mackeyOrbitUnion H Q s 0 : Set (G ⧸ H)) = ∅ := by
  simp [coe_mackeyOrbitUnion]

/-- If the `sᵢ` represent all double cosets, the union of all their orbits is `G ⧸ H`. -/
theorem mackeyOrbitUnion_eq_top (hs : Surjective fun i ↦ DoubleCoset.mk Q H (s i)) (hn : k ≤ n) :
    mackeyOrbitUnion H Q s n = ⊤ := by
  refine SetLike.ext fun t ↦ iff_of_true (mem_mackeyOrbitUnion.2 ?_) SubMulAction.mem_top
  choose i hi using hs
  obtain ⟨D, hD⟩ := mem_iUnion.1 ((iUnion_range_mackeyCoset H Q _ hi).ge (mem_univ t))
  exact ⟨i D, (i D).isLt.trans_le hn, hD⟩

/-- If the `sᵢ` represent different double cosets, the orbit of `sᵢ H` is what the `(i + 1)`-st
union, that of the orbits of `s₀ H, …, sᵢ H`, adds to the `i`-th. -/
theorem range_mackeyCoset_eq_sdiff (hs : Injective fun i ↦ DoubleCoset.mk Q H (s i)) (i : Fin k) :
    range (mackeyCoset (s i) H Q) = (mackeyOrbitUnion H Q s (i + 1) : Set (G ⧸ H)) \
      mackeyOrbitUnion H Q s i := by
  have h₁ : (mackeyOrbitUnion H Q s (i + 1) : Set (G ⧸ H)) =
      ⋃ j ∈ Iic i, range (mackeyCoset (s j) H Q) := by
    simp only [coe_mackeyOrbitUnion, Nat.lt_succ_iff, mem_Iic, Fin.le_def]
  have h₀ : (mackeyOrbitUnion H Q s i : Set (G ⧸ H)) =
      ⋃ j ∈ Iio i, range (mackeyCoset (s j) H Q) := by
    simp only [coe_mackeyOrbitUnion, mem_Iio, Fin.lt_def]
  rw [h₁, h₀, biUnion_sdiff_biUnion_eq fun a _ b _ hab ↦ disjoint_left.2 fun _ ha hb ↦
    hab (hs (doubleCosetMk_eq_of_mem_range_mackeyCoset ha hb)), Iic_sdiff_Iio_same,
    biUnion_singleton]

variable [TopologicalSpace G]

/-- **Given orbits can be numbered with open initial unions.** If the elements `s i` of a finite
family represent all double cosets in `Q \ G / H`, and if the orbits of the cosets `s i H` under `Q`
are locally closed, then the family can be listed such that the union of the first `n` of these
orbits is open for every `n`. -/
theorem exists_equiv_isOpen_mackeyOrbitUnion [ContinuousConstSMul Q (G ⧸ H)] {ι : Type*} [Finite ι]
    {s : ι → G} (hs : Surjective fun i ↦ DoubleCoset.mk Q H (s i))
    (h : ∀ i, IsLocallyClosed (range (mackeyCoset (s i) H Q))) :
    ∃ e : Fin (Nat.card ι) ≃ ι,
      ∀ n, IsOpen (mackeyOrbitUnion H Q (fun i ↦ s (e i)) n : Set (G ⧸ H)) := by
  choose i hi using hs
  have hU : IsOpen (⋃ i, range (mackeyCoset (s i) H Q)) := by
    convert isOpen_univ
    exact univ_subset_iff.1 <| (iUnion_range_mackeyCoset H Q _ hi).ge.trans <|
      iUnion_subset fun D ↦ subset_iUnion (fun i ↦ range (mackeyCoset (s i) H Q)) (i D)
  obtain ⟨e, he⟩ := exists_equiv_fin_isOpen_biUnion_of_isLocallyClosed hU h
    fun _ _ ↦ range_mackeyCoset_subset_closure
  exact ⟨e, fun n ↦ by rw [coe_mackeyOrbitUnion]; exact he n⟩

/-- **Orbits can be numbered with open initial unions.** If `Q` has finitely many orbits on `G ⧸ H`,
all of them locally closed, there are representatives `s₀, …, sₖ₋₁` of the double cosets in
`Q \ G / H` such that the union of the orbits of `s₀ H, …, sₙ₋₁ H` is open for every `n`. -/
theorem exists_isOpen_mackeyOrbitUnion [ContinuousConstSMul Q (G ⧸ H)]
    [Finite (DoubleCoset.Quotient (Q : Set G) (H : Set G))]
    (h : ∀ g : G, IsLocallyClosed (range (mackeyCoset g H Q))) :
    ∃ s : Fin (Nat.card (DoubleCoset.Quotient (Q : Set G) (H : Set G))) → G,
      Bijective (fun i ↦ DoubleCoset.mk Q H (s i)) ∧
        ∀ n, IsOpen (mackeyOrbitUnion H Q s n : Set (G ⧸ H)) := by
  have hr (D : DoubleCoset.Quotient (Q : Set G) (H : Set G)) : DoubleCoset.mk Q H D.out = D :=
    DoubleCoset.out_eq' D
  obtain ⟨e, he⟩ := exists_equiv_isOpen_mackeyOrbitUnion (fun D ↦ ⟨D, hr D⟩) fun D ↦ h D.out
  exact ⟨fun i ↦ (e i).out, by simpa only [hr] using e.bijective, he⟩

end TauCeti
