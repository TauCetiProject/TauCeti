/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Basis.WeightSpaces
public import TauCeti.RepresentationTheory.Crystal.IsotypicLattice

/-!
# Crystal bases with a single highest element

Let `(L, B)` be a crystal basis for lowering operators `Fₖ` and raising operators `Eₖ`, over a local
ring `O` with maximal ideal `𝔪`. Suppose that every member of `B` is congruent modulo `𝔪 L` to a
word in the `Fₖ` applied to one member `u`. Then `u` is the only member of `B` that can be killed by
all `Eₖ` modulo `𝔪 L`: every other member is mapped by some `Eₖ` to a member of `B` modulo `𝔪 L`.

If in addition the weight spaces are finite-dimensional, that of `u` is spanned by `u`, and the `Eₖ`
are locally nilpotent, then `B` satisfies `TauCeti.IsRaisingBasis`. This is the condition under
which stable lattices in direct sums of such spaces split into isotypic parts. The example is the
crystal basis of the irreducible module `V(λ)` over a quantized enveloping algebra.

## Main results

* `TauCeti.IsCrystalBasis.list_prod_F_mem_or_exists`: a word in the `Fₖ` maps a member of `B` into
  `𝔪 L` or to a member of `B` modulo `𝔪 L`.
* `TauCeti.IsCrystalBasis.exists_E_sub_mem`: every member of `B` other than `u` is mapped to a
  member of `B` by some `Eₖ`, modulo `𝔪 L`.
* `TauCeti.IsCrystalBasis.eq_of_forall_E_mem`: the highest element is unique.
* `TauCeti.IsCrystalBasis.isRaisingBasis`: a crystal basis with a highest element satisfies
  `TauCeti.IsRaisingBasis`.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.
-/

public section

open _root_.Module IsLocalRing

namespace TauCeti.IsCrystalBasis

variable {κ X K O V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [CommRing O] [IsLocalRing O] [Algebra O K] [Module O V] [IsScalarTower O K V]
  {F E : κ → End K V} {P : X → Submodule K V} {L : Submodule O V} {B : Set V} {u : V}

/-! ### Words in the operators -/

/-- A word in the `Fₖ` maps a member of a crystal basis into `𝔪 L` or to a member modulo `𝔪 L`. -/
theorem list_prod_F_mem_or_exists (h : IsCrystalBasis F E P L B) (hu : u ∈ B) (w : List κ) :
    (w.map F).prod u ∈ maximalIdeal O • L ∨
      ∃ b ∈ B, (w.map F).prod u - b ∈ maximalIdeal O • L := by
  induction w with
  | nil => exact .inr ⟨u, hu, by simp⟩
  | cons k w ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    obtain hw | ⟨b, hb, hw⟩ := ih
    · exact .inl (h.F_mem_smul k hw)
    · refine (h.F_mem_or_exists k b hb).imp (fun hz => ?_) fun ⟨b', hb', hbb'⟩ =>
        ⟨b', hb', (h.F_sub_mem_iff_of_sub_mem k hw (y' := b') (by simp)).mpr hbb'⟩
      simpa using (h.F_sub_mem_iff_of_sub_mem k (y := 0) (y' := 0) hw (by simp)).mpr (by simpa)

/-- A word in the `Eₖ` maps a member of a crystal basis into `𝔪 L` or to a member modulo `𝔪 L`. -/
theorem list_prod_E_mem_or_exists (h : IsCrystalBasis F E P L B) (hu : u ∈ B) (w : List κ) :
    (w.map E).prod u ∈ maximalIdeal O • L ∨
      ∃ b ∈ B, (w.map E).prod u - b ∈ maximalIdeal O • L :=
  h.symm.list_prod_F_mem_or_exists hu w

/-- If every member of `B` is a word in the `Fₖ` applied to `u ∈ B` modulo `𝔪 L`, then every other
member is mapped to a member by some `Eₖ`, modulo `𝔪 L`. -/
theorem exists_E_sub_mem (h : IsCrystalBasis F E P L B) (hu : u ∈ B)
    (hgen : ∀ b ∈ B, ∃ w : List κ, (w.map F).prod u - b ∈ maximalIdeal O • L) {b : V}
    (hb : b ∈ B) (hbu : b ≠ u) : ∃ k, ∃ b' ∈ B, E k b - b' ∈ maximalIdeal O • L := by
  obtain ⟨w, hw⟩ := hgen b hb
  cases w with
  | nil => exact absurd (h.eq_of_sub_mem_smul hu hb (by simpa using hw)).symm hbu
  | cons k w =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp] at hw
    obtain hw' | ⟨b', hb', hw'⟩ := h.list_prod_F_mem_or_exists hu w
    · exact absurd (by simpa using sub_mem (h.F_mem_smul k hw') hw) (h.notMem_smul hb)
    · exact ⟨k, b', hb', (h.F_sub_mem_iff k _ hb' _ hb).mp <|
        (h.F_sub_mem_iff_of_sub_mem k hw' (y' := b) (by simp)).mp hw⟩

/-- If every member of `B` is a word in the `Eₖ` applied to `u ∈ B` modulo `𝔪 L`, then every other
member is mapped to a member by some `Fₖ`, modulo `𝔪 L`. -/
theorem exists_F_sub_mem (h : IsCrystalBasis F E P L B) (hu : u ∈ B)
    (hgen : ∀ b ∈ B, ∃ w : List κ, (w.map E).prod u - b ∈ maximalIdeal O • L) {b : V}
    (hb : b ∈ B) (hbu : b ≠ u) : ∃ k, ∃ b' ∈ B, F k b - b' ∈ maximalIdeal O • L :=
  h.symm.exists_E_sub_mem hu hgen hb hbu

/-- **Uniqueness of the highest element**: if every member of `B` is a word in the `Fₖ` applied to
`u ∈ B` modulo `𝔪 L`, then no other member is killed by all `Eₖ` modulo `𝔪 L`. -/
theorem eq_of_forall_E_mem (h : IsCrystalBasis F E P L B) (hu : u ∈ B)
    (hgen : ∀ b ∈ B, ∃ w : List κ, (w.map F).prod u - b ∈ maximalIdeal O • L) {b : V}
    (hb : b ∈ B) (hE : ∀ k, E k b ∈ maximalIdeal O • L) : b = u := by
  by_contra hbu
  obtain ⟨k, b', hb', hk⟩ := h.exists_E_sub_mem hu hgen hb hbu
  exact h.notMem_smul hb' (by simpa using sub_mem (hE k) hk)

/-- **Uniqueness of the lowest element**: if every member of `B` is a word in the `Eₖ` applied to
`u ∈ B` modulo `𝔪 L`, then no other member is killed by all `Fₖ` modulo `𝔪 L`. -/
theorem eq_of_forall_F_mem (h : IsCrystalBasis F E P L B) (hu : u ∈ B)
    (hgen : ∀ b ∈ B, ∃ w : List κ, (w.map E).prod u - b ∈ maximalIdeal O • L) {b : V}
    (hb : b ∈ B) (hF : ∀ k, F k b ∈ maximalIdeal O • L) : b = u :=
  h.symm.eq_of_forall_E_mem hu hgen hb hF

/-! ### Raising bases -/

section Raising

variable [∀ μ, FiniteDimensional K (P μ)]

/-- If every member of `B` is a word in the `Fₖ` applied to `u ∈ B` modulo `𝔪 L`, and the `Fₖ` map
weight spaces into weight spaces, then `L` is generated over `O` by the words applied to `u`. -/
theorem span_range_list_prod_F (h : IsCrystalBasis F E P L B) (hP : iSupIndep P)
    (hF : ∀ k μ, ∃ ν, ∀ x ∈ P μ, F k x ∈ P ν) (hu : u ∈ B)
    (hgen : ∀ b ∈ B, ∃ w : List κ, (w.map F).prod u - b ∈ maximalIdeal O • L) :
    Submodule.span O (Set.range fun w : List κ => (w.map F).prod u) = L := by
  have hword (w : List κ) : (w.map F).prod u ∈ L ∧ ∃ μ, (w.map F).prod u ∈ P μ := by
    induction w with
    | nil => simpa using ⟨h.subset hu, h.exists_mem u hu⟩
    | cons k w ih =>
      obtain ⟨hL, μ, hμ⟩ := ih
      obtain ⟨ν, hν⟩ := hF k μ
      exact ⟨h.F_mem k _ hL, ν, hν _ hμ⟩
  refine h.span_eq_of_le_span_sup hP (Set.range_subset_iff.mpr fun w => (hword w).left)
    (Set.forall_mem_range.mpr fun w => (hword w).right)
    (h.le_span_sup.trans (sup_le (Submodule.span_le.mpr fun b hb => ?_) le_sup_right))
  obtain ⟨w, hw⟩ := hgen b hb
  have hwu := Submodule.subset_span (R := O)
    (Set.mem_range_self (f := fun w : List κ => (w.map F).prod u) w)
  simpa using sub_mem (Submodule.mem_sup_left hwu) (Submodule.mem_sup_right hw)

/-- If `x` is congruent to the member `c` of `B` modulo `𝔪 L`, then the coordinates of `x` are those
of `c` modulo `𝔪`. -/
theorem exists_basis_repr_eq_single_add (h : IsCrystalBasis F E P L B) (hP : iSupIndep P) {x : V}
    {c : B} (hx : x - c ∈ maximalIdeal O • L) (b : B) : ∃ a ∈ maximalIdeal O,
      (h.basis hP).repr x b = Finsupp.single c (1 : K) b + algebraMap O K a := by
  obtain ⟨a, ha, hxa⟩ := (h.mem_smul_iff_forall_basis_repr_mem hP).mp hx b
  refine ⟨a, ha, ?_⟩
  rw [hxa, map_sub, sub_apply, ← h.basis_apply hP c, Basis.repr_self, add_sub_cancel]

/-- **A crystal basis with a highest element is a raising basis.** Let the `P_μ` be independent and
finite-dimensional, let each `Eₖ` map `P_μ` into `P_(shift k μ)` and each `Fₖ` map every `P_μ` into
some `P_ν`, and let every vector be killed by all long enough words in the `Eₖ`. Let `u ∈ B` span
its weight space, and let every member of `B` be a word in the `Fₖ` applied to `u` modulo `𝔪 L`.
Then `B` satisfies `TauCeti.IsRaisingBasis`. -/
theorem isRaisingBasis (h : IsCrystalBasis F E P L B) (hP : iSupIndep P) {wt : B → X}
    (hwt : ∀ b : B, (b : V) ∈ P (wt b)) {shift : κ → X → X}
    (hE : ∀ k μ, ∀ x ∈ P μ, E k x ∈ P (shift k μ)) (hF : ∀ k μ, ∃ ν, ∀ x ∈ P μ, F k x ∈ P ν)
    (hnil : ⨆ d, End.wordKer E d = ⊤) {u : B} (hu : P (wt u) = Submodule.span K {(u : V)})
    (hgen : ∀ b ∈ B, ∃ w : List κ, (w.map F).prod (u : V) - b ∈ maximalIdeal O • L) :
    IsRaisingBasis O F E shift (h.basis hP) wt u where
  eq_of_wt_eq j hj := by
    have hjP := hwt j
    rw [hj, hu] at hjP
    by_contra hne
    exact h.linearIndependent.notMem_span_image (s := {u}) (x := j) hne
      (by rwa [Set.image_singleton])
  wt_eq_shift k j m hm := by
    rw [basis_apply] at hm
    exact h.wt_eq_of_basis_repr_ne_zero hP hwt (hE k _ _ (hwt j)) hm
  iSup_wordKer_eq_top := hnil
  mem_span j := by
    rw [basis_apply, basis_apply, h.span_range_list_prod_F hP hF u.property hgen]
    exact h.subset j.property
  exists_repr_eq_single_add j hj := by
    obtain ⟨k, b', hb', hk⟩ := h.exists_E_sub_mem u.property hgen j.property
      (Subtype.coe_injective.ne hj)
    refine ⟨k, ⟨b', hb'⟩, fun m _ => ?_⟩
    rw [basis_apply]
    rcases eq_or_ne m j with rfl | hmj
    · simpa using h.exists_basis_repr_eq_single_add hP (c := ⟨b', hb'⟩) hk ⟨b', hb'⟩
    · rw [Finsupp.single_eq_of_ne hmj]
      obtain h0 | ⟨c, hc, hmc⟩ := h.E_mem_or_exists k _ m.property
      · obtain ⟨a, ha, hma⟩ := (h.mem_smul_iff_forall_basis_repr_mem hP).mp h0 ⟨b', hb'⟩
        exact ⟨a, ha, by rw [zero_add, hma]⟩
      · have hne : (⟨b', hb'⟩ : B) ≠ ⟨c, hc⟩ := by
          rintro heq
          obtain rfl : b' = c := congrArg Subtype.val heq
          refine hmj (Subtype.ext (h.eq_of_sub_mem_smul m.property j.property ?_))
          simpa using sub_mem ((h.F_sub_mem_iff k _ hb' _ j.property).mpr hk)
            ((h.F_sub_mem_iff k _ hb' _ m.property).mpr hmc)
        simpa [Finsupp.single_eq_of_ne hne] using
          h.exists_basis_repr_eq_single_add hP (c := ⟨c, hc⟩) hmc ⟨b', hb'⟩

end Raising

end TauCeti.IsCrystalBasis
