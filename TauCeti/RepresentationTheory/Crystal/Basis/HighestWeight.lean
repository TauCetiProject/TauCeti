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
ring `O` with maximal ideal `𝔪`, and let `u ∈ B`. If a member `b ≠ u` of `B` is congruent modulo
`𝔪 L` to a word in the `Fₖ` applied to `u`, then some `Eₖ` maps `b` to a member of `B` modulo `𝔪 L`.
So if all members of `B` are such words, then `u` is the only member that can be killed by all `Eₖ`
modulo `𝔪 L`.

Suppose in addition that the weight spaces `P_μ` are independent and finite-dimensional, that `u`
spans its weight space, that each `Eₖ` changes weights by a rule that depends only on `k`, that each
`Fₖ` maps every weight space into some weight space, and that the `Eₖ` are locally nilpotent. Then
`B` satisfies `TauCeti.IsRaisingBasis`. Consider a direct sum of spaces `V_λ ⊗ H_λ`, where the `V_λ`
have such bases and the weights of their elements `u_λ` are distinct for different `λ`. A lattice in
it that is stable under the operators and graded by weights splits into isotypic parts
(`TauCeti.mem_iff_forall_isotypicCoord_mem`). The example is the crystal basis of the irreducible
module `V(λ)` over a quantized enveloping algebra.

## Main results

* `TauCeti.IsCrystalBasis.exists_E_sub_mem`: a member of `B` other than `u` that is a word in the
  `Fₖ` applied to `u`, modulo `𝔪 L`, is mapped to a member of `B` by some `Eₖ`, modulo `𝔪 L`.
* `TauCeti.IsCrystalBasis.eq_of_forall_E_mem`: the highest element is unique.
* `TauCeti.IsCrystalBasis.span_range_list_prod_F`: if the `P_μ` are independent and
  finite-dimensional, each `Fₖ` maps every `P_μ` into some `P_ν`, and every member of `B` is a word
  in the `Fₖ` applied to `u` modulo `𝔪 L`, then these words generate `L`.
* `TauCeti.IsCrystalBasis.isRaisingBasis`: under the hypotheses above, `B` satisfies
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

/-! ### The highest element -/

/-- If a member `b ≠ u` of `B` is a word in the `Fₖ` applied to `u ∈ B` modulo `𝔪 L`, then some `Eₖ`
maps `b` to a member of `B` modulo `𝔪 L`. -/
theorem exists_E_sub_mem (h : IsCrystalBasis F E P L B) (hu : u ∈ B)
    {b : V} (hb : b ∈ B) (hgen : ∃ w : List κ, (w.map F).prod u - b ∈ maximalIdeal O • L)
    (hbu : b ≠ u) : ∃ k, ∃ b' ∈ B, E k b - b' ∈ maximalIdeal O • L := by
  obtain ⟨w, hw⟩ := hgen
  cases w with
  | nil => exact absurd (h.eq_of_sub_mem_smul hu hb (by simpa using hw)).symm hbu
  | cons k w =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp] at hw
    obtain hw' | ⟨b', hb', hw'⟩ := h.list_prod_F_mem_or_exists hu w
    · exact absurd (by simpa using sub_mem (h.F_mem_smul k hw') hw) (h.notMem_smul hb)
    · exact ⟨k, b', hb', (h.F_sub_mem_iff k _ hb' _ hb).mp <|
        (h.F_sub_mem_iff_of_sub_mem k hw' (y' := b) (by simp)).mp hw⟩

/-- If a member `b ≠ u` of `B` is a word in the `Eₖ` applied to `u ∈ B` modulo `𝔪 L`, then some `Fₖ`
maps `b` to a member of `B` modulo `𝔪 L`. -/
theorem exists_F_sub_mem (h : IsCrystalBasis F E P L B) (hu : u ∈ B)
    {b : V} (hb : b ∈ B) (hgen : ∃ w : List κ, (w.map E).prod u - b ∈ maximalIdeal O • L)
    (hbu : b ≠ u) : ∃ k, ∃ b' ∈ B, F k b - b' ∈ maximalIdeal O • L :=
  h.symm.exists_E_sub_mem hu hb hgen hbu

/-- **Uniqueness of the highest element**: if a member of `B` is a word in the `Fₖ` applied to
`u ∈ B` modulo `𝔪 L` and is killed by all `Eₖ` modulo `𝔪 L`, then it is `u`. -/
theorem eq_of_forall_E_mem (h : IsCrystalBasis F E P L B) (hu : u ∈ B)
    {b : V} (hb : b ∈ B) (hgen : ∃ w : List κ, (w.map F).prod u - b ∈ maximalIdeal O • L)
    (hE : ∀ k, E k b ∈ maximalIdeal O • L) : b = u := by
  by_contra hbu
  obtain ⟨k, b', hb', hk⟩ := h.exists_E_sub_mem hu hb hgen hbu
  exact h.notMem_smul hb' (by simpa using sub_mem (hE k) hk)

/-- **Uniqueness of the lowest element**: if a member of `B` is a word in the `Eₖ` applied to
`u ∈ B` modulo `𝔪 L` and is killed by all `Fₖ` modulo `𝔪 L`, then it is `u`. -/
theorem eq_of_forall_F_mem (h : IsCrystalBasis F E P L B) (hu : u ∈ B)
    {b : V} (hb : b ∈ B) (hgen : ∃ w : List κ, (w.map E).prod u - b ∈ maximalIdeal O • L)
    (hF : ∀ k, F k b ∈ maximalIdeal O • L) : b = u :=
  h.symm.eq_of_forall_E_mem hu hb hgen hF

/-! ### Raising bases -/

section Raising

variable [∀ μ, FiniteDimensional K (P μ)]

/-- Let the `P_μ` be independent and finite-dimensional, and let each `Fₖ` map every `P_μ` into some
`P_ν`. If every member of `B` is a word in the `Fₖ` applied to `u ∈ B` modulo `𝔪 L`, then `L` is
generated over `O` by the words applied to `u`. -/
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
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      exact ⟨h.F_mem k _ hL, ν, hν _ hμ⟩
  exact h.span_eq_of_le_span_sup hP (Set.range_subset_iff.mpr fun w => (hword w).left)
    (Set.forall_mem_range.mpr fun w => (hword w).right)
    (h.le_span_sup_of_congr fun b hb => (hgen b hb).elim fun w hw =>
      ⟨_, Set.mem_range_self w, hw⟩)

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
    obtain ⟨k, b', hb', hk⟩ := h.exists_E_sub_mem u.property j.property (hgen j j.property)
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
