/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Homeomorph.Lemmas
public import TauCeti.Topology.Compactification.SeparationMatrix

/-!
# The strata of the extended separation matrices

An extended separation matrix `D : S → S → EReal` (`TauCeti.IsSeparationMatrix`) splits the
indices into blocks at finite separations from each other, and orders the blocks: `D i j = ⊤`
says that the block of `i` is infinitely far ahead of the block of `j`. This file stratifies the
compact space of extended separation matrices by this ordered partition, recorded as a map
`b : S → ι` to a linearly ordered type whose fibres are the blocks, ordered by `b`. The stratum
`TauCeti.separationStratum b` consists of the extended separation matrices with
`D i j = ⊤ ↔ b j < b i`.

* **Every matrix lies in a stratum.** For finite `S`, an extended separation matrix lies in the
  stratum of the map counting, for each index, the indices it is infinitely far ahead of
  (`TauCeti.IsSeparationMatrix.mem_separationStratum_ncard`), and two strata are equal or disjoint
  (`TauCeti.separationStratum_eq_separationStratum_iff`). Renumbering the blocks consecutively, it
  lies in the stratum of a surjective map to `Fin (k + 1)` for some `k`
  (`TauCeti.IsSeparationMatrix.exists_surjective_mem_separationStratum`). The stratum of a
  constant map is the open stratum of the separation matrices themselves
  (`TauCeti.separationStratum_const`).
* **Each stratum is a product.** Recording the entries within each block gives a homeomorphism
  from the stratum of `b` onto the product, over the blocks, of the spaces of families of times on
  the block modulo a common translation (`TauCeti.separationStratumHomeomorph`). Its inverse
  assembles the separation matrices of the blocks, putting the later blocks infinitely far ahead of
  the earlier ones (`TauCeti.blockSeparationMatrix`). The family recorded on the fibre of an index
  `c` is the column of `c`, the separations from `c`
  (`TauCeti.separationStratumHomeomorph_apply_eq_mk`).
* **The closure of a stratum.** For finite `S`, the closure of the stratum of `b` consists of the
  extended separation matrices in which every block of `b` is still infinitely far ahead of the
  earlier blocks (`TauCeti.closure_separationStratum`): in the limit, the blocks of `b` may only
  break up further. So the stratum of `b'` lies in the closure of the stratum of `b` exactly when
  the order of `b'` refines that of `b`
  (`TauCeti.separationStratum_subset_closure_separationStratum_iff`).

For the compactified spaces of broken trajectories parametrized by time shifts, as for the
Euclidean quartic (`TauCeti.quarticConnectingOrbitSeparationHomeomorph`), the blocks are the
coordinates moving together along one piece of a broken trajectory, and a block infinitely far
ahead of another is traversed first: its coordinates have finished moving before those of the
other start. A stratum with `k + 1` nonempty blocks has `k` breaks, and it is homeomorphic to the
product of `k + 1` spaces of families of times modulo translation, one for each piece (an empty
fibre of `b` contributes a point).

## Main definitions

* `TauCeti.separationStratum b`: the extended separation matrices whose blocks, in order, are the
  fibres of `b`.
* `TauCeti.blockSeparationMatrix b E`: the matrix assembled from matrices `E m` on the fibres of
  `b`, with the later fibres infinitely far ahead of the earlier ones.
* `TauCeti.separationStratumHomeomorph b`: the stratum of `b` is homeomorphic to the product over
  the fibres of `b` of the families of times modulo the constants, and
  `TauCeti.separationStratumRangeHomeomorph b` to the product of the separation matrices of these
  families.

## Main results

* `TauCeti.IsSeparationMatrix.mem_separationStratum_ncard`: for finite `S`, every extended
  separation matrix lies in a stratum.
* `TauCeti.IsSeparationMatrix.exists_surjective_mem_separationStratum`: for finite nonempty `S`,
  every extended separation matrix lies in the stratum of a surjective map to `Fin (k + 1)`.
* `TauCeti.closure_separationStratum`: the closure of a stratum.
* `TauCeti.separationStratum_subset_closure_separationStratum_iff`: the frontier condition.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.2 (the strata of the compactified spaces of broken
  trajectories).
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

variable {S ι ι' : Type*} [LinearOrder ι] [LinearOrder ι']

/-! ### The strata -/

/-- The **stratum** of the extended separation matrices whose blocks of indices at finite
separations are the fibres of `b : S → ι`, ordered by `b`: an index `i` is infinitely far ahead of
`j` exactly when `b j < b i`. -/
def separationStratum (b : S → ι) : Set (S → S → EReal) :=
  {D | IsSeparationMatrix D ∧ ∀ i j, D i j = ⊤ ↔ b j < b i}

theorem mem_separationStratum_iff {b : S → ι} {D : S → S → EReal} :
    D ∈ separationStratum b ↔ IsSeparationMatrix D ∧ ∀ i j, D i j = ⊤ ↔ b j < b i :=
  Iff.rfl

theorem separationStratum_subset_setOf_isSeparationMatrix (b : S → ι) :
    separationStratum b ⊆ {D | IsSeparationMatrix D} :=
  fun _ hD ↦ hD.1

section Mem

variable {D : S → S → EReal} {b : S → ι}

/-- In the stratum of `b`, an index is infinitely far ahead of exactly the indices of the earlier
fibres. -/
theorem apply_eq_top_iff_of_mem_separationStratum (hD : D ∈ separationStratum b) {i j : S} :
    D i j = ⊤ ↔ b j < b i :=
  hD.2 i j

/-- In the stratum of `b`, an index is infinitely far behind exactly the indices of the later
fibres. -/
theorem apply_eq_bot_iff_of_mem_separationStratum (hD : D ∈ separationStratum b) {i j : S} :
    D i j = ⊥ ↔ b i < b j := by
  rw [hD.1.apply_eq_bot_iff, hD.2]

/-- In the stratum of `b`, two indices are at a finite separation exactly when they lie in the same
fibre. -/
theorem apply_ne_top_and_ne_bot_iff_of_mem_separationStratum (hD : D ∈ separationStratum b)
    {i j : S} : D i j ≠ ⊤ ∧ D i j ≠ ⊥ ↔ b i = b j := by
  rw [ne_eq, hD.2, ne_eq, apply_eq_bot_iff_of_mem_separationStratum hD, not_lt, not_lt,
    le_antisymm_iff]

end Mem

namespace IsSeparationMatrix

variable {D : S → S → EReal} (hD : IsSeparationMatrix D)
include hD

/-- **For finite `S`, every extended separation matrix lies in a stratum**: that of the map
counting, for each index, the indices it is infinitely far ahead of. -/
theorem mem_separationStratum_ncard [Finite S] :
    D ∈ separationStratum fun i ↦ {k | D i k = ⊤}.ncard := by
  refine ⟨hD, fun i j ↦ ⟨hD.ncard_lt_of_apply_eq_top, fun h ↦ ?_⟩⟩
  by_contra ht
  by_cases hb : D i j = ⊥
  · exact (hD.ncard_lt_of_apply_eq_top (hD.apply_eq_bot_iff.1 hb)).not_gt h
  lift D i j to ℝ using ⟨ht, hb⟩ with x hx
  exact h.ne (congrArg Set.ncard (hD.setOf_apply_eq_top_eq hx.symm)).symm

end IsSeparationMatrix

/-- The stratum of a constant map is the open stratum of the separation matrices, those with no
infinite entry. -/
theorem separationStratum_const (m : ι) :
    separationStratum (fun _ : S ↦ m) = range separationMatrix := by
  ext D
  rw [mem_range_separationMatrix_iff]
  simp [mem_separationStratum_iff]

/-! ### Assembling the blocks -/

/-- The matrix assembled from matrices `E m` on the fibres `{i // b i = m}` of `b : S → ι`: the
entries within a fibre are those of `E`, and an index of a later fibre is infinitely far ahead of an
index of an earlier fibre. On separation matrices of the fibres, it is the inverse of the
homeomorphism `TauCeti.separationStratumRangeHomeomorph b`. -/
def blockSeparationMatrix (b : S → ι) (E : ∀ m, {i // b i = m} → {i // b i = m} → EReal) :
    S → S → EReal := fun i j ↦
  if h : b j = b i then E (b i) ⟨i, rfl⟩ ⟨j, h⟩ else if b j < b i then ⊤ else ⊥

variable {b : S → ι} {E : ∀ m, {i // b i = m} → {i // b i = m} → EReal}

theorem blockSeparationMatrix_apply_of_eq {m : ι} {i j : S} (hi : b i = m) (hj : b j = m) :
    blockSeparationMatrix b E i j = E m ⟨i, hi⟩ ⟨j, hj⟩ := by
  subst hi
  simp [blockSeparationMatrix, hj]

theorem blockSeparationMatrix_apply_of_lt {i j : S} (h : b j < b i) :
    blockSeparationMatrix b E i j = ⊤ := by
  simp [blockSeparationMatrix, h.ne, h]

theorem blockSeparationMatrix_apply_of_gt {i j : S} (h : b i < b j) :
    blockSeparationMatrix b E i j = ⊥ := by
  simp [blockSeparationMatrix, h.ne', h.not_gt]

/-- Assembling extended separation matrices on the fibres of `b` gives an extended separation
matrix. -/
theorem isSeparationMatrix_blockSeparationMatrix (hE : ∀ m, IsSeparationMatrix (E m)) :
    IsSeparationMatrix (blockSeparationMatrix b E) := by
  refine ⟨fun i j ↦ ?_, fun i j k h₁ h₂ ↦ ?_⟩
  · rcases lt_trichotomy (b i) (b j) with h | h | h
    · rw [blockSeparationMatrix_apply_of_lt h, blockSeparationMatrix_apply_of_gt h,
        EReal.neg_bot]
    · rw [blockSeparationMatrix_apply_of_eq (i := j) (j := i) h.symm rfl,
        blockSeparationMatrix_apply_of_eq (i := i) (j := j) rfl h.symm]
      exact (hE _).apply_swap _ _
    · rw [blockSeparationMatrix_apply_of_lt h, blockSeparationMatrix_apply_of_gt h,
        EReal.neg_top]
  -- The entries at two different fibres are infinite, with the sign given by `b`; a sum of
  -- opposite infinities is excluded by the hypotheses.
  rcases lt_trichotomy (b j) (b i) with hij | hij | hij <;>
    rcases lt_trichotomy (b k) (b j) with hjk | hjk | hjk
  · rw [blockSeparationMatrix_apply_of_lt hij, blockSeparationMatrix_apply_of_lt hjk,
      blockSeparationMatrix_apply_of_lt (hjk.trans hij), EReal.top_add_top]
  · rw [blockSeparationMatrix_apply_of_lt hij, blockSeparationMatrix_apply_of_lt (hjk ▸ hij),
      EReal.top_add_of_ne_bot (by simpa [blockSeparationMatrix_apply_of_lt hij] using h₁)]
  · simp [blockSeparationMatrix_apply_of_lt hij, blockSeparationMatrix_apply_of_gt hjk] at h₁
  · rw [blockSeparationMatrix_apply_of_lt (hij ▸ hjk), blockSeparationMatrix_apply_of_lt hjk,
      EReal.add_top_of_ne_bot (by simpa [blockSeparationMatrix_apply_of_lt hjk] using h₂)]
  · have hik : b k = b i := hjk.trans hij
    rw [blockSeparationMatrix_apply_of_eq (i := i) (j := j) rfl hij,
      blockSeparationMatrix_apply_of_eq (i := j) (j := k) hij hik] at h₁ h₂ ⊢
    rw [blockSeparationMatrix_apply_of_eq (i := i) (j := k) rfl hik]
    exact (hE _).apply_add _ _ _ h₁ h₂
  · rw [blockSeparationMatrix_apply_of_gt (hij ▸ hjk), blockSeparationMatrix_apply_of_gt hjk,
      EReal.add_bot]
  · simp [blockSeparationMatrix_apply_of_gt hij, blockSeparationMatrix_apply_of_lt hjk] at h₂
  · rw [blockSeparationMatrix_apply_of_gt hij, blockSeparationMatrix_apply_of_gt (hjk ▸ hij),
      EReal.bot_add]
  · rw [blockSeparationMatrix_apply_of_gt hij, blockSeparationMatrix_apply_of_gt hjk,
      blockSeparationMatrix_apply_of_gt (hij.trans hjk), EReal.bot_add]

/-- Assembling extended separation matrices with no infinite entry on the fibres of `b` gives a
matrix in the stratum of `b`. -/
theorem blockSeparationMatrix_mem_separationStratum (hE : ∀ m, IsSeparationMatrix (E m))
    (hfin : ∀ m i j, E m i j ≠ ⊤) : blockSeparationMatrix b E ∈ separationStratum b := by
  refine ⟨isSeparationMatrix_blockSeparationMatrix hE, fun i j ↦ ?_⟩
  rcases lt_trichotomy (b j) (b i) with h | h | h
  · simp [blockSeparationMatrix_apply_of_lt h, h]
  · simp [blockSeparationMatrix_apply_of_eq rfl h, hfin, h]
  · simp [blockSeparationMatrix_apply_of_gt h, h.not_gt]

/-- Assembling separation matrices on the fibres of `b` gives a matrix in the stratum of `b`. -/
theorem blockSeparationMatrix_mem_separationStratum_of_mem_range
    (hE : ∀ m, E m ∈ range separationMatrix) :
    blockSeparationMatrix b E ∈ separationStratum b :=
  blockSeparationMatrix_mem_separationStratum (fun m ↦ (mem_range_separationMatrix_iff.1 (hE m)).1)
    fun m ↦ (mem_range_separationMatrix_iff.1 (hE m)).2

/-- A matrix in the stratum of `b` is assembled from its restrictions to the fibres of `b`. -/
theorem blockSeparationMatrix_restrict {D : S → S → EReal} (hD : D ∈ separationStratum b) :
    blockSeparationMatrix b (fun m (i j : {i // b i = m}) ↦ D i j) = D := by
  funext i j
  rcases lt_trichotomy (b j) (b i) with h | h | h
  · rw [blockSeparationMatrix_apply_of_lt h, (hD.2 i j).2 h]
  · rw [blockSeparationMatrix_apply_of_eq rfl h]
  · rw [blockSeparationMatrix_apply_of_gt h, (apply_eq_bot_iff_of_mem_separationStratum hD).2 h]

/-- The restriction of a matrix in the stratum of `b` to a fibre of `b` is a separation matrix. -/
theorem restrict_mem_range_separationMatrix {D : S → S → EReal} (hD : D ∈ separationStratum b)
    (m : ι) : (fun i j : {i // b i = m} ↦ D i j) ∈ range separationMatrix :=
  mem_range_separationMatrix_iff.2
    ⟨⟨fun i j ↦ hD.1.apply_swap i j, fun i j k ↦ hD.1.apply_add i j k⟩,
      fun i j ↦ ((apply_ne_top_and_ne_bot_iff_of_mem_separationStratum hD).2
        (i.property.trans j.property.symm)).1⟩

/-- Every stratum is nonempty. -/
theorem separationStratum_nonempty (b : S → ι) : (separationStratum b).Nonempty :=
  ⟨_, blockSeparationMatrix_mem_separationStratum_of_mem_range (E := fun _ ↦ separationMatrix 0)
    fun _ ↦ mem_range_self _⟩

/-- Two strata are equal exactly when their maps order the indices in the same way, and they are
disjoint otherwise (`TauCeti.separationStratum_inter_nonempty_iff`). -/
theorem separationStratum_eq_separationStratum_iff {b' : S → ι'} :
    separationStratum b = separationStratum b' ↔ ∀ i j, b j < b i ↔ b' j < b' i := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨D, hD⟩ := separationStratum_nonempty b
    rw [← (hD.2 i j), (h ▸ hD : D ∈ separationStratum b').2 i j]
  · ext D
    simp only [mem_separationStratum_iff, h]

/-- Two strata meet exactly when their maps order the indices in the same way. -/
theorem separationStratum_inter_nonempty_iff {b' : S → ι'} :
    (separationStratum b ∩ separationStratum b').Nonempty ↔ ∀ i j, b j < b i ↔ b' j < b' i := by
  refine ⟨fun ⟨D, hD, hD'⟩ i j ↦ (hD.2 i j).symm.trans (hD'.2 i j), fun h ↦ ?_⟩
  rw [separationStratum_eq_separationStratum_iff.2 h, inter_self]
  exact separationStratum_nonempty b'

/-- **Every extended separation matrix lies in the stratum of a surjective map to `Fin (k + 1)`**,
for finite nonempty `S`: rank its blocks consecutively. -/
theorem IsSeparationMatrix.exists_surjective_mem_separationStratum [Finite S] [Nonempty S]
    {D : S → S → EReal} (hD : IsSeparationMatrix D) :
    ∃ (k : ℕ) (b : S → Fin (k + 1)), Function.Surjective b ∧ D ∈ separationStratum b := by
  classical
  have := Fintype.ofFinite S
  -- The blocks are ranked by the number of indices they are infinitely far ahead of, and these
  -- ranks are renumbered consecutively.
  let r : S → ℕ := fun i ↦ {j | D i j = ⊤}.ncard
  let s : Finset ℕ := Finset.univ.image r
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.univ_nonempty.image r).card_pos.ne'
  let e := s.orderIsoOfFin hk
  let b : S → Fin (k + 1) := fun i ↦ e.symm ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩
  refine ⟨k, b, fun m ↦ ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (e m).property
    exact ⟨i, e.symm_apply_eq.2 (Subtype.ext hi)⟩
  · have h : separationStratum r = separationStratum b :=
      separationStratum_eq_separationStratum_iff.2 fun i j ↦ by
        simp only [b, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
    rw [← h]
    exact hD.mem_separationStratum_ncard

/-! ### Each stratum is a product -/

variable (b) in
/-- The stratum of `b` is homeomorphic to the product, over the fibres of `b`, of the separation
matrices of the families of times on the fibre, by restricting to the fibres. -/
def separationStratumRangeHomeomorph :
    separationStratum b ≃ₜ
      ∀ m, range (separationMatrix : ({i // b i = m} → ℝ) → _ → _ → EReal) where
  toFun D m := ⟨fun i j ↦ D.val i j, restrict_mem_range_separationMatrix D.property m⟩
  invFun E := ⟨blockSeparationMatrix b fun m ↦ (E m).val,
    blockSeparationMatrix_mem_separationStratum_of_mem_range fun m ↦ (E m).property⟩
  left_inv D := Subtype.ext (blockSeparationMatrix_restrict D.property)
  right_inv E := funext fun m ↦ Subtype.ext <| funext₂ fun i j ↦
    blockSeparationMatrix_apply_of_eq (E := fun m ↦ (E m).val) i.property j.property
  continuous_toFun := continuous_pi fun _ ↦ by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply_apply i.val j.val).comp continuous_subtypeVal
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
    simp only [blockSeparationMatrix]
    split_ifs
    · exact (continuous_apply_apply _ _).comp (continuous_subtypeVal.comp (continuous_apply _))
    · exact continuous_const
    · exact continuous_const

@[simp]
theorem coe_separationStratumRangeHomeomorph_apply (D : separationStratum b) (m : ι) :
    (separationStratumRangeHomeomorph b D m : {i // b i = m} → {i // b i = m} → EReal) =
      fun i j : {i // b i = m} ↦ D.val i j :=
  (rfl)

@[simp]
theorem coe_separationStratumRangeHomeomorph_symm_apply
    (E : ∀ m, range (separationMatrix : ({i // b i = m} → ℝ) → _ → _ → EReal)) :
    ((separationStratumRangeHomeomorph b).symm E : S → S → EReal) =
      blockSeparationMatrix b fun m ↦ (E m).val :=
  (rfl)

variable (b) in
/-- **Each stratum is a product.** The stratum of `b` is homeomorphic to the product, over the
fibres of `b`, of the families of times on the fibre modulo a common translation, with the quotient
topology. The matrix in the stratum corresponding to the families `τ m` is assembled from their
separation matrices (`TauCeti.separationStratumHomeomorph_symm_mk`). -/
def separationStratumHomeomorph :
    separationStratum b ≃ₜ ∀ m, ({i // b i = m} → ℝ) ⧸ ℝ ∙ (1 : {i // b i = m} → ℝ) :=
  (separationStratumRangeHomeomorph b).trans
    (Homeomorph.piCongrRight fun _ ↦ separationMatrixHomeomorph.symm)

/-- The family modulo translation recorded on the fibre `m` by
`TauCeti.separationStratumHomeomorph` is the one whose separation matrix is the restriction of
the matrix to that fibre. -/
theorem separationStratumHomeomorph_apply (D : separationStratum b) (m : ι) :
    separationStratumHomeomorph b D m = separationMatrixHomeomorph.symm
      ⟨fun i j : {i // b i = m} ↦ D.val i j, restrict_mem_range_separationMatrix D.property m⟩ :=
  (rfl)

@[simp]
theorem separationMatrixHomeomorph_separationStratumHomeomorph_apply (D : separationStratum b)
    (m : ι) :
    separationMatrixHomeomorph (separationStratumHomeomorph b D m) =
      ⟨fun i j : {i // b i = m} ↦ D.val i j, restrict_mem_range_separationMatrix D.property m⟩ := by
  rw [separationStratumHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- In the stratum of `b`, the restriction of a matrix to the fibre of an index `c` is the
separation matrix of the column of `c`: the entries within a fibre are finite and add up. -/
theorem restrict_eq_separationMatrix_of_mem_separationStratum {D : S → S → EReal}
    (hD : D ∈ separationStratum b) (c : S) :
    (fun i j : {i // b i = b c} ↦ D i j) =
      separationMatrix fun i : {i // b i = b c} ↦ (D i c).toReal := by
  funext i j
  have hfin (k : {i // b i = b c}) : D k c ≠ ⊤ ∧ D k c ≠ ⊥ :=
    (apply_ne_top_and_ne_bot_iff_of_mem_separationStratum hD).2 k.property
  lift D i c to ℝ using hfin i with x hx
  lift D j c to ℝ using hfin j with y hy
  rw [hD.1.apply_eq_coe_add hx.symm, hD.1.apply_swap j c]
  simp [separationMatrix_apply, sub_eq_add_neg, ← hx, ← hy]

/-- The family modulo translation recorded by `TauCeti.separationStratumHomeomorph` on the fibre of
an index `c` is the column of `c`. -/
theorem separationStratumHomeomorph_apply_eq_mk (D : separationStratum b) (c : S) :
    separationStratumHomeomorph b D (b c) =
      Submodule.Quotient.mk fun i : {i // b i = b c} ↦ (D.val i c).toReal := by
  rw [separationStratumHomeomorph_apply, Homeomorph.symm_apply_eq, separationMatrixHomeomorph_mk]
  exact Subtype.ext (restrict_eq_separationMatrix_of_mem_separationStratum D.property c)

@[simp]
theorem separationStratumHomeomorph_symm_mk (τ : ∀ m, {i // b i = m} → ℝ) :
    (separationStratumHomeomorph b).symm (fun m ↦ Submodule.Quotient.mk (τ m)) =
      ⟨blockSeparationMatrix b fun m ↦ separationMatrix (τ m),
        blockSeparationMatrix_mem_separationStratum_of_mem_range fun m ↦ mem_range_self _⟩ := by
  simp [separationStratumHomeomorph, separationStratumRangeHomeomorph]

@[simp]
theorem separationStratumHomeomorph_blockSeparationMatrix (τ : ∀ m, {i // b i = m} → ℝ) :
    separationStratumHomeomorph b ⟨blockSeparationMatrix b fun m ↦ separationMatrix (τ m),
        blockSeparationMatrix_mem_separationStratum_of_mem_range fun m ↦ mem_range_self _⟩ =
      fun m ↦ Submodule.Quotient.mk (τ m) := by
  rw [← separationStratumHomeomorph_symm_mk, Homeomorph.apply_symm_apply]

/-! ### The closure of a stratum -/

/-- **The closure of a stratum.** For finite `S`, the closure of the stratum of `b` consists of the
extended separation matrices in which an index is infinitely far ahead of the indices of the earlier
fibres of `b`: in the limit, the blocks may only break up further. -/
theorem closure_separationStratum [Finite S] (b : S → ι) :
    closure (separationStratum b) = {D | IsSeparationMatrix D ∧ ∀ i j, b j < b i → D i j = ⊤} := by
  refine Subset.antisymm (closure_minimal (fun D hD ↦ ⟨hD.1, fun i j ↦ (hD.2 i j).2⟩) ?_)
    fun D ⟨hD, htop⟩ ↦ ?_
  · simp only [ofPred_and, ofPred_forall]
    exact isClosed_setOf_isSeparationMatrix.inter (isClosed_iInter fun i ↦ isClosed_iInter
      fun j ↦ isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply_apply i j) continuous_const)
  -- Approximate `D` by separation matrices, and break each of them up along the fibres of `b`.
  obtain ⟨τ, hτ⟩ := hD.exists_tendsto
  refine mem_closure_of_tendsto (b := atTop) (f := fun n ↦ blockSeparationMatrix b fun m ↦
      separationMatrix fun i : {i // b i = m} ↦ τ n i) (tendsto_pi_nhds.2 fun i ↦
      tendsto_pi_nhds.2 fun j ↦ ?_)
    (Eventually.of_forall fun n ↦
      blockSeparationMatrix_mem_separationStratum_of_mem_range fun m ↦ mem_range_self _)
  rcases lt_trichotomy (b j) (b i) with h | h | h
  · simp only [blockSeparationMatrix_apply_of_lt h, htop i j h]
    exact tendsto_const_nhds
  · simp only [blockSeparationMatrix_apply_of_eq rfl h, separationMatrix_apply]
    simpa using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hτ i) j
  · simp only [blockSeparationMatrix_apply_of_gt h, hD.apply_eq_bot_iff.2 (htop j i h)]
    exact tendsto_const_nhds

/-- **The frontier condition.** For finite `S`, the stratum of `b'` lies in the closure of the
stratum of `b` exactly when the order of `b'` refines that of `b`: whenever `b` puts `i` in a later
fibre than `j`, so does `b'`. -/
theorem separationStratum_subset_closure_separationStratum_iff [Finite S] {b' : S → ι'} :
    separationStratum b' ⊆ closure (separationStratum b) ↔ ∀ i j, b j < b i → b' j < b' i := by
  rw [closure_separationStratum]
  refine ⟨fun h i j hij ↦ ?_, fun h D hD ↦ ⟨hD.1, fun i j hij ↦ (hD.2 i j).2 (h i j hij)⟩⟩
  obtain ⟨D, hD⟩ := separationStratum_nonempty b'
  exact (hD.2 i j).1 ((h hD).2 i j hij)

end TauCeti
