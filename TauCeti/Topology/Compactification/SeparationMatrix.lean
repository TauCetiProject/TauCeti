/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Topology.Instances.EReal
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Extended separation matrices

A family `τ : S → ℝ` of times, up to a common translation, is recorded by its **separation
matrix** `TauCeti.separationMatrix τ`, the matrix of the differences `τ i - τ j` viewed as extended
reals. This file describes the closure of the separation matrices in the compact space
`S → S → EReal`, which compactifies the families modulo translation by letting groups of times
drift infinitely far apart.

A limit `D` of separation matrices is antisymmetric, `D j i = -D i j`, and additive,
`D i k = D i j + D j k`, whenever the sum is defined, that is, unless it is `⊤ + ⊥` or `⊥ + ⊤`
(`TauCeti.IsSeparationMatrix`). Conversely, every such matrix is a limit of separation matrices
(`TauCeti.IsSeparationMatrix.exists_tendsto`) when `S` is finite. Indeed, the indices at a finite
separation from `i` form a block, and the blocks are totally ordered by `D i j = ⊤` (`i` is
infinitely far ahead of `j`). Counting the indices behind each index ranks the blocks, and moving
each block by `n` times its rank gives separations that converge to `D` as `n → ∞`. So, for finite
`S`, the closure of the separation matrices is exactly the set of extended separation matrices
(`TauCeti.closure_range_separationMatrix`); it is compact, as a closed subset of the compact space
`S → S → EReal` (`TauCeti.isCompact_setOf_isSeparationMatrix`).

The separation matrices themselves are the extended separation matrices with no infinite entry
(`TauCeti.mem_range_separationMatrix_iff`). Two families have the same separation matrix exactly
when they differ by a constant (`TauCeti.separationMatrix_eq_separationMatrix_iff`), and the
separation matrix is a homeomorphism from the families modulo the constants, with the quotient
topology, onto the set of separation matrices, with the topology of `S → S → EReal`
(`TauCeti.separationMatrixHomeomorph`). Reindexing along an equivalence `S ≃ T` identifies the
families modulo the constants on `S` and on `T` (`TauCeti.quotientSpanOneCongrLeft`). On at most
one index the only extended separation matrix is `0` (`TauCeti.IsSeparationMatrix.eq_zero`), and
on two indices `i ≠ j` the entry `D i j` identifies the extended separation matrices with
`EReal = [-∞, ∞]` (`TauCeti.isSeparationMatrixHomeomorphEReal`).

This is the topology of the compactified spaces of broken trajectories in Morse theory when the
trajectories are parametrized by time shifts, as for the Euclidean quartic: a sequence of
trajectories converges to a broken trajectory when the differences of its time shifts converge in
`EReal`.

## Main definitions

* `TauCeti.separationMatrix τ`: the matrix of the differences `τ i - τ j`, as extended reals.
* `TauCeti.IsSeparationMatrix D`: `D` is antisymmetric and additive whenever the sum is defined.
* `TauCeti.separationMatrixHomeomorph`: the families modulo the constants are homeomorphic to
  their separation matrices.
* `TauCeti.quotientSpanOneCongrLeft`: reindexing the families modulo the constants.
* `TauCeti.isSeparationMatrixHomeomorphEReal`: on two indices, the extended separation matrices
  are homeomorphic to `EReal`.

## Main results

* `TauCeti.isClosed_setOf_isSeparationMatrix`, `TauCeti.IsSeparationMatrix.of_tendsto`,
  `TauCeti.IsSeparationMatrix.of_tendsto_coe_sub`: limits of extended separation matrices, and of
  differences of real families, are extended separation matrices.
* `TauCeti.isCompact_setOf_isSeparationMatrix`: the extended separation matrices form a compact
  set.
* `TauCeti.IsSeparationMatrix.exists_tendsto`: every extended separation matrix is a limit of
  separation matrices.
* `TauCeti.closure_range_separationMatrix`: the closure of the separation matrices is the set of
  extended separation matrices.
* `TauCeti.mem_range_separationMatrix_iff`: the separation matrices are the extended separation
  matrices with finite entries.
* `TauCeti.IsSeparationMatrix.eq_zero`: on at most one index, the only extended separation matrix
  is `0`.
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

variable {S : Type*}

/-! ### Separation matrices -/

/-- The **separation matrix** of a family `τ : S → ℝ` of times: the matrix of the differences
`τ i - τ j`, as extended reals. It determines `τ` up to a common translation
(`TauCeti.separationMatrix_eq_separationMatrix_iff`). -/
def separationMatrix (τ : S → ℝ) : S → S → EReal := fun i j ↦ ((τ i - τ j : ℝ) : EReal)

@[simp]
theorem separationMatrix_apply (τ : S → ℝ) (i j : S) :
    separationMatrix τ i j = ((τ i - τ j : ℝ) : EReal) :=
  (rfl)

theorem continuous_separationMatrix :
    Continuous (separationMatrix : (S → ℝ) → S → S → EReal) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_coe_real_ereal.comp ((continuous_apply i).sub (continuous_apply j))

/-- Two families have the same separation matrix exactly when they differ by a constant. -/
theorem separationMatrix_eq_separationMatrix_iff {τ τ' : S → ℝ} :
    separationMatrix τ = separationMatrix τ' ↔ τ - τ' ∈ ℝ ∙ (1 : S → ℝ) := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ funext₂ fun i j ↦ ?_⟩
  · rcases isEmpty_or_nonempty S with hS | hS
    · exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨i₀⟩ := hS
    refine ⟨τ i₀ - τ' i₀, funext fun i ↦ ?_⟩
    have := congr_fun₂ h i i₀
    simp only [separationMatrix_apply, EReal.coe_eq_coe_iff] at this
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.sub_apply]
    linarith
  · have hi := congr_fun hc i
    have hj := congr_fun hc j
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.sub_apply] at hi hj
    simp only [separationMatrix_apply, EReal.coe_eq_coe_iff]
    linarith

/-! ### Extended separation matrices -/

/-- An **extended separation matrix**: a matrix `D : S → S → EReal` that is antisymmetric and
additive along any three indices whenever the sum is defined. For finite `S` these are exactly the
limits of separation matrices (`TauCeti.closure_range_separationMatrix`). The indices at a finite
separation from each other form blocks, and `D i j = ⊤` says that the block of `i` is infinitely far
ahead of that of `j`. -/
structure IsSeparationMatrix (D : S → S → EReal) : Prop where
  /-- Exchanging two indices negates their separation. -/
  apply_swap (i j : S) : D j i = -D i j
  /-- Separations add along three indices, whenever the sum is defined. -/
  apply_add (i j k : S) : (D i j ≠ ⊤ ∨ D j k ≠ ⊥) → (D i j ≠ ⊥ ∨ D j k ≠ ⊤) →
    D i k = D i j + D j k

theorem isSeparationMatrix_separationMatrix (τ : S → ℝ) :
    IsSeparationMatrix (separationMatrix τ) where
  apply_swap i j := by simp only [separationMatrix_apply, ← EReal.coe_neg, neg_sub]
  apply_add i j k _ _ := by simp only [separationMatrix_apply, ← EReal.coe_add, sub_add_sub_cancel]

namespace IsSeparationMatrix

variable {D : S → S → EReal}

/-- A limit of extended separation matrices along a nontrivial filter is an extended separation
matrix. -/
theorem of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {D' : α → S → S → EReal}
    (hD' : ∀ᶠ a in l, IsSeparationMatrix (D' a)) (h : Tendsto D' l (𝓝 D)) :
    IsSeparationMatrix D := by
  have hD : ∀ i j, Tendsto (fun a ↦ D' a i j) l (𝓝 (D i j)) := fun i j ↦
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j
  refine ⟨fun i j ↦ tendsto_nhds_unique (hD j i) ?_, fun i j k h₁ h₂ ↦
    tendsto_nhds_unique (hD i k) ?_⟩
  · exact ((continuous_neg.tendsto _).comp (hD i j)).congr'
      (hD'.mono fun a ha ↦ (ha.apply_swap i j).symm)
  · refine (EReal.Tendsto.add (hD i j) (hD j k) h₁ h₂).congr' ?_
    -- The sums along `l` are eventually defined, since the limits of the summands are.
    have e₁ : ∀ᶠ a in l, D' a i j ≠ ⊤ ∨ D' a j k ≠ ⊥ := by
      rcases h₁ with h₁ | h₁
      · exact ((hD i j).eventually_ne h₁).mono fun _ ↦ .inl
      · exact ((hD j k).eventually_ne h₁).mono fun _ ↦ .inr
    have e₂ : ∀ᶠ a in l, D' a i j ≠ ⊥ ∨ D' a j k ≠ ⊤ := by
      rcases h₂ with h₂ | h₂
      · exact ((hD i j).eventually_ne h₂).mono fun _ ↦ .inl
      · exact ((hD j k).eventually_ne h₂).mono fun _ ↦ .inr
    filter_upwards [hD', e₁, e₂] with a ha h₁ h₂ using (ha.apply_add i j k h₁ h₂).symm

/-- A matrix of limits of differences of real families is an extended separation matrix. -/
theorem of_tendsto_coe_sub {α : Type*} {l : Filter α} [l.NeBot] {τ : α → S → ℝ}
    (h : ∀ i j, Tendsto (fun a ↦ ((τ a i - τ a j : ℝ) : EReal)) l (𝓝 (D i j))) :
    IsSeparationMatrix D :=
  of_tendsto (D' := fun a ↦ separationMatrix (τ a))
    (Eventually.of_forall fun a ↦ isSeparationMatrix_separationMatrix (τ a))
    (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ h i j)

variable (hD : IsSeparationMatrix D)
include hD

/-- The transpose of an extended separation matrix, which reverses the order of time, is an
extended separation matrix. -/
theorem transpose : IsSeparationMatrix fun i j ↦ D j i where
  apply_swap i j := hD.apply_swap j i
  apply_add i j k h₁ h₂ := by
    rw [hD.apply_add k j i h₂.symm h₁.symm, add_comm]

/-- Reindexing an extended separation matrix along any map of index types gives one. -/
theorem comp {T : Type*} (f : T → S) : IsSeparationMatrix fun i j ↦ D (f i) (f j) where
  apply_swap i j := hD.apply_swap (f i) (f j)
  apply_add i j k := hD.apply_add (f i) (f j) (f k)

theorem apply_self (i : S) : D i i = 0 := by
  have h := hD.apply_swap i i
  generalize D i i = x at h ⊢
  induction x using EReal.rec with
  | bot => simp at h
  | top => simp at h
  | coe x =>
    rw [← EReal.coe_neg, EReal.coe_eq_coe_iff] at h
    exact_mod_cast (by linarith : x = 0)

theorem apply_eq_bot_iff {i j : S} : D i j = ⊥ ↔ D j i = ⊤ := by
  rw [hD.apply_swap i j, EReal.neg_eq_top_iff]

/-- Separations add along three indices when the first one is finite. -/
theorem apply_eq_coe_add {i j : S} {x : ℝ} (hx : D i j = x) (k : S) : D i k = x + D j k := by
  rw [hD.apply_add i j k (.inl (by simp [hx])) (.inl (by simp [hx])), hx]

theorem apply_eq_top_of_eq_top_of_ne_bot {i j k : S} (h₁ : D i j = ⊤) (h₂ : D j k ≠ ⊥) :
    D i k = ⊤ := by
  rw [hD.apply_add i j k (.inr h₂) (.inl (by simp [h₁])), h₁, EReal.top_add_of_ne_bot h₂]

theorem apply_eq_top_of_ne_bot_of_eq_top {i j k : S} (h₁ : D i j ≠ ⊥) (h₂ : D j k = ⊤) :
    D i k = ⊤ := by
  rw [hD.apply_add i j k (.inr (by simp [h₂])) (.inl h₁), h₂, EReal.add_top_of_ne_bot h₁]

/-- Indices at a finite separation are infinitely far ahead of the same indices. -/
theorem setOf_apply_eq_top_eq {i j : S} {x : ℝ} (hx : D i j = x) :
    {k | D i k = ⊤} = {k | D j k = ⊤} := by
  ext k
  simp only [Set.mem_ofPred_eq, hD.apply_eq_coe_add hx k]
  generalize D j k = y
  induction y using EReal.rec <;> simp [← EReal.coe_add]

/-- Indices at a finite separation are at a finite separation from the same indices. -/
private theorem apply_ne_top_and_ne_bot_eq {i j : S} {x : ℝ} (hx : D i j = x) :
    (fun k ↦ D i k ≠ ⊤ ∧ D i k ≠ ⊥) = fun k ↦ D j k ≠ ⊤ ∧ D j k ≠ ⊥ := by
  funext k
  rw [hD.apply_eq_coe_add hx k]
  generalize D j k = y
  induction y using EReal.rec <;> simp [← EReal.coe_add]

/-- The relation "the separation of `i` and `j` is smaller in `D` than in `D'`" is transitive. -/
theorem apply_lt_apply_trans {D' : S → S → EReal} (hD' : IsSeparationMatrix D') {i j k : S}
    (h₁ : D i j < D' i j) (h₂ : D j k < D' j k) : D i k < D' i k := by
  rw [hD.apply_add i j k (.inl h₁.ne_top) (.inr h₂.ne_top),
    hD'.apply_add i j k (.inr h₂.ne_bot) (.inl h₁.ne_bot)]
  exact EReal.add_lt_add h₁ h₂

/-- An index infinitely far ahead of `j` is infinitely far ahead of more indices than `j`. -/
theorem ncard_lt_of_apply_eq_top [Finite S] {i j : S} (h : D i j = ⊤) :
    {k | D j k = ⊤}.ncard < {k | D i k = ⊤}.ncard :=
  Set.ncard_lt_ncard
    ⟨fun k hk ↦ hD.apply_eq_top_of_eq_top_of_ne_bot h (by simp [Set.mem_ofPred.1 hk]),
      fun hsub ↦ by simpa [hD.apply_self] using hsub (Set.mem_ofPred.2 h)⟩
    (Set.toFinite _)

/-- An index `i` infinitely far ahead of `j` has fewer indices infinitely far ahead of it than
`j`: the column form of `TauCeti.IsSeparationMatrix.ncard_lt_of_apply_eq_top`. -/
theorem ncard_lt_of_apply_eq_top' [Finite S] {i j : S} (h : D i j = ⊤) :
    {k | D k i = ⊤}.ncard < {k | D k j = ⊤}.ncard :=
  Set.ncard_lt_ncard
    ⟨fun k hk ↦ hD.apply_eq_top_of_eq_top_of_ne_bot hk (by simp [h]),
      fun hsub ↦ by simpa [hD.apply_self] using hsub (Set.mem_ofPred.2 h)⟩
    (Set.toFinite _)

/-- **Every extended separation matrix is a limit of separation matrices**, for finite `S`. -/
theorem exists_tendsto [Finite S] :
    ∃ τ : ℕ → S → ℝ, Tendsto (fun n ↦ separationMatrix (τ n)) atTop (𝓝 D) := by
  -- The approximating times move each block of indices at finite separations by `n` times its
  -- rank, the number of indices it is infinitely far ahead of.
  -- A representative `c i` of the block of `i`, the same for all indices of the block.
  let c : S → S := fun i ↦ @Classical.epsilon S ⟨i⟩ fun k ↦ D i k ≠ ⊤ ∧ D i k ≠ ⊥
  have hc (i : S) : D i (c i) ≠ ⊤ ∧ D i (c i) ≠ ⊥ :=
    Classical.epsilon_spec (p := fun k ↦ D i k ≠ ⊤ ∧ D i k ≠ ⊥) ⟨i, by simp [hD.apply_self]⟩
  have hcc {i j : S} {x : ℝ} (hx : D i j = x) : c i = c j := by
    simp only [c, hD.apply_ne_top_and_ne_bot_eq hx]
  -- The rank of the block of `i`.
  let r : S → ℕ := fun i ↦ {k | D i k = ⊤}.ncard
  let τ : ℕ → S → ℝ := fun n i ↦ (D i (c i)).toReal + n * r i
  have htop {i j : S} (h : D i j = ⊤) :
      Tendsto (fun n ↦ ((τ n i - τ n j : ℝ) : EReal)) atTop (𝓝 ⊤) := by
    have hr : (0 : ℝ) < r i - r j := sub_pos.2 (Nat.cast_lt.2 (hD.ncard_lt_of_apply_eq_top h))
    refine (EReal.tendsto_coe_atTop.comp (tendsto_atTop_add_const_left _
      ((D i (c i)).toReal - (D j (c j)).toReal)
      (tendsto_natCast_atTop_atTop.atTop_mul_const hr))).congr fun n ↦ ?_
    simp only [Function.comp_apply, τ]
    congr 1
    ring
  refine ⟨τ, tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_⟩
  simp only [separationMatrix_apply]
  by_cases ht : D i j = ⊤
  · rw [ht]
    exact htop ht
  by_cases hb : D i j = ⊥
  · rw [hb, ← EReal.neg_top]
    refine ((continuous_neg.tendsto _).comp (htop (hD.apply_eq_bot_iff.1 hb))).congr fun n ↦ ?_
    rw [Function.comp_apply, ← EReal.coe_neg, neg_sub]
  lift D i j to ℝ using ⟨ht, hb⟩ with x hx
  obtain ⟨y, hy⟩ : ∃ y : ℝ, D j (c j) = y :=
    ⟨_, (EReal.coe_toReal (hc j).1 (hc j).2).symm⟩
  refine tendsto_const_nhds.congr fun n ↦ ?_
  have hr : r i = r j := congrArg Set.ncard (hD.setOf_apply_eq_top_eq hx.symm)
  simp only [τ, hcc hx.symm, hr, hD.apply_eq_coe_add hx.symm, hy, ← EReal.coe_add,
    EReal.toReal_coe, EReal.coe_eq_coe_iff]
  ring

end IsSeparationMatrix

theorem isClosed_setOf_isSeparationMatrix :
    IsClosed {D : S → S → EReal | IsSeparationMatrix D} :=
  isClosed_of_closure_subset fun _ hD ↦
    haveI := mem_closure_iff_nhdsWithin_neBot.1 hD
    IsSeparationMatrix.of_tendsto (D' := fun D ↦ D)
      (eventually_mem_nhdsWithin (s := {D : S → S → EReal | IsSeparationMatrix D}))
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

/-- The extended separation matrices form a compact set, as a closed subset of the compact space
`S → S → EReal`. -/
theorem isCompact_setOf_isSeparationMatrix :
    IsCompact {D : S → S → EReal | IsSeparationMatrix D} :=
  isClosed_setOf_isSeparationMatrix.isCompact

/-- **The closure of the separation matrices** is the set of extended separation matrices, for
finite `S`. It is compact (`TauCeti.isCompact_setOf_isSeparationMatrix`). -/
theorem closure_range_separationMatrix [Finite S] :
    closure (range (separationMatrix : (S → ℝ) → S → S → EReal)) =
      {D | IsSeparationMatrix D} :=
  Subset.antisymm
    (closure_minimal (range_subset_iff.2 isSeparationMatrix_separationMatrix)
      isClosed_setOf_isSeparationMatrix)
    fun _ hD ↦
      let ⟨_, h⟩ := IsSeparationMatrix.exists_tendsto hD
      mem_closure_of_tendsto h (Eventually.of_forall fun _ ↦ mem_range_self _)

/-- The separation matrices are the extended separation matrices with finite entries. -/
theorem mem_range_separationMatrix_iff {D : S → S → EReal} :
    D ∈ range separationMatrix ↔ IsSeparationMatrix D ∧ ∀ i j, D i j ≠ ⊤ := by
  refine ⟨?_, fun ⟨hD, hfin⟩ ↦ ?_⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨isSeparationMatrix_separationMatrix τ, fun _ _ ↦ EReal.coe_ne_top _⟩
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨0, funext fun i ↦ isEmptyElim i⟩
  obtain ⟨i₀⟩ := hS
  refine ⟨fun i ↦ (D i i₀).toReal, funext₂ fun i j ↦ ?_⟩
  have hne (i j : S) : D i j ≠ ⊥ := fun h ↦ hfin j i (hD.apply_eq_bot_iff.1 h)
  lift D j i₀ to ℝ using ⟨hfin j i₀, hne j i₀⟩ with y hy
  lift D i j to ℝ using ⟨hfin i j, hne i j⟩ with x hx
  rw [separationMatrix_apply, hD.apply_eq_coe_add hx.symm, ← hy, ← EReal.coe_add,
    EReal.toReal_coe, EReal.toReal_coe, add_sub_cancel_right]

/-! ### At most two indices -/

/-- On at most one index, the only extended separation matrix is `0`. -/
theorem IsSeparationMatrix.eq_zero [Subsingleton S] {D : S → S → EReal}
    (hD : IsSeparationMatrix D) : D = 0 := funext₂ fun i j ↦ by
  obtain rfl := Subsingleton.elim i j
  exact hD.apply_self i

section TwoIndices

variable {i j : S}

/-- On two indices `i` and `j`, an extended separation matrix is determined by its entry `D i j`. -/
private theorem injective_isSeparationMatrix_apply (hS : ∀ k, k = i ∨ k = j) :
    Function.Injective fun D : {D : S → S → EReal // IsSeparationMatrix D} ↦ D.val i j := by
  rintro ⟨D, hD⟩ ⟨D', hD'⟩ (h : D i j = D' i j)
  refine Subtype.ext <| funext₂ fun k l ↦ ?_
  dsimp only
  rcases hS k with rfl | rfl <;> rcases hS l with rfl | rfl
  · exact (hD.apply_self _).trans (hD'.apply_self _).symm
  · exact h
  · rw [hD.apply_swap, hD'.apply_swap, h]
  · exact (hD.apply_self _).trans (hD'.apply_self _).symm

/-- For `i ≠ j`, the entry `D i j` of the extended separation matrices takes every value in
`EReal`: its range is compact, hence closed, and contains the dense set of real numbers. -/
private theorem surjective_isSeparationMatrix_apply (hij : i ≠ j) :
    Function.Surjective fun D : {D : S → S → EReal // IsSeparationMatrix D} ↦ D.val i j := by
  classical
  have : CompactSpace {D : S → S → EReal // IsSeparationMatrix D} :=
    isCompact_iff_compactSpace.1 isCompact_setOf_isSeparationMatrix
  have hclosed := (isCompact_range ((continuous_apply_apply i j).comp
    (continuous_subtypeVal (p := fun D : S → S → EReal ↦ IsSeparationMatrix D)))).isClosed
  have hreal : range ((↑) : ℝ → EReal) ⊆
      range fun D : {D : S → S → EReal // IsSeparationMatrix D} ↦ D.val i j := by
    rintro _ ⟨r, rfl⟩
    exact ⟨⟨separationMatrix (Pi.single i r), isSeparationMatrix_separationMatrix _⟩,
      by simp [hij.symm]⟩
  refine range_eq_univ.1 (eq_univ_of_forall fun x ↦ closure_minimal hreal hclosed ?_)
  rw [EReal.range_coe_eq_Ioo, closure_Ioo bot_ne_top]
  exact ⟨bot_le, le_top⟩

/-- **On two indices `i ≠ j`**, the entry `D i j` is a homeomorphism from the extended separation
matrices onto the closed interval `EReal = [-∞, ∞]`. -/
def isSeparationMatrixHomeomorphEReal (hij : i ≠ j) (hS : ∀ k, k = i ∨ k = j) :
    {D : S → S → EReal // IsSeparationMatrix D} ≃ₜ EReal :=
  haveI : CompactSpace {D : S → S → EReal // IsSeparationMatrix D} :=
    isCompact_iff_compactSpace.1 isCompact_setOf_isSeparationMatrix
  ((continuous_apply_apply i j).comp continuous_subtypeVal).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _
      ⟨injective_isSeparationMatrix_apply hS, surjective_isSeparationMatrix_apply hij⟩)

@[simp]
theorem isSeparationMatrixHomeomorphEReal_apply (hij : i ≠ j) (hS : ∀ k, k = i ∨ k = j)
    (D : {D : S → S → EReal // IsSeparationMatrix D}) :
    isSeparationMatrixHomeomorphEReal hij hS D = D.val i j :=
  (rfl)

end TwoIndices

/-! ### The families modulo the constants -/

section Homeomorph

/-- The entries of a matrix in a fixed column, as real numbers: on a separation matrix it recovers
the family up to a constant (`TauCeti.separationMatrixHomeomorph`). The column is
`Classical.choice ⟨i⟩`, the same index for every row `i`, since `Nonempty S` is a proposition. -/
private def columnEntries (D : S → S → EReal) (i : S) : ℝ :=
  (D i (Classical.choice ⟨i⟩)).toReal

private theorem columnEntries_separationMatrix_sub_mem (τ : S → ℝ) :
    columnEntries (separationMatrix τ) - τ ∈ ℝ ∙ (1 : S → ℝ) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · rw [Subsingleton.elim (columnEntries (separationMatrix τ) - τ) 0]
    exact zero_mem _
  refine Submodule.mem_span_singleton.2 ⟨-τ (Classical.choice hS), funext fun i ↦ ?_⟩
  -- The column `Classical.choice ⟨i⟩` is `Classical.choice hS`, by proof irrelevance.
  have hi : Classical.choice (⟨i⟩ : Nonempty S) = Classical.choice hS := rfl
  simp only [columnEntries, separationMatrix_apply, EReal.toReal_coe, hi, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one, Pi.sub_apply]
  ring

/-- **The families modulo the constants are homeomorphic to their separation matrices**: the
separation matrix descends to a homeomorphism from the quotient of `S → ℝ` by the constants, with
the quotient topology, onto the separation matrices, with the topology of `S → S → EReal`. -/
def separationMatrixHomeomorph :
    ((S → ℝ) ⧸ ℝ ∙ (1 : S → ℝ)) ≃ₜ range (separationMatrix : (S → ℝ) → S → S → EReal) where
  toFun := Quotient.lift (fun τ ↦ ⟨separationMatrix τ, mem_range_self τ⟩) fun _ _ h ↦
    Subtype.ext (separationMatrix_eq_separationMatrix_iff.2 ((Submodule.quotientRel_def _).1 h))
  invFun D := Submodule.Quotient.mk (columnEntries D.val)
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H τ => exact (Submodule.Quotient.eq _).2 (columnEntries_separationMatrix_sub_mem τ)
  right_inv := by
    rintro ⟨_, τ, rfl⟩
    exact Subtype.ext (separationMatrix_eq_separationMatrix_iff.2
      (columnEntries_separationMatrix_sub_mem τ))
  continuous_toFun := (continuous_separationMatrix.subtype_mk _).quotient_lift _
  continuous_invFun := by
    refine (Submodule.continuous_mkQ _).comp (continuous_pi fun i ↦ ?_)
    refine EReal.continuousOn_toReal.comp_continuous
      ((continuous_apply _).comp ((continuous_apply i).comp continuous_subtypeVal)) fun D ↦ ?_
    obtain ⟨τ, hτ⟩ := D.property
    rw [← hτ, separationMatrix_apply]
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, EReal.coe_ne_bot,
      EReal.coe_ne_top, or_self, not_false_eq_true]

@[simp]
theorem separationMatrixHomeomorph_mk (τ : S → ℝ) :
    separationMatrixHomeomorph (Submodule.Quotient.mk τ) =
      ⟨separationMatrix τ, mem_range_self τ⟩ :=
  (rfl)

@[simp]
theorem separationMatrixHomeomorph_symm_mk (τ : S → ℝ) :
    separationMatrixHomeomorph.symm ⟨separationMatrix τ, mem_range_self τ⟩ =
      Submodule.Quotient.mk τ :=
  separationMatrixHomeomorph.symm_apply_eq.2 (separationMatrixHomeomorph_mk τ).symm

variable {T : Type*}

/-- **Reindexing families of times modulo the constants.** An equivalence `e : S ≃ T` of index
sets identifies the families on `S` modulo the constants with those on `T`, with their quotient
topologies, by sending the class of `τ` to that of `τ ∘ e.symm`. -/
def quotientSpanOneCongrLeft (e : S ≃ T) :
    ((S → ℝ) ⧸ ℝ ∙ (1 : S → ℝ)) ≃ₜ ((T → ℝ) ⧸ ℝ ∙ (1 : T → ℝ)) :=
  Homeomorph.Quotient.congr (Homeomorph.piCongrLeft (Y := fun _ : T ↦ ℝ) e)
    fun τ τ' ↦ by
      simp only [Submodule.quotientRel_def, Submodule.mem_span_singleton]
      refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, funext fun t ↦ ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, funext fun s ↦ ?_⟩⟩
      · obtain ⟨s, rfl⟩ := e.surjective t
        simpa using congr_fun ha s
      · simpa using congr_fun ha (e s)

@[simp]
theorem quotientSpanOneCongrLeft_mk (e : S ≃ T) (τ : S → ℝ) :
    quotientSpanOneCongrLeft e (Submodule.Quotient.mk τ) = Submodule.Quotient.mk (τ ∘ e.symm) :=
  congrArg Submodule.Quotient.mk <| funext <| e.forall_congr_right.1 fun s ↦ by
    simp [Homeomorph.piCongrLeft_apply_apply]

@[simp]
theorem quotientSpanOneCongrLeft_symm (e : S ≃ T) :
    (quotientSpanOneCongrLeft e).symm = quotientSpanOneCongrLeft e.symm := by
  ext x
  induction x using Submodule.Quotient.induction_on
  rw [Homeomorph.symm_apply_eq, quotientSpanOneCongrLeft_mk, quotientSpanOneCongrLeft_mk]
  simp [Function.comp_assoc]

end Homeomorph

end TauCeti
