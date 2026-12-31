/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.VectorBundle.Basic
import TauCeti.Topology.VectorBundle.Section.Divisor
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The line bundle of a system of local equations

Let `U i` be an open cover of a space `B` and let `f i` be a continuous scalar function on `U i`,
nonzero on a dense subset of `U i`, such that on every overlap `U i ∩ U j` the functions `f i` and
`f j` differ by a continuous factor vanishing nowhere. This is the topological version of an
effective Cartier divisor (`TauCeti.ContinuousLocalEquations`). It determines a line bundle
(`TauCeti.ContinuousLocalEquations.core`) with a canonical section
(`TauCeti.ContinuousLocalEquations.canonicalSection`), whose coordinate in the chart over `U i` is
`f i` (`TauCeti.ContinuousLocalEquations.localTriv_canonicalSection`): the transition functions are
the factors `f j / f i`, which extend over the zeros of the equations by hypothesis and satisfy the
cocycle condition by density.

The canonical section is continuous, vanishes exactly at the common zeros of the equations
(`TauCeti.ContinuousLocalEquations.canonicalSection_eq_zero_iff`) and is nonzero on a dense set. A
line bundle `E` with a section `s` having the local equations `f i`, that is `s = f i • σ i` over
`U i` for a continuous frame `σ i`, is isomorphic to the line bundle of the equations, by an
isomorphism carrying the canonical section to `s`
(`TauCeti.ContinuousLocalEquations.exists_continuousLinearEquiv_core`).

The equations are only continuous and may vanish to any order. For the analytic line bundle of a
hypersurface, cut out by equations with nonzero differential, see `TauCeti.LocalEquations` in
`TauCeti.Geometry.Manifold.VectorBundle.HypersurfaceLineBundle`.

## Main definitions

* `TauCeti.ContinuousLocalEquations`: a system of local equations on `B`.
* `TauCeti.ContinuousLocalEquations.ofIndicator`: the system given by functions with arbitrary
  values off the base sets.
* `TauCeti.ContinuousLocalEquations.core`: the coordinate core of its line bundle.
* `TauCeti.ContinuousLocalEquations.canonicalSection`: the canonical section of this line bundle.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1,
  Section 1 (the line bundle of a divisor and its canonical section).
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977, II.6
  (Cartier divisors and invertible sheaves).
-/

public section

noncomputable section

open Bundle Set Topology

namespace TauCeti

/-- A **system of local equations** on a space `B`, with values in a field `𝕜`: an open cover
`baseSet i`, with a choice `indexAt b` of a member of the cover containing `b`, and on each
`baseSet i` a continuous function `eqn i`, nonzero on a dense subset, such that any two of them
differ on the overlap by a continuous factor vanishing nowhere. It is the topological version of an
effective Cartier divisor. Only the values of `eqn i` on `baseSet i` matter, so `eqn i` is required
to be `0` elsewhere, and a system is determined by its cover, its choice of indices and its
equations on the base sets (`TauCeti.ContinuousLocalEquations.ext`). To build a system from
functions with other values off the base sets, use
`TauCeti.ContinuousLocalEquations.ofIndicator`. -/
structure ContinuousLocalEquations (𝕜 : Type*) [NontriviallyNormedField 𝕜] (B : Type*)
    [TopologicalSpace B] (ι : Type*) where
  /-- The members of the cover. -/
  baseSet : ι → Set B
  /-- Each member of the cover is open. -/
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  /-- The index of a member of the cover containing a point. -/
  indexAt : B → ι
  /-- Each point lies in the member of the cover chosen for it. -/
  mem_baseSet_at : ∀ b, b ∈ baseSet (indexAt b)
  /-- The equations. -/
  eqn : ι → B → 𝕜
  /-- Each equation is continuous on its base set. -/
  continuousOn_eqn : ∀ i, ContinuousOn (eqn i) (baseSet i)
  /-- Each equation is nonzero on a dense subset of its base set. -/
  baseSet_subset_closure : ∀ i, baseSet i ⊆ closure {b | eqn i b ≠ 0}
  /-- Any two equations differ by a continuous factor vanishing nowhere. -/
  exists_eqn_eq_mul : ∀ i j, ∃ u : B → 𝕜, ContinuousOn u (baseSet i ∩ baseSet j) ∧
    ∀ b ∈ baseSet i ∩ baseSet j, u b ≠ 0 ∧ eqn j b = u b * eqn i b
  /-- Outside its base set, each equation is `0`. -/
  eqn_eq_zero_of_notMem_baseSet : ∀ i, ∀ b ∉ baseSet i, eqn i b = 0

namespace ContinuousLocalEquations

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} [TopologicalSpace B] {ι : Type*}
  (d : ContinuousLocalEquations 𝕜 B ι)

/-- Two systems of local equations are equal when they have the same base sets and the same choice
of indices, and their equations agree on the base sets. -/
@[ext]
theorem ext {d₁ d₂ : ContinuousLocalEquations 𝕜 B ι} (hbase : d₁.baseSet = d₂.baseSet)
    (hindex : d₁.indexAt = d₂.indexAt)
    (h : ∀ i, ∀ b ∈ d₁.baseSet i, d₁.eqn i b = d₂.eqn i b) : d₁ = d₂ := by
  have heqn : d₁.eqn = d₂.eqn := funext₂ fun i b ↦ by
    by_cases hb : b ∈ d₁.baseSet i
    · exact h i b hb
    · rw [d₁.eqn_eq_zero_of_notMem_baseSet i b hb,
        d₂.eqn_eq_zero_of_notMem_baseSet i b (hbase ▸ hb)]
  cases d₁
  cases d₂
  cases hbase
  cases hindex
  cases heqn
  rfl

section OfIndicator

variable (U : ι → Set B) (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι)
  (hindex : ∀ b, b ∈ U (indexAt b)) (g : ι → B → 𝕜) (hg : ∀ i, ContinuousOn (g i) (U i))
  (hdense : ∀ i, U i ⊆ closure {b | g i b ≠ 0})
  (hmul : ∀ i j, ∃ u : B → 𝕜, ContinuousOn u (U i ∩ U j) ∧
    ∀ b ∈ U i ∩ U j, u b ≠ 0 ∧ g j b = u b * g i b)

/-- The system of local equations given by functions `g i` on an open cover `U i`, whatever their
values off the `U i`: its equations are the functions `g i` on `U i`, extended by `0`. -/
def ofIndicator : ContinuousLocalEquations 𝕜 B ι where
  baseSet := U
  isOpen_baseSet := hU
  indexAt := indexAt
  mem_baseSet_at := hindex
  eqn i := (U i).indicator (g i)
  continuousOn_eqn i := (hg i).congr (eqOn_indicator (s := U i))
  baseSet_subset_closure i := fun _ hb ↦
    closure_mono (s := U i ∩ {b | g i b ≠ 0})
      (fun _ hy ↦ (indicator_of_mem hy.1 (g i)).trans_ne hy.2)
      ((hU i).inter_closure ⟨hb, hdense i hb⟩)
  exists_eqn_eq_mul i j := by
    obtain ⟨u, hu, h⟩ := hmul i j
    refine ⟨u, hu, fun b hb ↦ ?_⟩
    rw [indicator_of_mem hb.1, indicator_of_mem hb.2]
    exact h b hb
  eqn_eq_zero_of_notMem_baseSet i _ hb := indicator_of_notMem hb (g i)

@[simp]
theorem ofIndicator_baseSet : (ofIndicator U hU indexAt hindex g hg hdense hmul).baseSet = U :=
  (rfl)

@[simp]
theorem ofIndicator_indexAt :
    (ofIndicator U hU indexAt hindex g hg hdense hmul).indexAt = indexAt :=
  (rfl)

@[simp]
theorem ofIndicator_eqn (i : ι) :
    (ofIndicator U hU indexAt hindex g hg hdense hmul).eqn i = (U i).indicator (g i) :=
  (rfl)

end OfIndicator

/-- The ratio of the equations at `i` and `j`: on the common base set, the continuous function
vanishing nowhere which is `d.eqn j / d.eqn i` off the zeros. -/
def ratio (i j : ι) : B → 𝕜 :=
  (d.exists_eqn_eq_mul i j).choose

theorem continuousOn_ratio (i j : ι) :
    ContinuousOn (d.ratio i j) (d.baseSet i ∩ d.baseSet j) :=
  (d.exists_eqn_eq_mul i j).choose_spec.1

theorem ratio_ne_zero {i j : ι} {b : B} (hi : b ∈ d.baseSet i) (hj : b ∈ d.baseSet j) :
    d.ratio i j b ≠ 0 :=
  ((d.exists_eqn_eq_mul i j).choose_spec.2 b ⟨hi, hj⟩).1

/-- The ratios carry the equations to each other. -/
theorem ratio_mul_eqn {i j : ι} {b : B} (hi : b ∈ d.baseSet i) (hj : b ∈ d.baseSet j) :
    d.ratio i j b * d.eqn i b = d.eqn j b :=
  ((d.exists_eqn_eq_mul i j).choose_spec.2 b ⟨hi, hj⟩).2.symm

/-- Off the zeros of the equation at `i`, the ratio of the equations at `i` and `j` is their
quotient. -/
theorem ratio_eq_div {i j : ι} {b : B} (hj : b ∈ d.baseSet j) (hb : d.eqn i b ≠ 0) :
    d.ratio i j b = d.eqn j b / d.eqn i b := by
  have hi : b ∈ d.baseSet i := by_contra fun hi ↦ hb (d.eqn_eq_zero_of_notMem_baseSet i b hi)
  rw [← d.ratio_mul_eqn hi hj, mul_div_cancel_right₀ _ hb]

/-- The ratio of the equations at `i` and `j` is the only continuous factor carrying `d.eqn i` to
`d.eqn j`: on an open subset `V` of the common base set, any such factor agrees with it, also at the
zeros of the equations. -/
theorem ratio_eq_of_eqn_eq_mul {i j : ι} {V : Set B} (hV : IsOpen V)
    (hVij : V ⊆ d.baseSet i ∩ d.baseSet j) {u : B → 𝕜} (hu : ContinuousOn u V)
    (h : ∀ b ∈ V, d.eqn j b = u b * d.eqn i b) {b : B} (hb : b ∈ V) : d.ratio i j b = u b := by
  have hE : EqOn (d.ratio i j) u (V ∩ {b | d.eqn i b ≠ 0}) := fun y hy ↦
    mul_right_cancel₀ hy.2 <|
      (d.ratio_mul_eqn (hVij hy.1).1 (hVij hy.1).2).trans (h y hy.1)
  exact hE.of_subset_closure ((d.continuousOn_ratio i j).mono hVij) hu inter_subset_left
    (fun y hy ↦ hV.inter_closure ⟨hy, d.baseSet_subset_closure i (hVij hy).1⟩) hb

/-- The ratio of an equation to itself is `1`. -/
theorem ratio_self {i : ι} {b : B} (hi : b ∈ d.baseSet i) : d.ratio i i b = 1 :=
  d.ratio_eq_of_eqn_eq_mul (u := fun _ ↦ 1) (d.isOpen_baseSet i)
    (subset_inter subset_rfl subset_rfl) continuousOn_const (fun _ _ ↦ (one_mul _).symm) hi

/-- **The cocycle condition** for the ratios of the equations. -/
theorem ratio_mul_ratio {i j k : ι} {b : B}
    (hb : b ∈ d.baseSet i ∩ d.baseSet j ∩ d.baseSet k) :
    d.ratio j k b * d.ratio i j b = d.ratio i k b :=
  (d.ratio_eq_of_eqn_eq_mul (u := fun b ↦ d.ratio j k b * d.ratio i j b)
    (((d.isOpen_baseSet i).inter (d.isOpen_baseSet j)).inter (d.isOpen_baseSet k))
    (inter_subset_inter_left _ inter_subset_left)
    (((d.continuousOn_ratio j k).mono (inter_subset_inter_left _ inter_subset_right)).mul
      ((d.continuousOn_ratio i j).mono inter_subset_left))
    (fun y hy ↦ by
      rw [mul_assoc, d.ratio_mul_eqn hy.1.1 hy.1.2, d.ratio_mul_eqn hy.1.2 hy.2]) hb).symm

/-- **The line bundle of a system of local equations**, as a coordinate core: it has a chart over
each `d.baseSet i`, and the transition from the chart `i` to the chart `j` is multiplication by the
ratio of the equations `d.eqn j / d.eqn i`. -/
def core : VectorBundleCore 𝕜 B 𝕜 ι where
  baseSet := d.baseSet
  isOpen_baseSet := d.isOpen_baseSet
  indexAt := d.indexAt
  mem_baseSet_at := d.mem_baseSet_at
  coordChange i j b := d.ratio i j b • ContinuousLinearMap.id 𝕜 𝕜
  coordChange_self i b hb v := by simp [d.ratio_self hb]
  continuousOn_coordChange i j := (d.continuousOn_ratio i j).smul continuousOn_const
  coordChange_comp i j k b hb v := by simp [← d.ratio_mul_ratio hb, mul_assoc]

/-- The base sets of the core are those of the equations. Not a simp lemma: Mathlib's
`VectorBundleCore.baseSet_at` rewrites the left side to the base set of the local trivialization,
which `TauCeti.ContinuousLocalEquations.core_localTriv_baseSet` simplifies. -/
theorem core_baseSet (i : ι) : d.core.baseSet i = d.baseSet i :=
  (rfl)

/-- The chart `i` of the line bundle lives over `d.baseSet i`. -/
@[simp]
theorem core_localTriv_baseSet (i : ι) : (d.core.localTriv i).baseSet = d.baseSet i :=
  (rfl)

@[simp]
theorem core_indexAt (b : B) : d.core.indexAt b = d.indexAt b :=
  (rfl)

@[simp]
theorem core_coordChange_apply (i j : ι) (b : B) (v : 𝕜) :
    d.core.coordChange i j b v = d.ratio i j b * v := by
  simp [core]

/-- **The canonical section** of the line bundle of a system of local equations, with coordinate
`d.eqn i` in the chart over `d.baseSet i`
(`TauCeti.ContinuousLocalEquations.localTriv_canonicalSection`). -/
def canonicalSection (b : B) : d.core.Fiber b :=
  d.eqn (d.indexAt b) b

/-- The canonical section is, by definition, its coordinate in the chart chosen at the point. -/
theorem canonicalSection_apply (b : B) : d.canonicalSection b = d.eqn (d.indexAt b) b :=
  (rfl)

/-- The coordinate of the canonical section in the chart `i` is the equation `d.eqn i`. -/
theorem localTriv_canonicalSection {i : ι} {b : B} (hb : b ∈ d.baseSet i) :
    (d.core.localTriv i (TotalSpace.mk' 𝕜 b (d.canonicalSection b))).2 = d.eqn i b := by
  rw [VectorBundleCore.localTriv_apply]
  exact (d.core_coordChange_apply _ i b _).trans (d.ratio_mul_eqn (d.mem_baseSet_at b) hb)

/-- The canonical section is continuous. -/
theorem continuous_canonicalSection :
    Continuous fun b ↦ TotalSpace.mk' 𝕜 b (d.canonicalSection b) := by
  refine continuous_iff_continuousAt.2 fun b ↦
    (FiberBundle.continuousAt_totalSpace 𝕜 _).2 ⟨continuousAt_id, ?_⟩
  have hU : d.baseSet (d.indexAt b) ∈ 𝓝 b := (d.isOpen_baseSet _).mem_nhds (d.mem_baseSet_at b)
  refine ((d.continuousOn_eqn _).continuousAt hU).congr ?_
  filter_upwards [hU] with y hy
  exact (d.localTriv_canonicalSection hy).symm

/-- The canonical section vanishes at a point of `d.baseSet i` exactly when `d.eqn i` does. -/
theorem canonicalSection_eq_zero_iff {i : ι} {b : B} (hb : b ∈ d.baseSet i) :
    d.canonicalSection b = 0 ↔ d.eqn i b = 0 := by
  rw [← d.localTriv_canonicalSection hb]
  exact ((d.core.localTriv i).snd_apply_eq_zero_iff 𝕜
    (v := TotalSpace.mk' 𝕜 b (d.canonicalSection b)) hb).symm

/-- The canonical section is nonzero on a dense set. -/
theorem dense_setOf_canonicalSection_ne_zero : Dense {b | d.canonicalSection b ≠ 0} := fun b ↦
  closure_mono (s := d.baseSet (d.indexAt b) ∩ {y | d.eqn (d.indexAt b) y ≠ 0})
    (fun _ hy ↦ (d.canonicalSection_eq_zero_iff hy.1).not.2 hy.2)
    ((d.isOpen_baseSet _).inter_closure
      ⟨d.mem_baseSet_at b, d.baseSet_subset_closure _ (d.mem_baseSet_at b)⟩)

/-- Over `d.baseSet i` the line bundle has a continuous frame `σ` with coordinate `1` in the chart
`i`, in which the canonical section is `d.eqn i • σ`. -/
theorem exists_canonicalSection_eq_smul (i : ι) :
    ∃ σ : ∀ b, d.core.Fiber b, ∀ b ∈ d.baseSet i,
      (d.core.localTriv i (TotalSpace.mk' 𝕜 b (σ b))).2 = 1 ∧
        ContinuousAt (fun b ↦ TotalSpace.mk' 𝕜 b (σ b)) b ∧ σ b ≠ 0 ∧
          d.canonicalSection b = d.eqn i b • σ b := by
  set e := d.core.localTriv i
  refine ⟨fun b ↦ e.symm b 1, fun b hb ↦ ?_⟩
  have hb' : b ∈ e.baseSet := hb
  refine ⟨congrArg Prod.snd (e.apply_mk_symm hb' 1),
    ContinuousAt.comp (f := fun b ↦ (b, (1 : 𝕜))) (x := b) (e.continuousAt_mk_symm hb' 1)
      (continuousAt_id.prodMk continuousAt_const),
    (e.symm_apply_ne_zero_iff 𝕜 hb').2 one_ne_zero, ?_⟩
  rw [← e.symm_apply_smul hb', smul_eq_mul, mul_one, ← d.localTriv_canonicalSection hb]
  exact (e.symm_apply_apply_mk hb' _).symm

/-- **The line bundle of a section is that of its local equations.** Let `s` be a section of a line
bundle `E` which over each `d.baseSet i` is `d.eqn i` times a continuous frame `σ i`. Then the line
bundle of `d` is isomorphic to `E`, by an isomorphism carrying the canonical section to `s`. -/
theorem exists_continuousLinearEquiv_core {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
    (hF : Module.finrank 𝕜 F = 1) {s : ∀ b, E b} {σ : ι → ∀ b, E b}
    (hσ : ∀ i, ∀ b ∈ d.baseSet i, ContinuousAt (fun b ↦ TotalSpace.mk' F b (σ i b)) b ∧
      σ i b ≠ 0 ∧ s b = d.eqn i b • σ i b) :
    ∃ Φ : ∀ b, d.core.Fiber b ≃L[𝕜] E b,
      (Continuous fun v : TotalSpace 𝕜 d.core.Fiber ↦ TotalSpace.mk' F v.proj (Φ v.proj v.snd)) ∧
      ∀ b, Φ b (d.canonicalSection b) = s b := by
  have h : VectorBundle.SameDivisor 𝕜 𝕜 F d.canonicalSection s := by
    refine VectorBundle.sameDivisor_iff.2 fun b ↦ ?_
    obtain ⟨τ, hτ⟩ := d.exists_canonicalSection_eq_smul (d.indexAt b)
    refine ⟨τ, σ (d.indexAt b), d.eqn (d.indexAt b), ?_⟩
    filter_upwards [(d.isOpen_baseSet _).mem_nhds (d.mem_baseSet_at b)] with y hy
    exact ⟨(hτ y hy).2, hσ _ y hy⟩
  obtain ⟨Φ, hΦ, -, hs⟩ := h.exists_continuousLinearEquiv (Module.finrank_self 𝕜) hF
    d.dense_setOf_canonicalSection_ne_zero
  exact ⟨Φ, hΦ, hs⟩

end ContinuousLocalEquations

end TauCeti
