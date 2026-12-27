/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Section.Basic
public import TauCeti.Topology.VectorBundle.Section.Homotopy
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Analysis.Convex.Segment.Basic
import TauCeti.Geometry.Manifold.SmoothApprox.NowhereZero
import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Sections without zeros, or with finitely many

Let `E → B` be a continuous real vector bundle over a compact Hausdorff space `B` which is locally
homeomorphic to a normed space `X`, such as a compact topological manifold. Neither the bundle nor
the base is assumed to be smooth. Let `σ` be a continuous section of `E` (on all of `B`) with no
zeros on a closed set `D`.

* If the rank of `E` is larger than the dimension of `X`, then `σ` can be changed outside `D` to a
  continuous section without zeros (`TauCeti.exists_continuous_section_forall_ne_zero_eqOn`). In
  particular `E` has a continuous section without zeros
  (`TauCeti.exists_continuous_section_forall_ne_zero_of_finrank_lt`).
* If the rank of `E` is at least the dimension of `X`, then `σ` can be changed outside `D` to a
  continuous section with finitely many zeros
  (`TauCeti.exists_continuous_section_finite_zeros_eqOn`).

Locally these are approximation statements for maps from a compact subset of a chart domain to a
normed space (`OpenPartialHomeomorph.exists_continuousOn_forall_ne_zero_dist_lt`,
`OpenPartialHomeomorph.exists_continuousOn_finite_zeros_dist_lt`). Over a compact base finitely many
such corrections, each supported away from the zeros already allowed and too small to create a zero
near the part of the base already treated, give the result.

If the rank of `E` is larger than the dimension of `X`, it follows that any two continuous sections
without zeros are homotopic through sections without zeros outside a finite subset of `B`
(`TauCeti.exists_finite_nonvanishingHomotopicOn_compl`). Indeed the straight line between them is a
section over `B × [0, 1]` without zeros over the two ends, and the dimension of `B × [0, 1]` is at
most the rank of `E`, so this section can be changed away from the ends to have finitely many zeros.
To stay within spaces without boundary, the interval is replaced by a circle, on which the segment
is run through forwards and then backwards. In a bundle of real rank four over a closed
three-manifold, such as a spinor bundle, the finite set is where a homotopy is obstructed.

## Main results

* `TauCeti.exists_continuous_section_forall_ne_zero_eqOn`: in a bundle of rank larger than the
  dimension of its compact base, a section without zeros on a closed set can be changed outside
  this set to a section without zeros.
* `TauCeti.exists_continuous_section_forall_ne_zero_of_finrank_lt`: a bundle of rank larger than
  the dimension of its compact base has a continuous section without zeros.
* `TauCeti.exists_continuous_section_finite_zeros_eqOn`: in a bundle of rank at least the dimension
  of its compact base, a section without zeros on a closed set can be changed outside this set to a
  section with finitely many zeros.
* `TauCeti.exists_finite_nonvanishingHomotopicOn_compl`: in a bundle of rank larger than the
  dimension of its compact base, sections without zeros are homotopic through such sections outside
  a finite set.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapters 3 and 4.
-/

public section

open Bundle Filter Module Set Topology
open scoped Manifold

namespace TauCeti

variable {X B F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace B] [ChartedSpace X B] [T2Space B] [CompactSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

omit [T2Space B] in
/-- **Correcting a section inside a trivialization.** Let `χ` be a cutoff function with compact
support in an open subset `U` of the base set of a trivialization `e`, and let `σ` be a continuous
section without zeros on `C ∩ tsupport χ`, for a closed set `C`. Every map `h : B → F`, continuous
on `U` and close enough on `tsupport χ` to `σ` read in `e`, gives a continuous section which agrees
with `σ` where `χ = 0`, has no zeros on `C ∩ tsupport χ`, and has the zeros of `h` where `χ = 1`. -/
private theorem exists_section_correction (e : Trivialization F (π F E))
    [MemTrivializationAtlas e] {U : Set B} (hU : IsOpen U) (hUe : U ⊆ e.baseSet) {χ : C(B, ℝ)}
    (hχU : tsupport χ ⊆ U) (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {C : Set B} (hC : IsClosed C)
    {σ : ∀ x, E x} (hσ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F E))
    (hσC : ∀ x ∈ C ∩ tsupport χ, σ x ≠ 0) :
    ∃ δ > 0, ∀ h : B → F, ContinuousOn h U →
      (∀ x ∈ tsupport χ, dist (h x) (e ⟨x, σ x⟩).2 < δ) →
      ∃ σ' : ∀ x, E x, Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F E)) ∧
        (∀ x, χ x = 0 → σ' x = σ x) ∧ (∀ x ∈ C ∩ tsupport χ, σ' x ≠ 0) ∧
          ∀ x, χ x = 1 → h x ≠ 0 → σ' x ≠ 0 := by
  -- The section read in the trivialization, and a lower bound of its norm where it is nonzero.
  let g : B → F := fun x ↦ (e ⟨x, σ x⟩).2
  have hg : ContinuousOn g U := (e.continuousOn_section_iff (s := σ) hUe).1 hσ.continuousOn
  have hge (x : B) (hx : x ∈ U) : e.continuousLinearMapAt ℝ x (σ x) = g x :=
    e.continuousLinearMapAt_apply_of_mem ℝ (hUe hx) _
  have hg₀ : ∀ x ∈ C ∩ tsupport χ, 0 < ‖g x‖ := fun x hx ↦ norm_pos_iff.2 fun h ↦ hσC x hx <| by
    have hxU := hχU hx.2
    rw [← e.symmL_continuousLinearMapAt (R := ℝ) (hUe hxU) (σ x), hge x hxU, h, map_zero]
  obtain ⟨δ, hδ, hδg⟩ := (hC.inter (isClosed_tsupport χ)).isCompact.exists_forall_le'
    (f := fun x ↦ ‖g x‖) (hg.mono (inter_subset_right.trans hχU)).norm hg₀
  refine ⟨δ, hδ, fun h hh hhg ↦ ?_⟩
  -- Add the difference to `h`, cut off by `χ`.
  let τ : ∀ x, E x := fun x ↦ e.symmL ℝ x (h x - g x)
  have hτ : ContinuousOn (fun x ↦ (⟨x, τ x⟩ : TotalSpace F E)) U :=
    (e.continuousOn_section_iff (s := τ) hUe).2
      ((hh.sub hg).congr fun x hx ↦
        (e.continuousLinearMapAt_apply_of_mem ℝ (hUe hx) _).symm.trans
          (e.continuousLinearMapAt_symmL (hUe hx) _))
  -- In the trivialization the new section is `g + χ • (h - g)`.
  have hread (x : B) (hx : x ∈ tsupport χ) (h₀ : g x + χ x • (h x - g x) ≠ 0) :
      σ x + χ x • τ x ≠ 0 := fun h₁ ↦ h₀ <| by
    rw [← map_zero (e.continuousLinearMapAt ℝ x), ← h₁, map_add, map_smul, hge x (hχU hx),
      e.continuousLinearMapAt_symmL (hUe (hχU hx))]
  refine ⟨fun x ↦ σ x + χ x • τ x, hσ.add_section ℝ
    (ContinuousOn.smul_section_of_tsupport χ.continuous hU hχU hτ), fun x hx ↦ by simp [hx],
    fun x hx ↦ hread x hx.2 fun h₁ ↦ ?_, fun x hx hhx ↦
      hread x (subset_tsupport _ (by simp [hx])) (by simpa [hx] using hhx)⟩
  have hlt : ‖h x - (1 : ℝ) • g x‖ < 1 * ‖g x‖ := by
    simpa [dist_eq_norm] using (hhg x hx.2).trans_le (hδg x hx)
  refine zero_notMem_segment_of_norm_sub_smul_lt hlt ?_
  rw [segment_symm, segment_eq_image']
  exact ⟨χ x, hχI x, h₁⟩

section Filter

variable {f : Filter B}

omit [NormedSpace ℝ X] in
/-- The local step for `exists_continuous_section_eventually_ne_zero_eqOn`. Every point has a
closed neighbourhood `N` such that a section with few zeros near a closed set `K` can be changed
outside `K` to a section with few zeros near `K ∪ N`. -/
private theorem exists_nhds_forall_exists_section_eventually_ne_zero
    (hf : ∀ s ∈ f, IsOpen s)
    (H : ∀ (φ : OpenPartialHomeomorph B X) {T : Set B} {g : B → F} {δ : ℝ}, IsCompact T →
      T ⊆ φ.source → ContinuousOn g T → 0 < δ → ∃ h : B → F, ContinuousOn h φ.source ∧
        (∀ᶠ x in f, x ∈ T → h x ≠ 0) ∧ ∀ x ∈ T, dist (h x) (g x) < δ) (x₀ : B) :
    ∃ N ∈ 𝓝 x₀, IsClosed N ∧ ∀ (K G : Set B) (_ : IsClosed K) (_ : IsOpen G) (_ : K ⊆ G)
      (σ : ∀ x, E x) (_ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F E))
      (_ : ∀ᶠ x in f, x ∈ G → σ x ≠ 0),
      ∃ (G' : Set B) (σ' : ∀ x, E x), IsOpen G' ∧ K ∪ N ⊆ G' ∧
        Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F E)) ∧ (∀ x ∈ K, σ' x = σ x) ∧
          ∀ᶠ x in f, x ∈ G' → σ' x ≠ 0 := by
  let e := trivializationAt F E x₀
  let φ := chartAt X x₀
  let U := φ.source ∩ e.baseSet
  have hU : IsOpen U := φ.open_source.inter e.open_baseSet
  have hx₀ : U ∈ 𝓝 x₀ := hU.mem_nhds ⟨mem_chart_source X x₀, mem_baseSet_trivializationAt F E x₀⟩
  obtain ⟨N₁, hN₁, hN₁c, hN₁U⟩ := exists_mem_nhds_isClosed_subset hx₀
  obtain ⟨N, hN, hNc, hNN₁⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hN₁)
  refine ⟨N, hN, hNc, fun K G hK hG hKG σ hσ hσG ↦ ?_⟩
  -- Keep `σ` near `K` and near its zeros in `G`, and correct it on the rest of `N₁`.
  have hZ : IsClosed {x | x ∈ G ∧ σ x = 0} := by
    simpa [compl_ofPred, not_imp] using (hf _ hσG).isClosed_compl
  obtain ⟨G₁, hG₁, hKG₁, hG₁G⟩ := normal_exists_closure_subset (hK.union hZ) hG
    (union_subset hKG fun x hx ↦ hx.1)
  obtain ⟨χ, hχU, hχN, hχI⟩ := exists_tsupport_one_of_isOpen_isClosed
    (hU.sdiff (hK.union hZ)) isClosed_closure.isCompact (hN₁c.sdiff hG₁)
    fun x hx ↦ ⟨hN₁U hx.1, fun h ↦ hx.2 (hKG₁ h)⟩
  have hχU' : tsupport χ ⊆ U := hχU.trans sdiff_subset
  obtain ⟨δ, hδ, hcor⟩ := exists_section_correction e hU inter_subset_right hχU' hχI
    isClosed_closure hσ (C := closure G₁) fun x hx h₀ ↦ (hχU hx.2).2 (.inr ⟨hG₁G hx.1, h₀⟩)
  have hσU : ContinuousOn (fun x ↦ (e ⟨x, σ x⟩).2) U :=
    (e.continuousOn_section_iff (s := σ) inter_subset_right).1 hσ.continuousOn
  obtain ⟨h, hh, hh₀, hhσ⟩ := H φ (isClosed_tsupport χ).isCompact
    (hχU'.trans inter_subset_left) (hσU.mono hχU') hδ
  obtain ⟨σ', hσ', hσσ', hσ'C, hσ'h⟩ := hcor h (hh.mono inter_subset_left) hhσ
  refine ⟨G₁ ∪ interior N₁, σ', hG₁.union isOpen_interior, union_subset_union
    (subset_union_left.trans hKG₁) hNN₁, hσ', fun x hx ↦ hσσ' x <|
      image_eq_zero_of_notMem_tsupport fun hxχ ↦ (hχU hxχ).2 (.inl hx), ?_⟩
  filter_upwards [hσG, hh₀] with x hxG hxh hx
  by_cases hxG₁ : x ∈ G₁
  · by_cases hxχ : x ∈ tsupport χ
    · exact hσ'C x ⟨subset_closure hxG₁, hxχ⟩
    · rw [hσσ' x (image_eq_zero_of_notMem_tsupport hxχ)]
      exact hxG (hG₁G (subset_closure hxG₁))
  · have hχx : χ x = 1 := hχN ⟨interior_subset (hx.resolve_left hxG₁), hxG₁⟩
    exact hσ'h x hχx (hxh (subset_tsupport _ (by simp [hχx])))

omit [NormedSpace ℝ X] in
/-- The common form of the two theorems below: `f = ⊤` for sections without zeros, `f = cofinite`
for sections with finitely many zeros. If maps on compact subsets of charts can be approximated by
maps which are eventually nonzero along `f`, then a section without zeros on a closed set `D` can be
changed outside `D` to a section which is eventually nonzero along `f`. -/
private theorem exists_continuous_section_eventually_ne_zero_eqOn
    (hf : ∀ s ∈ f, IsOpen s)
    (H : ∀ (φ : OpenPartialHomeomorph B X) {T : Set B} {g : B → F} {δ : ℝ}, IsCompact T →
      T ⊆ φ.source → ContinuousOn g T → 0 < δ → ∃ h : B → F, ContinuousOn h φ.source ∧
        (∀ᶠ x in f, x ∈ T → h x ≠ 0) ∧ ∀ x ∈ T, dist (h x) (g x) < δ)
    {D : Set B} (hD : IsClosed D) {σ : ∀ x, E x}
    (hσ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F E)) (hσD : ∀ x ∈ D, σ x ≠ 0) :
    ∃ σ' : ∀ x, E x, Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F E)) ∧
      (∀ x ∈ D, σ' x = σ x) ∧ ∀ᶠ x in f, σ' x ≠ 0 := by
  choose N hN hNc hstep using
    exists_nhds_forall_exists_section_eventually_ne_zero (E := E) hf H
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover N hN
  -- Correct the section successively over the closed sets of the finite cover.
  have key (t : Finset B) : ∃ (G : Set B) (σ' : ∀ x, E x), IsOpen G ∧ D ∪ ⋃ y ∈ t, N y ⊆ G ∧
      Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F E)) ∧ (∀ x ∈ D, σ' x = σ x) ∧
        ∀ᶠ x in f, x ∈ G → σ' x ≠ 0 := by
    classical
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨_, σ, hσ.isOpen_setOf_ne_zero ℝ, by simpa [subset_def] using hσD, hσ,
        fun _ _ ↦ rfl, .of_forall fun _ ↦ id⟩
    | insert a t _ ih =>
      obtain ⟨G, σ₁, hG, htG, hσ₁, hσ₁D, hσ₁G⟩ := ih
      obtain ⟨G', σ₂, hG', htG', hσ₂, hσ₂σ₁, hσ₂G⟩ := hstep a _ G
        (hD.union (t.finite_toSet.isClosed_biUnion fun y _ ↦ hNc y)) hG htG σ₁ hσ₁ hσ₁G
      refine ⟨G', σ₂, hG', ?_, hσ₂, fun x hx ↦ (hσ₂σ₁ x (.inl hx)).trans (hσ₁D x hx), hσ₂G⟩
      rwa [Finset.set_biUnion_insert, union_comm (N a), ← union_assoc]
  obtain ⟨G, σ', -, htG, hσ', hσ'D, hσ'G⟩ := key t
  exact ⟨σ', hσ', hσ'D, hσ'G.mono fun x hx ↦ hx (htG (.inr (ht ▸ mem_univ x)))⟩

end Filter

variable (X) in
/-- **Removing zeros away from a closed set.** Let `E` be a continuous real vector bundle over a
compact Hausdorff space `B` locally homeomorphic to the normed space `X`, whose fibre `F` has larger
dimension than `X`. A continuous section of `E` with no zeros on a closed set `D` can be changed
outside `D` to a continuous section without zeros. -/
theorem exists_continuous_section_forall_ne_zero_eqOn (hdim : finrank ℝ X < finrank ℝ F)
    {D : Set B} (hD : IsClosed D) {σ : ∀ x, E x}
    (hσ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F E)) (hσD : ∀ x ∈ D, σ x ≠ 0) :
    ∃ σ' : ∀ x, E x, Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F E)) ∧
      (∀ x ∈ D, σ' x = σ x) ∧ ∀ x, σ' x ≠ 0 := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b⟩⟩
  · exact ⟨σ, hσ, fun _ _ ↦ rfl, fun x ↦ isEmptyElim x⟩
  have : Nonempty B := ⟨b⟩
  have : FiniteDimensional ℝ X := .of_locallyCompact_manifold B 𝓘(ℝ, X)
  simpa using exists_continuous_section_eventually_ne_zero_eqOn (X := X) (f := ⊤)
    (by simp) (fun φ T g δ hT hTφ hg hδ ↦ by
      obtain ⟨h, hh, hh₀, hhg⟩ := φ.exists_continuousOn_forall_ne_zero_dist_lt hdim hT hTφ hg hδ
      exact ⟨h, hh, by simp [hh₀], hhg⟩) hD hσ hσD

variable (X) in
/-- **A bundle of rank larger than the dimension of its base has a section without zeros.** Let `E`
be a continuous real vector bundle over a compact Hausdorff space `B` locally homeomorphic to the
normed space `X`. If the fibre `F` of `E` has larger dimension than `X`, then `E` has a continuous
section without zeros. -/
theorem exists_continuous_section_forall_ne_zero_of_finrank_lt
    (hdim : finrank ℝ X < finrank ℝ F) :
    ∃ σ : ∀ x, E x, Continuous (fun x ↦ (⟨x, σ x⟩ : TotalSpace F E)) ∧ ∀ x, σ x ≠ 0 := by
  obtain ⟨σ, hσ, -, hσ₀⟩ := exists_continuous_section_forall_ne_zero_eqOn X hdim isClosed_empty
    (Trivialization.continuous_zeroSection ℝ (F := F) (E := E)) (by simp)
  exact ⟨σ, hσ, hσ₀⟩

variable (X) in
/-- **Sections with finitely many zeros.** Let `E` be a continuous real vector bundle over a compact
Hausdorff space `B` locally homeomorphic to the normed space `X`, whose fibre `F` has at least the
dimension of `X`. A continuous section of `E` with no zeros on a closed set `D` can be changed
outside `D` to a continuous section with finitely many zeros. -/
theorem exists_continuous_section_finite_zeros_eqOn (hdim : finrank ℝ X ≤ finrank ℝ F)
    {D : Set B} (hD : IsClosed D) {σ : ∀ x, E x}
    (hσ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F E)) (hσD : ∀ x ∈ D, σ x ≠ 0) :
    ∃ σ' : ∀ x, E x, Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F E)) ∧
      (∀ x ∈ D, σ' x = σ x) ∧ {x | σ' x = 0}.Finite := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b⟩⟩
  · exact ⟨σ, hσ, fun _ _ ↦ rfl, toFinite _⟩
  have : Nonempty B := ⟨b⟩
  have : FiniteDimensional ℝ X := .of_locallyCompact_manifold B 𝓘(ℝ, X)
  simpa [eventually_cofinite] using
    exists_continuous_section_eventually_ne_zero_eqOn (X := X) (f := cofinite)
      (fun s hs ↦ isClosed_compl_iff.1 (mem_cofinite.1 hs).isClosed)
      (fun φ T g δ hT hTφ hg hδ ↦ by
        obtain ⟨h, hh, hh₀, hhg⟩ := φ.exists_continuousOn_finite_zeros_dist_lt hdim hT hTφ hg hδ
        exact ⟨h, hh, by simpa [eventually_cofinite] using hh₀, hhg⟩) hD hσ hσD

open scoped unitInterval in
variable (X) in
/-- **Sections without zeros are homotopic outside a finite set.** Let `E` be a continuous real
vector bundle over a compact Hausdorff space `B` locally homeomorphic to the normed space `X`, whose
fibre `F` has larger dimension than `X`. Any two continuous sections of `E` without zeros are
homotopic through sections without zeros over the complement of a finite set. -/
theorem exists_finite_nonvanishingHomotopicOn_compl (hdim : finrank ℝ X < finrank ℝ F)
    {V W : ∀ x, E x} (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
    (hW : Continuous fun x ↦ (⟨x, W x⟩ : TotalSpace F E)) (hW₀ : ∀ x, W x ≠ 0) :
    ∃ P : Set B, P.Finite ∧ NonvanishingHomotopicOn F Pᶜ V W := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b⟩⟩
  · obtain rfl : V = W := funext fun x ↦ isEmptyElim x
    exact ⟨∅, finite_empty, .refl hV.continuousOn fun x _ ↦ hV₀ x⟩
  have : Nonempty B := ⟨b⟩
  have : FiniteDimensional ℝ X := .of_locallyCompact_manifold B 𝓘(ℝ, X)
  -- The product charts of `B × Circle`, with values in the normed space `X × ℝ¹`.
  let _ : ChartedSpace (X × EuclideanSpace ℝ (Fin 1)) (B × Circle) :=
    prodChartedSpace X B (EuclideanSpace ℝ (Fin 1)) Circle
  let p : C(B × Circle, B) := ContinuousMap.fst
  -- The height `w` on the circle is `0` at `1` and `1` at `-1`.
  let w (z : Circle) : ℝ := (1 - (z : ℂ).re) / 2
  have hw : Continuous w := by fun_prop
  let ρ (q : B × Circle) : (p *ᵖ E) q := (1 - w q.2) • V q.1 + w q.2 • W q.1
  -- These equalities hold in the fibre of `E`, which is by definition the fibre of the pullback.
  have hρ₀ (q : B × Circle) (hq : w q.2 = 0) : ρ q = V q.1 :=
    (by simp [hq] : (1 - w q.2) • V q.1 + w q.2 • W q.1 = V q.1)
  have hρ₁ (q : B × Circle) (hq : w q.2 = 1) : ρ q = W q.1 :=
    (by simp [hq] : (1 - w q.2) • V q.1 + w q.2 • W q.1 = W q.1)
  have hρ : Continuous fun q ↦ (⟨q, ρ q⟩ : TotalSpace F (p *ᵖ E)) := by
    refine (inducing_pullbackTotalSpaceEmbedding F E p).continuous_iff.2
      (continuous_id.prodMk ?_)
    exact Continuous.add_totalSpace ℝ
      (Continuous.smul_totalSpace (c := fun q : B × Circle ↦ 1 - w q.2) (by fun_prop)
        (hV.comp continuous_fst))
      (Continuous.smul_totalSpace (c := fun q : B × Circle ↦ w q.2) (by fun_prop)
        (hW.comp continuous_fst))
  have hD : IsClosed {q : B × Circle | w q.2 = 0 ∨ w q.2 = 1} :=
    (isClosed_eq (by fun_prop) continuous_const).union (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨ρ', hρ', hρρ', hfin⟩ := exists_continuous_section_finite_zeros_eqOn
    (X × EuclideanSpace ℝ (Fin 1)) (by simpa using hdim) hD hρ (by
      rintro q (hq | hq)
      · exact fun h ↦ hV₀ q.1 ((hρ₀ q hq).symm.trans h)
      · exact fun h ↦ hW₀ q.1 ((hρ₁ q hq).symm.trans h))
  -- Go from `1` to `-1` along the upper half of the circle.
  let γ (t : I) : Circle := Circle.exp (Real.pi * t)
  have hγ : Continuous γ := by fun_prop
  have hγ₀ : w (γ 0) = 0 := by simp [w, γ]
  have hγ₁ : w (γ 1) = 1 := by simp [w, γ]
  refine ⟨Prod.fst '' {q | ρ' q = 0}, hfin.image _, (nonvanishingHomotopicOn_iff ..).2
    ⟨fun x t ↦ ρ' (x, γ t), ?_, fun x hx t h ↦ hx ⟨(x, γ t), h, rfl⟩, fun x _ ↦ ?_, fun x _ ↦ ?_⟩⟩
  · exact ((Pullback.continuous_lift F E p).comp (hρ'.comp
      (continuous_fst.prodMk (hγ.comp continuous_snd)))).continuousOn
  · exact (hρρ' _ (.inl hγ₀)).trans (hρ₀ (x, γ 0) hγ₀)
  · exact (hρρ' _ (.inr hγ₁)).trans (hρ₁ (x, γ 1) hγ₁)

end TauCeti
