/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.ZeroSection
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.Convex.Segment.Basic
import TauCeti.Geometry.Manifold.SmoothApprox.NowhereZero
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.ShrinkingLemma

/-!
# Nowhere-zero sections of bundles of rank above the dimension of the base

Let `E → B` be a continuous real vector bundle over a compact Hausdorff space `B` which is locally
homeomorphic to a normed space `X`, such as a compact topological manifold. If the rank of `E` is
larger than the dimension of `X`, then `E` has a continuous section without zeros
(`TauCeti.exists_continuous_section_forall_ne_zero_of_finrank_lt`). Neither the bundle nor the
base is assumed to be smooth. More generally, a continuous section without zeros on a closed set
`A` agrees on `A` with a continuous section without zeros
(`TauCeti.exists_continuous_section_forall_ne_zero_eq_of_finrank_lt`).

Two continuous sections without zeros need not be homotopic through such sections. But for every
open cover of `B` they are joined by a finite chain of continuous sections without zeros, each
agreeing with the next outside a member of the cover
(`TauCeti.reflTransGen_exists_forall_notMem_eq_of_finrank_lt`): over the closed sets of a finite
closed refinement one after the other, the first section is interpolated with the second, and the
zeros which this creates are removed.

Locally this is an approximation statement: a continuous map from a compact subset of a chart domain
to a normed space `F` of dimension larger than that of `X` is uniformly close to a map without zeros
(`OpenPartialHomeomorph.exists_continuousOn_forall_ne_zero_dist_lt`), because the range of a
differentiable map `X → F` has dense complement. Over a compact base finitely many such
corrections, each too small to create a zero where the section is already nonzero, remove all the
zeros of a section, and a cutoff function keeps them away from a closed set free of zeros.

## Main results

* `TauCeti.exists_continuous_section_forall_ne_zero_eq_of_finrank_lt`: over a compact base of
  dimension smaller than the rank, sections without zeros extend from closed sets.
* `TauCeti.exists_continuous_section_forall_ne_zero_of_finrank_lt`: a bundle of rank larger than
  the dimension of its compact base has a continuous section without zeros.
* `TauCeti.reflTransGen_exists_forall_notMem_eq_of_finrank_lt`: two sections without zeros are
  joined by a chain of sections without zeros which changes only inside one member of an open cover
  at a time.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapters 3 and 4.
-/

public section

open Bundle Module Set Topology
open scoped Manifold

namespace TauCeti

variable {X B F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace B] [ChartedSpace X B] [T2Space B] [CompactSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The segment from `v` to a vector closer to `v` than `0` does not contain `0`. -/
private theorem add_smul_sub_ne_zero {v w : F} {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (h : ‖w - v‖ < ‖v‖) : v + c • (w - v) ≠ 0 := fun h₀ ↦
  zero_notMem_segment_of_norm_sub_smul_lt (μ := 1) (by simpa using h) <| by
    rw [segment_symm, segment_eq_image']
    exact ⟨c, hc, h₀⟩

/-- Every point off a closed set `A` has a closed neighbourhood `N` such that a continuous section
without zeros on a closed set `K` can be replaced, without changing it on `A`, by one without zeros
on `K ∪ N`. -/
private theorem exists_nhds_forall_exists_section_ne_zero [FiniteDimensional ℝ X]
    (hdim : finrank ℝ X < finrank ℝ F) {A : Set B} (hA : IsClosed A) {x₀ : B} (hx₀A : x₀ ∉ A) :
    ∃ N ∈ 𝓝 x₀, IsClosed N ∧ ∀ (K : Set B) (_ : IsClosed K) (σ : ∀ x, E x)
      (_ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F E)) (_ : ∀ x ∈ K, σ x ≠ 0),
      ∃ σ' : ∀ x, E x, Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F E)) ∧
        (∀ x ∈ K ∪ N, σ' x ≠ 0) ∧ ∀ x ∈ A, σ' x = σ x := by
  let e := trivializationAt F E x₀
  let φ := chartAt X x₀
  let U := φ.source ∩ e.baseSet ∩ Aᶜ
  have hU : IsOpen U := (φ.open_source.inter e.open_baseSet).inter hA.isOpen_compl
  have hUe : U ⊆ e.baseSet := inter_subset_left.trans inter_subset_right
  have hUφ : U ⊆ φ.source := inter_subset_left.trans inter_subset_left
  have hx₀ : U ∈ 𝓝 x₀ :=
    hU.mem_nhds ⟨⟨mem_chart_source X x₀, mem_baseSet_trivializationAt F E x₀⟩, hx₀A⟩
  obtain ⟨N, hN, hNc, hNU⟩ := exists_mem_nhds_isClosed_subset hx₀
  refine ⟨N, hN, hNc, fun K hK σ hσ hσK ↦ ?_⟩
  obtain ⟨χ, hχU, hχN, hχI⟩ := exists_tsupport_one_of_isOpen_isClosed hU
    isClosed_closure.isCompact hNc hNU
  have hT : IsCompact (tsupport χ) := (isClosed_tsupport _).isCompact
  -- The section read in the trivialization, and a lower bound of its norm where it is nonzero.
  let g : B → F := fun x ↦ (e ⟨x, σ x⟩).2
  have hg : ContinuousOn g U :=
    (e.continuousOn_section_iff (s := σ) hUe).1 hσ.continuousOn
  have hge (x : B) (hx : x ∈ e.baseSet) : e.continuousLinearMapAt ℝ x (σ x) = g x :=
    e.continuousLinearMapAt_apply_of_mem ℝ hx _
  have hg₀ : ∀ x ∈ K ∩ tsupport χ, 0 < ‖g x‖ := fun x hx ↦ norm_pos_iff.2 fun h ↦ hσK x hx.1 <| by
    have hxe := hUe (hχU hx.2)
    rw [← e.symmL_continuousLinearMapAt (R := ℝ) hxe (σ x), hge x hxe, h, map_zero]
  obtain ⟨δ, hδ, hδg⟩ := (hT.inter_left hK).exists_forall_le' (f := fun x ↦ ‖g x‖)
    (hg.mono (inter_subset_right.trans hχU)).norm hg₀
  -- Add the difference to a nowhere-zero approximation `h`, cut off by `χ`.
  obtain ⟨h, hh, hh₀, hhg⟩ := φ.exists_continuousOn_forall_ne_zero_dist_lt hdim hT
    (hχU.trans hUφ) (hg.mono hχU) hδ
  let τ : ∀ x, E x := fun x ↦ e.symmL ℝ x (h x - g x)
  have hτ : ContinuousOn (fun x ↦ (⟨x, τ x⟩ : TotalSpace F E)) U :=
    (e.continuousOn_section_iff (s := τ) hUe).2
      (((hh.mono hUφ).sub hg).congr fun x hx ↦
        (e.continuousLinearMapAt_apply_of_mem ℝ (hUe hx) _).symm.trans
          (e.continuousLinearMapAt_symmL (hUe hx) _))
  refine ⟨fun x ↦ σ x + χ x • τ x, hσ.add_section ℝ
    (ContinuousOn.smul_section_of_tsupport χ.continuous hU hχU hτ), fun x hx ↦ ?_,
    fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦ (hχU h).2 hx]⟩
  by_cases hxT : x ∈ tsupport χ
  · -- In the trivialization the new section is `g + χ • (h - g)`, which is `h` on `N`.
    have hxe := hUe (hχU hxT)
    refine fun h₀ ↦ (?_ : g x + χ x • (h x - g x) ≠ 0) ?_
    · rcases hx with hxK | hxN
      · exact add_smul_sub_ne_zero (hχI x)
          (dist_eq_norm (h x) (g x) ▸ (hhg x hxT).trans_le (hδg x ⟨hxK, hxT⟩))
      · simpa [hχN hxN] using hh₀ x
    · rw [← map_zero (e.continuousLinearMapAt ℝ x), ← h₀, map_add, map_smul, hge x hxe,
        e.continuousLinearMapAt_symmL hxe]
  · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hxT
    have hxK : x ∈ K := hx.resolve_right fun hxN ↦ by simpa [hχx] using hχN hxN
    simpa [hχx] using hσK x hxK

variable (X) in
/-- **Sections without zeros extend from closed sets.** Let `E` be a continuous real vector bundle
over a compact Hausdorff space `B` locally homeomorphic to the normed space `X`, with fibre `F` of
larger dimension than `X`. A continuous section without zeros on a closed set `A` agrees on `A` with
a continuous section without zeros. -/
theorem exists_continuous_section_forall_ne_zero_eq_of_finrank_lt
    (hdim : finrank ℝ X < finrank ℝ F) {A : Set B} (hA : IsClosed A) {σ : ∀ x, E x}
    (hσ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F E)) (hσA : ∀ x ∈ A, σ x ≠ 0) :
    ∃ σ' : ∀ x, E x, Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F E)) ∧ (∀ x, σ' x ≠ 0) ∧
      ∀ x ∈ A, σ' x = σ x := by
  classical
  rcases isEmpty_or_nonempty B with _ | _
  · exact ⟨σ, hσ, fun x ↦ isEmptyElim x, fun _ _ ↦ rfl⟩
  have : FiniteDimensional ℝ X := .of_locallyCompact_manifold B 𝓘(ℝ, X)
  have hZ : IsOpen {x | σ x ≠ 0} := hσ.isOpen_setOf_ne_zero ℝ
  choose! N hN hNc hstep using
    fun x (hx : x ∉ A) ↦ exists_nhds_forall_exists_section_ne_zero (E := E) hdim hA hx
  have hZA (x : B) (hx : x ∈ {x | σ x ≠ 0}ᶜ) : x ∉ A := fun hxA ↦ hx (hσA x hxA)
  obtain ⟨t, htZ, ht⟩ := hZ.isClosed_compl.isCompact.elim_nhds_subcover
    (fun x ↦ interior (N x)) fun x hx ↦ interior_mem_nhds.2 (hN x (hZA x hx))
  -- Off the interiors of the finite cover of the zeros `σ` has no zeros. Correct it successively
  -- over the closed sets of the cover.
  let C : Set B := (⋃ x ∈ t, interior (N x))ᶜ
  have hC : IsClosed C := (isOpen_biUnion fun _ _ ↦ isOpen_interior).isClosed_compl
  have key (u : Finset B) (hu : u ⊆ t) : ∃ σ' : ∀ x, E x,
      Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F E)) ∧
        (∀ x ∈ C ∪ ⋃ y ∈ u, N y, σ' x ≠ 0) ∧ ∀ x ∈ A, σ' x = σ x := by
    induction u using Finset.induction_on with
    | empty => exact ⟨σ, hσ, by simpa using fun x hx ↦ not_not.1 fun h ↦ hx (ht h), fun _ _ ↦ rfl⟩
    | insert a u _ ih =>
      obtain ⟨ha, hu⟩ := Finset.insert_subset_iff.1 hu
      obtain ⟨σ₁, hσ₁, hσ₁u, hσ₁A⟩ := ih hu
      obtain ⟨σ₂, hσ₂, hσ₂u, hσ₂A⟩ := hstep a (hZA a (htZ a ha)) _
        (hC.union (u.finite_toSet.isClosed_biUnion fun y hy ↦ hNc y (hZA y (htZ y (hu hy)))))
        σ₁ hσ₁ hσ₁u
      refine ⟨σ₂, hσ₂, fun x hx ↦ hσ₂u x ?_, fun x hx ↦ (hσ₂A x hx).trans (hσ₁A x hx)⟩
      rwa [Finset.set_biUnion_insert, union_comm (N a), ← union_assoc] at hx
  obtain ⟨σ', hσ', hσ't, hσ'A⟩ := key t subset_rfl
  refine ⟨σ', hσ', fun x ↦ hσ't x ?_, hσ'A⟩
  by_cases hx : x ∈ C
  · exact .inl hx
  · exact .inr (biUnion_mono subset_rfl (fun _ _ ↦ interior_subset) (not_not.1 hx))

variable (X) in
/-- **A bundle of rank larger than the dimension of its base has a section without zeros.** Let `E`
be a continuous real vector bundle over a compact Hausdorff space `B` locally homeomorphic to the
normed space `X`. If the fibre `F` of `E` has larger dimension than `X`, then `E` has a continuous
section without zeros. -/
theorem exists_continuous_section_forall_ne_zero_of_finrank_lt
    (hdim : finrank ℝ X < finrank ℝ F) :
    ∃ σ : ∀ x, E x, Continuous (fun x ↦ (⟨x, σ x⟩ : TotalSpace F E)) ∧ ∀ x, σ x ≠ 0 :=
  let ⟨σ, hσ, hσ₀, _⟩ := exists_continuous_section_forall_ne_zero_eq_of_finrank_lt X hdim
    isClosed_empty (Trivialization.continuous_zeroSection ℝ) (E := E) (by simp)
  ⟨σ, hσ, hσ₀⟩

/-- One step of the comparison of two sections without zeros: if `ρ` agrees with `τ` on a closed set
`A`, and `K` is a closed subset of an open set `U`, then `ρ` can be changed inside `U` to agree with
`τ` on `A ∪ K`. -/
private theorem exists_section_ne_zero_eq_on_union (hdim : finrank ℝ X < finrank ℝ F)
    {A K U : Set B} (hA : IsClosed A) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    {ρ τ : ∀ x, E x} (hρ : Continuous fun x ↦ (⟨x, ρ x⟩ : TotalSpace F E)) (hρ₀ : ∀ x, ρ x ≠ 0)
    (hτ : Continuous fun x ↦ (⟨x, τ x⟩ : TotalSpace F E)) (hτ₀ : ∀ x, τ x ≠ 0)
    (hA' : ∀ x ∈ A, ρ x = τ x) :
    ∃ ρ' : ∀ x, E x, Continuous (fun x ↦ (⟨x, ρ' x⟩ : TotalSpace F E)) ∧ (∀ x, ρ' x ≠ 0) ∧
      (∀ x ∈ A ∪ K, ρ' x = τ x) ∧ ∀ x ∉ U, ρ' x = ρ x := by
  obtain ⟨χ, hχU, hχK, -⟩ := exists_tsupport_one_of_isOpen_isClosed hU
    isClosed_closure.isCompact hK hKU
  -- The interpolation `ρ + χ • (τ - ρ)` is `τ` on `A ∪ K` and `ρ` off `U`.
  let σ : ∀ x, E x := fun x ↦ ρ x + χ x • (τ x - ρ x)
  have hσ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F E) :=
    hρ.add_section ℝ ((VectorBundle.continuous_smul ℝ F E).comp
      (χ.continuous.prodMk (hτ.sub_totalSpace (b := id) ℝ hρ)))
  have hσU (x : B) (hx : x ∈ Uᶜ) : σ x = ρ x := by
    simp [σ, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχU h)]
  have hστ (x : B) (hx : x ∈ A ∪ K) : σ x = τ x := by
    rcases hx with hx | hx
    · simp [σ, hA' x hx]
    · simp [σ, hχK hx]
  obtain ⟨ρ', hρ', hρ'₀, h⟩ := exists_continuous_section_forall_ne_zero_eq_of_finrank_lt X hdim
    ((hA.union hK).union hU.isClosed_compl) hσ (by
      rintro x (hx | hx)
      · exact hστ x hx ▸ hτ₀ x
      · exact hσU x hx ▸ hρ₀ x)
  exact ⟨ρ', hρ', hρ'₀, fun x hx ↦ (h x (.inl hx)).trans (hστ x hx),
    fun x hx ↦ (h x (.inr hx)).trans (hσU x hx)⟩

variable (X) in
/-- **Sections without zeros are connected by local changes.** Let `E` be a continuous real vector
bundle over a compact Hausdorff space `B` locally homeomorphic to the normed space `X`, with fibre
`F` of larger dimension than `X`, and let `U i` be an open cover of `B`. Any two continuous sections
without zeros are joined by a finite chain of continuous sections without zeros, each of which
agrees with the next outside some `U i`. The two sections need not be homotopic without zeros. -/
theorem reflTransGen_exists_forall_notMem_eq_of_finrank_lt (hdim : finrank ℝ X < finrank ℝ F)
    {ι : Type*} {U : ι → Set B} (hU : ∀ i, IsOpen (U i)) (hUB : ⋃ i, U i = univ)
    (σ τ : {σ : ∀ x, E x // Continuous (fun x ↦ (⟨x, σ x⟩ : TotalSpace F E)) ∧ ∀ x, σ x ≠ 0}) :
    Relation.ReflTransGen (fun ρ ρ' : {σ : ∀ x, E x //
      Continuous (fun x ↦ (⟨x, σ x⟩ : TotalSpace F E)) ∧ ∀ x, σ x ≠ 0} ↦
        ∃ i, ∀ x ∉ U i, ρ.val x = ρ'.val x) σ τ := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hUB.ge
  obtain ⟨K, hK, hKc, hKU⟩ := exists_iUnion_eq_closed_subset (u := fun i : t ↦ U i)
    (fun i ↦ hU i) (fun _ ↦ toFinite _) (by simpa [iUnion_subtype] using univ_subset_iff.1 ht)
  have key (u : Finset t) : ∃ ρ : {σ : ∀ x, E x //
      Continuous (fun x ↦ (⟨x, σ x⟩ : TotalSpace F E)) ∧ ∀ x, σ x ≠ 0},
      Relation.ReflTransGen (fun ρ ρ' ↦ ∃ i, ∀ x ∉ U i, ρ.val x = ρ'.val x) σ ρ ∧
        ∀ x ∈ ⋃ i ∈ u, K i, ρ.val x = τ.val x := by
    induction u using Finset.induction_on with
    | empty => exact ⟨σ, .refl, by simp⟩
    | insert i u _ ih =>
      obtain ⟨ρ, hρ, hρu⟩ := ih
      obtain ⟨ρ', hρ', hρ'₀, h, h'⟩ := exists_section_ne_zero_eq_on_union hdim
        (u.finite_toSet.isClosed_biUnion fun j _ ↦ hKc j) (hKc i) (hU i) (hKU i)
        ρ.property.1 ρ.property.2 τ.property.1 τ.property.2 hρu
      exact ⟨⟨ρ', hρ', hρ'₀⟩, hρ.tail ⟨i, fun x hx ↦ (h' x hx).symm⟩, by
        rwa [Finset.set_biUnion_insert, union_comm]⟩
  obtain ⟨ρ, hρ, h⟩ := key Finset.univ
  obtain rfl : ρ = τ := Subtype.ext <| funext fun x ↦ h x (by simp [hK])
  exact hρ

end TauCeti
