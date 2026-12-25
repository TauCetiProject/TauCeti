/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UrysohnsLemma

/-!
# Namioka's joint continuity theorem and Ellis's theorem

This file proves Namioka's joint continuity theorem for separately continuous maps into a
pseudometrizable space, and deduces Ellis's theorem that every weakly locally compact `R₁`
(in particular, locally compact Hausdorff or compact Hausdorff) group with separately continuous
multiplication is a topological group.

## Main results

* `isGδ_setOf_forall_continuousAt`: for a compact space `Y`, a pseudometrizable space `Z`, and a
  map `f : X × Y → Z` continuous in the second variable, the set `{x | ∀ y, ContinuousAt f (x, y)}`
  is a `Gδ` set.
* `dense_setOf_forall_continuousAt` (**Namioka's theorem**): when `X` is weakly locally compact
  and Baire, `Y` is compact, `Z` is pseudometrizable, and `f : X × Y → Z` is separately continuous,
  the set `{x | ∀ y, ContinuousAt f (x, y)}` is dense in `X`.
* `setOf_forall_continuousAt_mem_residual` and `exists_isGδ_dense_forall_continuousAt`: residual
  and existential dense-`Gδ` formulations of Namioka's theorem.
* `IsTopologicalGroup.of_separatelyContinuousMul` /
  `IsTopologicalAddGroup.of_separatelyContinuousAdd` (**Ellis's theorem**): a weakly locally
  compact `R₁` group with separately continuous multiplication is a topological group.

## Proof outline

For Namioka's theorem, endow `Z` with a compatible pseudometric. The set of points `x ∈ X` where
`f` is jointly continuous along `{x} × Y` equals the countable intersection of the open sets
`U_n` of points admitting an open neighbourhood on which the uniform oscillation of `f (·, y)`
over `y ∈ Y` is at most `1 / (n + 1)`. If some `U_n` fails to be dense, an inductive bisection
using compactness of `f (a_n, Y)` produces sequences `(a_n)` in a compact neighbourhood `L ⊆ X`,
`(y_n)` in `Y`, and centres `(c_n)` in `Z` such that `dist (f (a_n, y_m)) (c_n) ≤ ε / 8` for
`n ≤ m` while `ε / 2 < dist (f (a_m, y_n)) (c_n)` for `n < m`. Evaluating limits along a single
non-principal ultrafilter on `ℕ` yields a contradiction by the triangle inequality.

For Ellis's theorem, extend group multiplication to `OnePoint G × OnePoint G → OnePoint G` by
sending pairs involving `∞` to `∞`. Since left and right translations are homeomorphisms of `G`,
this extension is separately continuous on the compact `R₁` normal space `OnePoint G`. Namioka's
theorem applied to `φ ∘ onePointMul` for `φ ∈ C(OnePoint G, ℝ)`, followed by translation on
`OnePoint G` and Urysohn's lemma, gives joint continuity of `onePointMul` at every `(↑x₀, q₀)`.
This yields `ContinuousMul G` immediately and `ContinuousInv G` by taking limits of `x * x⁻¹ = 1`
along ultrafilters in `OnePoint G`.

## References

* R. Ellis, *Locally compact transformation groups*, Duke Math. J. 24 (1957), 119–125.
* I. Namioka, *Separate continuity and joint continuity*, Pacific J. Math. 51 (1974), 515–531.
* J. Saint-Raymond, *Jeux topologiques et espaces de Namioka*, Proc. Amer. Math. Soc. 87 (1983),
  499–504.
-/

open Filter Set TopologicalSpace Topology

/-! ### Namioka's joint continuity theorem -/

section NamiokaPrivate

variable {X Y Z : Type*} [TopologicalSpace X] [PseudoMetricSpace Z]

/-- Points `x ∈ X` admitting an open neighbourhood on which `f (·, y)` oscillates by at most `r`
uniformly in `y ∈ Y`. -/
private def NamiokaOscSet (f : X × Y → Z) (r : ℝ) : Set X :=
  ⋃ V ∈ {V : Set X |
    IsOpen V ∧ ∀ x₁ ∈ V, ∀ x₂ ∈ V, ∀ y : Y, dist (f (x₁, y)) (f (x₂, y)) ≤ r}, V

private theorem isOpen_namiokaOscSet (f : X × Y → Z) (r : ℝ) : IsOpen (NamiokaOscSet f r) :=
  isOpen_biUnion fun _ hV ↦ hV.left

private theorem subset_namiokaOscSet [TopologicalSpace Y] [CompactSpace Y] {f : X × Y → Z} {r : ℝ}
    (hr : 0 < r) : {x : X | ∀ y : Y, ContinuousAt f (x, y)} ⊆ NamiokaOscSet f r := by
  intro x hx
  have hcov : ∀ y : Y, ∃ V W, IsOpen V ∧ x ∈ V ∧ IsOpen W ∧ y ∈ W ∧
      ∀ x' ∈ V, ∀ y' ∈ W, dist (f (x', y')) (f (x, y)) < r / 2 := by
    intro y
    have hmem : f ⁻¹' Metric.ball (f (x, y)) (r / 2) ∈ 𝓝 (x, y) :=
      (hx y).preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr))
    rw [nhds_prod_eq] at hmem
    obtain ⟨V, hV, W, hW, hsub⟩ := mem_prod_iff.mp hmem
    obtain ⟨V', hV'sub, hV'o, hxV'⟩ := mem_nhds_iff.mp hV
    obtain ⟨W', hW'sub, hW'o, hyW'⟩ := mem_nhds_iff.mp hW
    exact ⟨V', W', hV'o, hxV', hW'o, hyW', fun x' hx' y' hy' ↦
      hsub (mk_mem_prod (hV'sub hx') (hW'sub hy'))⟩
  choose V W hVo hxV hWo hyW hdist using hcov
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hWo fun y _ ↦ mem_iUnion.mpr ⟨y, hyW y⟩
  refine mem_iUnion₂.mpr ⟨⋂ y ∈ s, V y, ⟨isOpen_biInter_finset fun y _ ↦ hVo y, ?_⟩,
    mem_iInter₂.mpr fun y _ ↦ hxV y⟩
  intro x₁ hx₁ x₂ hx₂ y'
  obtain ⟨y, hy, hy'W⟩ := mem_iUnion₂.mp (hs (mem_univ y'))
  have h1 := hdist y x₁ (mem_iInter₂.mp hx₁ y hy) y' hy'W
  have h2 := hdist y x₂ (mem_iInter₂.mp hx₂ y hy) y' hy'W
  linarith [dist_triangle_right (f (x₁, y')) (f (x₂, y')) (f (x, y))]

private theorem iInter_namiokaOscSet_subset [TopologicalSpace Y] {f : X × Y → Z}
    (hy : ∀ x, Continuous fun y ↦ f (x, y)) :
    (⋂ n : ℕ, NamiokaOscSet f (1 / (n + 1 : ℝ))) ⊆ {x : X | ∀ y : Y, ContinuousAt f (x, y)} := by
  intro x hx y
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨V, ⟨hVo, hVosc⟩, hxV⟩ := mem_iUnion₂.mp (mem_iInter.mp hx n)
  have hW : {y' : Y | dist (f (x, y')) (f (x, y)) < ε / 2} ∈ 𝓝 y :=
    (hy x).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε))
  refine Filter.mem_of_superset (prod_mem_nhds (hVo.mem_nhds hxV) hW) ?_
  rintro ⟨x', y'⟩ ⟨hx'V, hy'W⟩
  have h1 : dist (f (x', y')) (f (x, y')) ≤ 1 / (n + 1 : ℝ) := hVosc x' hx'V x hxV y'
  have h2 : dist (f (x, y')) (f (x, y)) < ε / 2 := hy'W
  calc dist (f (x', y')) (f (x, y))
      ≤ dist (f (x', y')) (f (x, y')) + dist (f (x, y')) (f (x, y)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h1 hn) h2
    _ = ε := add_halves ε

private theorem setOf_forall_continuousAt_eq_iInter [TopologicalSpace Y] [CompactSpace Y]
    {f : X × Y → Z} (hy : ∀ x, Continuous fun y ↦ f (x, y)) :
    {x : X | ∀ y : Y, ContinuousAt f (x, y)} = ⋂ n : ℕ, NamiokaOscSet f (1 / (n + 1 : ℝ)) :=
  Subset.antisymm
    (subset_iInter fun n ↦ subset_namiokaOscSet (by positivity))
    (iInter_namiokaOscSet_subset hy)

/-- `NamiokaBad f ε U K` states that on every nonempty open subset of `U`, the oscillation of
`f (·, y)` exceeds `ε` for some `y ∈ K`. -/
private def NamiokaBad (f : X × Y → Z) (ε : ℝ) (U : Set X) (K : Set Y) : Prop :=
  ∀ V ⊆ U, IsOpen V → V.Nonempty → ∃ x₁ ∈ V, ∃ x₂ ∈ V, ∃ y ∈ K, ε < dist (f (x₁, y)) (f (x₂, y))

/-- State for the inductive construction in Namioka's theorem. -/
private structure NamiokaState (f : X × Y → Z) (ε : ℝ) where
  U : Set X
  K : Set Y
  isOpen : IsOpen U
  nonempty : U.Nonempty
  bad : NamiokaBad f ε U K

/-- One inductive step from a `NamiokaState`. -/
private structure NamiokaStep (f : X × Y → Z) (ε : ℝ) (s : NamiokaState f ε) where
  next : NamiokaState f ε
  a : X
  c : Z
  y : Y
  a_mem : a ∈ s.U
  U_subset : next.U ⊆ s.U
  K_subset : next.K ⊆ s.K
  y_mem : y ∈ next.K
  dist_le : ∀ y' ∈ next.K, dist (f (a, y')) c ≤ ε / 8
  dist_gt : ∀ x ∈ next.U, ε / 2 < dist (f (x, y)) c

private theorem namiokaBad_mono {f : X × Y → Z} {ε : ℝ} {U U' : Set X} {K : Set Y}
    (h : NamiokaBad f ε U K) (hU : U' ⊆ U) : NamiokaBad f ε U' K :=
  fun V hVU' hVo hVne ↦ h V (hVU'.trans hU) hVo hVne

private theorem namiokaBad_biUnion_finset {ι : Type*} {f : X × Y → Z} {ε : ℝ} {C : Finset ι}
    {K_ : ι → Set Y} : ∀ {U : Set X} {K : Set Y}, IsOpen U → U.Nonempty → NamiokaBad f ε U K →
    K ⊆ ⋃ i ∈ C, K_ i → ∃ i ∈ C, ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ NamiokaBad f ε V (K_ i) := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    intro U K hUo hUne hBad hsub
    obtain ⟨_, _, _, _, y, hyK, _⟩ := hBad U Subset.rfl hUo hUne
    have hmem := hsub hyK
    simp at hmem
  | @insert c s hcs ih =>
    intro U K hUo hUne hBad hsub
    by_cases hBadc : NamiokaBad f ε U (K_ c)
    · exact ⟨c, Finset.mem_insert_self c s, U, Subset.rfl, hUo, hUne, hBadc⟩
    · simp only [NamiokaBad, not_forall, not_exists, not_and, not_lt] at hBadc
      obtain ⟨W, hWU, hWo, hWne, hWosc⟩ := hBadc
      have hBadDiff : NamiokaBad f ε W (K \ K_ c) := by
        intro V hVW hVo hVne
        obtain ⟨x₁, hx₁, x₂, hx₂, y, hyK, hgt⟩ := hBad V (hVW.trans hWU) hVo hVne
        refine ⟨x₁, hx₁, x₂, hx₂, y, ⟨hyK, fun hyc ↦ ?_⟩, hgt⟩
        exact not_le.mpr hgt (hWosc x₁ (hVW hx₁) x₂ (hVW hx₂) y hyc)
      have hsubDiff : K \ K_ c ⊆ ⋃ i ∈ s, K_ i := by
        intro y ⟨hyK, hyc⟩
        obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hsub hyK)
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact absurd hyi hyc
        · exact mem_iUnion₂.mpr ⟨i, his, hyi⟩
      obtain ⟨i, his, V, hVW, hVo, hVne, hBadV⟩ := ih hWo hWne hBadDiff hsubDiff
      exact ⟨i, Finset.mem_insert_of_mem his, V, hVW.trans hWU, hVo, hVne, hBadV⟩

private theorem exists_namiokaStep [TopologicalSpace Y] [CompactSpace Y] {f : X × Y → Z}
    (hx : ∀ y, Continuous fun x ↦ f (x, y)) (hy : ∀ x, Continuous fun y ↦ f (x, y))
    {ε : ℝ} (hε : 0 < ε) (s : NamiokaState f ε) : Nonempty (NamiokaStep f ε s) := by
  obtain ⟨a, haU⟩ := s.nonempty
  have hcomp : IsCompact (range fun y : Y ↦ f (a, y)) := by
    simpa [image_univ] using isCompact_univ.image (hy a)
  obtain ⟨C, hC⟩ := hcomp.elim_finite_subcover (fun z : Z ↦ Metric.ball z (ε / 8))
    (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by positivity)⟩)
  let K_ : Z → Set Y := fun z ↦ s.K ∩ {y' : Y | dist (f (a, y')) z ≤ ε / 8}
  have hcov : s.K ⊆ ⋃ z ∈ C, K_ z := fun y hyK ↦ by
    obtain ⟨z, hzC, hball⟩ := mem_iUnion₂.mp (hC (mem_range_self y))
    exact mem_iUnion₂.mpr ⟨z, hzC, hyK, le_of_lt (Metric.mem_ball.mp hball)⟩
  obtain ⟨c, _, V, hVU, hVo, hVne, hBadV⟩ :=
    namiokaBad_biUnion_finset s.isOpen s.nonempty s.bad hcov
  obtain ⟨x₁, hx₁, x₂, hx₂, y, hyK', hgt⟩ := hBadV V Subset.rfl hVo hVne
  have hb : ∃ b ∈ V, ε / 2 < dist (f (b, y)) c := by
    by_contra h
    push Not at h
    linarith [dist_triangle_right (f (x₁, y)) (f (x₂, y)) c, h x₁ hx₁, h x₂ hx₂]
  obtain ⟨b, hbV, hbgt⟩ := hb
  let U' : Set X := V ∩ {x : X | ε / 2 < dist (f (x, y)) c}
  have hU'o : IsOpen U' :=
    hVo.inter (isOpen_lt continuous_const ((hx y).dist continuous_const))
  have hU'ne : U'.Nonempty := ⟨b, hbV, hbgt⟩
  have hU'subV : U' ⊆ V := inter_subset_left
  refine ⟨⟨⟨U', K_ c, hU'o, hU'ne, namiokaBad_mono hBadV hU'subV⟩, a, c, y, haU,
    hU'subV.trans hVU, inter_subset_left, hyK', fun _ hy' ↦ hy'.right, fun _ hx' ↦ hx'.right⟩⟩

private theorem namioka_seq_mono {f : X × Y → Z} {ε : ℝ}
    (step : ∀ s : NamiokaState f ε, NamiokaStep f ε s) (s₀ : NamiokaState f ε) :
    let S : ℕ → NamiokaState f ε := Nat.rec s₀ fun _ s ↦ (step s).next
    ∀ {n m : ℕ}, n ≤ m → (S m).U ⊆ (S n).U ∧ (S m).K ⊆ (S n).K := by
  intro S n m hnm
  induction hnm with
  | refl => exact ⟨Subset.rfl, Subset.rfl⟩
  | @step k _ ih =>
    exact ⟨(step (S k)).U_subset.trans ih.left, (step (S k)).K_subset.trans ih.right⟩

private theorem namioka_ultrafilter_absurd [TopologicalSpace Y] {f : X × Y → Z}
    (hx : ∀ y, Continuous fun x ↦ f (x, y)) (hy : ∀ x, Continuous fun y ↦ f (x, y))
    {ε : ℝ} (hε : 0 < ε) {a : ℕ → X} {y : ℕ → Y} {c : ℕ → Z} {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {x' : X} {y' : Y}
    (hx' : Tendsto a 𝒰 (𝓝 x')) (hy' : Tendsto y 𝒰 (𝓝 y'))
    (hle : ∀ {n m}, n ≤ m → dist (f (a n, y m)) (c n) ≤ ε / 8)
    (hge : ∀ {n m}, n < m → ε / 2 < dist (f (a m, y n)) (c n)) : False := by
  have hle' : ∀ n, dist (f (a n, y')) (c n) ≤ ε / 8 := fun n ↦
    le_of_tendsto (((hy (a n)).continuousAt.tendsto.comp hy').dist tendsto_const_nhds)
      (Filter.Eventually.mono (h𝒰 (eventually_ge_atTop n)) fun _ hnm ↦ hle hnm)
  have hge' : ∀ n, ε / 2 ≤ dist (f (x', y n)) (c n) := fun n ↦
    ge_of_tendsto (((hx (y n)).continuousAt.tendsto.comp hx').dist tendsto_const_nhds)
      (Filter.Eventually.mono (h𝒰 (eventually_gt_atTop n)) fun _ hnm ↦ le_of_lt (hge hnm))
  have h1 : ∀ᶠ n in 𝒰, dist (f (a n, y')) (f (x', y')) < ε / 8 :=
    ((hx y').continuousAt.tendsto.comp hx').eventually (Metric.ball_mem_nhds _ (by positivity))
  have h2 : ∀ᶠ n in 𝒰, dist (f (x', y n)) (f (x', y')) < ε / 8 :=
    ((hy x').continuousAt.tendsto.comp hy').eventually (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  have htri1 := dist_triangle (f (x', y n)) (f (x', y')) (c n)
  have htri2 := dist_triangle (f (x', y')) (f (a n, y')) (c n)
  rw [dist_comm (f (x', y')) (f (a n, y'))] at htri2
  linarith [hge' n, hle' n]

private theorem not_namiokaBad_univ [WeaklyLocallyCompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {f : X × Y → Z}
    (hx : ∀ y, Continuous fun x ↦ f (x, y)) (hy : ∀ x, Continuous fun y ↦ f (x, y))
    {O : Set X} (hOo : IsOpen O) (hOne : O.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ¬ NamiokaBad f ε O univ := by
  intro hBadO
  obtain ⟨x₀, hx₀O⟩ := hOne
  obtain ⟨L, hLc, hLnhds⟩ := exists_compact_mem_nhds x₀
  let s₀ : NamiokaState f ε :=
    ⟨O ∩ interior L, univ, hOo.inter isOpen_interior,
      ⟨x₀, hx₀O, mem_interior_iff_mem_nhds.mpr hLnhds⟩, namiokaBad_mono hBadO inter_subset_left⟩
  let step : ∀ s : NamiokaState f ε, NamiokaStep f ε s :=
    fun s ↦ Classical.choice (exists_namiokaStep hx hy hε s)
  let S : ℕ → NamiokaState f ε := Nat.rec s₀ fun _ s ↦ (step s).next
  let a : ℕ → X := fun n ↦ (step (S n)).a
  let y : ℕ → Y := fun n ↦ (step (S n)).y
  have hmono : ∀ {n m : ℕ}, n ≤ m → (S m).U ⊆ (S n).U ∧ (S m).K ⊆ (S n).K :=
    namioka_seq_mono step s₀
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have haL : ∀ n, a n ∈ L := fun n ↦
    interior_subset ((hmono (Nat.zero_le n)).left (step (S n)).a_mem).right
  obtain ⟨x', _, hx'⟩ := hLc.ultrafilter_le_nhds (𝒰.map a)
    (le_principal_iff.mpr (Filter.mem_map.mpr (Filter.univ_mem' haL)))
  obtain ⟨y', _, hy'⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map y)
    (le_principal_iff.mpr univ_mem)
  exact namioka_ultrafilter_absurd hx hy hε h𝒰 hx' hy'
    (fun hnm ↦ (step (S _)).dist_le _ ((hmono (Nat.succ_le_succ hnm)).right (step (S _)).y_mem))
    (fun hnm ↦ (step (S _)).dist_gt _ ((hmono hnm).left (step (S _)).a_mem))

private theorem dense_namiokaOscSet [WeaklyLocallyCompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {f : X × Y → Z}
    (hx : ∀ y, Continuous fun x ↦ f (x, y)) (hy : ∀ x, Continuous fun y ↦ f (x, y))
    {r : ℝ} (hr : 0 < r) : Dense (NamiokaOscSet f r) := by
  rw [dense_iff_inter_open]
  intro O hOo hOne
  have hnot := not_namiokaBad_univ hx hy hOo hOne hr
  simp only [NamiokaBad, mem_univ, true_and, not_forall, not_exists, not_and, not_lt] at hnot
  obtain ⟨V, hVO, hVo, ⟨x, hxV⟩, hVosc⟩ := hnot
  exact ⟨x, hVO hxV, mem_iUnion₂.mpr ⟨V, ⟨hVo, hVosc⟩, hxV⟩⟩

end NamiokaPrivate

public section

section Namioka

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- For a compact space `Y`, a pseudometrizable space `Z`, and a map `f : X × Y → Z` continuous in
the second variable, the set of points `x ∈ X` at which `f` is jointly continuous along `{x} × Y`
is a `Gδ` set. -/
theorem isGδ_setOf_forall_continuousAt [CompactSpace Y] [PseudoMetrizableSpace Z] {f : X × Y → Z}
    (hy : ∀ x, Continuous fun y ↦ f (x, y)) :
    IsGδ {x : X | ∀ y : Y, ContinuousAt f (x, y)} := by
  let : PseudoMetricSpace Z := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  rw [setOf_forall_continuousAt_eq_iInter hy]
  exact IsGδ.iInter_of_isOpen fun n ↦ isOpen_namiokaOscSet f (1 / (n + 1 : ℝ))

/-- **Namioka's joint continuity theorem.** Let `X` be a weakly locally compact Baire space (for
instance, any locally compact `R₁` or compact Hausdorff space), `Y` a compact space, and `Z` a
pseudometrizable space. If `f : X × Y → Z` is separately continuous, then the `Gδ` set of points
`x ∈ X` at which `f` is jointly continuous at `(x, y)` for every `y ∈ Y` is dense in `X`. -/
theorem dense_setOf_forall_continuousAt [WeaklyLocallyCompactSpace X] [BaireSpace X]
    [CompactSpace Y] [PseudoMetrizableSpace Z] {f : X × Y → Z}
    (hx : ∀ y, Continuous fun x ↦ f (x, y)) (hy : ∀ x, Continuous fun y ↦ f (x, y)) :
    Dense {x : X | ∀ y : Y, ContinuousAt f (x, y)} := by
  let : PseudoMetricSpace Z := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  rw [setOf_forall_continuousAt_eq_iInter hy]
  exact dense_iInter_of_isOpen_nat (fun n ↦ isOpen_namiokaOscSet f (1 / (n + 1 : ℝ)))
    (fun n ↦ dense_namiokaOscSet hx hy (by positivity))

/-- **Namioka's theorem (residual form).** Under the hypotheses of
`dense_setOf_forall_continuousAt`, the set `{x | ∀ y, ContinuousAt f (x, y)}` is residual
(comeagre) in `X`. -/
theorem setOf_forall_continuousAt_mem_residual [WeaklyLocallyCompactSpace X] [BaireSpace X]
    [CompactSpace Y] [PseudoMetrizableSpace Z] {f : X × Y → Z}
    (hx : ∀ y, Continuous fun x ↦ f (x, y)) (hy : ∀ x, Continuous fun y ↦ f (x, y)) :
    {x : X | ∀ y : Y, ContinuousAt f (x, y)} ∈ residual X :=
  residual_of_dense_Gδ (isGδ_setOf_forall_continuousAt hy) (dense_setOf_forall_continuousAt hx hy)

/-- **Namioka's theorem (existential dense `Gδ` form).** Let `X` be a weakly locally compact Baire
space, `Y` a compact space, and `Z` a pseudometrizable space. For every separately continuous map
`f : X × Y → Z`, there is a dense `Gδ` set `A ⊆ X` such that `f` is jointly continuous at every
point of `A × Y`. -/
theorem exists_isGδ_dense_forall_continuousAt [WeaklyLocallyCompactSpace X] [BaireSpace X]
    [CompactSpace Y] [PseudoMetrizableSpace Z] {f : X × Y → Z}
    (hx : ∀ y, Continuous fun x ↦ f (x, y)) (hy : ∀ x, Continuous fun y ↦ f (x, y)) :
    ∃ A : Set X, IsGδ A ∧ Dense A ∧ ∀ x ∈ A, ∀ y : Y, ContinuousAt f (x, y) :=
  ⟨_, isGδ_setOf_forall_continuousAt hy, dense_setOf_forall_continuousAt hx hy, fun _ h ↦ h⟩

end Namioka

end

/-! ### Ellis's theorem on locally compact semitopological groups -/

section EllisPrivate

open OnePoint

private theorem r1Space_onePoint {X : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    [R1Space X] : R1Space (OnePoint X) := by
  have key : ∀ z : X, Disjoint (𝓝 (OnePoint.some z)) (𝓝 ∞) := fun z ↦ by
    rw [nhds_infty_eq, disjoint_sup_right, nhds_coe_eq, coclosedCompact_eq_cocompact,
      disjoint_map coe_injective, ← principal_singleton, disjoint_principal_right, compl_infty]
    exact ⟨disjoint_nhds_cocompact z, range_mem_map⟩
  refine ⟨fun x y ↦ ?_⟩
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · exact Or.inl le_rfl
  · exact Or.inr (key _).symm
  · exact Or.inr (key _)
  · rw [nhds_coe_eq, nhds_coe_eq, disjoint_map coe_injective, specializes_coe]
    exact specializes_or_disjoint_nhds _ _

private theorem baireSpace_of_compact_regular {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [RegularSpace X] : BaireSpace X where
  baire_property f ho hd := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨x₀, hx₀⟩
    obtain ⟨C₀, hC₀nhds, hC₀c, hC₀sub⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hx₀)
    have hstep : ∀ (n : ℕ) (p : {V : Set X // IsOpen V ∧ V.Nonempty}),
        ∃ q : {V : Set X // IsOpen V ∧ V.Nonempty}, closure q.val ⊆ f n ∩ p.val := by
      intro n p
      obtain ⟨x, hxV, hxf⟩ := (hd n).inter_open_nonempty p.val p.property.left p.property.right
      obtain ⟨C, hCnhds, hCc, hCsub⟩ :=
        exists_mem_nhds_isClosed_subset (((ho n).inter p.property.left).mem_nhds ⟨hxf, hxV⟩)
      exact ⟨⟨interior C, isOpen_interior, ⟨x, mem_interior_iff_mem_nhds.mpr hCnhds⟩⟩,
        (closure_minimal interior_subset hCc).trans hCsub⟩
    choose next hnext using hstep
    let seq : ℕ → {V : Set X // IsOpen V ∧ V.Nonempty} :=
      Nat.rec ⟨interior C₀, isOpen_interior, ⟨x₀, mem_interior_iff_mem_nhds.mpr hC₀nhds⟩⟩ next
    have hanti : ∀ n, closure (seq (n + 1)).val ⊆ closure (seq n).val := fun n ↦
      (hnext n (seq n)).trans (inter_subset_right.trans subset_closure)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ closure (seq n).val) hanti (fun n ↦ (seq n).property.right.closure)
      isClosed_closure.isCompact (fun _ ↦ isClosed_closure)
    refine ⟨x, ((closure_minimal interior_subset hC₀c).trans hC₀sub) (mem_iInter.mp hx 0),
      mem_iInter.mpr fun n ↦ (hnext n (seq n) (mem_iInter.mp hx (n + 1))).left⟩

/-- Extension of group multiplication to the one-point compactification, sending any pair with `∞`
to `∞`. -/
@[to_additive onePointAdd /-- Extension of group addition to the one-point compactification, sending
any pair with `∞` to `∞`. -/]
private def onePointMul {G : Type*} [Mul G] (p : OnePoint G × OnePoint G) : OnePoint G :=
  p.fst.elim ∞ fun x ↦ p.snd.elim ∞ fun y ↦ OnePoint.some (x * y)

@[to_additive]
private def mulLeftHomeo {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    (a : G) : G ≃ₜ G where
  toEquiv := Equiv.mulLeft a
  continuous_toFun := continuous_const_mul a
  continuous_invFun := continuous_const_mul a⁻¹

@[to_additive]
private def mulRightHomeo {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    (a : G) : G ≃ₜ G where
  toEquiv := Equiv.mulRight a
  continuous_toFun := continuous_mul_const a
  continuous_invFun := continuous_mul_const a⁻¹

@[to_additive continuous_onePointAdd_left]
private theorem continuous_onePointMul_left {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (p : OnePoint G) :
    Continuous fun q : OnePoint G ↦ onePointMul (p, q) := by
  induction p using OnePoint.rec with
  | infty => exact continuous_const
  | coe a =>
    have heq : (fun q : OnePoint G ↦ onePointMul (OnePoint.some a, q)) =
        (mulLeftHomeo a).onePointCongr := by
      funext q
      induction q using OnePoint.rec <;> rfl
    rw [heq]
    exact (mulLeftHomeo a).onePointCongr.continuous

@[to_additive continuous_onePointAdd_right]
private theorem continuous_onePointMul_right {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (q : OnePoint G) :
    Continuous fun p : OnePoint G ↦ onePointMul (p, q) := by
  induction q using OnePoint.rec with
  | infty =>
    have heq : (fun p : OnePoint G ↦ onePointMul (p, ∞)) = fun _ ↦ ∞ := by
      funext p
      induction p using OnePoint.rec <;> rfl
    rw [heq]
    exact continuous_const
  | coe a =>
    have heq : (fun p : OnePoint G ↦ onePointMul (p, OnePoint.some a)) =
        (mulRightHomeo a).onePointCongr := by
      funext p
      induction p using OnePoint.rec <;> rfl
    rw [heq]
    exact (mulRightHomeo a).onePointCongr.continuous

@[to_additive onePointAdd_translate]
private theorem onePointMul_translate {G : Type*} [Group G] (a x₀ : G) (p q : OnePoint G) :
    onePointMul (onePointMul (p, OnePoint.some (x₀⁻¹ * a)),
        onePointMul (OnePoint.some (a⁻¹ * x₀), q)) =
      onePointMul (p, q) := by
  induction p using OnePoint.rec <;> induction q using OnePoint.rec
  · rfl
  · rfl
  · rfl
  · simp only [onePointMul, elim_some, some_eq_iff]
    rw [mul_assoc, mul_assoc, mul_assoc a⁻¹, mul_inv_cancel_left, inv_mul_cancel_left]

@[to_additive continuousAt_comp_onePointAdd]
private theorem continuousAt_comp_onePointMul {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [WeaklyLocallyCompactSpace G] [R1Space G]
    (φ : C(OnePoint G, ℝ)) (x₀ : G) (q₀ : OnePoint G) :
    ContinuousAt (fun p : OnePoint G × OnePoint G ↦ φ (onePointMul p)) (OnePoint.some x₀, q₀) := by
  have : R1Space (OnePoint G) := r1Space_onePoint
  have : BaireSpace (OnePoint G) := baireSpace_of_compact_regular
  have hx : ∀ q : OnePoint G, Continuous fun p ↦ φ (onePointMul (p, q)) := fun q ↦
    φ.continuous.comp (continuous_onePointMul_right q)
  have hy : ∀ p : OnePoint G, Continuous fun q ↦ φ (onePointMul (p, q)) := fun p ↦
    φ.continuous.comp (continuous_onePointMul_left p)
  have hdense := dense_setOf_forall_continuousAt (f := fun p ↦ φ (onePointMul p)) hx hy
  obtain ⟨_, ⟨a, rfl⟩, haA⟩ := hdense.inter_open_nonempty (range OnePoint.some) isOpen_range_coe
    ⟨OnePoint.some 1, 1, rfl⟩
  let h : OnePoint G × OnePoint G → OnePoint G × OnePoint G :=
    fun p ↦ (onePointMul (p.fst, OnePoint.some (x₀⁻¹ * a)),
      onePointMul (OnePoint.some (a⁻¹ * x₀), p.snd))
  have hh : Continuous h :=
    (continuous_onePointMul_right (OnePoint.some (x₀⁻¹ * a))).prodMap
      (continuous_onePointMul_left (OnePoint.some (a⁻¹ * x₀)))
  have hcomp : (fun p ↦ φ (onePointMul p)) ∘ h = fun p ↦ φ (onePointMul p) := by
    funext ⟨p, q⟩
    exact congrArg φ (onePointMul_translate a x₀ p q)
  have hval : h (OnePoint.some x₀, q₀) =
      (OnePoint.some a, onePointMul (OnePoint.some (a⁻¹ * x₀), q₀)) := by
    simp [h, onePointMul]
  have hcont : ContinuousAt ((fun p ↦ φ (onePointMul p)) ∘ h) (OnePoint.some x₀, q₀) :=
    ContinuousAt.comp (hval.symm ▸ haA (onePointMul (OnePoint.some (a⁻¹ * x₀), q₀))) hh.continuousAt
  rwa [hcomp] at hcont

@[to_additive continuousAt_onePointAdd]
private theorem continuousAt_onePointMul {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [WeaklyLocallyCompactSpace G] [R1Space G]
    (x₀ : G) (q₀ : OnePoint G) :
    ContinuousAt (onePointMul : OnePoint G × OnePoint G → OnePoint G) (OnePoint.some x₀, q₀) := by
  have : R1Space (OnePoint G) := r1Space_onePoint
  rw [ContinuousAt, tendsto_nhds]
  intro W hWo hzW
  let z : OnePoint G := onePointMul (OnePoint.some x₀, q₀)
  have hdisj : Disjoint (closure ({z} : Set (OnePoint G))) Wᶜ := by
    rw [disjoint_compl_right_iff_subset]
    intro w hw
    have hspec : z ⤳ w := specializes_iff_mem_closure.mpr hw
    exact hspec.symm.mem_open hWo hzW
  obtain ⟨φ, hφ0, hφ1, _⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_closure hWo.isClosed_compl hdisj
  have hφz : φ z = 0 := hφ0 (subset_closure rfl)
  have hpre : (fun p ↦ φ (onePointMul p)) ⁻¹' Iio (1 : ℝ) ∈ 𝓝 (OnePoint.some x₀, q₀) :=
    (continuousAt_comp_onePointMul φ x₀ q₀).preimage_mem_nhds
      (isOpen_Iio.mem_nhds (show φ (onePointMul (OnePoint.some x₀, q₀)) < 1 by
        rw [show onePointMul (OnePoint.some x₀, q₀) = z from rfl, hφz]
        exact zero_lt_one))
  refine Filter.mem_of_superset hpre fun p hp ↦ ?_
  by_contra hpW
  have h1 : φ (onePointMul p) = 1 := hφ1 hpW
  have hlt : φ (onePointMul p) < 1 := hp
  linarith

@[to_additive continuousAdd_of_onePointAdd]
private theorem continuousMul_of_onePointMul {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [WeaklyLocallyCompactSpace G] [R1Space G] :
    ContinuousMul G := by
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨x₀, y₀⟩ ↦ ?_⟩
  rw [isOpenEmbedding_coe.isInducing.continuousAt_iff]
  change Tendsto (onePointMul ∘ Prod.map OnePoint.some OnePoint.some) (𝓝 (x₀, y₀))
    (𝓝 (onePointMul (OnePoint.some x₀, OnePoint.some y₀)))
  exact (continuousAt_onePointMul x₀ (OnePoint.some y₀)).tendsto.comp
    (continuous_coe.prodMap continuous_coe).continuousAt.tendsto

@[to_additive continuousNeg_of_onePointAdd]
private theorem continuousInv_of_onePointMul {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [WeaklyLocallyCompactSpace G] [R1Space G] :
    ContinuousInv G := by
  have : R1Space (OnePoint G) := r1Space_onePoint
  refine ⟨continuous_iff_continuousAt.mpr fun x₀ ↦ ?_⟩
  rw [isOpenEmbedding_coe.isInducing.continuousAt_iff, ContinuousAt, tendsto_iff_comap,
    le_iff_ultrafilter]
  intro 𝒰 h𝒰
  rw [← tendsto_iff_comap]
  obtain ⟨q, _, hq⟩ := isCompact_univ.ultrafilter_le_nhds
    (𝒰.map fun x : G ↦ OnePoint.some x⁻¹) (le_principal_iff.mpr univ_mem)
  have hcoe : Tendsto (fun x : G ↦ OnePoint.some x) 𝒰 (𝓝 (OnePoint.some x₀)) :=
    (continuous_coe.tendsto x₀).mono_left h𝒰
  have hmul : Tendsto (fun x : G ↦ onePointMul (OnePoint.some x, OnePoint.some x⁻¹)) 𝒰
      (𝓝 (onePointMul (OnePoint.some x₀, q))) :=
    (continuousAt_onePointMul x₀ q).tendsto.comp (hcoe.prodMk_nhds hq)
  have hconst : Tendsto (fun _ : G ↦ OnePoint.some (1 : G)) 𝒰
      (𝓝 (onePointMul (OnePoint.some x₀, q))) :=
    hmul.congr fun x ↦ by simp [onePointMul]
  have hspec : OnePoint.some (1 : G) ⤳ onePointMul (OnePoint.some x₀, q) := by
    rw [specializes_iff_pure]
    simpa [Filter.Tendsto, Filter.map_const] using hconst
  have hinsep : Inseparable (OnePoint.some (1 : G)) (onePointMul (OnePoint.some x₀, q)) :=
    hspec.inseparable
  induction q using OnePoint.rec with
  | infty => exact absurd hinsep (not_inseparable_coe_infty (x := (1 : G)))
  | coe y =>
    have h1 : Inseparable (1 : G) (x₀ * y) := inseparable_coe.mp hinsep
    have h2 : Inseparable x₀⁻¹ y := by
      simpa using h1.map (continuous_const_mul x₀⁻¹)
    have h3 : Inseparable (OnePoint.some x₀⁻¹) (OnePoint.some y) := inseparable_coe.mpr h2
    change Tendsto (fun x : G ↦ OnePoint.some x⁻¹) 𝒰 (𝓝 (OnePoint.some x₀⁻¹))
    rwa [h3.nhds_eq]

end EllisPrivate

public section

/-- **Ellis's theorem.** A weakly locally compact `R₁` (in particular, locally compact Hausdorff or
compact Hausdorff) group with separately continuous multiplication is a topological group. -/
@[to_additive /-- **Ellis's theorem (additive form).** A weakly locally compact `R₁` (in particular,
locally compact Hausdorff or compact Hausdorff) additive group with separately continuous addition
is a topological additive group. -/]
theorem IsTopologicalGroup.of_separatelyContinuousMul (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [WeaklyLocallyCompactSpace G] [R1Space G] :
    IsTopologicalGroup G where
  toContinuousMul := continuousMul_of_onePointMul
  toContinuousInv := continuousInv_of_onePointMul

end

/-! ### Checks and sharpness examples -/

section Examples

/-- The compact Hausdorff specialization of Ellis's theorem yields both `ContinuousMul` and
`ContinuousInv`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    [CompactSpace G] [T2Space G] : ContinuousMul G ∧ ContinuousInv G :=
  let h := IsTopologicalGroup.of_separatelyContinuousMul G
  ⟨h.toContinuousMul, h.toContinuousInv⟩

private noncomputable def xyQuot (x y : ℝ) : ℝ :=
  2 * x * y / (x ^ 2 + y ^ 2)

private theorem continuous_xyQuot_left (x : ℝ) : Continuous fun y : ℝ ↦ xyQuot x y := by
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun y : ℝ ↦ xyQuot 0 y) = fun _ ↦ 0 := by
      funext y
      simp [xyQuot]
    rw [h0]
    exact continuous_const
  · refine Continuous.div (by fun_prop) (by fun_prop) fun y ↦ ?_
    positivity

private theorem continuous_xyQuot_right (y : ℝ) : Continuous fun x : ℝ ↦ xyQuot x y := by
  have hsym : (fun x : ℝ ↦ xyQuot x y) = fun x ↦ xyQuot y x := by
    funext x
    simp only [xyQuot]
    ring
  rw [hsym]
  exact continuous_xyQuot_left y

private theorem continuousAt_xyQuot_of_ne_zero {x y : ℝ} (hx : x ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦ xyQuot p.fst p.snd) (x, y) := by
  refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
  positivity

private theorem xyQuot_diag_eq_one {t : ℝ} (ht : t ≠ 0) : xyQuot t t = 1 := by
  simp only [xyQuot]
  field_simp [ht]
  ring

private theorem xyQuot_antidiag_eq_neg_one {t : ℝ} (ht : t ≠ 0) : xyQuot (-t) t = -1 := by
  simp only [xyQuot]
  field_simp [ht]
  ring

/-- The classic separately continuous map `(x, y) ↦ 2 x y / (x² + y²)` on `[-1, 1]²` (with value
`0` at `(0, 0)`) is not jointly continuous at `(0, 0)`, while `[-1, 1] \ {0}` is a dense `Gδ` set
of joint continuity points. -/
example :
    let f : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 → ℝ := fun p ↦ xyQuot p.fst.val p.snd.val
    (∀ y, Continuous fun x ↦ f (x, y)) ∧
    (∀ x, Continuous fun y ↦ f (x, y)) ∧
    ¬ ContinuousAt f (⟨0, by norm_num⟩, ⟨0, by norm_num⟩) ∧
    ∀ x : Icc (-1 : ℝ) 1, x.val ≠ 0 → ∀ y : Icc (-1 : ℝ) 1, ContinuousAt f (x, y) := by
  intro f
  refine ⟨fun y ↦ (continuous_xyQuot_right y.val).comp continuous_subtypeVal,
    fun x ↦ (continuous_xyQuot_left x.val).comp continuous_subtypeVal, ?_, ?_⟩
  · intro hcont
    let z : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    have hmem : ∀ n : ℕ, 1 / (n + 1 : ℝ) ∈ Icc (-1 : ℝ) 1 := fun n ↦
      ⟨by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity],
        div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have h0 : Tendsto (fun n : ℕ ↦ (⟨1 / (n + 1 : ℝ), hmem n⟩ : Icc (-1 : ℝ) 1)) atTop (𝓝 z) :=
      tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (f (z, z))) :=
      (hcont.tendsto.comp (h0.prodMk_nhds h0)).congr fun n ↦ xyQuot_diag_eq_one (by positivity)
    have heq : (1 : ℝ) = f (z, z) := tendsto_nhds_unique tendsto_const_nhds h1
    simp [f, z, xyQuot] at heq
  · intro x hx y
    change Tendsto ((fun p : ℝ × ℝ ↦ xyQuot p.fst p.snd) ∘ Prod.map Subtype.val Subtype.val)
      (𝓝 (x, y)) (𝓝 (xyQuot x.val y.val))
    exact (continuousAt_xyQuot_of_ne_zero hx).tendsto.comp
      (continuous_subtypeVal.prodMap continuous_subtypeVal).continuousAt.tendsto

private theorem not_continuousAt_sigma_xyQuot_lt {x₀ : Icc (0 : ℝ) 1} (hlt : x₀.val < 1) :
    ¬ ContinuousAt
      (fun p : Icc (0 : ℝ) 1 × (Σ _ : Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) ↦
        xyQuot (p.fst.val - p.snd.fst.val) p.snd.snd.val)
      (x₀, ⟨x₀, ⟨0, by norm_num⟩⟩) := by
  intro hcont
  let δ : ℕ → ℝ := fun n ↦ (1 - x₀.val) / (n + 1 : ℝ)
  have hδpos : ∀ n, 0 < δ n := fun n ↦ div_pos (sub_pos.mpr hlt) (by positivity)
  have hδle : ∀ n, δ n ≤ 1 - x₀.val := fun n ↦
    div_le_self (sub_nonneg.mpr x₀.property.right) (by linarith)
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, div_eq_mul_inv] using (tendsto_const_nhds (x := 1 - x₀.val)).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq : Tendsto (fun n ↦
      ((⟨x₀.val + δ n, ⟨by linarith [x₀.property.left, hδpos n], by linarith [hδle n]⟩⟩ :
        Icc (0 : ℝ) 1),
      (⟨x₀, ⟨δ n, ⟨le_of_lt (hδpos n), by linarith [x₀.property.left, hδle n]⟩⟩⟩ :
        Σ _ : Icc (0 : ℝ) 1, Icc (0 : ℝ) 1))) atTop (𝓝 (x₀, ⟨x₀, ⟨0, by norm_num⟩⟩)) :=
    (tendsto_subtype_rng.mpr (by simpa using tendsto_const_nhds.add hδ0)).prodMk_nhds
      ((continuous_sigmaMk (i := x₀)).continuousAt.tendsto.comp (tendsto_subtype_rng.mpr hδ0))
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (xyQuot (x₀.val - x₀.val) 0)) :=
    (hcont.tendsto.comp hseq).congr fun n ↦ by simpa using xyQuot_diag_eq_one (ne_of_gt (hδpos n))
  have heq : (1 : ℝ) = xyQuot (x₀.val - x₀.val) 0 := tendsto_nhds_unique tendsto_const_nhds h1
  simp [xyQuot] at heq

private theorem not_continuousAt_sigma_xyQuot_one {x₀ : Icc (0 : ℝ) 1} (hx1 : x₀.val = 1) :
    ¬ ContinuousAt
      (fun p : Icc (0 : ℝ) 1 × (Σ _ : Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) ↦
        xyQuot (p.fst.val - p.snd.fst.val) p.snd.snd.val)
      (x₀, ⟨x₀, ⟨0, by norm_num⟩⟩) := by
  intro hcont
  let δ : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hδpos : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hδle : ∀ n, δ n ≤ 1 := fun n ↦ div_le_one_of_le₀ (by linarith) (by positivity)
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq : Tendsto (fun n ↦
      ((⟨1 - δ n, ⟨by linarith [hδle n], by linarith [hδpos n]⟩⟩ : Icc (0 : ℝ) 1),
      (⟨x₀, ⟨δ n, ⟨le_of_lt (hδpos n), hδle n⟩⟩⟩ :
        Σ _ : Icc (0 : ℝ) 1, Icc (0 : ℝ) 1))) atTop (𝓝 (x₀, ⟨x₀, ⟨0, by norm_num⟩⟩)) :=
    (tendsto_subtype_rng.mpr (by simpa [hx1] using tendsto_const_nhds.sub hδ0)).prodMk_nhds
      ((continuous_sigmaMk (i := x₀)).continuousAt.tendsto.comp (tendsto_subtype_rng.mpr hδ0))
  have h1 : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 (xyQuot (x₀.val - x₀.val) 0)) :=
    (hcont.tendsto.comp hseq).congr fun n ↦ by
      have hsub : 1 - δ n - x₀.val = -δ n := by linarith [hx1]
      simpa [hsub] using xyQuot_antidiag_eq_neg_one (ne_of_gt (hδpos n))
  have heq : (-1 : ℝ) = xyQuot (x₀.val - x₀.val) 0 := tendsto_nhds_unique tendsto_const_nhds h1
  simp [xyQuot] at heq

/-- Sharpness of `CompactSpace Y` in Namioka's theorem: for `X = [0, 1]` and the non-compact
locally compact Hausdorff metrizable space `Y = Σ _ : [0, 1], [0, 1]`, the separately continuous
map `(x, ⟨x₀, t⟩) ↦ 2 (x - x₀) t / ((x - x₀)² + t²)` has no point `x ∈ X` of joint continuity
along `{x} × Y`. -/
example :
    let f : Icc (0 : ℝ) 1 × (Σ _ : Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) → ℝ :=
      fun p ↦ xyQuot (p.fst.val - p.snd.fst.val) p.snd.snd.val
    (∀ y, Continuous fun x ↦ f (x, y)) ∧
    (∀ x, Continuous fun y ↦ f (x, y)) ∧
    {x : Icc (0 : ℝ) 1 | ∀ y, ContinuousAt f (x, y)} = ∅ := by
  intro f
  refine ⟨fun y ↦ (continuous_xyQuot_right y.snd.val).comp
      (continuous_subtypeVal.sub (continuous_const (y := y.fst.val))),
    fun x ↦ continuous_sigma_iff.mpr fun x₀ ↦
      (continuous_xyQuot_left (x.val - x₀.val)).comp continuous_subtypeVal, ?_⟩
  ext x₀
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
  refine ⟨⟨x₀, ⟨0, by norm_num⟩⟩, ?_⟩
  by_cases hlt : x₀.val < 1
  · exact not_continuousAt_sigma_xyQuot_lt hlt
  · exact not_continuousAt_sigma_xyQuot_one (le_antisymm x₀.property.right (not_lt.mp hlt))

private theorem compactSpace_cofiniteTopology (α : Type*) [Nonempty α] :
    CompactSpace (CofiniteTopology α) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov (mem_univ (CofiniteTopology.of a₀)))
  rcases CofiniteTopology.isOpen_iff'.mp (hUo i₀) with h0 | hfin
  · exact absurd (h0 ▸ hi₀) (notMem_empty _)
  · have hchoose : ∀ x ∈ (U i₀)ᶜ, ∃ i : ι, x ∈ U i := fun x _ ↦
      mem_iUnion.mp (hcov (mem_univ x))
    choose f hf using hchoose
    refine ⟨insert i₀ (hfin.toFinset.attach.image fun x ↦
        f x.val (hfin.mem_toFinset.mp x.property)), fun x _ ↦ ?_⟩
    by_cases hx : x ∈ U i₀
    · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hx⟩
    · refine mem_iUnion₂.mpr ⟨f x hx, Finset.mem_insert_of_mem ?_, hf x hx⟩
      exact Finset.mem_image.mpr ⟨⟨x, hfin.mem_toFinset.mpr hx⟩, Finset.mem_attach _ _, rfl⟩

private theorem continuous_equiv_cofiniteTopology {α : Type*} (e : α ≃ α) :
    let : TopologicalSpace α := TopologicalSpace.induced (@CofiniteTopology.of α) inferInstance
    Continuous e := by
  let : TopologicalSpace α := TopologicalSpace.induced (@CofiniteTopology.of α) inferInstance
  rw [continuous_def]
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨(CofiniteTopology.of.symm.trans (e.trans CofiniteTopology.of)) ⁻¹' t, ?_, ?_⟩
  · rcases CofiniteTopology.isOpen_iff'.mp ht with rfl | hfin
    · exact isOpen_empty
    · refine CofiniteTopology.isOpen_iff'.mpr (Or.inr ?_)
      rw [← preimage_compl]
      exact hfin.preimage (Equiv.injective _).injOn
  · ext x
    simp

/-- Sharpness of `R₁` in Ellis's theorem: `ℤ` with the cofinite topology is a compact `T₁`
abelian group with separately continuous addition and continuous negation, yet addition is not
jointly continuous. -/
example :
    ∃ τ : TopologicalSpace ℤ,
      @CompactSpace ℤ τ ∧ @T1Space ℤ τ ∧ @SeparatelyContinuousAdd ℤ τ _ ∧
      @ContinuousNeg ℤ τ _ ∧ ¬ @ContinuousAdd ℤ τ _ := by
  let τ : TopologicalSpace ℤ := TopologicalSpace.induced (@CofiniteTopology.of ℤ) inferInstance
  let : TopologicalSpace ℤ := τ
  have hind : IsInducing (@CofiniteTopology.of ℤ) := ⟨rfl⟩
  let h : ℤ ≃ₜ CofiniteTopology ℤ :=
    { toEquiv := CofiniteTopology.of
      continuous_toFun := hind.continuous
      continuous_invFun := hind.continuous_iff.mpr (by simpa using continuous_id) }
  have : CompactSpace (CofiniteTopology ℤ) := compactSpace_cofiniteTopology ℤ
  have ht1 : T1Space ℤ :=
    ⟨fun x ↦ isClosed_induced_iff.mpr ⟨{CofiniteTopology.of x}, isClosed_singleton, by ext y; simp⟩⟩
  refine ⟨τ, h.symm.compactSpace, ht1,
    ⟨fun {a} ↦ continuous_equiv_cofiniteTopology (Equiv.addLeft a),
      fun {a} ↦ continuous_equiv_cofiniteTopology (Equiv.addRight a)⟩,
    ⟨continuous_equiv_cofiniteTopology (Equiv.neg _)⟩, fun hadd ↦ ?_⟩
  have h0o : IsOpen ({(0 : ℤ)}ᶜ : Set ℤ) :=
    ⟨{CofiniteTopology.of (0 : ℤ)}ᶜ, CofiniteTopology.isOpen_iff'.mpr (Or.inr (by simp)), by
      ext x; simp⟩
  have hnhds : (fun p : ℤ × ℤ ↦ p.fst + p.snd) ⁻¹' {(0 : ℤ)}ᶜ ∈ 𝓝 ((0 : ℤ), (1 : ℤ)) :=
    hadd.continuous_add.continuousAt.preimage_mem_nhds (h0o.mem_nhds (by decide))
  rw [nhds_prod_eq] at hnhds
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp hnhds
  have hfin : ∀ {x : ℤ} {W : Set ℤ}, W ∈ 𝓝 x → Wᶜ.Finite := fun {x W} hW ↦ by
    rw [hind.nhds_eq_comap, mem_comap] at hW
    obtain ⟨t, ht, hsub⟩ := hW
    exact ((CofiniteTopology.mem_nhds_iff.mp ht).right.preimage
      CofiniteTopology.of.injective.injOn).subset (compl_subset_compl.mpr hsub)
  have hbad : (Uᶜ ∪ Neg.neg ⁻¹' Vᶜ).Finite :=
    (hfin hU).union ((hfin hV).preimage neg_injective.injOn)
  obtain ⟨a, ha⟩ := (Set.infinite_univ.sdiff hbad).nonempty
  have haU : a ∈ U := not_not.mp fun h ↦ ha.right (Or.inl h)
  have hnaV : -a ∈ V := not_not.mp fun h ↦ ha.right (Or.inr h)
  exact hUV (mk_mem_prod haU hnaV) (add_neg_cancel a)

/-- Sharpness of `Group` in Ellis's theorem (cannot weaken to `CommMonoid`): `OnePoint ℤ` with
`onePointAdd` is a compact Hausdorff space with separately continuous associative commutative
multiplication and identity `↑0`, yet multiplication is not jointly continuous at `(∞, ∞)`. -/
example :
    (∀ p : OnePoint ℤ, Continuous fun q ↦ onePointAdd (p, q)) ∧
    (∀ q : OnePoint ℤ, Continuous fun p ↦ onePointAdd (p, q)) ∧
    ¬ Continuous (onePointAdd : OnePoint ℤ × OnePoint ℤ → OnePoint ℤ) := by
  refine ⟨continuous_onePointAdd_left, continuous_onePointAdd_right, fun hcont ↦ ?_⟩
  have ht1 : Tendsto (fun n : ℕ ↦ OnePoint.some (n : ℤ)) atTop (𝓝 (OnePoint.infty : OnePoint ℤ)) :=
    OnePoint.tendsto_coe_infty.comp (by
      rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite]
      exact Nat.cast_injective.tendsto_cofinite.mono_left (by simp [Nat.cofinite_eq_atTop]))
  have ht2 : Tendsto (fun n : ℕ ↦ OnePoint.some (-(n : ℤ))) atTop
      (𝓝 (OnePoint.infty : OnePoint ℤ)) :=
    OnePoint.tendsto_coe_infty.comp (by
      rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite]
      exact (neg_injective.comp Nat.cast_injective).tendsto_cofinite.mono_left
        (by simp [Nat.cofinite_eq_atTop]))
  have hlim : Tendsto (fun n : ℕ ↦ onePointAdd (OnePoint.some (n : ℤ), OnePoint.some (-(n : ℤ))))
      atTop (𝓝 (OnePoint.infty : OnePoint ℤ)) :=
    (hcont.tendsto (OnePoint.infty, OnePoint.infty)).comp (ht1.prodMk_nhds ht2)
  have h0 : Tendsto (fun _ : ℕ ↦ OnePoint.some (0 : ℤ)) atTop
      (𝓝 (OnePoint.infty : OnePoint ℤ)) :=
    hlim.congr fun n ↦ by simp [onePointAdd]
  exact OnePoint.coe_ne_infty (0 : ℤ) (tendsto_nhds_unique tendsto_const_nhds h0)

end Examples
