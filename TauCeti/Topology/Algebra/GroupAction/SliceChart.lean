/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Topology.Homeomorph.Prod
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Orbit-space charts from slices

Let a group `G` act on a topological space `X`, and let `σ : S → X` be a map from a topological
space `S`, thought of as a slice. The **slice map** `(g, s) ↦ g • σ s : G × S → X` sweeps the
slice along the orbits of the action. If the slice map is injective on `G × U`, then distinct points
of `U` lie in distinct orbits (`TauCeti.MulAction.injOn_quotientMk_slice`). Suppose moreover that
`U ⊆ S` is open and that the slice map is a local homeomorphism on `G × U`. Then:

* its restriction to `G × U` is an open embedding into `X`, so it identifies `G × U` with an open
  invariant neighbourhood of the orbits through `σ '' U`
  (`TauCeti.MulAction.isOpenEmbedding_smul_slice`);
* `s ↦ [σ s]` is an open embedding of `U` into the orbit space `X ⧸ G`
  (`TauCeti.MulAction.isOpenEmbedding_quotientMk_slice`).

Without injectivity, a local homeomorphism on `G × U` still makes `s ↦ [σ s]` an open map from `U`
to `X ⧸ G` (`TauCeti.MulAction.isOpenMap_quotientMk_slice`), as does any open slice map
(`TauCeti.MulAction.isOpenMap_quotientMk_of_isOpenMap_smul`), and every set whose closure contains a
point `σ s` of the slice, `s ∈ U`, contains translates of points `σ t` with `t` arbitrarily close to
`s` (`TauCeti.MulAction.exists_smul_mem_of_mem_closure`). The map `s ↦ [σ s]` is the chart of an
orbit space with finite isotropy, where the points of `U` on one orbit form an orbit of the finite
stabilizer. If the points with trivial stabilizer are dense in `X`, then every point of `U` is a
limit of points `s` of `S` for which `σ s` has trivial stabilizer, so for open `U` these points of
`U` are dense in `U` (`TauCeti.MulAction.subset_closure_setOf_stabilizer_slice_eq_bot`). A map `t`
into a second slice `σ₂` with `γ s • σ s = σ₂ (t s)` is locally injective as soon as the slice map
of `σ` is (`TauCeti.MulAction.exists_mem_nhds_injOn_of_smul_eq_slice`). Conversely, moving the
points of a family of slices along their orbits by continuous labels `b` and reindexing them along a
local homeomorphism `φ` gives a family `τ y = b y • σ (φ y)` of slices: its slice map is that of `σ`
composed with `(h, y) ↦ (h * b y, φ y)` (`IsLocalHomeomorph.smul_slice_refine`).

These are the charts of the orbit space of a free proper action of a Lie group: the inverse
function theorem makes the slice map of a transverse slice a local diffeomorphism near `(1, s₀)`
(`TauCeti.isLocalDiffeomorphAt_smul_slice_iff`), properness makes it injective on `G × U` after
shrinking the slice, and the smoothness of the transitions between these charts is
`TauCeti.exists_contMDiffAt_quotientMk_slice_eq_iff`. No properness, separation or smoothness is
used in this file.

For a topological group acting continuously, the two hypotheses of these theorems hold near a point
`x` of a slice `T ⊆ X` that has a local gauge fixing at `x`, a map `g` to `G`, continuous near `x`
with `g x = 1`, moving every point `y` near `x` into `T` by `g y`, provided that `T` meets the
orbits near `x` at most once and freely
(`TauCeti.MulAction.exists_isOpen_injOn_isLocalHomeomorphOn_smul_slice`). The local inverse of the
slice map near `u • s` is `z ↦ (u * (g w)⁻¹, g w • w)` with `w = u⁻¹ • z`. This is the form in which
the slice theorem arises in gauge theory, where `g` comes from solving the gauge-fixing equation by
the inverse function theorem.

A gauge may also be given only on a subset `A ⊆ X`, such as a space of solutions of an equation.
If `γ` is continuous on `V ∩ A` for an open set `V`, moves the points of `V ∩ A` into the slice
`T`, and no element of `G` other than `1` moves a point of `V ∩ T ∩ A` into `V ∩ T`, then `T` charts
the orbit spaces of all `G`-spaces `E` over `X`: for a continuous equivariant `π : E → X` and a set
`𝓔` of orbits lying over `A`, `e ↦ [e]` is an open embedding into `𝓔` of the points of these orbits
over `V ∩ T` (`TauCeti.MulAction.isOpenEmbedding_quotientMk_of_gauge`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, proof of Theorem 21.10
  (the quotient manifold theorem).
* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003, proof of
  Theorem 1.21.
-/

public section

open Filter Function Set Topology

variable {G X : Type*} [Group G] [MulAction G X]

namespace TauCeti.MulAction

variable {S : Type*} {σ : S → X} {U : Set S}

variable [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace S]

/-- A slice `σ` is continuous when its slice map `(g, s) ↦ g • σ s` is, being its restriction to
`{1} × S`. -/
theorem continuous_of_continuous_smul_slice (hΦ : Continuous fun p : G × S ↦ p.1 • σ p.2) :
    Continuous σ := by
  simpa only [Function.comp_def, one_smul] using hΦ.comp (Continuous.prodMk_right (1 : G))

/-- If the slice map `(g, s) ↦ g • σ s` is a local homeomorphism on `G × U`, for an open set `U`,
then its restriction to `G × U` is an open map into `X`. -/
theorem isOpenMap_smul_slice (hU : IsOpen U)
    (hloc : IsLocalHomeomorphOn (fun p : G × S ↦ p.1 • σ p.2) (univ ×ˢ U)) :
    IsOpenMap fun p : G × U ↦ p.1 • σ p.2 := fun W hW ↦ by
  -- An open subset of `G × U` is open in `G × S`, and the slice map is open on `univ ×ˢ U`.
  have hW' : IsOpen (Prod.map id ((↑) : U → S) '' W) :=
    (IsOpenMap.id.prodMap hU.isOpenMap_subtypeVal) W hW
  have h1 := (hloc.mono (image_subset_iff.2 fun p _ ↦
    ⟨mem_univ _, p.2.property⟩)).isOpen_image hW'
  rwa [image_image] at h1

/-- **Slice maps parametrize open invariant neighbourhoods of orbits.** If the slice map
`(g, s) ↦ g • σ s` is injective on `G × U` and a local homeomorphism there, for an open set `U`,
then its restriction to `G × U` is an open embedding into `X`. -/
theorem isOpenEmbedding_smul_slice (hU : IsOpen U)
    (hinj : InjOn (fun p : G × S ↦ p.1 • σ p.2) (univ ×ˢ U))
    (hloc : IsLocalHomeomorphOn (fun p : G × S ↦ p.1 • σ p.2) (univ ×ˢ U)) :
    IsOpenEmbedding fun p : G × U ↦ p.1 • σ p.2 := by
  -- The restriction is the slice map composed with the inclusion `G × U → G × S`.
  have hmaps : ∀ p : G × U, (p.1, (p.2 : S)) ∈ univ ×ˢ U := fun p ↦ ⟨mem_univ _, p.2.property⟩
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.2 ⟨?_, ?_, isOpenMap_smul_slice hU hloc⟩
  · exact hloc.continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)) hmaps
  · intro p q hpq
    have h1 := hinj (hmaps p) (hmaps q) hpq
    exact Prod.ext (Prod.ext_iff.1 h1).1 (Subtype.ext (Prod.ext_iff.1 h1).2)

/-- **Open slice maps give open maps to the orbit space.** If the slice map `(g, s) ↦ g • σ s` is
open, then so is `s ↦ [σ s]`, from `S` to the orbit space `X ⧸ G`: the orbits through an open subset
`W` of `S` pull back to the image of the open set `G × W` under the slice map. -/
theorem isOpenMap_quotientMk_of_isOpenMap_smul (hΦ : IsOpenMap fun p : G × S ↦ p.1 • σ p.2) :
    IsOpenMap fun s : S ↦ Quotient.mk (MulAction.orbitRel G X) (σ s) := by
  intro W hW
  have hpre : Quotient.mk (MulAction.orbitRel G X) ⁻¹'
      ((fun s : S ↦ Quotient.mk (MulAction.orbitRel G X) (σ s)) '' W) =
      (fun p : G × S ↦ p.1 • σ p.2) '' (univ ×ˢ W) := by
    convert MulAction.quotient_preimage_image_eq_union_mul (G := G) (σ '' W) using 1
    · simp only [image_image]; rfl
    · rw [image_prod (fun (g : G) (s : S) ↦ g • σ s), ← iUnion_image_left, biUnion_univ]
      simp only [image_image]
  -- The quotient topology is coinduced; `hpre` computes the preimage.
  rw [isOpen_coinduced]
  convert hΦ _ (isOpen_univ.prod hW) using 1
  exact hpre

/-- **Slices map open sets to open sets of orbits.** If the slice map `(g, s) ↦ g • σ s` is a local
homeomorphism on `G × U`, for an open set `U`, then `s ↦ [σ s]` is an open map from `U` to the
orbit space `X ⧸ G`. No injectivity is needed. -/
theorem isOpenMap_quotientMk_slice (hU : IsOpen U)
    (hloc : IsLocalHomeomorphOn (fun p : G × S ↦ p.1 • σ p.2) (univ ×ˢ U)) :
    IsOpenMap fun s : U ↦ Quotient.mk (MulAction.orbitRel G X) (σ s) :=
  isOpenMap_quotientMk_of_isOpenMap_smul (σ := fun s : U ↦ σ s) (isOpenMap_smul_slice hU hloc)

/-- **Quotient charts from slices.** If the slice map `(g, s) ↦ g • σ s` is injective on `G × U`
and a local homeomorphism there, for an open set `U`, then `s ↦ [σ s]` is an open embedding of `U`
into the orbit space `X ⧸ G`: distinct points of `U` lie in distinct orbits, and the orbits
through an open subset of `U` form an open subset of `X ⧸ G`. -/
theorem isOpenEmbedding_quotientMk_slice (hU : IsOpen U)
    (hinj : InjOn (fun p : G × S ↦ p.1 • σ p.2) (univ ×ˢ U))
    (hloc : IsLocalHomeomorphOn (fun p : G × S ↦ p.1 • σ p.2) (univ ×ˢ U)) :
    IsOpenEmbedding fun s : U ↦ Quotient.mk (MulAction.orbitRel G X) (σ s) := by
  -- On `U`, the slice `σ` is the restriction of the slice map to `{1} × U`.
  have hσ : ContinuousOn σ U := by
    have h1 : ContinuousOn (fun s : S ↦ (1 : G) • σ s) U :=
      hloc.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨mem_univ _, hs⟩
    simpa only [one_smul] using h1
  exact isOpenEmbedding_iff_continuous_injective_isOpenMap.2
    ⟨continuous_quot_mk.comp hσ.domRestrict,
      fun s s' hss' ↦ Subtype.ext (injOn_quotientMk_slice hinj s.property s'.property hss'),
      isOpenMap_quotientMk_slice hU hloc⟩

/-- **Translates of a slice cover a neighbourhood.** If the slice map `(g, s) ↦ g • σ s` is a local
homeomorphism on `G × U`, and `B` is a neighbourhood of a point `s ∈ U`, then every set `A` whose
closure contains `σ s` contains a translate `g • σ t` of a point of the slice with `t ∈ B`. -/
theorem exists_smul_mem_of_mem_closure
    (hloc : IsLocalHomeomorphOn (fun p : G × S ↦ p.1 • σ p.2) (univ ×ˢ U)) {s : S} (hs : s ∈ U)
    {B : Set S} (hB : B ∈ 𝓝 s) {A : Set X} (hA : σ s ∈ closure A) :
    ∃ g : G, ∃ t ∈ B, g • σ t ∈ A := by
  have hmem := image_mem_map (m := fun p : G × S ↦ p.1 • σ p.2)
    (prod_mem_nhds (univ_mem (f := 𝓝 (1 : G))) hB)
  rw [hloc.map_nhds_eq ⟨mem_univ _, hs⟩, one_smul] at hmem
  obtain ⟨_, ⟨⟨g, t⟩, ⟨-, ht⟩, rfl⟩, hA⟩ := mem_closure_iff_nhds.1 hA _ hmem
  exact ⟨g, t, ht, hA⟩

/-- **Slices meet a dense free locus densely.** If the points of `X` with trivial stabilizer are
dense and the slice map `(g, s) ↦ g • σ s` is a local homeomorphism on `G × U`, then every point
of `U` is a limit of points `s` of `S` for which `σ s` has trivial stabilizer. For open `U`, the
points `s` of `U` for which `σ s` has trivial stabilizer are therefore dense in `U`. -/
theorem subset_closure_setOf_stabilizer_slice_eq_bot
    (hloc : IsLocalHomeomorphOn (fun p : G × S ↦ p.1 • σ p.2) (univ ×ˢ U))
    (hdense : Dense {x : X | MulAction.stabilizer G x = ⊥}) :
    U ⊆ closure {s | MulAction.stabilizer G (σ s) = ⊥} := by
  refine fun s hs ↦ mem_closure_iff.2 fun B hB hsB ↦ ?_
  obtain ⟨a, v, hvB, hfree⟩ :=
    exists_smul_mem_of_mem_closure hloc hs (hB.mem_nhds hsB) (hdense (σ s))
  refine ⟨v, hvB, ?_⟩
  -- The stabilizer of `a • σ v` is conjugate to that of `σ v`.
  rw [mem_ofPred_eq, MulAction.stabilizer_smul_eq_stabilizer_map_conj] at hfree
  exact (Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj a).injective).1 hfree

omit [TopologicalSpace X] in
/-- **Transitions into a slice are locally injective.** Let the slice map `(g, s) ↦ g • σ s` be
injective on a neighbourhood of `(1, s₀)`, and let `t : S → S'` describe how `σ` meets another
slice `σ₂` near `s₀`: `γ s • σ s = σ₂ (t s)` for `s` near `s₀`, for a map `γ : S → G` continuous at
`s₀`. Then `t` is injective on a neighbourhood of `s₀`. -/
theorem exists_mem_nhds_injOn_of_smul_eq_slice [ContinuousMul G] [ContinuousInv G] {s₀ : S}
    {N : Set (G × S)} (hN : N ∈ 𝓝 ((1 : G), s₀)) (hinj : InjOn (fun p : G × S ↦ p.1 • σ p.2) N)
    {S' : Type*} {σ₂ : S' → X} {γ : S → G} {t : S → S'} (hγ : ContinuousAt γ s₀)
    (ht : ∀ᶠ s in 𝓝 s₀, γ s • σ s = σ₂ (t s)) : ∃ O ∈ 𝓝 s₀, InjOn t O := by
  -- `((γ s)⁻¹ * γ s', s')` and `(1, s)` are close to `(1, s₀)` when `s` and `s'` are close to `s₀`.
  have h1 : Tendsto (fun p : S × S ↦ ((γ p.1)⁻¹ * γ p.2, p.2)) (𝓝 (s₀, s₀)) (𝓝 (1, s₀)) := by
    have hγ1 := hγ.tendsto.comp (continuous_fst.tendsto (s₀, s₀))
    have hγ2 := hγ.tendsto.comp (continuous_snd.tendsto (s₀, s₀))
    simpa using (hγ1.inv.mul hγ2).prodMk_nhds (continuous_snd.tendsto (s₀, s₀))
  have h2 : Tendsto (fun p : S × S ↦ ((1 : G), p.1)) (𝓝 (s₀, s₀)) (𝓝 (1, s₀)) :=
    (continuous_const.prodMk continuous_fst).tendsto _
  obtain ⟨O, hO, h0O, hON⟩ := exists_nhds_square (inter_mem (h1 hN) (h2 hN))
  refine ⟨O ∩ {s | γ s • σ s = σ₂ (t s)}, inter_mem (hO.mem_nhds h0O) ht,
    fun s hs s' hs' hss' ↦ ?_⟩
  have hss := hON (mk_mem_prod hs.1 hs'.1)
  -- `(γ s)⁻¹ * γ s'` carries `σ s'` to `σ s`, so the injectivity of the slice map gives `s = s'`.
  refine (Prod.ext_iff.1 (hinj hss.2 hss.1 ?_)).2
  simp only [one_smul, mul_smul]
  rw [hs'.2, ← hss', ← hs.2, inv_smul_smul]

/-! ### Slices with a local gauge fixing -/

section GaugeFixing

variable [IsTopologicalGroup G] [ContinuousSMul G X] {T : Set X} {x : X}

/-- **Tubes over a slice with a local gauge fixing.** Let a topological group `G` act continuously
on `X`, and let `T ⊆ X` be a slice through `x ∈ T`. Suppose that

* `T` has a local gauge fixing at `x`: a map `g : X → G`, continuous on a neighbourhood `W` of `x`
  with `g x = 1`, such that `g y • y ∈ T` for every `y ∈ W`;
* `T` meets the orbits near `x` at most once, and freely: on some neighbourhood `V` of `x`,
  `u • y = y'` with `y, y' ∈ T ∩ V` forces `u = 1`.

Then for some open neighbourhood `U` of `x` in `T`, the slice map `(u, s) ↦ u • s : G × T → X` is
injective and a local homeomorphism on `G × U`. These are the hypotheses of
`TauCeti.MulAction.isOpenEmbedding_smul_slice` and
`TauCeti.MulAction.isOpenEmbedding_quotientMk_slice`. -/
theorem exists_isOpen_injOn_isLocalHomeomorphOn_smul_slice (hx : x ∈ T) {W : Set X}
    (hW : W ∈ 𝓝 x) {g : X → G} (hg : ContinuousOn g W) (hgx : g x = 1)
    (hgT : ∀ y ∈ W, g y • y ∈ T)
    (huniq : ∃ V ∈ 𝓝 x, ∀ y ∈ T ∩ V, ∀ y' ∈ T ∩ V, ∀ u : G, u • y = y' → u = 1) :
    ∃ U : Set T, IsOpen U ∧ ⟨x, hx⟩ ∈ U ∧
      InjOn (fun p : G × T ↦ p.1 • (p.2 : X)) (univ ×ˢ U) ∧
      IsLocalHomeomorphOn (fun p : G × T ↦ p.1 • (p.2 : X)) (univ ×ˢ U) := by
  obtain ⟨V, hV, hVT⟩ := huniq
  set F : G × T → X := fun p ↦ p.1 • (p.2 : X)
  -- Shrink to an open neighbourhood `O` of `x` whose points the gauge fixing keeps inside `V`.
  have hgV : {y | g y • y ∈ V} ∈ 𝓝 x :=
    ((hg.continuousAt hW).smul continuousAt_id).preimage_mem_nhds (by simpa [hgx] using hV)
  set O := interior (W ∩ V ∩ {y | g y • y ∈ V})
  have hOx : x ∈ O := mem_interior_iff_mem_nhds.2 (inter_mem (inter_mem hW hV) hgV)
  have hOW : O ⊆ W := interior_subset.trans (inter_subset_left.trans inter_subset_left)
  have hOV : O ⊆ V := interior_subset.trans (inter_subset_left.trans inter_subset_right)
  have hOg : ∀ y ∈ O, g y • y ∈ V := fun y hy ↦ (interior_subset hy).2
  -- The gauge fixing is trivial on the slice near `x`.
  have hg1 : ∀ s ∈ T, s ∈ O → g s = 1 := fun s hsT hs ↦
    hVT s ⟨hsT, hOV hs⟩ (g s • s) ⟨hgT s (hOW hs), hOg s hs⟩ (g s) rfl
  have hU : IsOpen (((↑) : T → X) ⁻¹' O) := isOpen_interior.preimage continuous_subtypeVal
  have hinj : InjOn F (univ ×ˢ (((↑) : T → X) ⁻¹' O)) := by
    rintro ⟨u, s⟩ ⟨-, hs⟩ ⟨u', s'⟩ ⟨-, hs'⟩ (h : u • (s : X) = u' • (s' : X))
    have h1 : (u'⁻¹ * u) • (s : X) = s' := by rw [mul_smul, h, inv_smul_smul]
    obtain rfl : u' = u :=
      inv_mul_eq_one.1 (hVT s ⟨s.property, hOV hs⟩ s' ⟨s'.property, hOV hs'⟩ _ h1)
    exact Prod.ext rfl (Subtype.ext (smul_left_cancel u' h))
  refine ⟨_, hU, hOx, hinj, (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2 fun p hp ↦
    ⟨_, (isOpen_univ.prod hU).mem_nhds hp, ?_⟩⟩
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.2 ⟨?_, fun a b h ↦
    Subtype.ext (hinj a.property b.property h), isOpenMap_iff_nhds_le.2 fun q ↦ ?_⟩
  · exact (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).comp
      continuous_subtypeVal
  -- Near `u • s`, a point `z` is `F (u * (g w)⁻¹, g w • w)` for `w = u⁻¹ • z`, and these
  -- coordinates tend to `(u, s)` as `z → u • s`, since `g s = 1`.
  rw [domRestrict_eq, ← map_map, map_nhds_subtypeVal_eq_nhds q.property
    ((isOpen_univ.prod hU).mem_nhds q.property)]
  obtain ⟨⟨u, s⟩, -, hs⟩ := q
  have hWs : W ∈ 𝓝 (s : X) := mem_of_superset (isOpen_interior.mem_nhds hs) hOW
  have hw : Tendsto (fun z ↦ u⁻¹ • z) (𝓝 (u • (s : X))) (𝓝 (s : X)) := by
    simpa using (continuous_const_smul u⁻¹).tendsto (u • (s : X))
  have hgw := (hg.continuousAt hWs).tendsto.comp hw
  rw [hg1 s s.property hs] at hgw
  have h₁ : Tendsto (fun z ↦ u * (g (u⁻¹ • z))⁻¹) (𝓝 (u • (s : X))) (𝓝 u) := by
    simpa using tendsto_const_nhds (x := u).mul hgw.inv
  have h₂ : Tendsto (fun z ↦ g (u⁻¹ • z) • u⁻¹ • z) (𝓝 (u • (s : X))) (𝓝 (s : X)) := by
    simpa using hgw.smul hw
  classical
  -- The slice coordinate of the local inverse, extended by `s` off `u • W`.
  let t : X → T := fun z ↦ if h : u⁻¹ • z ∈ W then ⟨_, hgT _ h⟩ else s
  have ht : ∀ᶠ z in 𝓝 (u • (s : X)), (t z : X) = g (u⁻¹ • z) • u⁻¹ • z := by
    filter_upwards [hw hWs] with z hz
    simp [t, show u⁻¹ • z ∈ W from hz]
  exact le_map_of_right_inverse (mba := fun z ↦ (u * (g (u⁻¹ • z))⁻¹, t z))
    (ht.mono fun z hz ↦ by simp [F, hz, mul_smul])
    (h₁.prodMk_nhds (tendsto_subtype_rng.2 (h₂.congr' (ht.mono fun _ h ↦ h.symm))))

end GaugeFixing

/-! ### Charts from a gauge on a subset -/

section Gauge

variable {E : Type*} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]

/-- **Slices chart the orbit spaces of all spaces over `X`.** Let `T`, `A ⊆ X` and an open set `V`
be such that no element of `G` other than `1` moves a point of `V ∩ T ∩ A` into `V ∩ T`, and let
`γ : X → G` be continuous on `V ∩ A`, equal to `1` on `V ∩ T ∩ A`, with `γ y • y ∈ T` for
`y ∈ V ∩ A`. Let `π : E → X` be a continuous equivariant map, and let `𝓔` be a set of orbits in `E`
all of whose points lie over `A`. Then `e ↦ [e]` is an open embedding into `𝓔` of the set of those
points of the orbits in `𝓔` that lie over `V ∩ T`.

For `E = X` this is a chart of a subspace of the orbit space of `X`. For `E = X × Y` and `π` the
projection, it identifies a part of the orbit space of `X × Y` with a product of the slice and
`Y`. -/
@[to_additive TauCeti.AddAction.isOpenEmbedding_quotientMk_of_gauge
  /-- **Slices chart the orbit spaces of all spaces over `X`.** Let `T`, `A ⊆ X` and an open set
  `V` be such that no element of `G` other than `0` moves a point of `V ∩ T ∩ A` into `V ∩ T`, and
  let `γ : X → G` be continuous on `V ∩ A`, equal to `0` on `V ∩ T ∩ A`, with `γ y +ᵥ y ∈ T` for
  `y ∈ V ∩ A`. Let `π : E → X` be a continuous equivariant map, and let `𝓔` be a set of orbits in
  `E` all of whose points lie over `A`. Then `e ↦ [e]` is an open embedding into `𝓔` of the set of
  those points of the orbits in `𝓔` that lie over `V ∩ T`.

  For `E = X` this is a chart of a subspace of the orbit space of `X`. For `E = X × Y` and `π` the
  projection, it identifies a part of the orbit space of `X × Y` with a product of the slice and
  `Y`. -/]
theorem isOpenEmbedding_quotientMk_of_gauge {A T V : Set X} (hV : IsOpen V) {γ : X → G}
    (hγ : ContinuousOn γ (V ∩ A)) (hγT : ∀ y ∈ V ∩ A, γ y • y ∈ T)
    (hone : ∀ y ∈ V ∩ T ∩ A, γ y = 1 ∧ ∀ g : G, g • y ∈ V ∩ T → g = 1)
    {π : E → X} (hπ : Continuous π) (hπG : ∀ (g : G) (e : E), π (g • e) = g • π e)
    {𝓔 : Set (MulAction.orbitRel.Quotient G E)} (h𝓔 : ∀ e : E, Quotient.mk _ e ∈ 𝓔 → π e ∈ A) :
    IsOpenEmbedding fun e : {e : E | Quotient.mk (MulAction.orbitRel G E) e ∈ 𝓔 ∧ π e ∈ V ∩ T} ↦
      (⟨Quotient.mk (MulAction.orbitRel G E) e, e.property.1⟩ : 𝓔) := by
  refine .of_continuous_injective_isOpenMap
    ((continuous_quot_mk.comp continuous_subtypeVal).subtype_mk _) ?_ ?_
  · rintro ⟨e, he𝓔, he⟩ ⟨e', he'𝓔, he'⟩ hee'
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact (congrArg Subtype.val hee')))
    have hg : g = 1 := (hone _ ⟨he', h𝓔 _ he'𝓔⟩).2 g (by rwa [← hπG])
    simp [hg]
  · rintro _ ⟨t, ht, rfl⟩
    -- The orbits through `t` are those through the points `e` with `γ (π e) • e` in `t`.
    set B : Set E := Quotient.mk (MulAction.orbitRel G E) ⁻¹' 𝓔
    have hγB : ContinuousOn (fun e : B ↦ γ (π e) • (e : E)) {e : B | π e ∈ V} :=
      (hγ.comp (hπ.comp continuous_subtypeVal).continuousOn fun e he ↦ ⟨he, h𝓔 _ e.property⟩).smul
        continuous_subtypeVal.continuousOn
    have hVB : IsOpen {e : B | π e ∈ V} := hV.preimage (hπ.comp continuous_subtypeVal)
    have hopen := hγB.isOpen_inter_preimage hVB (ht.inter (hV.preimage hπ))
    have hmap := (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := E)).isOpenMap
      |>.restrictPreimage 𝓔 _ hopen
    convert hmap using 1
    ext q
    constructor
    · rintro ⟨⟨e, he𝓔, he⟩, het, rfl⟩
      refine ⟨⟨e, he𝓔⟩, ⟨he.1, ?_⟩, rfl⟩
      simpa [(hone _ ⟨he, h𝓔 _ he𝓔⟩).1] using And.intro het he.1
    · rintro ⟨⟨e, he𝓔⟩, ⟨heV, het, heV'⟩, rfl⟩
      have hmk : Quotient.mk (MulAction.orbitRel G E) (γ (π e) • e) = Quotient.mk _ e :=
        Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit e (γ (π e))))
      exact ⟨⟨γ (π e) • e, hmk.symm ▸ he𝓔, heV', hπG _ e ▸ hγT _ ⟨heV, h𝓔 e he𝓔⟩⟩, het,
        Subtype.ext hmk⟩

end Gauge

end TauCeti.MulAction

section Refine

variable {S T : Type*} [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace S]
  [TopologicalSpace T] {σ : S → X} {τ : T → X} {φ : T → S} {b : T → G}

/-- **A refinement of a family of slices is a family of slices.** If the slice map
`(h, s) ↦ h • σ s` is a local homeomorphism, `φ` is a local homeomorphism, `b` is continuous and
`b t • σ (φ t) = τ t`, then the slice map `(h, t) ↦ h • τ t` is a local homeomorphism. -/
theorem IsLocalHomeomorph.smul_slice_refine [IsTopologicalGroup G]
    (hΦ : IsLocalHomeomorph fun p : G × S ↦ p.1 • σ p.2) (hφ : IsLocalHomeomorph φ)
    (hb : Continuous b) (h : ∀ t, b t • σ (φ t) = τ t) :
    IsLocalHomeomorph fun p : G × T ↦ p.1 • τ p.2 := by
  -- The shear `(t, h) ↦ (t, h * b t)` of `T × G`.
  let e : T × G ≃ₜ T × G := (Homeomorph.refl T).prodShear (fun t ↦ Equiv.mulRight (b t))
    (by simpa only [Equiv.coe_mulRight] using by fun_prop)
    (by simpa only [Equiv.mulRight_symm, Equiv.coe_mulRight] using by fun_prop)
  convert (hΦ.comp ((Homeomorph.refl G).isLocalHomeomorph.prodMap hφ)).comp
    (((Homeomorph.prodComm G T).trans e).trans (Homeomorph.prodComm T G)).isLocalHomeomorph using 1
  funext p
  simp [e, mul_smul, h]

end Refine
