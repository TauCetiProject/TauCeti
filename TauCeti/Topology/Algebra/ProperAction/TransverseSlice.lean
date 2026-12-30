/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.ProperAction.Orbit
import Mathlib.Topology.LocalAtTarget

/-!
# Injectivity of slice maps of proper actions, and slice charts of orbit spaces

Let a topological group `G` act on a space `X`, let `σ : S → X` be a map from a space of slice
parameters, and consider the **slice map** `(g, s) ↦ g • σ s : G × S → X`. In the proof of the
quotient manifold theorem for a free proper action, one first finds a slice through `σ s₀` for
which this map is a local diffeomorphism near `(1, s₀)`. Properness then upgrades this to
injectivity on the whole tube `G × U` over a smaller neighbourhood `U` of `s₀`. This file proves
that properness step. It is purely topological.

The main result is `ProperSMul.exists_mem_nhds_injOn_smul_slice`: if `σ` is continuous at `s₀`,
the point `σ s₀` has trivial stabilizer, and the slice map is injective near `(1, s₀)`, then it is
injective on `G × U` for some neighbourhood `U` of `s₀`. Combined with
`MulAction.injOn_smul_univ_prod_iff`, this makes the quotient chart `s ↦ ⟦σ s⟧ : U → X ⧸ G`
injective.

The proof uses `ProperSMul.mem_nhdsSet_stabilizer_iff`: for a proper action, the elements moving
a small neighbourhood of `σ s₀` to meet itself lie in any prescribed neighbourhood of the trivial
stabilizer. So if `g • σ s = g' • σ s'` with `s, s'` near `s₀`, then `g'⁻¹ * g` moves a point near
`σ s₀` to a point near `σ s₀`, so it lies near `1`. Then local injectivity gives `g = g'` and
`s = s'`.

When the stabilizer `K` of `σ s₀` is finite but not trivial, as for a locally free proper action,
the slice map is no longer injective on tubes, but it is injective modulo `K`. Suppose that `K` acts
on the slice parameters near `s₀`, by maps `ρ k` fixing `s₀` with `σ (ρ k s) = k • σ s`. Then
`ProperSMul.exists_mem_nhds_smul_slice_eq_iff` gives a neighbourhood `U` of `s₀` such that, for
`s, s' ∈ U`, an element `g` carries `σ s` to `σ s'` exactly when `g ∈ K` and `ρ g s = s'`. The
proof is the same, with the neighbourhood `V K` of `K` in place of a neighbourhood of `1`: if
`g • σ s = σ s'`, then `g k⁻¹ ∈ V` for some `k ∈ K`, and `g k⁻¹` carries `σ (ρ k s) = k • σ s` to
`σ s'`, so local injectivity gives `g = k` and `ρ k s = s'`. Every element of `K` is retained,
including those acting trivially near `σ s₀`.

In infinite dimensions, as in gauge theory, a slice through `x` is often cut out by a gauge
condition, and the analysis supplies a continuous gauge `γ` near `x` moving each point into the
slice `S`, unique near `1`, rather than a local diffeomorphism of the slice map. For a proper
action with trivial stabilizer at `x` this already gives the quotient chart:
`ProperSMul.exists_isOpen_isOpenEmbedding_quotientMk_inter` shows that `y ↦ [y]` is an open
embedding of `V ∩ S` into `X ⧸ G` for an open neighbourhood `V` of `x`.

The argument has two steps. Properness forces a group element carrying a point of `S` near `x` to
another such point to lie near `1`, so it is `1`; in particular `y ↦ γ y • y` fixes `S` near `x`
(`ProperSMul.exists_isOpen_forall_smul_mem_eq_one`). Then the orbits through an open part of the
slice pull back to an open set of `X` (`MulAction.isOpenEmbedding_quotientMk_of_gauge`). Both steps
allow a gauge defined only on a subset `A` of `X`, such as a space of solutions of an equation, and
the second gives charts of the orbit spaces of all `G`-spaces over `X` at once, such as `X × Y` for
a second `G`-space `Y`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, proof of
  Theorem 21.10 (the quotient manifold theorem), the injectivity step.
* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003,
  proof of Theorem 1.21.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, Section 4.2.1, for slices of gauge group actions.
-/

public section

open Set Filter Topology
open scoped Pointwise

namespace ProperSMul

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X]
  [ProperSMul G X]

/-- **Slice maps of free proper actions are injective on small tubes.** Let `σ : S → X` be
continuous at `s₀`, with `σ s₀` a point of trivial stabilizer. If `(g, s) ↦ g • σ s` is injective
on a neighbourhood of `(1, s₀)`, then it is injective on `G × U` for some neighbourhood `U` of
`s₀`. -/
@[to_additive /-- **Slice maps of free proper additive actions are injective on small tubes.** Let
`σ : S → X` be continuous at `s₀`, with `σ s₀` a point of trivial stabilizer. If
`(g, s) ↦ g +ᵥ σ s` is injective on a neighbourhood of `(0, s₀)`, then it is injective on `G × U`
for some neighbourhood `U` of `s₀`. -/]
theorem exists_mem_nhds_injOn_smul_slice {S : Type*} [TopologicalSpace S] {σ : S → X} {s₀ : S}
    (hσ : ContinuousAt σ s₀) (hfree : MulAction.stabilizer G (σ s₀) = ⊥) {N : Set (G × S)}
    (hN : N ∈ 𝓝 ((1 : G), s₀)) (hinj : InjOn (fun p : G × S ↦ p.1 • σ p.2) N) :
    ∃ U ∈ 𝓝 s₀, InjOn (fun p : G × S ↦ p.1 • σ p.2) (univ ×ˢ U) := by
  obtain ⟨V, hV, U₁, hU₁, hVU⟩ := mem_nhds_prod_iff.mp hN
  have hV' : V ∈ 𝓝ˢ (MulAction.stabilizer G (σ s₀) : Set G) := by
    rwa [hfree, Subgroup.coe_bot, nhdsSet_singleton]
  obtain ⟨W, hW, hWV⟩ := mem_nhdsSet_stabilizer_iff.mp hV'
  refine ⟨U₁ ∩ σ ⁻¹' W, inter_mem hU₁ (hσ hW), ?_⟩
  rintro ⟨g, s⟩ ⟨-, hsU, hsW⟩ ⟨g', s'⟩ ⟨-, hs'U, hs'W⟩ (hgg' : g • σ s = g' • σ s')
  have hmove : (g'⁻¹ * g) • σ s = σ s' := by rw [mul_smul, hgg', inv_smul_smul]
  -- The element `g'⁻¹ * g` moves `W` to meet itself at `σ s'`, so it lies in `V`.
  have hgV : g'⁻¹ * g ∈ V := hWV ⟨σ s', ⟨σ s, hsW, hmove⟩, hs'W⟩
  -- Both `(g'⁻¹ * g, s)` and `(1, s')` lie in `N` and have the same image `σ s'`.
  have h := @hinj (g'⁻¹ * g, s) (hVU ⟨hgV, hsU⟩) (1, s') (hVU ⟨mem_of_mem_nhds hV, hs'U⟩)
    (by simpa using hmove)
  obtain ⟨hg, rfl⟩ := Prod.ext_iff.mp h
  rw [inv_mul_eq_one.mp hg]

/-- **Slice maps of proper actions are injective modulo a finite stabilizer.** Let `σ : S → X` be
continuous at `s₀`, let the stabilizer `K` of `σ s₀` be finite, and let each `k ∈ K` act on slice
parameters near `s₀` by a map `ρ k` with `ρ k s → s₀` as `s → s₀` and `σ (ρ k s) = k • σ s` for
`s` near `s₀`. If `(g, s) ↦ g • σ s` is injective on a neighbourhood of `(1, s₀)`, then on some
neighbourhood `U` of `s₀` an element `g` carries `σ s` to `σ s'`, for `s, s' ∈ U`, exactly when
`g ∈ K` and `ρ g s = s'`. -/
@[to_additive /-- **Slice maps of proper additive actions are injective modulo a finite
stabilizer.** Let `σ : S → X` be continuous at `s₀`, let the stabilizer `K` of `σ s₀` be finite,
and let each `k ∈ K` act on slice parameters near `s₀` by a map `ρ k` with `ρ k s → s₀` as
`s → s₀` and `σ (ρ k s) = k +ᵥ σ s` for `s` near `s₀`. If `(g, s) ↦ g +ᵥ σ s` is injective on a
neighbourhood of `(0, s₀)`, then on some neighbourhood `U` of `s₀` an element `g` carries `σ s` to
`σ s'`, for `s, s' ∈ U`, exactly when `g ∈ K` and `ρ g s = s'`. -/]
theorem exists_mem_nhds_smul_slice_eq_iff [ContinuousMul G] {S : Type*} [TopologicalSpace S]
    {σ : S → X} {s₀ : S} (hσ : ContinuousAt σ s₀)
    (hK : (MulAction.stabilizer G (σ s₀) : Set G).Finite)
    {ρ : MulAction.stabilizer G (σ s₀) → S → S} (hρ : ∀ k, Tendsto (ρ k) (𝓝 s₀) (𝓝 s₀))
    (hρσ : ∀ k, ∀ᶠ s in 𝓝 s₀, σ (ρ k s) = (k : G) • σ s)
    {N : Set (G × S)} (hN : N ∈ 𝓝 ((1 : G), s₀)) (hinj : InjOn (fun p : G × S ↦ p.1 • σ p.2) N) :
    ∃ U ∈ 𝓝 s₀, ∀ g : G, ∀ s ∈ U, ∀ s' ∈ U,
      g • σ s = σ s' ↔ ∃ hg : g ∈ MulAction.stabilizer G (σ s₀), ρ ⟨g, hg⟩ s = s' := by
  obtain ⟨V, hV, U₁, hU₁, hVU⟩ := mem_nhds_prod_iff.mp hN
  -- The right translates `V k` of `V` by the elements `k` of the stabilizer cover it.
  have hVK : (⋃ k ∈ MulAction.stabilizer G (σ s₀), (· * k⁻¹) ⁻¹' V) ∈
      𝓝ˢ (MulAction.stabilizer G (σ s₀) : Set G) :=
    mem_nhdsSet_iff_forall.mpr fun k hk ↦ mem_of_superset
      ((continuous_mul_const k⁻¹).continuousAt.preimage_mem_nhds (by rwa [mul_inv_cancel]))
      (subset_biUnion_of_mem (u := fun k ↦ (· * k⁻¹) ⁻¹' V) hk)
  obtain ⟨W, hW, hWV⟩ := mem_nhdsSet_stabilizer_iff.mp hVK
  -- Near `s₀`, each of the finitely many `ρ k` stays in `U₁` and is equivariant.
  have := hK.to_subtype
  have hρU : ∀ᶠ s in 𝓝 s₀, ∀ k : MulAction.stabilizer G (σ s₀),
      ρ k s ∈ U₁ ∧ σ (ρ k s) = (k : G) • σ s :=
    eventually_all.mpr fun k ↦ ((hρ k).eventually_mem hU₁).and (hρσ k)
  refine ⟨_, inter_mem (inter_mem hU₁ (hσ hW)) hρU,
    fun g s ⟨⟨_, hsW⟩, hsρ⟩ s' ⟨⟨hs'U, hs'W⟩, _⟩ ↦
      ⟨fun hgs ↦ ?_, fun ⟨hg, hgs⟩ ↦ hgs ▸ ((hsρ ⟨g, hg⟩).2).symm⟩⟩
  -- The element `g` moves `W` to meet itself, so `g k⁻¹ ∈ V` for some `k` in the stabilizer.
  obtain ⟨k, hk, hgk⟩ := mem_iUnion₂.mp (hWV ⟨σ s', ⟨σ s, hsW, hgs⟩, hs'W⟩)
  obtain ⟨hρk, hσk⟩ := hsρ ⟨k, hk⟩
  have hmove : (g * k⁻¹) • σ (ρ ⟨k, hk⟩ s) = σ s' := by
    rw [hσk, smul_smul, inv_mul_cancel_right, hgs]
  -- Both `(g k⁻¹, ρ k s)` and `(1, s')` lie in `N` and have the same image `σ s'`.
  have h := @hinj (g * k⁻¹, ρ ⟨k, hk⟩ s) (hVU ⟨hgk, hρk⟩) (1, s') (hVU ⟨mem_of_mem_nhds hV, hs'U⟩)
    (by simpa using hmove)
  obtain ⟨hg, hρs⟩ := Prod.ext_iff.mp h
  obtain rfl : g = k := mul_inv_eq_one.mp hg
  exact ⟨hk, hρs⟩

/-- **Properness for a gauge condition.** Let `G` act properly on `X`, let `x` be a point of trivial
stabilizer in a set `A`, and let `S` be a set, the slice. Suppose that on a neighbourhood `U` of `x`
within `A` there is a map `γ` to `G`, continuous on `U` with `γ x = 1`, such that `γ y • y ∈ S` for
`y ∈ U`, and that near `1` no element other than `1` moves a point of `S ∩ U` into `S`. Then `x` has
an open neighbourhood `V` with `V ∩ A ⊆ U` such that no element of `G` other than `1` moves a point
of `V ∩ S ∩ A` into `V ∩ S`, and `γ = 1` on `V ∩ S ∩ A`. -/
@[to_additive /-- **Properness for a gauge condition.** Let `G` act properly on `X`, let `x` be a
point of trivial stabilizer in a set `A`, and let `S` be a set, the slice. Suppose that on a
neighbourhood `U` of `x` within `A` there is a map `γ` to `G`, continuous on `U` with `γ x = 0`,
such that `γ y +ᵥ y ∈ S` for `y ∈ U`, and that near `0` no element other than `0` moves a point of
`S ∩ U` into `S`. Then `x` has an open neighbourhood `V` with `V ∩ A ⊆ U` such that no element of
`G` other than `0` moves a point of `V ∩ S ∩ A` into `V ∩ S`, and `γ = 0` on `V ∩ S ∩ A`. -/]
theorem exists_isOpen_forall_smul_mem_eq_one {A S U : Set X} {x : X}
    (hfree : MulAction.stabilizer G x = ⊥) (hxA : x ∈ A) (hU : U ∈ 𝓝[A] x) {γ : X → G}
    (hγ : ContinuousOn γ U) (hγx : γ x = 1) (hγS : ∀ y ∈ U, γ y • y ∈ S) {N : Set G}
    (hN : N ∈ 𝓝 1) (huniq : ∀ y ∈ U, ∀ g ∈ N, y ∈ S → g • y ∈ S → g = 1) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ A ⊆ U ∧ ∀ y ∈ V ∩ S ∩ A,
      γ y = 1 ∧ ∀ g : G, g • y ∈ V ∩ S → g = 1 := by
  -- Elements moving a small neighbourhood `W` of `x` to meet itself lie in `N`.
  have hN' : N ∈ 𝓝ˢ (MulAction.stabilizer G x : Set G) := by
    rwa [hfree, Subgroup.coe_bot, nhdsSet_singleton]
  obtain ⟨W, hW, hWN⟩ := mem_nhdsSet_stabilizer_iff.mp hN'
  -- The retraction `y ↦ γ y • y` onto the slice fixes `x`, so it carries points near `x` into `W`.
  have hr : ContinuousWithinAt (fun y ↦ γ y • y) A x :=
    ((hγ.smul continuousOn_id).continuousWithinAt
      (mem_of_mem_nhdsWithin hxA hU)).mono_of_mem_nhdsWithin hU
  have hrW : (fun y ↦ γ y • y) ⁻¹' W ∈ 𝓝[A] x :=
    hr.preimage_mem_nhdsWithin (by simpa [hγx] using hW)
  obtain ⟨O, hO, hxO, hOA⟩ := mem_nhdsWithin.mp (inter_mem hU hrW)
  have hone {y : X} (hyW : y ∈ W) (hyU : y ∈ U) (hyS : y ∈ S) {g : G} (hgW : g • y ∈ W)
      (hgS : g • y ∈ S) : g = 1 :=
    huniq y hyU g (hWN ⟨g • y, ⟨y, hyW, rfl⟩, hgW⟩) hyS hgS
  refine ⟨O ∩ interior W, hO.inter isOpen_interior, ⟨hxO, mem_interior_iff_mem_nhds.mpr hW⟩,
    fun y hy ↦ (hOA ⟨hy.1.1, hy.2⟩).1, fun y hy ↦ ?_⟩
  have hyW := interior_subset hy.1.1.2
  obtain ⟨hyU, hyr⟩ := hOA ⟨hy.1.1.1, hy.2⟩
  exact ⟨hone hyW hyU hy.1.2 hyr (hγS y hyU),
    fun g hg ↦ hone hyW hyU hy.1.2 (interior_subset hg.1.2) hg.2⟩

end ProperSMul

namespace MulAction

variable {G X E : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]

/-- **Slices chart the orbit spaces of all spaces over `X`.** Let `S`, `A ⊆ X` and an open set `V`
be such that no element of `G` other than `1` moves a point of `V ∩ S ∩ A` into `V ∩ S`, and let
`γ : X → G` be continuous on `V ∩ A`, equal to `1` on `V ∩ S ∩ A`, with `γ y • y ∈ S` for
`y ∈ V ∩ A`. Let `π : E → X` be a continuous equivariant map, and let `𝓔` be a set of orbits in `E`
all of whose points lie over `A`. Then `e ↦ [e]` is an open embedding into `𝓔` of the set of those
points of the orbits in `𝓔` that lie over `V ∩ S`.

For `E = X` this is a chart of a subspace of the orbit space of `X`. For `E = X × Y` and `π` the
projection, it identifies a part of the orbit space of `X × Y` with a product of the slice and
`Y`. -/
@[to_additive /-- **Slices chart the orbit spaces of all spaces over `X`.** Let `S`, `A ⊆ X` and an
open set `V` be such that no element of `G` other than `0` moves a point of `V ∩ S ∩ A` into
`V ∩ S`, and let `γ : X → G` be continuous on `V ∩ A`, equal to `0` on `V ∩ S ∩ A`, with
`γ y +ᵥ y ∈ S` for `y ∈ V ∩ A`. Let `π : E → X` be a continuous equivariant map, and let `𝓔` be a
set of orbits in `E` all of whose points lie over `A`. Then `e ↦ [e]` is an open embedding into `𝓔`
of the set of those points of the orbits in `𝓔` that lie over `V ∩ S`.

For `E = X` this is a chart of a subspace of the orbit space of `X`. For `E = X × Y` and `π` the
projection, it identifies a part of the orbit space of `X × Y` with a product of the slice and
`Y`. -/]
theorem isOpenEmbedding_quotientMk_of_gauge {A S V : Set X} (hV : IsOpen V) {γ : X → G}
    (hγ : ContinuousOn γ (V ∩ A)) (hγS : ∀ y ∈ V ∩ A, γ y • y ∈ S)
    (hone : ∀ y ∈ V ∩ S ∩ A, γ y = 1 ∧ ∀ g : G, g • y ∈ V ∩ S → g = 1)
    {π : E → X} (hπ : Continuous π) (hπG : ∀ (g : G) (e : E), π (g • e) = g • π e)
    {𝓔 : Set (orbitRel.Quotient G E)} (h𝓔 : ∀ e : E, Quotient.mk _ e ∈ 𝓔 → π e ∈ A) :
    IsOpenEmbedding fun e : {e : E | Quotient.mk (orbitRel G E) e ∈ 𝓔 ∧ π e ∈ V ∩ S} ↦
      (⟨Quotient.mk (orbitRel G E) e, e.property.1⟩ : 𝓔) := by
  refine .of_continuous_injective_isOpenMap
    ((continuous_quot_mk.comp continuous_subtypeVal).subtype_mk _) ?_ ?_
  · rintro ⟨e, he𝓔, he⟩ ⟨e', he'𝓔, he'⟩ hee'
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp
      (orbitRel_apply.mp (Quotient.exact (congrArg Subtype.val hee')))
    have hg : g = 1 := (hone _ ⟨he', h𝓔 _ he'𝓔⟩).2 g (by rwa [← hπG])
    simp [hg]
  · rintro _ ⟨t, ht, rfl⟩
    -- The orbits through `t` are those through the points `e` with `γ (π e) • e` in `t`.
    set B : Set E := Quotient.mk (orbitRel G E) ⁻¹' 𝓔
    have hγB : ContinuousOn (fun e : B ↦ γ (π e) • (e : E)) {e : B | π e ∈ V} :=
      (hγ.comp (hπ.comp continuous_subtypeVal).continuousOn fun e he ↦ ⟨he, h𝓔 _ e.property⟩).smul
        continuous_subtypeVal.continuousOn
    have hVB : IsOpen {e : B | π e ∈ V} := hV.preimage (hπ.comp continuous_subtypeVal)
    have hopen := hγB.isOpen_inter_preimage hVB (ht.inter (hV.preimage hπ))
    have hmap :=
      (isOpenQuotientMap_quotientMk (Γ := G) (T := E)).isOpenMap.restrictPreimage 𝓔 _ hopen
    convert hmap using 1
    ext q
    constructor
    · rintro ⟨⟨e, he𝓔, he⟩, het, rfl⟩
      refine ⟨⟨e, he𝓔⟩, ⟨he.1, ?_⟩, rfl⟩
      simpa [(hone _ ⟨he, h𝓔 _ he𝓔⟩).1] using And.intro het he.1
    · rintro ⟨⟨e, he𝓔⟩, ⟨heV, het, heV'⟩, rfl⟩
      have hmk : Quotient.mk (orbitRel G E) (γ (π e) • e) = Quotient.mk _ e :=
        Quotient.sound (orbitRel_apply.mpr (mem_orbit e (γ (π e))))
      exact ⟨⟨γ (π e) • e, hmk.symm ▸ he𝓔, heV', hπG _ e ▸ hγS _ ⟨heV, h𝓔 e he𝓔⟩⟩, het,
        Subtype.ext hmk⟩

end MulAction

namespace ProperSMul

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X]
  [ProperSMul G X]

/-- **Slices cut out by a gauge condition chart the orbit space.** Let `G` act properly on `X`, let
`x` be a point of trivial stabilizer, and let `S` be a set, the slice. Suppose that near `x` every
point is moved into `S` by a continuous choice of group element: on a neighbourhood `U` of `x`
there is `γ`, continuous on `U` with `γ x = 1`, such that `γ y • y ∈ S` for `y ∈ U`. Suppose also
that near `1` no element other than `1` moves a point of `S ∩ U` into `S`. Then there is an open
neighbourhood `V ⊆ U` of `x` such that `y ↦ [y]` is an open embedding of `V ∩ S` into the orbit
space `X ⧸ G`. -/
@[to_additive /-- **Slices cut out by a gauge condition chart the orbit space.** Let `G` act
properly on `X`, let `x` be a point of trivial stabilizer, and let `S` be a set, the slice.
Suppose that near `x` every point is moved into `S` by a continuous choice of group element: on a
neighbourhood `U` of `x` there is `γ`, continuous on `U` with `γ x = 0`, such that `γ y +ᵥ y ∈ S`
for `y ∈ U`. Suppose also that near `0` no element other than `0` moves a point of `S ∩ U` into
`S`. Then there is an open neighbourhood `V ⊆ U` of `x` such that `y ↦ [y]` is an open embedding
of `V ∩ S` into the orbit space `X ⧸ G`. -/]
theorem exists_isOpen_isOpenEmbedding_quotientMk_inter {S U : Set X} {x : X}
    (hfree : MulAction.stabilizer G x = ⊥) (hU : U ∈ 𝓝 x) {γ : X → G} (hγ : ContinuousOn γ U)
    (hγx : γ x = 1) (hγS : ∀ y ∈ U, γ y • y ∈ S) {N : Set G} (hN : N ∈ 𝓝 1)
    (huniq : ∀ y ∈ U, ∀ g ∈ N, y ∈ S → g • y ∈ S → g = 1) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      IsOpenEmbedding fun y : ↥(V ∩ S) ↦ Quotient.mk (MulAction.orbitRel G X) (y : X) := by
  obtain ⟨V, hV, hxV, hVU, hone⟩ := exists_isOpen_forall_smul_mem_eq_one hfree (mem_univ x)
    (by rwa [nhdsWithin_univ]) hγ hγx hγS hN huniq
  rw [inter_univ] at hVU
  refine ⟨V, hV, hxV, hVU, ?_⟩
  have h := MulAction.isOpenEmbedding_quotientMk_of_gauge (A := univ) (𝓔 := univ) hV
    (hγ.mono (by simpa using hVU)) (fun y hy ↦ hγS y (hVU hy.1)) hone continuous_id (fun _ _ ↦ rfl)
    fun _ _ ↦ mem_univ _
  -- Remove the trivial conditions `[y] ∈ univ` and `y ∈ univ` from the domain and the codomain.
  let e : ↥(V ∩ S) ≃ₜ {y : X | Quotient.mk (MulAction.orbitRel G X) y ∈ univ ∧ y ∈ V ∩ S} :=
    Homeomorph.setCongr (by simp)
  -- By definition `e` does not change the underlying point.
  have he (y : ↥(V ∩ S)) : (e y : X) = y := rfl
  convert (Homeomorph.Set.univ _).isOpenEmbedding.comp (h.comp e.isOpenEmbedding) using 1
  funext y
  simp [he]

end ProperSMul
