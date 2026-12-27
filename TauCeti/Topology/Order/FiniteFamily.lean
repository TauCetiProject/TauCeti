/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Data.Fintype.Sort
import TauCeti.Topology.Order.IntermediateValue

/-!
# Locally ordering the distinct values of a finite family

A finite family of functions into a linearly ordered space, each converging along a filter, can
be ordered eventually along that filter by selecting one fixed label for each distinct limit,
provided labels with equal limits eventually coincide. The selected labels then eventually
enumerate all distinct values in strictly increasing order. For a family continuous at a
parameter and the neighborhood filter there, this happens on one common neighborhood. Empty
families are included.

This keeps the original functions, rather than sorting their values independently at each
parameter, so any additional regularity of the functions survives the selection. In particular,
it is useful for turning analytic root labellings with persistent collisions into distinct
ordered root sections.

More simply, functions converging pointwise on a finite set to a function strictly increasing there
are eventually strictly increasing on it (`StrictMonoOn.eventually_of_tendsto`).

Finitely many functions, any two of which are strictly ordered in the same way at every point, can
be listed as a stack strictly increasing at every point
(`TauCeti.exists_strictMono_range_eq_of_pairwise`). Over a preconnected space this applies to
finitely many continuous functions whose values never coincide: their order at one point is their
order everywhere (`TauCeti.exists_strictMono_range_eq`).
-/

public section

open Filter Set Topology

/-- If the functions `f i` converge pointwise on a finite set `s` to a function strictly increasing
on `s`, then eventually `f i` is strictly increasing on `s`. -/
theorem StrictMonoOn.eventually_of_tendsto {ι α β : Type*} [Preorder α] [LinearOrder β]
    [TopologicalSpace β] [OrderClosedTopology β] {l : Filter ι} {f : ι → α → β} {g : α → β}
    {s : Set α} (hg : StrictMonoOn g s) (hs : s.Finite)
    (hf : ∀ a ∈ s, Tendsto (fun i ↦ f i a) l (𝓝 (g a))) : ∀ᶠ i in l, StrictMonoOn (f i) s := by
  filter_upwards [(eventually_all_finite hs).2 fun a ha ↦ (eventually_all_finite hs).2 fun b hb ↦
    eventually_imp_distrib_left.2 fun hab ↦
      (hf a ha).eventually_lt (hf b hb) (hg ha hb hab)] with i hi
  exact fun a ha b hb hab ↦ hi a ha b hb hab

namespace TauCeti

/-- Strictly decreasing tuples on a finite index type form an open subset of the product space. -/
theorem isOpen_setOf_strictAnti {ι Y : Type*} [Finite ι] [Preorder ι] [LinearOrder Y]
    [TopologicalSpace Y] [OrderClosedTopology Y] : IsOpen {d : ι → Y | StrictAnti d} := by
  classical
  have h : {d : ι → Y | StrictAnti d} = ⋂ ij : {p : ι × ι // p.1 < p.2},
      {d | d ij.val.2 < d ij.val.1} := by
    ext d
    simp only [Set.mem_ofPred_eq, mem_iInter]
    exact ⟨fun hd ij ↦ hd ij.property, fun hd i j hij ↦ hd ⟨(i, j), hij⟩⟩
  rw [h]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply _) (continuous_apply _)

/-- A finite family converging along a filter `l`, whose members with equal limits eventually
coincide along `l`, admits a fixed selection of labels whose values eventually enumerate its
range in strictly increasing order. Only pairs with equal limits need an equality hypothesis.
For `l = 𝓝 x₀` and a family continuous at `x₀`, the limits are the central values. -/
theorem exists_eventually_strictMono_range_eq {B Y ι : Type*} [LinearOrder Y]
    [TopologicalSpace Y] [OrderClosedTopology Y] [Finite ι] {f : ι → B → Y} {l : Filter B}
    {a : ι → Y} (hf : ∀ i, Tendsto (f i) l (𝓝 (a i)))
    (heq : ∀ i j, a i = a j → f i =ᶠ[l] f j) :
    ∃ k : ℕ, ∃ e : Fin k ↪ ι, ∀ᶠ x in l,
      StrictMono (fun i ↦ f (e i) x) ∧
        range (fun i ↦ f (e i) x) = range (fun i ↦ f i x) := by
  let := Fintype.ofFinite ι
  -- Label the distinct limits in increasing order, each by one index attaining it.
  let S := Finset.univ.image a
  let v := S.orderEmbOfFin rfl
  have hlabel (i : Fin S.card) : ∃ j, a j = v i := by
    have hi := S.orderEmbOfFin_mem rfl i
    simpa only [S, Finset.mem_image, Finset.mem_univ, true_and] using hi
  choose e he using hlabel
  have hmono : StrictMono (a ∘ e) := by
    simpa only [Function.comp_def, he] using v.strictMono
  have hcover (j : ι) : ∃ i, a (e i) = a j := by
    obtain ⟨i, hi⟩ : a j ∈ range v := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem a (Finset.mem_univ j))
    exact ⟨i, (he i).trans hi⟩
  have hlt : ∀ᶠ x in l, StrictMonoOn (fun i ↦ f (e i) x) univ :=
    (hmono.strictMonoOn univ).eventually_of_tendsto finite_univ fun i _ ↦ hf (e i)
  have hmem : ∀ᶠ x in l, ∀ j, ∃ i, f (e i) x = f j x :=
    eventually_all.2 fun j ↦ (hcover j).elim fun i hi ↦ (heq (e i) j hi).mono fun _ h ↦ ⟨i, h⟩
  refine ⟨S.card, ⟨e, hmono.injective.of_comp⟩, ?_⟩
  filter_upwards [hlt, hmem] with x hx hm
  exact ⟨strictMonoOn_univ.1 hx,
    Subset.antisymm (range_subset_iff.2 fun i ↦ mem_range_self (e i)) (range_subset_iff.2 hm)⟩

/-- A finite set `G` of functions into a preorder, any two of which are strictly ordered in the same
way at every point, can be listed as `θ₀, θ₁, …, θₖ₋₁` with `θ₀ x < θ₁ x < ⋯ < θₖ₋₁ x` at every
point `x`. -/
theorem exists_strictMono_range_eq_of_pairwise {B Y : Type*} [Preorder Y] {G : Set (B → Y)}
    (hG : G.Finite) (h : G.Pairwise fun f g ↦ (∀ x, f x < g x) ∨ ∀ x, g x < f x) :
    ∃ k, ∃ θ : Fin k → B → Y, range θ = G ∧ ∀ x, StrictMono fun i ↦ θ i x := by
  classical
  -- Over an empty base there is a single function, so `G` has at most one member.
  rcases isEmpty_or_nonempty B with hB | ⟨⟨x₀⟩⟩
  · rcases G.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · exact ⟨0, Fin.elim0, by simp, fun x ↦ (hB.false x).elim⟩
    · refine ⟨1, fun _ ↦ g, ?_, fun x ↦ (hB.false x).elim⟩
      ext f
      simp [Subsingleton.elim f g, hg]
  -- Otherwise "smaller at every point" is a strict total order on `G`.
  let r (f g : G) : Prop := ∀ x, f.val x < g.val x
  have : IsStrictTotalOrder G r :=
    { trichotomous f g hfg hgf := by
        by_contra hne
        exact (h f.property g.property (Subtype.coe_injective.ne hne)).elim hfg hgf
      irrefl f hf := (hf x₀).false
      trans f g k hfg hgk x := (hfg x).trans (hgk x) }
  have := hG.fintype
  -- The order is passed explicitly, as `G` also carries the pointwise order of `B → Y`.
  have hlist {α : Type _} [LinearOrder α] [Fintype α] :
      ∃ e : Fin (Fintype.card α) → α, Function.Surjective e ∧ StrictMono e :=
    ⟨monoEquivOfFin α rfl, (monoEquivOfFin α rfl).surjective, (monoEquivOfFin α rfl).strictMono⟩
  obtain ⟨e, he, hmono⟩ := @hlist G (linearOrderOfSTO r) _
  exact ⟨_, fun i ↦ (e i).val, (he.range_comp _).trans Subtype.range_coe,
    fun x i j hij ↦ hmono hij x⟩

/-- On a preconnected space, a finite set `G` of continuous functions into a linear
order, no two of which take the same value at any point, can be listed as `θ₀, θ₁, …, θₖ₋₁`
with `θ₀ x < θ₁ x < ⋯ < θₖ₋₁ x` at every point `x`. -/
theorem exists_strictMono_range_eq {B Y : Type*} [TopologicalSpace B] [PreconnectedSpace B]
    [LinearOrder Y] [TopologicalSpace Y] [OrderClosedTopology Y] {G : Set (B → Y)}
    (hG : G.Finite) (hc : ∀ g ∈ G, Continuous g) (hne : G.Pairwise fun f g ↦ ∀ x, f x ≠ g x) :
    ∃ k, ∃ θ : Fin k → B → Y, range θ = G ∧ ∀ x, StrictMono fun i ↦ θ i x :=
  exists_strictMono_range_eq_of_pairwise hG fun f hf g hg hfg ↦ by
    simpa using isPreconnected_univ.forall_lt_or_forall_lt (hc f hf).continuousOn
      (hc g hg).continuousOn fun x _ ↦ hne hf hg hfg x

end TauCeti
