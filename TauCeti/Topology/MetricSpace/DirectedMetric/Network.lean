/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.LeftRightNhds
public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic

/-!
# Directed geodesic networks

The network between two points records all space-time points traversed by geodesics.
Uniqueness concerns paths only on the time interval between the endpoints. Suppose that the times
increase. For the Dirichlet metric the network is precisely the straight segment. For differences of
a real potential, including elapsed time, every path is geodesic and the network fills the open
strip together with the two endpoints.

The vertex set `TauCeti.directedGeodesicNetworkVertices` includes both endpoints. An interior
point is a vertex exactly when two geodesics meet there and differ at every time in some open
interval immediately before or after the meeting. If the time projection is injective on the
network, only the endpoints are vertices. This holds in particular for the Dirichlet metric.

The paths are arbitrary functions of time, as in `TauCeti.IsDirectedGeodesic`. The network of the
reference is the union over continuous geodesics only, so it is contained in this one and can be
smaller.

See D. Dauvergne, *The 27 geodesic networks in the directed landscape*, §1.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*}

/-- The union of the graphs of all directed geodesics from `p` to `q`, including endpoints. The
geodesics need not be continuous. -/
def directedGeodesicNetwork (e : X × ℝ → X × ℝ → EReal) (p q : X × ℝ) : Set (X × ℝ) :=
  {z | z.2 ∈ Icc p.2 q.2 ∧ ∃ γ : ℝ → X, γ p.2 = p.1 ∧ γ q.2 = q.1 ∧
    IsDirectedGeodesic e γ p.2 q.2 ∧ γ z.2 = z.1}

/-- A network point lies on a geodesic joining the prescribed endpoints. -/
@[simp] theorem mem_directedGeodesicNetwork_iff {e : X × ℝ → X × ℝ → EReal}
    {p q z : X × ℝ} :
    z ∈ directedGeodesicNetwork e p q ↔
      z.2 ∈ Icc p.2 q.2 ∧ ∃ γ : ℝ → X, γ p.2 = p.1 ∧ γ q.2 = q.1 ∧
        IsDirectedGeodesic e γ p.2 q.2 ∧ γ z.2 = z.1 :=
  Iff.rfl

/-- A geodesic fills the entire network exactly when every geodesic with the same
endpoints agrees with it throughout the interval. -/
theorem IsDirectedGeodesic.network_eq_graph_iff {e : X × ℝ → X × ℝ → EReal}
    {γ : ℝ → X} {s t : ℝ} (hγ : IsDirectedGeodesic e γ s t) :
    directedGeodesicNetwork e (γ s, s) (γ t, t) = {z | z.2 ∈ Icc s t ∧ γ z.2 = z.1} ↔
      ∀ δ : ℝ → X, δ s = γ s → δ t = γ t → IsDirectedGeodesic e δ s t →
        EqOn δ γ (Icc s t) := by
  constructor
  · intro h δ hs ht hδ r hr
    have hm : (δ r, r) ∈ directedGeodesicNetwork e (γ s, s) (γ t, t) :=
      mem_directedGeodesicNetwork_iff.mpr ⟨hr, δ, hs, ht, hδ, rfl⟩
    rw [h] at hm
    exact hm.2.symm
  · intro h
    ext z
    rw [mem_directedGeodesicNetwork_iff]
    constructor
    · rintro ⟨hr, δ, hs, ht, hδ, hz⟩
      exact ⟨hr, (h δ hs ht hδ hr).symm.trans hz⟩
    · rintro ⟨hr, hz⟩
      exact ⟨hr, γ, rfl, rfl, hγ, hz⟩

/-- If `s < t` and every path joining the endpoints is geodesic, any spatial value is possible
at an interior time.
At the two endpoint times only the prescribed values occur. -/
theorem directedGeodesicNetwork_eq_of_forall {e : X × ℝ → X × ℝ → EReal}
    (x y : X) {s t : ℝ} (hst : s < t)
    (h : ∀ γ : ℝ → X, γ s = x → γ t = y → IsDirectedGeodesic e γ s t) :
    directedGeodesicNetwork e (x, s) (y, t) =
      insert (x, s) (insert (y, t) (univ ×ˢ Ioo s t)) := by
  ext ⟨z, r⟩
  simp only [mem_directedGeodesicNetwork_iff, mem_Icc, mem_insert_iff, mem_prod, mem_Ioo]
  constructor
  · rintro ⟨⟨hs, ht⟩, γ, hx, hy, _, rfl⟩
    rcases hs.eq_or_lt with rfl | hs
    · exact Or.inl (Prod.ext hx rfl)
    rcases ht.eq_or_lt with rfl | ht
    · exact Or.inr (Or.inl (Prod.ext hy rfl))
    exact Or.inr (Or.inr ⟨mem_univ _, hs, ht⟩)
  · let γ (a : ℝ) := if a = s then x else if a = t then y else z
    have hx : γ s = x := by simp [γ]
    have hy : γ t = y := by simp [γ, hst.ne']
    rintro (he | he | ⟨_, hs, ht⟩)
    · cases he
      exact ⟨left_mem_Icc.mpr hst.le, γ, hx, hy, h γ hx hy, hx⟩
    · cases he
      exact ⟨right_mem_Icc.mpr hst.le, γ, hx, hy, h γ hx hy, hy⟩
    · exact ⟨⟨hs.le, ht.le⟩, γ, hx, hy, h γ hx hy, by simp [γ, hs.ne', ht.ne]⟩

/-- The Dirichlet network at distinct times is the straight segment for increasing times
and empty for decreasing times. -/
theorem directedGeodesicNetwork_dirichletMetric (x y : ℝ) {s t : ℝ} (hne : s ≠ t) :
    directedGeodesicNetwork dirichletMetric (x, s) (y, t) =
      {z | z.2 ∈ Icc s t ∧ x + (z.2 - s) / (t - s) * (y - x) = z.1} := by
  obtain hts | hst := hne.symm.lt_or_gt
  · ext z
    simp [Icc_eq_empty_of_lt hts]
  let γ (r : ℝ) := x + (r - s) / (t - s) * (y - x)
  have hs : γ s = x := by simp [γ]
  have ht : γ t = y := by simp [γ, div_self (sub_ne_zero.mpr hst.ne')]
  have hγ : IsDirectedGeodesic dirichletMetric γ s t := by
    rw [isDirectedGeodesic_dirichletMetric_iff hst, hs, ht]
    exact fun _ _ => rfl
  have h := hγ.network_eq_graph_iff.mpr (by
    intro δ h₁ h₂ hδ r hr
    rw [(isDirectedGeodesic_dirichletMetric_iff hst).mp hδ r hr, h₁, h₂, hs, ht])
  rw [hs, ht] at h
  exact h

/-- Vertices of the directed geodesic network graph. Besides the two endpoints, include
each point where two geodesics coincide but are disjoint on an open interval immediately
before or after it. This uses the same unrestricted paths as `directedGeodesicNetwork`
and defines the vertex set even without finiteness of the family of geodesics. -/
def directedGeodesicNetworkVertices (e : X × ℝ → X × ℝ → EReal) (p q : X × ℝ) :
    Set (X × ℝ) :=
  insert p (insert q {z | z.2 ∈ Ioo p.2 q.2 ∧ ∃ γ δ : ℝ → X,
    (γ p.2 = p.1 ∧ γ q.2 = q.1 ∧ IsDirectedGeodesic e γ p.2 q.2 ∧ γ z.2 = z.1) ∧
    (δ p.2 = p.1 ∧ δ q.2 = q.1 ∧ IsDirectedGeodesic e δ p.2 q.2 ∧ δ z.2 = z.1) ∧
    ((∀ᶠ r in 𝓝[<] z.2, γ r ≠ δ r) ∨
      ∀ᶠ r in 𝓝[>] z.2, γ r ≠ δ r)})

/-- A vertex is an endpoint or a meeting of two geodesics that separate on one side. -/
@[simp low] theorem mem_directedGeodesicNetworkVertices_iff {e : X × ℝ → X × ℝ → EReal}
    {p q z : X × ℝ} :
    z ∈ directedGeodesicNetworkVertices e p q ↔ z = p ∨ z = q ∨
      z.2 ∈ Ioo p.2 q.2 ∧ ∃ γ δ : ℝ → X,
      (γ p.2 = p.1 ∧ γ q.2 = q.1 ∧ IsDirectedGeodesic e γ p.2 q.2 ∧ γ z.2 = z.1) ∧
      (δ p.2 = p.1 ∧ δ q.2 = q.1 ∧ IsDirectedGeodesic e δ p.2 q.2 ∧ δ z.2 = z.1) ∧
      ((∀ᶠ r in 𝓝[<] z.2, γ r ≠ δ r) ∨
        ∀ᶠ r in 𝓝[>] z.2, γ r ≠ δ r) := Iff.rfl

/-- The initial point is always a vertex, even when there are no geodesics. -/
@[simp] theorem left_mem_directedGeodesicNetworkVertices (e : X × ℝ → X × ℝ → EReal)
    (p q : X × ℝ) : p ∈ directedGeodesicNetworkVertices e p q :=
  mem_directedGeodesicNetworkVertices_iff.mpr (Or.inl rfl)

/-- The terminal point is always a vertex, even when there are no geodesics. -/
@[simp] theorem right_mem_directedGeodesicNetworkVertices (e : X × ℝ → X × ℝ → EReal)
    (p q : X × ℝ) : q ∈ directedGeodesicNetworkVertices e p q :=
  mem_directedGeodesicNetworkVertices_iff.mpr (Or.inr (Or.inl rfl))

/-- A network with at most one spatial point at each time has only endpoint vertices. -/
theorem directedGeodesicNetworkVertices_eq_pair_of_injOn {e : X × ℝ → X × ℝ → EReal}
    {p q : X × ℝ} (h : InjOn Prod.snd (directedGeodesicNetwork e p q)) :
    directedGeodesicNetworkVertices e p q = {p, q} := by
  ext z
  simp only [mem_directedGeodesicNetworkVertices_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, fun hz ↦ hz.imp_right Or.inl⟩
  rintro (hp | hq | ⟨⟨hs, ht⟩, γ, δ, ⟨ha, hb, hg, _⟩, ⟨hc, hd, hf, _⟩, hsep⟩)
  · exact Or.inl hp
  · exact Or.inr hq
  have he (r : ℝ) (hr : r ∈ Icc p.2 q.2) : γ r = δ r := by
    have hm : (γ r, r) ∈ directedGeodesicNetwork e p q := ⟨hr, γ, ha, hb, hg, rfl⟩
    have hn : (δ r, r) ∈ directedGeodesicNetwork e p q := ⟨hr, δ, hc, hd, hf, rfl⟩
    exact congrArg Prod.fst (h hm hn rfl)
  exfalso
  rcases hsep with hl | hr
  · obtain ⟨r, hne, hr⟩ := (hl.and (Ioo_mem_nhdsLT hs)).exists
    exact hne (he r ⟨hr.1.le, (hr.2.trans ht).le⟩)
  · obtain ⟨r, hne, hl⟩ := (hr.and (Ioo_mem_nhdsGT ht)).exists
    exact hne (he r ⟨(hs.trans hl.1).le, hl.2.le⟩)

/-- The Dirichlet network has no interior vertices. -/
@[simp] theorem directedGeodesicNetworkVertices_dirichletMetric (p q : ℝ × ℝ) :
    directedGeodesicNetworkVertices dirichletMetric p q = {p, q} := by
  apply directedGeodesicNetworkVertices_eq_pair_of_injOn
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy (hst : s = t)
  subst t
  obtain he | he := eq_or_ne p.2 q.2
  · simp only [mem_directedGeodesicNetwork_iff] at hx hy
    obtain ⟨hr, γ, hγ, _, _, rfl⟩ := hx
    obtain ⟨_, δ, hδ, _, _, rfl⟩ := hy
    have hs : s = p.2 := le_antisymm (hr.2.trans_eq he.symm) hr.1
    rw [hs, hγ, hδ]
  rw [← Prod.eta p, ← Prod.eta q, directedGeodesicNetwork_dirichletMetric _ _ he] at hx hy
  exact Prod.ext (hx.2.symm.trans hy.2) rfl

end TauCeti
