/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic

/-!
# Directed geodesic networks

The network between two points records all space-time points traversed by geodesics.
Uniqueness concerns paths only on the time interval between the endpoints. Suppose that the times
increase. For the Dirichlet metric the network is precisely the straight segment. For differences of
a real potential, including elapsed time, every path is geodesic and the network fills the open
strip together with the two endpoints.

The paths are arbitrary functions of time, as in `TauCeti.IsDirectedGeodesic`. The network of the
reference is the union over continuous geodesics only, so it is contained in this one and can be
smaller.

See D. Dauvergne, *The 27 geodesic networks in the directed landscape*, §1.
-/

public section

open Set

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

end TauCeti
