/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import TauCeti.Topology.Sym.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.UrysohnsLemma

/-!
# Neighbourhoods in the symmetric power of a pseudometric space

For a pseudometric space `α`, two unordered `n`-tuples `s t : Sym α n` are `ε`-close when their
points can be paired off one-to-one with paired points at distance less than `ε`, that is, when
`Multiset.Rel (fun a b ↦ dist a b < ε) s t`. This file shows that these matchings describe the
quotient topology of `Sym α n`: the sets of tuples `ε`-matched to `s` form a basis of the
neighbourhoods of `s` (`Sym.nhds_basis_rel_dist_lt`). Consequently a family of tuples converges
to `s` exactly when, for every `ε > 0`, its members are eventually `ε`-matched to `s`
(`Sym.tendsto_nhds_iff_rel_dist_lt`).

This is the form in which convergence of zero divisors is proved: by counting zeros, with
multiplicity, in small discs around the points of the limit divisor. The two descriptions agree
because `Sym.ofFn` is an open quotient map, so the images of the balls of `Fin n → α` form a basis
of neighbourhoods, and an unordered tuple is in the image of the `ε`-ball about `f` exactly when it
is `ε`-matched to `ofFn f` (`Sym.rel_coe_ofFn_iff`). An unordered pair with one point near each of
`a` and `b` is matched to `{a, b}` (`Sym.rel_dist_lt_pair_of_mem`).

A continuous family of unordered pairs over a preconnected set, whose points all lie near one of
two far-apart centres, has one point near each centre as soon as some member has a point near the
first centre and some member has a point near the second (`TauCeti.exists_mem_ball_eq_pair`):
counting the points near the first centre with a continuous cutoff gives a continuous function
with values in `{0, 1, 2}`, hence constant, and the two given members force it to be `1`.
-/

public section

open Filter Topology

namespace Sym

variable {α : Type*} [PseudoMetricSpace α] {n : ℕ}

/-- **Neighbourhoods by matchings.** The unordered tuples whose points can be paired off with
those of `s` at distances less than `ε` form, for `ε > 0`, a basis of the neighbourhoods of `s` in
`Sym α n`. -/
theorem nhds_basis_rel_dist_lt (s : Sym α n) :
    (𝓝 s).HasBasis (fun ε : ℝ ↦ 0 < ε)
      fun ε ↦ {t | Multiset.Rel (fun a b ↦ dist a b < ε) (s : Multiset α) t} := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  rw [← isOpenQuotientMap_ofFn.map_nhds_eq f]
  refine (Metric.nhds_basis_ball.map ofFn).congr (fun _ ↦ Iff.rfl) fun ε hε ↦ ?_
  ext t
  simp only [Set.mem_image, Metric.mem_ball, Set.mem_ofPred_eq, rel_coe_ofFn_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, rfl, fun i ↦ by rw [dist_comm]; exact (dist_pi_lt_iff hε).1 hg i⟩
  · rintro ⟨g, rfl, hg⟩
    exact ⟨g, (dist_pi_lt_iff hε).2 fun i ↦ by rw [dist_comm]; exact hg i, rfl⟩

/-- **Convergence by matchings.** A family of unordered tuples tends to `s` exactly when, for
every `ε > 0`, its members are eventually matched to `s` with paired points at distance less than
`ε`. -/
theorem tendsto_nhds_iff_rel_dist_lt {ι : Type*} {l : Filter ι} {t : ι → Sym α n} {s : Sym α n} :
    Tendsto t l (𝓝 s) ↔
      ∀ ε > 0, ∀ᶠ i in l, Multiset.Rel (fun a b ↦ dist a b < ε) (s : Multiset α) (t i) :=
  (nhds_basis_rel_dist_lt s).tendsto_right_iff

/-- **Matching an unordered pair.** If an unordered pair `s` contains two distinct points, one
within `ε` of `a` and the other within `ε` of `b`, then the pair `{a, b}` is `ε`-matched to `s`. -/
theorem rel_dist_lt_pair_of_mem {s : Sym α 2} {a b x y : α} {ε : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≠ y) (hax : dist a x < ε) (hby : dist b y < ε) :
    Multiset.Rel (fun c d ↦ dist c d < ε) {a, b} (s : Multiset α) := by
  obtain ⟨c, d, hcd⟩ : ∃ c d : α, (s : Multiset α) = {c, d} := Multiset.card_eq_two.1 s.property
  rw [← Sym.mem_coe, hcd] at hx hy
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
  rw [hcd]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact .cons hax (.cons hby .zero)
  · rw [Multiset.pair_comm a b]
    exact .cons hby (.cons hax .zero)
  · exact absurd rfl hxy

end Sym

namespace TauCeti

open Metric Set

/-- **Counting the points of an unordered pair near two centres.** Let `v` be a continuous family
of unordered pairs over a preconnected set `D`, all of whose points lie within `r` of `p₁` or of
`p₂`, where `2 r < dist p₁ p₂`. If some `v z₁` has a point within `r` of `p₁` and some `v z₂` has
a point within `r` of `p₂`, then every `v z` has one point within `r` of each centre. -/
theorem exists_mem_ball_eq_pair {β α : Type*} [TopologicalSpace β] [PseudoMetricSpace α]
    {D : Set β} (hD : IsPreconnected D) {v : β → Sym α 2} (hv : ContinuousOn v D) {p₁ p₂ : α}
    {r : ℝ} (h2 : 2 * r < dist p₁ p₂)
    (hvD : ∀ z ∈ D, ∀ w ∈ v z, w ∈ ball p₁ r ∪ ball p₂ r) {z₁ z₂ : β} (hz₁ : z₁ ∈ D)
    (hz₂ : z₂ ∈ D) {w₁ w₂ : α} (hw₁ : w₁ ∈ v z₁) (hw₁r : w₁ ∈ ball p₁ r) (hw₂ : w₂ ∈ v z₂)
    (hw₂r : w₂ ∈ ball p₂ r) :
    ∀ z ∈ D, ∃ a ∈ ball p₁ r, ∃ b ∈ ball p₂ r, (v z : Multiset α) = {a, b} := by
  -- a continuous function equal to `1` near `p₁` and to `0` near `p₂` counts the points near `p₁`
  obtain ⟨g, hg₂, hg₁, hg01⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closedBall (x := p₂) (ε := r)) (isClosed_closedBall (x := p₁) (ε := r))
    (closedBall_disjoint_closedBall (by rw [dist_comm]; linarith))
  replace hg₁ (w : α) (hw : w ∈ ball p₁ r) : g w = 1 := hg₁ (ball_subset_closedBall hw)
  replace hg₂ (w : α) (hw : w ∈ ball p₂ r) : g w = 0 := hg₂ (ball_subset_closedBall hw)
  have hgB (w : α) (hw : w ∈ ball p₁ r ∪ ball p₂ r) : g w = 0 ∨ g w = 1 :=
    hw.elim (fun hw => .inr (hg₁ w hw)) fun hw => .inl (hg₂ w hw)
  have hpair (z : β) : ∃ a b : α, (v z : Multiset α) = {a, b} :=
    Multiset.card_eq_two.1 (v z).property
  have hmem (z : β) {a b : α} (hab : (v z : Multiset α) = {a, b}) : a ∈ v z ∧ b ∈ v z := by
    simp [← Sym.mem_coe, hab]
  set h : β → ℝ := fun z => ((v z : Multiset α).map g).sum
  have hh (z : β) {a b : α} (hab : (v z : Multiset α) = {a, b}) : h z = g a + g b := by
    simp [h, hab]
  -- the count is constant on `D`, with values in `{0, 1, 2}`
  have hmaps : MapsTo h D {0, 1, 2} := fun z hz => by
    obtain ⟨a, b, hab⟩ := hpair z
    rw [hh z hab]
    rcases hgB a (hvD z hz a (hmem z hab).1) with ha | ha <;>
      rcases hgB b (hvD z hz b (hmem z hab).2) with hb | hb <;> norm_num [ha, hb]
  have hconst {z z' : β} (hz : z ∈ D) (hz' : z' ∈ D) : h z = h z' :=
    hD.constant_of_mapsTo (toFinite _).isDiscrete
      ((Sym.continuous_sum_map g.continuous).comp_continuousOn hv) hmaps hz hz'
  -- `w₁` makes it at least `1`, and `w₂` at most `1`
  have hbound (z : β) (w : α) (hw : w ∈ v z) : g w ≤ h z ∧ h z ≤ g w + 1 := by
    obtain ⟨a, b, hab⟩ := hpair z
    rw [← Sym.mem_coe, hab] at hw
    rw [hh z hab]
    have hga := hg01 a
    have hgb := hg01 b
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> constructor <;> linarith [hga.1, hga.2, hgb.1, hgb.2]
  intro z hz
  have h₁ := hg₁ w₁ hw₁r ▸ (hbound z₁ w₁ hw₁).1
  have h₂ := hg₂ w₂ hw₂r ▸ (hbound z₂ w₂ hw₂).2
  obtain ⟨a, b, hab⟩ := hpair z
  have hsum : g a + g b = 1 := by
    rw [← hh z hab, hconst hz hz₁]
    linarith [hconst hz₁ hz₂]
  have ha := hvD z hz a (hmem z hab).1
  have hb := hvD z hz b (hmem z hab).2
  have hne₁ (c : α) (hc : c ∈ ball p₁ r ∪ ball p₂ r) (hgc : g c = 0) : c ∈ ball p₂ r :=
    hc.resolve_left fun hc₁ => by simp [hg₁ c hc₁] at hgc
  have hne₂ (c : α) (hc : c ∈ ball p₁ r ∪ ball p₂ r) (hgc : g c = 1) : c ∈ ball p₁ r :=
    hc.resolve_right fun hc₂ => by simp [hg₂ c hc₂] at hgc
  rcases hgB a ha with hga | hga
  · exact ⟨b, hne₂ b hb (by linarith), a, hne₁ a ha hga, by rw [hab, Multiset.pair_comm]⟩
  · exact ⟨a, hne₂ a ha hga, b, hne₁ b hb (by linarith), hab⟩

end TauCeti
