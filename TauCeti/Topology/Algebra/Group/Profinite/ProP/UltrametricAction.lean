/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
public import TauCeti.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Separation.Connected
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Group.Ultra.Action
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Order
import TauCeti.Topology.Connected.TotallyDisconnected

/-!
# Pro-`p` groups from wild actions on ultrametric groups

An additive action of a topological group `G` on an ultrametric normed group `M` is called wild here
if all orbit maps `g ↦ g • x` are continuous and `‖g • x - x‖ < ‖x‖` for all `g` and all `x ≠ 0`: no
element of `G` changes the leading term of an element of `M`. This file shows that a compact group
with a faithful wild action is pro-`p`, as soon as multiplication by every other prime preserves the
norm of `M`. For a nonarchimedean field in which `p` has norm less than one, this says that
automorphisms in a profinite group which act trivially on leading terms form a pro-`p` group. It is
used to bound the cohomological dimension of profinite groups of automorphisms of a nonarchimedean
field.

## Main results

* `TauCeti.IsProP.smul_eq_self_of_norm_smul_sub_lt`: a wild action of a compact pro-`q` group is
  trivial if multiplication by `q` preserves the norm.
* `TauCeti.isProP_of_norm_smul_sub_lt`: a compact group with a faithful wild action is pro-`p` if
  multiplication by every prime `q ≠ p` preserves the norm.
* `TauCeti.isProP_of_norm_map_div_self_sub_one_lt_one`: the wild kernel is pro-`p`. Let a compact
  group act faithfully by automorphisms, with continuous orbit maps, on a nonarchimedean field in
  which the prime `p` has norm less than one. Then a subgroup is pro-`p` if its elements act
  trivially on leading terms.

* `TauCeti.isProP_closedZpowers_of_norm_map_div_self_sub_one_lt_one` and
  `TauCeti.tendsto_pow_pow_apply_of_norm_map_div_self_sub_one_lt_one`: under the same field
  and continuity hypotheses for a compact group, a single element acting trivially on leading
  terms generates a closed pro-`p` subgroup if the action is faithful. Its `p`-power powers
  converge pointwise even without faithfulness.

## References

* P. Scholze, *Étale cohomology of diamonds*, Proposition 21.16 and Lemma 21.17.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] {M : Type*} [NormedAddCommGroup M] [IsUltrametricDist M]
  [DistribMulAction G M]

variable [TopologicalSpace G]

/-- A faithful action by field automorphisms with continuous orbit maps on an ultrametric
normed field forces the acting group to be totally disconnected. -/
private theorem totallyDisconnectedSpace_of_continuous_orbit {C : Type*}
    [NormedField C] [IsUltrametricDist C] (ρ : G →* (C ≃+* C))
    (hρ : Function.Injective ρ) (hcont : ∀ x : C, Continuous fun g : G ↦ ρ g x) :
    TotallyDisconnectedSpace G := by
  let _ : MulSemiringAction G C := MulSemiringAction.compHom C ρ
  have : FaithfulSMul G C := ⟨fun {g h} hgh ↦ hρ (RingEquiv.ext hgh)⟩
  -- The action from compHom is evaluation by ρ.
  exact .of_continuous_smul hcont

variable [IsTopologicalGroup G] [CompactSpace G]

/-- Let a compact pro-`q` group act continuously on an ultrametric normed group on which
multiplication by `q` preserves the norm. If `‖g • x - x‖ < ‖x‖` for all `g` and all `x ≠ 0`, then
the action is trivial. -/
theorem IsProP.smul_eq_self_of_norm_smul_sub_lt {q : ℕ} [Fact q.Prime] (hG : IsProP q G)
    (hq : ∀ x : M, ‖q • x‖ = ‖x‖)
    (hcont : ∀ x : M, Continuous fun g : G ↦ g • x)
    (hlt : ∀ (g : G) (x : M), x ≠ 0 → ‖g • x - x‖ < ‖x‖) (g : G) (x : M) : g • x = x := by
  by_contra hne
  have hnorm (h : G) (y : M) : ‖h • y‖ = ‖y‖ := by
    rcases eq_or_ne y 0 with rfl | hy
    · rw [smul_zero]
    · exact (IsUltrametricDist.norm_eq_of_norm_sub_lt_left
        (norm_sub_rev y (h • y) ▸ hlt h y hy)).symm
  have hqpow (n : ℕ) (y : M) : ‖q ^ n • y‖ = ‖y‖ := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ', mul_smul, hq, ih]
  -- Choose `k` that moves `x` as far as possible, and an open subgroup that moves `x` by less.
  have hf : Continuous fun h : G ↦ ‖h • x - x‖ := ((hcont x).sub continuous_const).norm
  obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  have hmax (h : G) : ‖h • x - x‖ ≤ ‖k • x - x‖ := hk (Set.mem_univ h)
  have hpos : 0 < ‖k • x - x‖ := (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).trans_le (hmax g)
  have hclopen : IsClopen {h : G | ‖h • x - x‖ < ‖k • x - x‖} := by
    have hball : {h : G | ‖h • x - x‖ < ‖k • x - x‖} =
        (fun h : G ↦ h • x - x) ⁻¹' Metric.ball 0 ‖k • x - x‖ := by
      ext h
      simp
    rw [hball]
    exact (IsUltrametricDist.isClopen_ball _ _).preimage ((hcont x).sub continuous_const)
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hclopen
    (by simpa using hpos)
  have : Finite (G ⧸ U.toSubgroup) :=
    U.toSubgroup.quotient_finite_of_isOpen U.toOpenSubgroup.isOpen
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (isProP_iff.mp hG U)
  -- The orbit sum `y` is almost invariant, and it differs from `q ^ n • x` by a small element.
  set y := ∑ c : G ⧸ U.toSubgroup, c.out • x
  have hyx : ‖y - q ^ n • x‖ ≤ ‖k • x - x‖ := by
    have : y - q ^ n • x = ∑ c : G ⧸ U.toSubgroup, (c.out • x - x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hn]
    rw [this]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hpos.le fun c _ ↦ hmax _
  have hky : ‖k • y - y‖ < ‖k • x - x‖ :=
    IsUltrametricDist.norm_smul_sum_out_sub_lt hnorm (fun u hu ↦ hU hu) k
  have hkz : ‖k • (y - q ^ n • x) - (y - q ^ n • x)‖ < ‖k • x - x‖ := by
    rcases eq_or_ne (y - q ^ n • x) 0 with hz | hz
    · rwa [hz, smul_zero, sub_zero, norm_zero]
    · exact (hlt k _ hz).trans_le hyx
  have hsub : q ^ n • (k • x - x) =
      (k • y - y) - (k • (y - q ^ n • x) - (y - q ^ n • x)) := by
    rw [smul_sub k, smul_comm k (q ^ n) x, smul_sub (q ^ n)]
    abel
  have hlast := (IsUltrametricDist.norm_sub_le_max _ _).trans_lt (max_lt hky hkz)
  rw [← hsub, hqpow] at hlast
  exact hlast.false

/-- Let a compact group act faithfully and continuously on an ultrametric normed group on which
multiplication by every prime `q ≠ p` preserves the norm. If `‖g • x - x‖ < ‖x‖` for all `g` and
all `x ≠ 0`, then the group is pro-`p`. Here `p` is a prime. -/
theorem isProP_of_norm_smul_sub_lt [FaithfulSMul G M] {p : ℕ} [Fact p.Prime]
    (hp : ∀ q : ℕ, q.Prime → q ≠ p → ∀ x : M, ‖q • x‖ = ‖x‖)
    (hcont : ∀ x : M, Continuous fun g : G ↦ g • x)
    (hlt : ∀ (g : G) (x : M), x ≠ 0 → ‖g • x - x‖ < ‖x‖) : IsProP p G := by
  have : TotallyDisconnectedSpace G := .of_continuous_smul hcont
  -- For a prime `q ≠ p`, a Sylow pro-`q` subgroup acts trivially, so it is trivial.
  refine isProP_iff_profiniteOrder_apply_eq_zero.mpr fun q hne ↦ ?_
  have : Fact (q : ℕ).Prime := ⟨q.prop⟩
  obtain ⟨S, hS⟩ := exists_isProPSylow q G
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isClosed.isCompact
  refine hS.eq_bot_iff.mp ((Subgroup.eq_bot_iff_forall S).mpr fun s hs ↦
    FaithfulSMul.eq_of_smul_eq_smul fun x : M ↦ ?_)
  rw [one_smul]
  exact hS.isProP.smul_eq_self_of_norm_smul_sub_lt (hp q q.prop hne)
    (fun y ↦ (hcont y).comp continuous_subtypeVal) (fun s ↦ hlt s) ⟨s, hs⟩ x

/-- **The wild kernel is pro-`p`.** Let `C` be a nonarchimedean field in which the prime `p` has
norm less than one, for example a field of characteristic `p`. Let a compact group `G` act
faithfully on `C` by field automorphisms, with continuous orbit maps `g ↦ ρ g x`. If a subgroup
`P` satisfies `‖ρ g x / x - 1‖ < 1` for all `g ∈ P` and all `x ≠ 0`, then `P` is pro-`p`. -/
theorem isProP_of_norm_map_div_self_sub_one_lt_one {p : ℕ} (hp : p.Prime) {C : Type*}
    [NormedField C] [IsUltrametricDist C] (hpC : ‖(p : C)‖ < 1) (ρ : G →* (C ≃+* C))
    (hρ : Function.Injective ρ) (hcont : ∀ x : C, Continuous fun g : G ↦ ρ g x)
    {P : Subgroup G} (hP : ∀ g ∈ P, ∀ x : C, x ≠ 0 → ‖ρ g x / x - 1‖ < 1) : IsProP p P := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : MulSemiringAction G C := MulSemiringAction.compHom C ρ
  -- This is the definition of the action.
  have hsmul (g : G) (x : C) : g • x = ρ g x := rfl
  simp only [← hsmul] at hcont hP
  have : FaithfulSMul G C := ⟨fun {g h} hgh ↦ hρ (RingEquiv.ext hgh)⟩
  have : TotallyDisconnectedSpace G := .of_continuous_smul hcont
  -- Open balls are closed, so the bound extends to the closure of `P`, which is compact.
  rw [← P.isProP_topologicalClosure_iff]
  have hP' (g : G) (hg : g ∈ P.topologicalClosure) (x : C) (hx : x ≠ 0) :
      ‖g • x / x - 1‖ < 1 := by
    have hcl : IsClosed ((fun g : G ↦ g • x / x) ⁻¹' Metric.ball 1 1) :=
      (IsUltrametricDist.isClosed_ball 1 1).preimage ((hcont x).div_const x)
    have hsub : (P : Set G) ⊆ (fun g : G ↦ g • x / x) ⁻¹' Metric.ball 1 1 := fun g hg ↦
      Set.mem_preimage.mpr (mem_ball_iff_norm.mpr (hP g hg x hx))
    exact mem_ball_iff_norm.mp (Set.mem_preimage.mp (closure_minimal hsub hcl hg))
  have : CompactSpace P.topologicalClosure :=
    isCompact_iff_compactSpace.mp P.isClosed_topologicalClosure.isCompact
  refine isProP_of_norm_smul_sub_lt (M := C) (fun q hq hne x ↦ ?_) (fun x ↦ ?_) fun g x hx ↦ ?_
  · rw [nsmul_eq_mul, mul_comm]
    exact IsUltrametricDist.norm_mul_natCast_eq_of_coprime hpC
      ((Nat.coprime_primes hp hq).mpr hne.symm) x
  · exact (hcont x).comp continuous_subtypeVal
  · have hmul : g • x - x = (g • x / x - 1) * x := by
      rw [sub_mul, div_mul_cancel₀ _ hx, one_mul]
    rw [hmul, norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hx)
      (hP' g g.property x hx)

/-- Field automorphisms that preserve the leading term of every nonzero element. -/
private def wildAutomorphisms (C : Type*) [NormedField C] [IsUltrametricDist C] :
    Subgroup (C ≃+* C) where
  carrier := {b | ∀ y : C, y ≠ 0 → ‖b y - y‖ < ‖y‖}
  one_mem' := by
    intro y hy
    rw [RingAut.one_apply, sub_self, norm_zero]
    exact norm_pos_iff.mpr hy
  mul_mem' := by
    intro b c hb hc y hy
    rw [RingAut.mul_apply, ← dist_eq_norm]
    have hcy := hc y hy
    have he := IsUltrametricDist.norm_eq_of_norm_sub_lt_left
      ((norm_sub_rev y (c y)).trans_lt hcy)
    refine (dist_triangle_max (b (c y)) (c y) y).trans_lt ?_
    rw [max_lt_iff, dist_eq_norm, dist_eq_norm]
    refine ⟨?_, hcy⟩
    rw [he]
    exact hb _ ((map_ne_zero _).mpr hy)
  inv_mem' := by
    intro b hb y hy
    rw [RingAut.inv_apply]
    have hby := hb (b.symm y) ((map_ne_zero _).mpr hy)
    rw [RingEquiv.apply_symm_apply] at hby
    have he := IsUltrametricDist.norm_eq_of_norm_sub_lt_left
      ((norm_sub_rev _ _).trans_lt hby)
    rw [norm_sub_rev, ← he]
    exact hby

/-- Let a compact group act faithfully on an ultrametric normed field by field
automorphisms with continuous orbit maps. If the prime `p` has norm less than one
and `g` acts trivially on leading terms, the closed cyclic subgroup of `g` is pro-`p`. -/
theorem isProP_closedZpowers_of_norm_map_div_self_sub_one_lt_one
    {p : ℕ} (hp : p.Prime) {C : Type*}
    [NormedField C] [IsUltrametricDist C] (hpC : ‖(p : C)‖ < 1)
    (ρ : G →* (C ≃+* C)) (hρ : Function.Injective ρ)
    (hcont : ∀ x : C, Continuous fun a : G ↦ ρ a x) (g : G)
    (hg : ∀ x : C, x ≠ 0 → ‖ρ g x / x - 1‖ < 1) :
    IsProP p (closedZpowers g) := by
  have : TotallyDisconnectedSpace G := totallyDisconnectedSpace_of_continuous_orbit ρ hρ hcont
  rw [closedZpowers_def, Subgroup.isProP_topologicalClosure_iff]
  apply isProP_of_norm_map_div_self_sub_one_lt_one hp hpC ρ hρ hcont
  have hz : Subgroup.zpowers g ≤ (wildAutomorphisms C).comap ρ := by
    apply Subgroup.zpowers_le.mpr
    intro x hx
    simpa only [div_sub_one hx, norm_div, div_lt_one (norm_pos_iff.mpr hx)] using hg x hx
  intro a ha x hx
  rw [div_sub_one hx, norm_div, div_lt_one (norm_pos_iff.mpr hx)]
  exact hz ha x hx

open Filter Topology in
/-- In a profinite group, if the closed cyclic subgroup of `g` is pro-`p`,
the powers `g ^ (p ^ n)` converge to the identity. -/
theorem tendsto_pow_pow_of_isProP_closedZpowers [TotallyDisconnectedSpace G]
    {p : ℕ} {g : G} (h : IsProP p (closedZpowers g)) :
    Tendsto (fun n : ℕ ↦ g ^ p ^ n) atTop (𝓝 1) := by
  have : CompactSpace (closedZpowers g) :=
    isCompact_iff_compactSpace.mp (isClosed_closedZpowers g).isCompact
  have hlim := h.tendsto_pow_pow ⟨g, mem_closedZpowers g⟩
  simpa only [Function.comp_def, Subgroup.coe_pow, Subgroup.coe_one] using
    (continuous_subtypeVal.tendsto (1 : closedZpowers g)).comp hlim

open Filter Topology in
/-- Let a compact group act by field automorphisms with continuous orbit maps on an
ultrametric normed field. If the prime `p` has norm less than one and `g` acts trivially
on leading terms, the powers `g ^ (p ^ n)` converge pointwise to the identity. -/
theorem tendsto_pow_pow_apply_of_norm_map_div_self_sub_one_lt_one
    {p : ℕ} (hp : p.Prime) {C : Type*}
    [NormedField C] [IsUltrametricDist C] (hpC : ‖(p : C)‖ < 1)
    (ρ : G →* (C ≃+* C))
    (hcont : ∀ x : C, Continuous fun a : G ↦ ρ a x) (g : G)
    (hg : ∀ x : C, x ≠ 0 → ‖ρ g x / x - 1‖ < 1) (x : C) :
    Tendsto (fun n : ℕ ↦ ρ (g ^ p ^ n) x) atTop (𝓝 x) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmk (a : G) : QuotientGroup.kerLift ρ (QuotientGroup.mk' ρ.ker a) = ρ a :=
    QuotientGroup.kerLift_mk ρ a
  have hc (y : C) : Continuous fun a : G ⧸ ρ.ker ↦ QuotientGroup.kerLift ρ a y := by
    -- The quotient projection is the canonical map for the kernel setoid.
    apply (isQuotientMap_quotient_mk' (s := QuotientGroup.leftRel ρ.ker)).continuous_iff.mpr
    have hcoe (a : G) : QuotientGroup.kerLift ρ
        (@Quotient.mk' G (QuotientGroup.leftRel ρ.ker) a) = ρ a :=
      QuotientGroup.kerLift_mk ρ a
    simpa only [Function.comp_def, hcoe] using hcont y
  have hi := QuotientGroup.kerLift_injective ρ
  have : TotallyDisconnectedSpace (G ⧸ ρ.ker) :=
    totallyDisconnectedSpace_of_continuous_orbit _ hi hc
  have h := isProP_closedZpowers_of_norm_map_div_self_sub_one_lt_one hp hpC
    (QuotientGroup.kerLift ρ) hi hc (QuotientGroup.mk' ρ.ker g) (by
      rw [hmk]
      exact hg)
  simpa only [Function.comp_def, map_one, RingAut.one_apply, ← map_pow (QuotientGroup.mk' ρ.ker),
    hmk] using
    ((hc x).tendsto 1).comp (tendsto_pow_pow_of_isProP_closedZpowers h)

end TauCeti
