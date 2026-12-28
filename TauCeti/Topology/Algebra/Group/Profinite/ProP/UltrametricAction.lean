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
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Separation.Connected
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Group.Ultra.Action
import TauCeti.Analysis.Normed.Field.Ultra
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
norm of `M`. For a nonarchimedean division ring in which `p` has norm less than one, this says that
automorphisms in a profinite group which act trivially on leading terms form a pro-`p` group. It is
used to bound the cohomological dimension of profinite groups of automorphisms of a nonarchimedean
division ring.

## Main results

* `TauCeti.IsProP.smul_eq_self_of_norm_smul_sub_lt`: a wild action of a compact pro-`q` group is
  trivial if multiplication by `q` preserves the norm.
* `TauCeti.isProP_of_norm_smul_sub_lt`: a compact group with a faithful wild action is pro-`p` if
  multiplication by every prime `q ≠ p` preserves the norm.
* `Nat.Prime.isProP_of_norm_map_div_self_sub_one_lt_one`: the wild kernel is pro-`p`. Let a compact
  group act faithfully by automorphisms, with continuous orbit maps, on a nonarchimedean
  division ring in which the prime `p` has norm less than one. Then a subgroup is pro-`p`
  if its elements act trivially on leading terms.

* `Nat.Prime.isProP_closedZpowers_of_norm_map_div_self_sub_one_lt_one` and
  `Nat.Prime.tendsto_pow_pow_apply_of_norm_map_div_self_sub_one_lt_one`: under the same
  division ring and continuity hypotheses, an element with compact cyclic closure acting
  trivially on
  leading terms generates a closed pro-`p` subgroup if the action is faithful. Its `p`-power
  iterates converge pointwise even without faithfulness.

## References

* P. Scholze, *Étale cohomology of diamonds*, Proposition 21.16 and Lemma 21.17.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] {M : Type*} [NormedAddCommGroup M] [IsUltrametricDist M]
  [DistribMulAction G M]

variable [TopologicalSpace G]

variable [IsTopologicalGroup G] [CompactSpace G]

/-- Let a compact pro-`q` group act continuously on an ultrametric normed group on which
multiplication by `q` preserves the norm. If `‖g • x - x‖ < ‖x‖` for all `g` and all `x ≠ 0`, then
the action is trivial. -/
theorem IsProP.smul_eq_self_of_norm_smul_sub_lt {q : ℕ} [Fact q.Prime] (hG : IsProP q G)
    (hq : ∀ x : M, ‖q • x‖ = ‖x‖)
    (hcont : ∀ x : M, Continuous fun g : G ↦ g • x)
    (hlt : ∀ (g : G) (x : M), x ≠ 0 → ‖g • x - x‖ < ‖x‖) (g : G) (x : M) : g • x = x := by
  by_contra hne
  have hnorm (h : G) (y : M) : ‖h • y‖ = ‖y‖ :=
    AddMonoidHomClass.norm_apply_of_norm_sub_lt (DistribSMul.toAddMonoidHom M h) (hlt h) y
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

/-- **The wild kernel is pro-`p`.** Let `C` be a nonarchimedean division ring in which the prime `p`
has norm less than one, for example a division ring of characteristic `p`. Let a compact group
`G` act faithfully on `C` by division ring automorphisms, with continuous orbit maps `g ↦ ρ g x`.
If a subgroup `P` satisfies `‖ρ g x / x - 1‖ < 1` for all `g ∈ P` and all `x ≠ 0`,
then `P` is pro-`p`. -/
theorem _root_.Nat.Prime.isProP_of_norm_map_div_self_sub_one_lt_one
    {p : ℕ} (hp : p.Prime) {C : Type*}
    [NormedDivisionRing C] (hpC : ‖(p : C)‖ < 1) (ρ : G →* (C ≃+* C))
    (hρ : Function.Injective ρ) (hcont : ∀ x : C, Continuous fun g : G ↦ ρ g x)
    {P : Subgroup G} (hP : ∀ g ∈ P, ∀ x : C, x ≠ 0 → ‖ρ g x / x - 1‖ < 1) : IsProP p P := by
  have : IsUltrametricDist C :=
    IsUltrametricDist.isUltrametricDist_of_norm_natCast_le_one hp.one_lt hpC.le
  have : Fact p.Prime := ⟨hp⟩
  have : TotallyDisconnectedSpace G := .of_injective_continuous_apply
    (fun g x ↦ ρ g x) (DFunLike.coe_injective.comp hρ) hcont
  let _ : MulSemiringAction G C := MulSemiringAction.compHom C ρ
  -- This is the definition of the action.
  have hsmul (g : P.topologicalClosure) (x : C) : g • x = ρ (g : G) x := rfl
  have : FaithfulSMul G C := ⟨fun {g h} hgh ↦ (DFunLike.coe_injective.comp hρ) (funext hgh)⟩
  -- Open balls are closed, so the bound extends to the closure of `P`, which is compact.
  rw [← P.isProP_topologicalClosure_iff]
  have hP' (g : G) (hg : g ∈ P.topologicalClosure) (x : C) (hx : x ≠ 0) :
      ‖ρ g x / x - 1‖ < 1 := by
    have hsub : Set.MapsTo (fun g : G ↦ ρ g x / x) P (Metric.ball 1 1) :=
      fun g hg ↦ mem_ball_iff_norm.mpr (hP g hg x hx)
    exact mem_ball_iff_norm.mp
      (hsub.closure_left ((hcont x).div_const x) (IsUltrametricDist.isClosed_ball 1 1) hg)
  have : CompactSpace P.topologicalClosure :=
    isCompact_iff_compactSpace.mp P.isClosed_topologicalClosure.isCompact
  refine isProP_of_norm_smul_sub_lt (M := C) (fun q hq hne x ↦ ?_) (fun x ↦ ?_) fun g x hx ↦ ?_
  · rw [nsmul_eq_mul, (Nat.cast_commute q x).eq]
    exact IsUltrametricDist.norm_mul_natCast_eq_of_coprime hpC
      ((Nat.coprime_primes hp hq).mpr hne.symm) x
  · simp only [hsmul]
    exact (hcont x).comp continuous_subtypeVal
  · rw [hsmul]
    exact mem_wildAutomorphisms_iff.mp
      (mem_wildAutomorphisms_iff_norm_div_sub_one_lt_one.mpr (hP' g g.property)) x hx

omit [CompactSpace G] in
/-- Let a group act faithfully on an ultrametric normed division ring with continuous orbit maps.
If the prime `p` has norm less than one and `g` acts trivially on leading terms, its
compact closed cyclic subgroup is pro-`p`. -/
theorem _root_.Nat.Prime.isProP_closedZpowers_of_norm_map_div_self_sub_one_lt_one
    {p : ℕ} (hp : p.Prime) {C : Type*}
    [NormedDivisionRing C] (hpC : ‖(p : C)‖ < 1)
    (ρ : G →* (C ≃+* C)) (hρ : Function.Injective ρ)
    (hcont : ∀ x : C, Continuous fun a : G ↦ ρ a x) (g : G)
    (hc : IsCompact (closedZpowers g : Set G))
    (hg : ∀ x : C, x ≠ 0 → ‖ρ g x / x - 1‖ < 1) :
    IsProP p (closedZpowers g) := by
  have : IsUltrametricDist C :=
    IsUltrametricDist.isUltrametricDist_of_norm_natCast_le_one hp.one_lt hpC.le
  let H := closedZpowers g
  let a : H := ⟨g, mem_closedZpowers g⟩
  let σ := ρ.comp H.subtype
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc
  have hi : Function.Injective σ := fun _ _ h ↦ Subtype.ext (hρ h)
  have he : ∀ x : C, Continuous fun b : H ↦ σ b x :=
    fun x ↦ (hcont x).comp continuous_subtypeVal
  have : TotallyDisconnectedSpace H := .of_injective_continuous_apply
    (fun b x ↦ σ b x) (DFunLike.coe_injective.comp hi) he
  have hz : Subgroup.zpowers a ≤ (wildAutomorphisms C).comap σ :=
    Subgroup.zpowers_le.mpr (mem_wildAutomorphisms_iff_norm_div_sub_one_lt_one.mpr hg)
  have hP : IsProP p (Subgroup.zpowers a) :=
    hp.isProP_of_norm_map_div_self_sub_one_lt_one hpC σ hi he fun b hb ↦
      mem_wildAutomorphisms_iff_norm_div_sub_one_lt_one.mp (hz hb)
  have htop : IsProP p (⊤ : Subgroup H) := by
    rw [← topologicallyGenerates_closedZpowers g]
    exact hP.topologicalClosure
  exact htop.of_equiv Subgroup.topContinuousMulEquiv

omit [CompactSpace G] in
open Filter Topology in
/-- Let a group act by division ring automorphisms with continuous orbit maps on an ultrametric
normed division ring. If the prime `p` has norm less than one and `g` acts trivially on leading
terms with compact cyclic closure, the powers `g ^ (p ^ n)` converge pointwise to the identity. -/
theorem _root_.Nat.Prime.tendsto_pow_pow_apply_of_norm_map_div_self_sub_one_lt_one
    {p : ℕ} (hp : p.Prime) {C : Type*}
    [NormedDivisionRing C] (hpC : ‖(p : C)‖ < 1)
    (ρ : G →* (C ≃+* C))
    (hcont : ∀ x : C, Continuous fun a : G ↦ ρ a x) (g : G)
    (hc : IsCompact (closedZpowers g : Set G))
    (hg : ∀ x : C, x ≠ 0 → ‖ρ g x / x - 1‖ < 1) (x : C) :
    Tendsto (fun n : ℕ ↦ ρ (g ^ p ^ n) x) atTop (𝓝 x) := by
  have : IsUltrametricDist C :=
    IsUltrametricDist.isUltrametricDist_of_norm_natCast_le_one hp.one_lt hpC.le
  let H := closedZpowers g
  let a : H := ⟨g, mem_closedZpowers g⟩
  let σ := ρ.comp H.subtype
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc
  have hmk (b : H) : QuotientGroup.kerLift σ (QuotientGroup.mk' σ.ker b) = σ b := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.kerLift_mk]
  have hσ (b : H) : σ b = ρ (b : G) := by
    simp [σ]
  have he (y : C) : Continuous fun b : H ⧸ σ.ker ↦ QuotientGroup.kerLift σ b y := by
    apply (QuotientGroup.isQuotientMap_mk σ.ker).continuous_iff.mpr
    simpa only [Function.comp_def, QuotientGroup.kerLift_mk, hσ] using
      (hcont y).comp (continuous_subtypeVal (p := fun g : G ↦ g ∈ H))
  have hi := QuotientGroup.kerLift_injective σ
  have : TotallyDisconnectedSpace (H ⧸ σ.ker) := .of_injective_continuous_apply
    (fun b y ↦ QuotientGroup.kerLift σ b y) (DFunLike.coe_injective.comp hi) he
  let q := QuotientGroup.mk' σ.ker a
  have hq : IsCompact (closedZpowers q : Set (H ⧸ σ.ker)) :=
    (isClosed_closedZpowers q).isCompact
  have h := hp.isProP_closedZpowers_of_norm_map_div_self_sub_one_lt_one hpC
    (QuotientGroup.kerLift σ) hi he (QuotientGroup.mk' σ.ker a) hq (by
      rw [hmk]
      exact hg)
  have ha (n : ℕ) : σ (a ^ n) = ρ (g ^ n) := by
    rw [hσ, Subgroup.coe_pow]
  have hlim := ((he x).tendsto 1).comp (h.tendsto_pow_pow_of_mem hq (mem_closedZpowers q))
  rw [map_one, RingAut.one_apply] at hlim
  have heq (n : ℕ) :
      QuotientGroup.kerLift σ ((QuotientGroup.mk' σ.ker a) ^ p ^ n) x = ρ (g ^ p ^ n) x := by
    rw [map_pow, hmk, ← map_pow, ha]
  exact hlim.congr heq

end TauCeti
