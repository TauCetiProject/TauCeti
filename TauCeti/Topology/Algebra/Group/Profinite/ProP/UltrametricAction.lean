/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Separation.Connected
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence

/-!
# Pro-`p` groups from wild actions on ultrametric groups

An additive action of a group `G` on an ultrametric normed group `M` is called wild here if
`‖g • x - x‖ < ‖x‖` for all `g` and all `x ≠ 0`: no element of `G` changes the leading term of an
element of `M`. This file shows that a compact group with a faithful wild action is pro-`p`, as
soon as multiplication by every other prime preserves the norm of `M`. For a nonarchimedean field
in which `p` has norm less than one, this says that the automorphisms in a profinite group which
act trivially on leading terms form a pro-`p` group. It is used to bound the cohomological
dimension of profinite groups of automorphisms of a nonarchimedean field.

## Main results

* `TauCeti.IsProP.smul_eq_self_of_norm_smul_sub_lt`: a wild action of a pro-`q` group is trivial
  if multiplication by `q` preserves the norm.
* `TauCeti.isProP_of_norm_smul_sub_lt`: a compact group with a faithful wild action is pro-`p` if
  multiplication by every prime `q ≠ p` preserves the norm.
* `TauCeti.wild_kernel_pro_p`: a closed subgroup of a compact group of automorphisms of a
  nonarchimedean field is pro-`p` if its elements act trivially on leading terms.

## References

* P. Scholze, *Étale cohomology of diamonds*, Proposition 21.16 and Lemma 21.17.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] {M : Type*} [NormedAddCommGroup M] [IsUltrametricDist M]
  [DistribMulAction G M]

/-- If a subgroup `U` of finite index moves `x` by less than `δ`, then every element of `G` moves
the sum of `c • x` over representatives `c` of the cosets of `U` by less than `δ`. -/
private theorem norm_smul_sum_out_sub_lt {U : Subgroup G} [Fintype (G ⧸ U)] {x : M} {δ : ℝ}
    (hnorm : ∀ (g : G) (y : M), ‖g • y‖ = ‖y‖) (hU : ∀ u ∈ U, ‖u • x - x‖ < δ) (h : G) :
    ‖h • ∑ c : G ⧸ U, c.out • x - ∑ c : G ⧸ U, c.out • x‖ < δ := by
  have hperm : ∑ c : G ⧸ U, (h • c).out • x = ∑ c : G ⧸ U, c.out • x :=
    Equiv.sum_comp (MulAction.toPerm h) fun c : G ⧸ U ↦ c.out • x
  have hsum : h • ∑ c : G ⧸ U, c.out • x - ∑ c : G ⧸ U, c.out • x =
      ∑ c : G ⧸ U, (h • c.out • x - (h • c).out • x) := by
    rw [Finset.sum_sub_distrib, hperm, Finset.smul_sum]
  obtain ⟨c, -, hc⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    Finset.univ_nonempty fun c : G ⧸ U ↦ h • c.out • x - (h • c).out • x
  have hmem : (h • c).out⁻¹ * (h * c.out) ∈ U := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
  have hc' : h • c.out • x - (h • c).out • x =
      (h • c).out • (((h • c).out⁻¹ * (h * c.out)) • x - x) := by
    simp only [smul_sub, smul_smul, mul_inv_cancel_left]
  rw [hsum]
  refine hc.trans_lt ?_
  rw [hc', hnorm]
  exact hU _ hmem

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Let a pro-`q` group act continuously on an ultrametric normed group on which multiplication
by `q` preserves the norm. If `‖g • x - x‖ < ‖x‖` for all `g` and all `x ≠ 0`, then the action is
trivial. -/
theorem IsProP.smul_eq_self_of_norm_smul_sub_lt [TotallyDisconnectedSpace G] {q : ℕ}
    [Fact q.Prime] (hG : IsProP q G) (hq : ∀ x : M, ‖q • x‖ = ‖x‖)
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
  have hopen : IsOpen {h : G | ‖h • x - x‖ < ‖k • x - x‖} := isOpen_lt hf continuous_const
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen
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
    norm_smul_sum_out_sub_lt hnorm (fun u hu ↦ hU hu) k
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
all `x ≠ 0`, then the group is pro-`p`. -/
theorem isProP_of_norm_smul_sub_lt [FaithfulSMul G M] {p : ℕ}
    (hp : ∀ q : ℕ, q.Prime → q ≠ p → ∀ x : M, ‖q • x‖ = ‖x‖)
    (hcont : ∀ x : M, Continuous fun g : G ↦ g • x)
    (hlt : ∀ (g : G) (x : M), x ≠ 0 → ‖g • x - x‖ < ‖x‖) : IsProP p G := by
  -- `M` is totally disconnected, and `G` embeds continuously into a power of `M`.
  have : TotallyDisconnectedSpace G := ⟨fun t _ ht a ha b hb ↦
    FaithfulSMul.eq_of_smul_eq_smul fun x : M ↦
      (ht.image _ (hcont x).continuousOn).subsingleton
        (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)⟩
  refine isProP_iff.mpr fun U ↦ ?_
  have : Finite (G ⧸ U.toSubgroup) :=
    U.toSubgroup.quotient_finite_of_isOpen U.toOpenSubgroup.isOpen
  refine IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
    fun {q} hq hdvd ↦ ?_)
  by_contra hne
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨S, hS⟩ := exists_isProPSylow q G
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isClosed.isCompact
  have hbot : S = ⊥ := (Subgroup.eq_bot_iff_forall S).mpr fun s hs ↦
    FaithfulSMul.eq_of_smul_eq_smul fun x : M ↦ by
      rw [one_smul]
      exact hS.isProP.smul_eq_self_of_norm_smul_sub_lt (hp q hq hne)
        (fun y ↦ (hcont y).comp continuous_subtypeVal) (fun s ↦ hlt s) ⟨s, hs⟩ x
  apply hS.not_dvd_index U
  rwa [hbot, Subgroup.map_bot, Subgroup.index_bot]

/-- **The wild kernel is pro-`p`.** Let `C` be a nonarchimedean field in which the prime `p` has
norm less than one, for example a field of characteristic `p`. Let a compact group `G` act
faithfully on `C` by field automorphisms, with continuous orbit maps `g ↦ ρ g x`. If a closed
subgroup `P` satisfies `‖ρ g x / x - 1‖ < 1` for all `g ∈ P` and all `x ≠ 0`, then `P` is
pro-`p`. -/
theorem wild_kernel_pro_p {p : ℕ} (hp : p.Prime) {C : Type*} [NormedField C]
    [IsUltrametricDist C] (hpC : ‖(p : C)‖ < 1) (ρ : G →* (C ≃+* C))
    (hρ : Function.Injective ρ) (hcont : ∀ x : C, Continuous fun g : G ↦ ρ g x)
    {P : Subgroup G} (hclosed : IsClosed (P : Set G))
    (hP : ∀ g ∈ P, ∀ x : C, x ≠ 0 → ‖ρ g x / x - 1‖ < 1) : IsProP p P := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp hclosed.isCompact
  let _ : MulSemiringAction P C := MulSemiringAction.compHom C (ρ.comp P.subtype)
  have hsmul (g : P) (x : C) : g • x = ρ g x := rfl
  have : FaithfulSMul P C := ⟨fun {g h} hgh ↦ Subtype.ext (hρ (RingEquiv.ext hgh))⟩
  refine isProP_of_norm_smul_sub_lt (M := C) (fun q hq hne x ↦ ?_) (fun x ↦ ?_) fun g x hx ↦ ?_
  · rw [nsmul_eq_mul, mul_comm]
    exact IsUltrametricDist.norm_mul_natCast_eq_of_coprime hpC
      ((Nat.coprime_primes hp hq).mpr hne.symm) x
  · exact (hcont x).comp continuous_subtypeVal
  · have hmul : g • x - x = (ρ g x / x - 1) * x := by
      rw [hsmul, sub_mul, div_mul_cancel₀ _ hx, one_mul]
    rw [hmul, norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) (hP g g.property x hx)

end TauCeti
