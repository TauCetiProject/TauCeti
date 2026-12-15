/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.CohomFp
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Rank
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Torsion
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension

/-!
# Torsion-free abelian profinite groups containing an open pro-`p` subgroup

Let `B` be a commutative profinite group without torsion, and let `U ≤ B` be an open subgroup that
is pro-`p`. Then `B` itself is pro-`p` (`TauCeti.isProP_of_isOpen`): for `b ∈ B` write the index
`[B : U] = pᵏ n` with `p ∤ n`; then `(b ^ pᵏ) ^ n ∈ U`, the `n`-th power map of the pro-`p` group
`U` is bijective since `n` is a unit of `ℤ_[p]`, and torsion-freeness of `B` identifies `b ^ pᵏ`
with the `n`-th root of `(b ^ pᵏ) ^ n` in `U` (`TauCeti.mem_of_pow_mem_of_not_dvd`). So `B ⧸ U` is
a `p`-group, and `B` is an extension of it by `U`.

If moreover `U` is topologically finitely generated, then so is `B`, and `B` is topologically
isomorphic to `ℤ_p ^ d`, where `d` is the topological generator rank of `U`
(`TauCeti.nonempty_continuousMulEquiv_pi_padicInt_of_isOpen`). The rank is read off from the
Frattini quotients: `[B : Bᵖ] = [U : Uᵖ]` because the `p`-th power map of `B` is injective
(`TauCeti.index_powMonoidHom_range_eq_of_finiteIndex`), and these indices are `p ^ d(B)` and
`p ^ d(U)` by Burnside's basis theorem.

The typical application is to the quotient of a commutative profinite group by its finite torsion
subgroup, when an open subgroup is known to be a finitely generated torsion-free pro-`p` group: the
quotient is then `ℤ_p ^ d`, even though the group itself need not be pro-`p`.

## Main results

* `TauCeti.mem_of_pow_mem_of_not_dvd`: in a torsion-free commutative group, a compact pro-`p`
  subgroup contains every element having a power prime to `p` in it.
* `TauCeti.IsProP.nonempty_continuousMulEquiv_pi_padicInt`: a torsion-free topologically finitely
  generated abelian pro-`p` group `A` is topologically isomorphic to `ℤ_p ^ d(A)`.
* `TauCeti.isProP_of_isOpen`: a torsion-free commutative compact group with an open pro-`p`
  subgroup is pro-`p`.
* `TauCeti.nonempty_continuousMulEquiv_pi_padicInt_of_isOpen`: a torsion-free commutative
  profinite group with an open, topologically finitely generated, pro-`p` subgroup `U` is
  topologically isomorphic to `ℤ_p ^ d(U)`.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Sections 2.8 and 4.3.
-/

public section

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]
variable {B : Type*} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
  [IsMulTorsionFree B]

omit [CompactSpace B] in
/-- **Roots prime to `p` in a compact pro-`p` subgroup.** In a torsion-free commutative
topological group, a compact totally disconnected pro-`p` subgroup `U` contains `b` as soon as it
contains `b ^ n` for some `n` prime to `p`: the `n`-th root of `b ^ n` taken in `U` with the
`p`-adic exponent `n⁻¹` is an `n`-th root of `b ^ n` in the whole group, hence is `b`. -/
theorem mem_of_pow_mem_of_not_dvd {U : Subgroup B} [CompactSpace U] [TotallyDisconnectedSpace U]
    (hU : IsProP p U) {b : B} {n : ℕ} (hn : ¬p ∣ n) (hbn : b ^ n ∈ U) : b ∈ U := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  -- `n` is a unit of `ℤ_[p]`, so `c = (b ^ n) ^ n⁻¹` is an `n`-th root of `b ^ n` lying in `U`.
  let v : ℤ_[p]ˣ := (PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
    ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hn))).unit
  set c : U := hU.padicPow ⟨b ^ n, hbn⟩ ↑v⁻¹
  have hc : c ^ n = ⟨b ^ n, hbn⟩ := by
    rw [← hU.padicPow_natCast]
    exact hU.padicPow_inv_padicPow _ v
  have hcb : (c : B) = b :=
    (Commute.all _ _).eq_of_pow_eq_pow hn0 (by rw [← Subgroup.coe_pow, hc])
  exact hcb ▸ c.property

/-- **An open pro-`p` subgroup makes a torsion-free commutative group pro-`p`.** Let `B` be a
commutative compact totally disconnected group without torsion. If an open subgroup `U` is pro-`p`,
then `B ⧸ U` is a `p`-group by `TauCeti.mem_of_pow_mem_of_not_dvd`, and `B`, an extension of it
by `U`, is pro-`p`. Torsion-freeness is needed: `ℤ / 2` is not pro-`3`, although its trivial
subgroup is open and pro-`3`. -/
theorem isProP_of_isOpen [TotallyDisconnectedSpace B] {U : Subgroup B}
    (hUo : IsOpen (U : Set B)) (hU : IsProP p U) : IsProP p B := by
  have : Finite (B ⧸ U) := U.quotient_finite_of_isOpen hUo
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : CompactSpace U :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen U hUo).isCompact
  -- Every class in `B ⧸ U` is killed by the `p`-part `pᵏ` of the index `[B : U] = pᵏ n`.
  have hpg : IsPGroup p (B ⧸ U) := fun g ↦ by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨k, n, hn, hkn⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (Subgroup.FiniteIndex.index_ne_zero (H := U)) p hp.out.ne_one
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    refine mem_of_pow_mem_of_not_dvd hU hn ?_
    rw [← pow_mul, ← hkn]
    exact U.pow_index_mem b
  refine (IsPGroup.isProP hpg).of_ker_isProP (f := QuotientGroup.mk' U)
    QuotientGroup.isOpenMap_coe (QuotientGroup.mk'_surjective U) ?_
  rwa [QuotientGroup.ker_mk']

variable [TotallyDisconnectedSpace B]

/-- **A torsion-free finitely generated abelian pro-`p` group is `ℤ_p ^ d(A)`**, where `d(A)` is
its topological generator rank. This is `TauCeti.IsProP.exists_continuousMulEquiv_pi_padicInt`
with the rank identified: `d(ℤ_p ^ r) = r`. -/
theorem IsProP.nonempty_continuousMulEquiv_pi_padicInt {A : Type*} [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]
    [IsMulTorsionFree A] (hA : IsProP p A) (hfg : IsTopologicallyFinitelyGenerated A) :
    Nonempty (A ≃ₜ* Multiplicative (Fin (topologicalGeneratorRankNat A hfg) → ℤ_[p])) := by
  obtain ⟨r, ⟨e⟩⟩ := hA.exists_continuousMulEquiv_pi_padicInt hfg
  have hr : r = topologicalGeneratorRankNat A hfg := by
    rw [topologicalGeneratorRankNat_congr e hfg,
      topologicalGeneratorRankNat_multiplicative_pi_padicInt, Nat.card_fin]
  exact ⟨hr ▸ e⟩

/-- **A torsion-free commutative profinite group with an open `ℤ_p`-lattice is `ℤ_p ^ d`.** Let
`B` be a commutative profinite group without torsion, and `U` an open subgroup that is pro-`p`
and topologically finitely generated, with `d` topological generators. Then `B` is topologically
isomorphic to `ℤ_p ^ d`. The group `B` is pro-`p` (`TauCeti.isProP_of_isOpen`), and its
Frattini quotient has as many elements as that of `U`, since `[B : Bᵖ] = [U : Uᵖ]`
(`TauCeti.index_powMonoidHom_range_eq_of_finiteIndex`). -/
theorem nonempty_continuousMulEquiv_pi_padicInt_of_isOpen {U : Subgroup B}
    (hUo : IsOpen (U : Set B)) (hU : IsProP p U) (hfg : IsTopologicallyFinitelyGenerated U) :
    Nonempty (B ≃ₜ* Multiplicative (Fin (topologicalGeneratorRankNat U hfg) → ℤ_[p])) := by
  have hB := isProP_of_isOpen hUo hU
  have : Finite (B ⧸ U) := U.quotient_finite_of_isOpen hUo
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : CompactSpace U :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen U hUo).isCompact
  -- `Bᵖ` contains the open subgroup `Uᵖ` of `U`, so it is open, and `B` is finitely generated.
  have hBfg : IsTopologicallyFinitelyGenerated B := by
    refine hB.isTopologicallyFinitelyGenerated_iff_isOpen_proPFrattini.mpr ?_
    have hUΦ := hfg.isOpen_proPFrattini p
    rw [proPFrattini_eq_range_powMonoidHom hp.out] at hUΦ ⊢
    refine Subgroup.isOpen_mono (H₁ := (powMonoidHom p : U →* U).range.map U.subtype) ?_
      (hUo.isOpenMap_subtypeVal _ hUΦ)
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, rfl⟩
  -- Compare ranks: `p ^ d(B) = [B : Bᵖ] = [U : Uᵖ] = p ^ d(U)`.
  have hr : topologicalGeneratorRankNat B hBfg = topologicalGeneratorRankNat U hfg := by
    refine Nat.pow_right_injective hp.out.two_le ?_
    dsimp only
    rw [← hB.natCard_quotient_proPFrattini hBfg, ← hU.natCard_quotient_proPFrattini hfg,
      ← Subgroup.index_eq_card, ← Subgroup.index_eq_card,
      proPFrattini_eq_range_powMonoidHom hp.out, proPFrattini_eq_range_powMonoidHom hp.out,
      index_powMonoidHom_range_eq_of_finiteIndex p U]
  exact hr ▸ hB.nonempty_continuousMulEquiv_pi_padicInt hBfg

end TauCeti
