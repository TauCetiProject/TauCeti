/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Finiteness
public import TauCeti.RepresentationTheory.Homological.GroupHomology.InfiniteCyclic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.ReducedSchurMultiplier
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Hall

/-!
# Even-degree homology of a group with a subgroup of index two

Let `H` be a finite subgroup of index two in a group `G`. Then `G` has order `2 · |H|`, so by
Cauchy's theorem it contains an element `t` of order two, and the cyclic subgroup `⟨t⟩` has index
`|H|`. Corestriction after transfer to `⟨t⟩` is multiplication by that index
(`TauCeti.groupHomology.transfer_comp_map_subtype_id`), and the integral homology of the cyclic
group `⟨t⟩` vanishes in positive even degrees. So `|H|` kills `Hᵢ(G, ℤ)` for every positive even
`i`. When `|H|` is odd, this group therefore has odd order; when moreover `H` is normal, it is a
normal Hall subgroup and corestriction identifies `Hᵢ(G, ℤ)` with the coinvariants of the
conjugation action of `G` on `Hᵢ(H, ℤ)`: by `TauCeti.groupHomology.coresCoinvariantsEquivRange`
the coinvariants are the part of `Hᵢ(G, ℤ)` killed by powers of `|H|`, which is everything.

In degree two this describes the Schur multiplier `M(G) = H₂(G, ℤ)`: it is `M(H)_G` and has odd
order. Moreover the homological commutator `⟨x, y⟩` of an involution `x` is killed by `2`, hence
vanishes in the odd-order group `M(G)`. So the subgroup `Q_c` killed in Wood's reduced Schur
multiplier `M(G, c) = M(G) / Q_c` is zero for every set `c` of involutions, and `M(G, c) = M(G)`.
This is how the reduced multipliers of dihedral-type marked groups, such as the anti-diagonal
models `G ⋊ C₂` of abelian groups `G` of odd order, reduce to ordinary multipliers.

## Main results

* `Subgroup.index_nsmul_eq_zero_of_isCyclic`: the index of a cyclic subgroup kills
  integral homology in positive even degrees.
* `TauCeti.groupHomology.natCard_nsmul_eq_zero_of_index_eq_two`: for `H` of index two, `|H|`
  kills `Hᵢ(G, ℤ)` for positive even `i`.
* `TauCeti.groupHomology.odd_natCard_groupHomology_of_index_eq_two`: that group has odd order.
* `TauCeti.groupHomology.coresCoinvariantsEquivOfIndexEqTwo`: for normal `H`, corestriction
  identifies the coinvariants `Hᵢ(H, ℤ)_G` with `Hᵢ(G, ℤ)`.
* `TauCeti.groupHomology.commutatorSpan_eq_bot_of_index_eq_two`: `Q_c = 0` for every set `c` of
  involutions of `G`.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen–Lenstra conjecture over function fields, II*, arXiv:1212.0923v1, Example 9.3.2.
* C. Löh, *Group Cohomology*, Theorem 1.7.15 (transfer) and Corollary 1.6.13 (homology of finite
  cyclic groups).
-/

public section

open CategoryTheory _root_.groupHomology

variable {G : Type} [Group G]

namespace Subgroup

open TauCeti.groupHomology

/-- **The index of a cyclic subgroup kills even-degree integral homology**: for a cyclic subgroup
`P` of `G`, `[G : P] • x = 0` for every `x ∈ Hᵢ(G, ℤ)` with `i` positive and even. The transfer
of `x` lands in `Hᵢ(P, ℤ)`, which vanishes. For a subgroup of infinite index the statement is
trivial, as `Subgroup.index` is then `0`. -/
theorem index_nsmul_eq_zero_of_isCyclic (P : Subgroup G) [IsCyclic P] {n : ℕ}
    (hn : Even (n + 1)) (x : groupHomology (Rep.trivial ℤ G ℤ) (n + 1)) :
    P.index • x = 0 := by
  by_cases h : P.index = 0
  · rw [h, zero_nsmul]
  have : P.FiniteIndex := ⟨h⟩
  have : Subsingleton (groupHomology (Rep.res P.subtype (Rep.trivial ℤ G ℤ)) (n + 1)) :=
    subsingleton_groupHomology_trivial_int_of_isCyclic_of_even (G := P) (n + 1) hn
  exact index_nsmul_eq_zero_of_transfer_eq_zero (Subsingleton.elim _ _)

end Subgroup

namespace TauCeti.groupHomology

variable {H : Subgroup G}

/-- For a subgroup `H` of index two, `|H| • x = 0` for every `x ∈ Hᵢ(G, ℤ)` with `i` positive
and even: an element of order two of the group `G` of order `2 · |H|` generates a cyclic subgroup
of index `|H|`. -/
theorem natCard_nsmul_eq_zero_of_index_eq_two (hidx : H.index = 2) {n : ℕ} (hn : Even (n + 1))
    (x : groupHomology (Rep.trivial ℤ G ℤ) (n + 1)) :
    Nat.card H • x = 0 := by
  by_cases h0 : Nat.card H = 0
  · rw [h0, zero_nsmul]
  have hcard : Nat.card G = Nat.card H * 2 := by rw [← H.card_mul_index, hidx]
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact mul_ne_zero h0 two_ne_zero)
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hcard ▸ dvd_mul_left 2 _)
  have hidx' := (Subgroup.zpowers t).card_mul_index
  rw [Nat.card_zpowers, ht, hcard] at hidx'
  rw [show Nat.card H = (Subgroup.zpowers t).index by omega]
  exact (Subgroup.zpowers t).index_nsmul_eq_zero_of_isCyclic hn x

/-- For a subgroup `H` of odd order and index two, the integral homology `Hᵢ(G, ℤ)` has odd order
for every positive even `i`. In degree two: the Schur multiplier of `G` has odd order. -/
theorem odd_natCard_groupHomology_of_index_eq_two (hodd : Odd (Nat.card H)) (hidx : H.index = 2)
    {n : ℕ} (hn : Even (n + 1)) :
    Odd (Nat.card (groupHomology (Rep.trivial ℤ G ℤ) (n + 1))) := by
  have : Finite G := Nat.finite_of_card_ne_zero <| by
    rw [← H.card_mul_index, hidx]
    exact mul_ne_zero hodd.pos.ne' two_ne_zero
  rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  intro h2
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' 2 h2
  have := addOrderOf_dvd_of_nsmul_eq_zero (natCard_nsmul_eq_zero_of_index_eq_two hidx hn x)
  rw [hx] at this
  exact Nat.not_even_iff_odd.2 hodd (even_iff_two_dvd.2 this)

/-- **The reduced multiplier of a group with a subgroup of odd order and index two is the full
multiplier**: for `H` of odd order and index two in `G`, the homological commutators `⟨x, y⟩` of
the involutions `x ∈ c` vanish, so `Q_c = 0` and `M(G, c) = M(G) / Q_c` is `M(G)`. -/
theorem commutatorSpan_eq_bot_of_index_eq_two (hodd : Odd (Nat.card H)) (hidx : H.index = 2)
    {c : Set G} (hc : ∀ x ∈ c, x ^ 2 = 1) : commutatorSpan ℤ c = ⊥ :=
  commutatorSpan_eq_bot_of_coprime (Nat.coprime_two_left.2 hodd) hc
    (natCard_nsmul_eq_zero_of_index_eq_two hidx (n := 1) even_two)

variable [H.Normal]

/-- For a normal subgroup `H` of odd order and index two, corestriction from the coinvariants of
the conjugation action of `G` on `Hᵢ(H, ℤ)` to `Hᵢ(G, ℤ)` is bijective, for every positive even
`i`. -/
theorem coresCoinvariants_bijective_of_index_eq_two (hodd : Odd (Nat.card H))
    (hidx : H.index = 2) {n : ℕ} (hn : Even (n + 1)) :
    Function.Bijective (coresCoinvariants H (Rep.trivial ℤ G ℤ) (n + 1)) :=
  coresCoinvariants_bijective H _ (hidx ▸ Nat.coprime_two_right.2 hodd)
    fun x ↦ ⟨1, by rw [pow_one, natCard_nsmul_eq_zero_of_index_eq_two hidx hn]⟩

/-- **The homology of a group with a normal subgroup of odd order and index two**: corestriction
identifies the coinvariants `Hᵢ(H, ℤ)_G` of the conjugation action with `Hᵢ(G, ℤ)`, for every
positive even `i`. In degree two this identifies the Schur multiplier `M(G)` with `M(H)_G`.

This is an `≃+`: over `ℤ`, the instance `Module ℤ` found for `Representation.Coinvariants` is
`AddCommGroup.toIntModule`, which is not definitionally the module structure the coinvariants
inherit from the representation. The `ℤ`-linear equivalence for the latter is
`TauCeti.groupHomology.coresCoinvariantsEquiv`, which has the same underlying function. -/
noncomputable def coresCoinvariantsEquivOfIndexEqTwo (hodd : Odd (Nat.card H))
    (hidx : H.index = 2) {n : ℕ} (hn : Even (n + 1)) :
    Representation.Coinvariants (conjNormalRepresentation H (Rep.trivial ℤ G ℤ) (n + 1)) ≃+
      groupHomology (Rep.trivial ℤ G ℤ) (n + 1) :=
  AddEquiv.ofBijective (coresCoinvariants H (Rep.trivial ℤ G ℤ) (n + 1)).toAddMonoidHom
    (coresCoinvariants_bijective_of_index_eq_two hodd hidx hn)

/-- `coresCoinvariantsEquivOfIndexEqTwo` is `coresCoinvariants`; it sends the class of `z` to the
corestriction of `z` (`groupHomology.coresCoinvariants_mk`). -/
@[simp]
theorem coe_coresCoinvariantsEquivOfIndexEqTwo (hodd : Odd (Nat.card H)) (hidx : H.index = 2)
    {n : ℕ} (hn : Even (n + 1)) :
    ⇑(coresCoinvariantsEquivOfIndexEqTwo hodd hidx hn) =
      coresCoinvariants H (Rep.trivial ℤ G ℤ) (n + 1) :=
  (rfl)

end TauCeti.groupHomology
