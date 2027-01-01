/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Domination.Basic
import TauCeti.Algebra.Group.Subgroup.Finite
import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Defect groups of dominated blocks

Let `f : G →* H` be a surjective homomorphism of finite groups, `R` a commutative Artinian ring of
characteristic `p`, `b` a block idempotent of `R[G]` with defect group `D`, and `c` a block (or
nonzero central idempotent) of `R[H]` dominated by `b` (`TauCeti.BlockDominates f b c`, that is
`c π(b) = c`).

Because `b` is a relative trace from `D` to `G`, its image `π(b)` is a relative trace from `f(D)`
to `H` scaled by the index `|ker f : D ⊓ ker f|`
(`Function.Surjective.mapDomainRingHom_relTrace_top`).
Since `c π(b) = c` and `c ≠ 0`, we have `π(b) ≠ 0`, which gives two consequences:

* The index `|ker f : D ⊓ ker f|` is prime to `p`, so `D ⊓ ker f` is a Sylow `p`-subgroup of
  `ker f` (`TauCeti.BlockDominates.exists_sylow_eq_subgroupOf_ker`).
* `c = c π(b)` lies in the relative trace ideal from `f(D)` to `H`, so every `p`-subgroup of `H`
  with nonzero Brauer projection of `c` lies in a conjugate of `f(D)`. In particular, some defect
  group of `c` is contained in `f(D)` (`TauCeti.BlockDominates.exists_isDefectGroup_le_map`,
  Martínez, Theorem 8.5 (i), p. 52).

Combining both gives the defect bound `d(c) + ν_p(|ker f|) ≤ d(b)`
(`TauCeti.BlockDominates.blockDefect_add_factorization_ker_le`) and, when `D ≤ ker f`, the
defect-zero consequence `d(c) = 0` (`TauCeti.BlockDominates.blockDefect_eq_zero_of_le_ker`).

## Main results

* `TauCeti.BlockDominates.exists_sylow_eq_subgroupOf_ker`: if `b` dominates a nonzero `c`, then
  `D ⊓ ker f` is a Sylow `p`-subgroup of `ker f`.
* `TauCeti.BlockDominates.exists_le_conj_map`: any `p`-subgroup `Q ≤ H` with `Br_Q(c) ≠ 0` lies in
  a conjugate of `f(D)`.
* `TauCeti.BlockDominates.exists_isDefectGroup_le_map`: some defect group of `c` lies in `f(D)`.
* `TauCeti.BlockDominates.blockDefect_le_factorization_map`,
  `TauCeti.BlockDominates.blockDefect_add_factorization_ker_le`,
  `TauCeti.BlockDominates.blockDefect_le`: defect bounds under domination.
* `TauCeti.BlockDominates.isDefectGroup_bot_of_le_ker`,
  `TauCeti.BlockDominates.blockDefect_eq_zero_of_le_ker`: when `D ≤ ker f`, `c` has defect zero.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  <https://www.uv.es/jomimar8/pdfs/course%20notes.pdf>, Theorem 8.5 (i), p. 52.
-/

public section

namespace TauCeti

open _root_.MonoidAlgebra
open scoped _root_.MonoidAlgebra Pointwise

section Artinian

variable {R G H : Type*} [CommRing R] [IsArtinianRing R] [Group G] [Finite G] [Group H]
  {p : ℕ} [Fact p.Prime] [CharP R p] {f : G →* H}
  {b : Subalgebra.center R R[G]} {c : Subalgebra.center R R[H]} {D : Subgroup G}

/-- If a block `b` of `R[G]` with defect group `D` dominates a nonzero `c ∈ Z(R[H])`, then
`D ⊓ ker f` is a Sylow `p`-subgroup of `ker f`. -/
theorem BlockDominates.exists_sylow_eq_subgroupOf_ker (h : BlockDominates f b c)
    (hb : IsBlockIdempotent b) (hD : IsDefectGroup R p (b : R[G]) D) (hc : c ≠ 0) :
    ∃ S : Sylow p f.ker, (S : Subgroup f.ker) = D.subgroupOf f.ker :=
  hb.exists_sylow_eq_subgroupOf_ker_of_mapDomain_ne_zero hD (h.mapDomain_ne_zero hc)

/-- If a block `b` of `R[G]` with defect group `D` dominates `c ∈ Z(R[H])` along a surjection `f`,
then every `p`-subgroup `Q ≤ H` with `Br_Q(c) ≠ 0` lies in a conjugate of `f(D)`. -/
theorem BlockDominates.exists_le_conj_map (h : BlockDominates f b c) (hf : Function.Surjective f)
    (hb : IsBlockIdempotent b) (hD : IsDefectGroup R p (b : R[G]) D) {Q : Subgroup H}
    (hQ : IsPGroup p Q) (hQc : brauerProjection Q (c : R[H]) ≠ 0) :
    ∃ y : H, Q ≤ MulAut.conj y • (D.map f) := by
  have : Finite H := Finite.of_surjective f hf
  have hmem :=
    ((TauCeti.isDefectGroup_iff_minimal hb.isPrimitiveIdempotent_conjInvariants).1 hD).prop
  exact exists_le_conj_of_mem_relTraceIdeal (h.mem_relTraceIdeal_map hf hmem) hQ hQc

/-- **Defect groups of dominated blocks** (Martínez, Theorem 8.5 (i), p. 52). If a block `b` of
`R[G]` with defect group `D` dominates a nonzero `c ∈ Z(R[H])` along a surjection `f`, then some
defect group of `c` is contained in `f(D)`. -/
theorem BlockDominates.exists_isDefectGroup_le_map (h : BlockDominates f b c)
    (hf : Function.Surjective f) (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup R p (b : R[G]) D) (hc : c ≠ 0) :
    ∃ E : Subgroup H, IsDefectGroup R p (c : R[H]) E ∧ E ≤ D.map f := by
  obtain ⟨E₀, hE₀⟩ := exists_isDefectGroup p (ZeroMemClass.coe_eq_zero.not.2 hc)
  obtain ⟨y, hy⟩ := h.exists_le_conj_map hf hb hD hE₀.isPGroup hE₀.brauerProjection_ne_zero
  refine ⟨MulAut.conj y⁻¹ • E₀,
    hE₀.conj (mem_conjInvariants_iff.1 (center_le_conjInvariants ⊤ c.property) y⁻¹
      (Subgroup.mem_top _)), ?_⟩
  have := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj y⁻¹).2 hy
  simpa only [map_inv, inv_smul_smul] using this

/-- If a block `b` of `R[G]` with defect group `D` dominates `c ∈ Z(R[H])` along a surjection `f`,
then the defect of `c` is at most the exponent of `p` in `|f(D)|`. -/
theorem BlockDominates.blockDefect_le_factorization_map (h : BlockDominates f b c)
    (hf : Function.Surjective f) (hb : IsBlockIdempotent b) (hD : IsDefectGroup R p (b : R[G]) D) :
    blockDefect p (c : R[H]) ≤ (Nat.card (D.map f)).factorization p := by
  have : Finite H := Finite.of_surjective f hf
  rw [blockDefect_def]
  split_ifs with he
  · have hE := he.choose_spec
    obtain ⟨y, hy⟩ := h.exists_le_conj_map hf hb hD hE.isPGroup hE.brauerProjection_ne_zero
    have hdvd : Nat.card he.choose ∣ Nat.card (D.map f) := by
      simpa only [card_conj_smul_eq] using Subgroup.card_dvd_of_le hy
    exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').2 hdvd p
  · exact Nat.zero_le _

/-- **Defect bound under domination.** If a block `b` of `R[G]` dominates a nonzero `c ∈ Z(R[H])`
along a surjection `f`, then `d(c) + ν_p(|ker f|) ≤ d(b)`. -/
theorem BlockDominates.blockDefect_add_factorization_ker_le (h : BlockDominates f b c)
    (hf : Function.Surjective f) (hb : IsBlockIdempotent b) (hc : c ≠ 0) :
    blockDefect p (c : R[H]) + (Nat.card f.ker).factorization p ≤
      blockDefect p (b : R[G]) := by
  have : Finite H := Finite.of_surjective f hf
  obtain ⟨D, hD⟩ := hb.exists_isDefectGroup p
  obtain ⟨S, hS⟩ := h.exists_sylow_eq_subgroupOf_ker hb hD hc
  have hcard := (f.ker.subgroupOf D).card_mul_index
  rw [← Subgroup.relIndex, Subgroup.relIndex_ker, Subgroup.card_subgroupOf_comm f.ker D,
    ← hS, S.card_eq_multiplicity, hb.card_eq_pow_blockDefect hD] at hcard
  have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hcard
  rw [Nat.factorization_mul (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) Nat.card_pos.ne',
    add_apply, Nat.factorization_pow_self Fact.out,
    Nat.factorization_pow_self Fact.out] at hfac
  have hle := h.blockDefect_le_factorization_map hf hb hD
  omega

/-- If a block `b` of `R[G]` dominates `c ∈ Z(R[H])` along a surjection `f`, then `d(c) ≤ d(b)`. -/
theorem BlockDominates.blockDefect_le (h : BlockDominates f b c) (hf : Function.Surjective f)
    (hb : IsBlockIdempotent b) : blockDefect p (c : R[H]) ≤ blockDefect p (b : R[G]) := by
  by_cases hc : c = 0
  · simp [hc]
  · exact le_trans le_self_add (h.blockDefect_add_factorization_ker_le hf hb hc)

/-- **Defect zero when `D ≤ ker f`.** If a block `b` of `R[G]` with defect group `D ≤ ker f`
dominates a nonzero `c ∈ Z(R[H])` along a surjection `f`, then `1` is a defect group of `c`. -/
theorem BlockDominates.isDefectGroup_bot_of_le_ker (h : BlockDominates f b c)
    (hf : Function.Surjective f) (hb : IsBlockIdempotent b) (hD : IsDefectGroup R p (b : R[G]) D)
    (hc : c ≠ 0) (hDf : D ≤ f.ker) : IsDefectGroup R p (c : R[H]) ⊥ := by
  obtain ⟨E, hE, hED⟩ := h.exists_isDefectGroup_le_map hf hb hD hc
  rw [(Subgroup.map_eq_bot_iff D).2 hDf, le_bot_iff] at hED
  rwa [← hED]

/-- If a block `b` of `R[G]` with defect group `D ≤ ker f` dominates `c ∈ Z(R[H])` along a
surjection `f`, then `c` has defect `0`. -/
theorem BlockDominates.blockDefect_eq_zero_of_le_ker (h : BlockDominates f b c)
    (hf : Function.Surjective f) (hb : IsBlockIdempotent b) (hD : IsDefectGroup R p (b : R[G]) D)
    (hDf : D ≤ f.ker) : blockDefect p (c : R[H]) = 0 := by
  have hle := h.blockDefect_le_factorization_map hf hb hD
  rw [(Subgroup.map_eq_bot_iff D).2 hDf, Nat.card_unique, Nat.factorization_one,
    zero_apply] at hle
  exact Nat.eq_zero_of_le_zero hle

end Artinian

end TauCeti
