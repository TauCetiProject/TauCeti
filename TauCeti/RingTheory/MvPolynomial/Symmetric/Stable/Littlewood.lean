/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.VerticalStrip
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Pieri

/-!
# The sum of all Schur functions over the sums with even columns or even rows

Every Young diagram `λ` contains exactly one diagram `μ` with all columns of even length such that
`λ / μ` is a horizontal strip (`YoungDiagram.existsUnique_interlacedBy_forall_even_colLen`). By the
Pieri rule `h_r s_μ = Σ s_λ`, the sum over the `λ` with `λ / μ` a horizontal strip of `r` cells,
multiplying the sum of the Schur functions with columns of even length by `Ω = Σₙ hₙ` therefore
produces every Schur function exactly once:

`Σ_λ s_λ = Ω · Σ_(μ, columns even) s_μ`

in the completion `Λ̂_R`, over every commutative semiring `R`. In degree `n` this is the identity
`Σ_(λ ⊢ n) s_λ = Σ_(r + m = n) h_r · Σ_(μ ⊢ m, columns even) s_μ` in `Λ_R`. In the same way, by
the dual Pieri rule and the unique diagram with all rows of even length below a vertical strip
(`YoungDiagram.existsUnique_isVerticalStrip_forall_even_rowLen`),

`Σ_λ s_λ = (Σₙ eₙ) · Σ_(μ, rows even) s_μ`.

Littlewood's identities express the three sums `Σ_λ s_λ`, `Σ_(μ, rows even) s_μ` and
`Σ_(μ, columns even) s_μ` as plethystic exponentials; in `d` variables they are
`∏ᵢ (1 - xᵢ)⁻¹ ∏_(i<j) (1 - xᵢ xⱼ)⁻¹`, `∏_(i ≤ j) (1 - xᵢ xⱼ)⁻¹` and `∏_(i<j) (1 - xᵢ xⱼ)⁻¹`. The
two identities above relate the first to the other two, since `Ω` and `Σₙ eₙ` become
`∏ᵢ (1 - xᵢ)⁻¹` and `∏ᵢ (1 + xᵢ)` in `d` variables.

## Main results

* `TauCeti.SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableHsymm_mul_sum_forall_even_colLen`,
  `TauCeti.SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableEsymm_mul_sum_forall_even_rowLen`:
  in degree `n`,
  `Σ_(λ ⊢ n) s_λ = Σ_(r + m = n) h_r · Σ_(μ ⊢ m, columns even) s_μ` and
  `Σ_(λ ⊢ n) s_λ = Σ_(r + m = n) e_r · Σ_(μ ⊢ m, rows even) s_μ`.
* `TauCeti.CompletedSymmetricFunction.mk_sum_stableSchur_eq_hsymmSum_mul_mk_sum_forall_even_colLen`,
  `TauCeti.CompletedSymmetricFunction.mk_sum_stableSchur_eq_esymmSum_mul_mk_sum_forall_even_rowLen`:
  in the completion,
  `Σ_λ s_λ = Ω · Σ_(μ, columns even) s_μ` and `Σ_λ s_λ = (Σₙ eₙ) · Σ_(μ, rows even) s_μ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Examples 4 and 5(a)–(b): the identities of Littlewood, Example 5 deriving the
  last two from the first by the Pieri rule.
-/

public section

namespace TauCeti

open Finset _root_.DirectSum YoungDiagram

namespace SymmetricFunction

variable {R : Type*} [CommSemiring R]

open scoped Classical in
/-- **A Pieri-type rule with unique witnesses splits off the sum of all Schur functions.** Suppose
that multiplying `s_ν` by `g_r` gives the sum of the `s_μ` over the diagrams `μ` with
`rel μ ν`, each such `ν` lying inside `μ`, and that every diagram `μ` has exactly one `ν` with
`rel μ ν` and `P ν`. Then `Σ_(μ ⊢ n) s_μ = Σ_(r + m = n) g_r · Σ_(ν ⊢ m, P ν) s_ν`. -/
private theorem sum_of_stableSchur_eq_sum_mul_of_existsUnique
    (rel : YoungDiagram → YoungDiagram → Prop) (P : YoungDiagram → Prop)
    (g : ∀ r, stableSymmetricSubmodule R r)
    (hg : ∀ {m : ℕ} (ν : m.Partition) (r : ℕ),
      (of _ r (g r) * of _ m (stableSchur R ν) : SymmetricFunction R) =
        ∑ μ : (m + r).Partition with rel (ofPartition μ) (ofPartition ν),
          of _ (m + r) (stableSchur R μ))
    (hle : ∀ μ ν, rel μ ν → ν ≤ μ) (hu : ∀ μ, ∃! ν, rel μ ν ∧ P ν) (n : ℕ) :
    ∑ μ : n.Partition, (of _ n (stableSchur R μ) : SymmetricFunction R) =
      ∑ p ∈ antidiagonal n, of _ p.1 (g p.1) *
        ∑ ν : p.2.Partition with P (ofPartition ν), of _ p.2 (stableSchur R ν) := by
  -- Each product is a sum of Schur functions of degree `n`.
  have hg' : ∀ p ∈ antidiagonal n, ∀ ν : p.2.Partition,
      (of _ p.1 (g p.1) * of _ p.2 (stableSchur R ν) : SymmetricFunction R) =
        ∑ μ : n.Partition with rel (ofPartition μ) (ofPartition ν), of _ n (stableSchur R μ) := by
    rintro ⟨r, m⟩ hp ν
    obtain rfl : n = m + r := by rw [mem_antidiagonal] at hp; omega
    exact hg ν r
  -- Exchanging the sums, `s_μ` occurs once for each `ν` with `rel μ ν` and `P ν`.
  have hswap : ∀ p ∈ antidiagonal n,
      (of _ p.1 (g p.1) * ∑ ν : p.2.Partition with P (ofPartition ν),
        of _ p.2 (stableSchur R ν) : SymmetricFunction R) =
        ∑ μ : n.Partition, #{ν : p.2.Partition | rel (ofPartition μ) (ofPartition ν) ∧
          P (ofPartition ν)} • of _ n (stableSchur R μ) := fun p hp => by
    rw [mul_sum, sum_congr rfl fun ν _ => hg' p hp ν]
    rw [sum_comm' (t' := univ)
      (s' := fun μ => {ν : p.2.Partition | rel (ofPartition μ) (ofPartition ν) ∧
        P (ofPartition ν)}) (fun ν μ => by simp [and_comm])]
    exact sum_congr rfl fun μ _ => sum_const _
  rw [sum_congr rfl hswap, sum_comm]
  refine sum_congr rfl fun μ _ => ?_
  rw [← sum_smul, sum_antidiagonal_card_filter_eq_one _ (hu _) fun ν hν => ?_, one_smul]
  rw [← card_ofPartition μ]
  exact card_le_card (cells_subset_iff.mpr (hle _ _ hν.1))

open scoped Classical in
/-- **The sum of the Schur functions of degree `n` over the sums with even columns**:
`Σ_(λ ⊢ n) s_λ = Σ_(r + m = n) h_r · Σ_(μ ⊢ m) s_μ`, the inner sum running over the partitions `μ`
of `m` whose diagram has all its columns of even length. This is the degree-`n` part of
`Σ_λ s_λ = Ω · Σ_(μ, columns even) s_μ`. -/
theorem sum_of_stableSchur_eq_sum_of_stableHsymm_mul_sum_forall_even_colLen (n : ℕ) :
    ∑ μ : n.Partition, (of _ n (stableSchur R μ) : SymmetricFunction R) =
      ∑ p ∈ antidiagonal n, of _ p.1 (stableHsymm R p.1) *
        ∑ ν : p.2.Partition with ∀ j, Even ((ofPartition ν).colLen j),
          of _ p.2 (stableSchur R ν) :=
  sum_of_stableSchur_eq_sum_mul_of_existsUnique InterlacedBy _ (stableHsymm R)
    of_stableHsymm_mul_of_stableSchur (fun _ _ h => h.le)
    existsUnique_interlacedBy_forall_even_colLen n

open scoped Classical in
/-- **The sum of the Schur functions of degree `n` over the sums with even rows**:
`Σ_(λ ⊢ n) s_λ = Σ_(r + m = n) e_r · Σ_(μ ⊢ m) s_μ`, the inner sum running over the partitions `μ`
of `m` whose diagram has all its rows of even length, that is, whose parts are all even. This is
the degree-`n` part of `Σ_λ s_λ = (Σₙ eₙ) · Σ_(μ, rows even) s_μ`. -/
theorem sum_of_stableSchur_eq_sum_of_stableEsymm_mul_sum_forall_even_rowLen (n : ℕ) :
    ∑ μ : n.Partition, (of _ n (stableSchur R μ) : SymmetricFunction R) =
      ∑ p ∈ antidiagonal n, of _ p.1 (stableEsymm R p.1) *
        ∑ ν : p.2.Partition with ∀ i, Even ((ofPartition ν).rowLen i),
          of _ p.2 (stableSchur R ν) :=
  sum_of_stableSchur_eq_sum_mul_of_existsUnique IsVerticalStrip _ (stableEsymm R)
    of_stableEsymm_mul_of_stableSchur (fun _ _ h => h.le)
    existsUnique_isVerticalStrip_forall_even_rowLen n

end SymmetricFunction

namespace CompletedSymmetricFunction

variable {R : Type*} [CommSemiring R]

open scoped Classical in
/-- **The sum of all Schur functions is `Ω` times the sum over the diagrams with even columns**:
`Σ_λ s_λ = Ω · Σ_μ s_μ` in the completion, with `Ω = Σₙ hₙ` and the second sum running over the
partitions `μ` whose diagram has all its columns of even length. -/
theorem mk_sum_stableSchur_eq_hsymmSum_mul_mk_sum_forall_even_colLen :
    mk (fun n => ∑ μ : n.Partition, stableSchur R μ) =
      hsymmSum R * mk (fun n =>
        ∑ ν : n.Partition with ∀ j, Even ((ofPartition ν).colLen j), stableSchur R ν) := by
  rw [hsymmSum_def]
  refine mk_eq_mk_mul_mk fun n => ?_
  simpa only [map_sum] using
    SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableHsymm_mul_sum_forall_even_colLen n

open scoped Classical in
/-- **The sum of all Schur functions is `Σₙ eₙ` times the sum over the diagrams with even rows**:
`Σ_λ s_λ = (Σₙ eₙ) · Σ_μ s_μ` in the completion, the second sum running over the partitions `μ`
whose diagram has all its rows of even length, that is, whose parts are all even. -/
theorem mk_sum_stableSchur_eq_esymmSum_mul_mk_sum_forall_even_rowLen :
    mk (fun n => ∑ μ : n.Partition, stableSchur R μ) =
      esymmSum R * mk (fun n =>
        ∑ ν : n.Partition with ∀ i, Even ((ofPartition ν).rowLen i), stableSchur R ν) := by
  rw [esymmSum_def]
  refine mk_eq_mk_mul_mk fun n => ?_
  simpa only [map_sum] using
    SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableEsymm_mul_sum_forall_even_rowLen n

end CompletedSymmetricFunction

end TauCeti
