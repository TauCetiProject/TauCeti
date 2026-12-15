/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.VerticalStrip
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Pieri
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary

/-!
# Littlewood's identities for sums of Schur functions

In `d` variables, the sum of all Schur polynomials, the sum over the diagrams with all columns of
even length and the sum over the diagrams with all rows of even length have product formulas,
Littlewood's identities:

* `Σ_λ s_λ = ∏ᵢ (1 - xᵢ)⁻¹ ∏_(i<j) (1 - xᵢ xⱼ)⁻¹`;
* `Σ_(μ, columns even) s_μ = ∏_(i<j) (1 - xᵢ xⱼ)⁻¹`;
* `Σ_(μ, rows even) s_μ = ∏_(i≤j) (1 - xᵢ xⱼ)⁻¹`.

They are proved here over every commutative ring, first as identities of power series in a variable
`t` recording the degree, for the values at any finite family of elements of a commutative algebra,
and then as identities for the specializations to `d` variables of the three sums in the completion
`Λ̂_R`.

## The argument

*The last two from the first.* Every Young diagram `λ` contains exactly one diagram `μ` with all
columns of even length such that `λ / μ` is a horizontal strip
(`YoungDiagram.existsUnique_interlacedBy_forall_even_colLen`). By the Pieri rule
`h_r s_μ = Σ s_λ`, the sum over the `λ` with `λ / μ` a horizontal strip of `r` cells, multiplying
the sum of the Schur functions with columns of even length by `Ω = Σₙ hₙ` therefore produces every
Schur function exactly once:

`Σ_λ s_λ = Ω · Σ_(μ, columns even) s_μ`

in the completion `Λ̂_R`, over every commutative semiring `R`. In degree `n` this is the identity
`Σ_(λ ⊢ n) s_λ = Σ_(r + m = n) h_r · Σ_(μ ⊢ m, columns even) s_μ` in `Λ_R`. In the same way, by
the dual Pieri rule and the unique diagram with all rows of even length below a vertical strip
(`YoungDiagram.existsUnique_isVerticalStrip_forall_even_rowLen`),

`Σ_λ s_λ = (Σₙ eₙ) · Σ_(μ, rows even) s_μ`.

In `d` variables `Ω` and `Σₙ eₙ` become `∏ᵢ (1 - xᵢ)⁻¹` and `∏ᵢ (1 + xᵢ)`.

*The first identity* is proved by induction on the number of variables. Let `A(x)` be the sum of all
Schur polynomials in `x₁, …, x_d`, and adjoin a variable `y`. By the branching rule, `A(x, y)` is
the sum of `y^|λ/ν| s_ν(x)` over the pairs with `λ / ν` a horizontal strip. The horizontal strips of
`k` cells that can be added to `ν` are as many as those of at most `k` cells that can be removed
from it (`YoungDiagram.natCard_interlacedBy_card_eq_add`), and by the Pieri rule the sum of
`y^|ν/ρ| s_ν(x)` over the pairs with `ν / ρ` a horizontal strip is
`(Σₙ hₙ(x) yⁿ) A(x) = ∏ᵢ (1 - xᵢ y)⁻¹ A(x)`. Hence

`A(x, y) = (1 - y)⁻¹ ∏ᵢ (1 - xᵢ y)⁻¹ A(x)`,

which contributes the factors of the product that involve `y`.

## Main results

* `TauCeti.SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableHsymm_mul_sum_forall_even_colLen`,
  `TauCeti.SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableEsymm_mul_sum_forall_even_rowLen`:
  in degree `n`,
  `Σ_(λ ⊢ n) s_λ = Σ_(r + m = n) h_r · Σ_(μ ⊢ m, columns even) s_μ` and
  `Σ_(λ ⊢ n) s_λ = Σ_(r + m = n) e_r · Σ_(μ ⊢ m, rows even) s_μ`.
* `TauCeti.mk_sum_aeval_schurPoly_mul_prod_one_sub`,
  `TauCeti.mk_sum_aeval_schurPoly_forall_even_colLen_mul_prod_one_sub`,
  `TauCeti.mk_sum_aeval_schurPoly_forall_even_rowLen_mul_prod_one_sub`:
  **Littlewood's identities** for the values at a finite family, the degree recorded by `t`.
* `TauCeti.CompletedSymmetricFunction.mk_sum_stableSchur_eq_hsymmSum_mul_mk_sum_forall_even_colLen`,
  `TauCeti.CompletedSymmetricFunction.mk_sum_stableSchur_eq_esymmSum_mul_mk_sum_forall_even_rowLen`:
  in the completion,
  `Σ_λ s_λ = Ω · Σ_(μ, columns even) s_μ` and `Σ_λ s_λ = (Σₙ eₙ) · Σ_(μ, rows even) s_μ`.
* `TauCeti.CompletedSymmetricFunction.specialization_mk_sum_stableSchur_mul_prod_one_sub`,
  `TauCeti.CompletedSymmetricFunction.specialization_mk_sum_forall_even_colLen_mul_prod_one_sub`,
  `TauCeti.CompletedSymmetricFunction.specialization_mk_sum_forall_even_rowLen_mul_prod_one_sub`:
  **Littlewood's identities in `d` variables**, as power series in `x₀, …, x_(d-1)`.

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
/-- **Summing a Pieri-type rule.** Suppose that multiplying `s_ν` by `g_r` gives the sum of the
`s_μ` over the diagrams `μ` with `rel μ ν`. Then, for `r + m = n`, the product of `g_r` and the sum
of the `s_ν` over the `ν ⊢ m` with `P ν` contains every `s_μ`, `μ ⊢ n`, as many times as there are
`ν ⊢ m` with `rel μ ν` and `P ν`. -/
private theorem mul_sum_of_stableSchur (rel : YoungDiagram → YoungDiagram → Prop)
    (P : YoungDiagram → Prop) (g : ∀ r, stableSymmetricSubmodule R r)
    (hg : ∀ {m : ℕ} (ν : m.Partition) (r : ℕ),
      (of _ r (g r) * of _ m (stableSchur R ν) : SymmetricFunction R) =
        ∑ μ : (m + r).Partition with rel (ofPartition μ) (ofPartition ν),
          of _ (m + r) (stableSchur R μ)) {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ antidiagonal n) :
    (of _ p.1 (g p.1) * ∑ ν : p.2.Partition with P (ofPartition ν),
      of _ p.2 (stableSchur R ν) : SymmetricFunction R) =
      ∑ μ : n.Partition, #{ν : p.2.Partition | rel (ofPartition μ) (ofPartition ν) ∧
        P (ofPartition ν)} • of _ n (stableSchur R μ) := by
  -- Each product is a sum of Schur functions of degree `n`.
  have hg' (ν : p.2.Partition) :
      (of _ p.1 (g p.1) * of _ p.2 (stableSchur R ν) : SymmetricFunction R) =
        ∑ μ : n.Partition with rel (ofPartition μ) (ofPartition ν), of _ n (stableSchur R μ) := by
    obtain ⟨r, m⟩ := p
    obtain rfl : n = m + r := by rw [mem_antidiagonal] at hp; omega
    exact hg ν r
  rw [mul_sum, sum_congr rfl fun ν _ => hg' ν]
  rw [sum_comm' (t' := univ)
    (s' := fun μ => {ν : p.2.Partition | rel (ofPartition μ) (ofPartition ν) ∧
      P (ofPartition ν)}) (fun ν μ => by simp [and_comm])]
  exact sum_congr rfl fun μ _ => sum_const _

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
  -- Exchanging the sums, `s_μ` occurs once for each `ν` with `rel μ ν` and `P ν`.
  rw [sum_congr rfl fun p hp => mul_sum_of_stableSchur rel P g hg hp, sum_comm]
  refine sum_congr rfl fun μ _ => ?_
  rw [← sum_smul, sum_antidiagonal_card_filter_eq_one _ (hu _) fun ν hν => ?_, one_smul]
  rw [← card_ofPartition μ]
  exact card_le_card (cells_subset_iff.mpr (hle _ _ hν.1))

open scoped Classical in
/-- **Adding a horizontal strip to every diagram of size `m`**: summing the Schur functions `s_ν`,
`ν ⊢ m`, each multiplied by the number of `μ ⊢ m + k` with `μ / ν` a horizontal strip, gives
`Σ_(i + j = m, i ≤ k) h_i · Σ_(ρ ⊢ j) s_ρ`. -/
private theorem sum_card_interlacedBy_smul_of_stableSchur (m k : ℕ) :
    ∑ ν : m.Partition, #{μ : (m + k).Partition | InterlacedBy (ofPartition μ) (ofPartition ν)} •
        (of _ m (stableSchur R ν) : SymmetricFunction R) =
      ∑ q ∈ antidiagonal m with q.1 ≤ k,
        of _ q.1 (stableHsymm R q.1) * ∑ ρ : q.2.Partition, of _ q.2 (stableSchur R ρ) := by
  have hq (q : ℕ × ℕ) (hq : q ∈ {q ∈ antidiagonal m | q.1 ≤ k}) :
      (of _ q.1 (stableHsymm R q.1) * ∑ ρ : q.2.Partition, of _ q.2 (stableSchur R ρ) :
        SymmetricFunction R) = ∑ ν : m.Partition,
          #{ρ : q.2.Partition | InterlacedBy (ofPartition ν) (ofPartition ρ)} •
            of _ m (stableSchur R ν) := by
    simpa using mul_sum_of_stableSchur InterlacedBy (fun _ => True) (stableHsymm R)
      of_stableHsymm_mul_of_stableSchur (mem_filter.mp hq).1
  rw [sum_congr rfl hq, sum_comm]
  refine sum_congr rfl fun ν _ => ?_
  rw [← sum_smul, card_filter_interlacedBy_ofPartition_eq_sum]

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

/-! ### Littlewood's identities in a finite alphabet -/

section Finite

open MvPolynomial PowerSeries

variable {σ R S : Type*} [CommSemiring R]

/-- Substituting a family `f`, indexed by a finite type `σ`, for the variables is an algebra
homomorphism from `Λ_R`, with the expected values on Schur functions, on the `hₙ` and on the
`eₙ`. -/
private theorem exists_algHom_of_family [Fintype σ] [DecidableEq σ] [CommSemiring S] [Algebra R S]
    (f : σ → S) :
    ∃ φ : SymmetricFunction R →ₐ[R] S,
      (∀ (n : ℕ) (μ : n.Partition), φ (of _ n (stableSchur R μ)) = aeval f (schurPoly σ R μ)) ∧
      (∀ n, φ (of _ n (stableHsymm R n)) = aeval f (hsymm σ R n)) ∧
      ∀ n, φ (of _ n (stableEsymm R n)) = aeval f (esymm σ R n) := by
  let e := (Fintype.equivFin σ).symm
  refine ⟨(aeval (f ∘ e)).comp (SymmetricFunction.specialization R (Fintype.card σ)),
    fun n μ => ?_, fun n => ?_, fun n => ?_⟩ <;>
  rw [AlgHom.comp_apply, SymmetricFunction.specialization_of, ← aeval_rename]
  · rw [coe_stableSymmetricProj_stableSchur, rename_schurPoly]
  · rw [coe_stableSymmetricProj_stableHsymm, rename_hsymm]
  · rw [coe_stableSymmetricProj_stableEsymm, rename_esymm]

/-- Adjoining a value `y` to the family `x`: the branching rule, the count of the horizontal strips
that can be added, and the Pieri rule give the sum of the Schur polynomials of degree `n` at
`(x, y)` in terms of the same sums at `x`. -/
private theorem sum_aeval_snoc_schurPoly [CommSemiring S] [Algebra R S] {d : ℕ} (x : Fin d → S)
    (y : S) (n : ℕ) :
    ∑ μ : n.Partition, aeval (Fin.snoc x y : Fin (d + 1) → S) (schurPoly (Fin (d + 1)) R μ) =
      ∑ p ∈ antidiagonal n, y ^ p.1 * ∑ q ∈ antidiagonal p.2 with q.1 ≤ p.1,
        aeval x (hsymm (Fin d) R q.1) *
          ∑ ρ : q.2.Partition, aeval x (schurPoly (Fin d) R ρ) := by
  classical
  have hfin (N : ℕ) {m : ℕ} (μ : m.Partition) :
      schurPoly (Fin N) R μ = diagramSchurPoly N R (ofPartition μ) := by
    simpa using schurPoly_fin_toPartition (R := R) N (card_ofPartition μ)
  -- The branching rule, with the interlacing shapes sorted by their size.
  have hbranch (μ : n.Partition) :
      aeval (Fin.snoc x y : Fin (d + 1) → S) (schurPoly (Fin (d + 1)) R μ) =
        ∑ p ∈ antidiagonal n, y ^ p.1 * ∑ ν : p.2.Partition with
          InterlacedBy (ofPartition μ) (ofPartition ν), aeval x (schurPoly (Fin d) R ν) := by
    rw [hfin, aeval_snoc_diagramSchurPoly, card_ofPartition,
      ← sum_antidiagonal_sum_filter_ofPartition_mem (n := n) fun ν hν => by
        rw [← card_ofPartition μ]
        exact card_le_card (cells_subset_iff.mpr (mem_interlacingShapes.mp hν).1.le)]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum, sum_filter, sum_filter]
    refine sum_congr rfl fun ν _ => ?_
    have hp' : n - p.2 = p.1 := by rw [mem_antidiagonal] at hp; omega
    by_cases hν : (ofPartition ν).colLen 0 ≤ d
    · simp only [mem_interlacingShapes, hν, and_true, card_ofPartition, hp', hfin]
    · simp only [hfin, diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hν), map_zero, mul_zero,
        ite_self]
  obtain ⟨φ, hφ, hφh, -⟩ := exists_algHom_of_family (R := R) x
  rw [sum_congr rfl fun μ _ => hbranch μ, sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨k, m⟩ := p
  obtain rfl : n = m + k := by rw [mem_antidiagonal] at hp; omega
  have key := congrArg φ (SymmetricFunction.sum_card_interlacedBy_smul_of_stableSchur (R := R) m k)
  simp only [map_sum, map_mul, map_nsmul, hφ, hφh] at key
  rw [← key, ← mul_sum, sum_comm' (t' := univ)
    (s' := fun ν => {μ : (m + k).Partition | InterlacedBy (ofPartition μ) (ofPartition ν)})
    (fun μ ν => by simp)]
  simp only [sum_const]

/-- The convolution behind `TauCeti.sum_aeval_snoc_schurPoly`, as an identity of power series. -/
private theorem mk_sum_antidiagonal_eq_mk_pow_mul [CommRing S] (y : S) (h a : ℕ → S) :
    PowerSeries.mk (fun n => ∑ p ∈ antidiagonal n, y ^ p.1 *
        ∑ q ∈ antidiagonal p.2 with q.1 ≤ p.1, h q.1 * a q.2) =
      PowerSeries.mk (y ^ ·) * (PowerSeries.expand 2 two_ne_zero
        (PowerSeries.rescale y (PowerSeries.mk h)) * PowerSeries.mk a) := by
  ext n
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_expand,
    PowerSeries.coeff_rescale, ite_mul, zero_mul, ← sum_filter, mul_sum, sum_sigma']
  -- A strip of `k` cells is split into `i` and `k - i` cells, and the degree `m` into `i + j`.
  refine sum_nbij' (fun t => ⟨(t.1.1 - t.2.1, t.1.2 + t.2.1), (2 * t.2.1, t.2.2)⟩)
    (fun t => ⟨(t.1.1 + t.2.1 / 2, t.1.2 - t.2.1 / 2), (t.2.1 / 2, t.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨k, m⟩, i, j⟩ ht
    simp only [mem_sigma, mem_filter, mem_antidiagonal, dvd_mul_right, and_true] at ht ⊢
    omega
  · rintro ⟨⟨k, m⟩, i, j⟩ ht
    simp only [mem_sigma, mem_filter, mem_antidiagonal] at ht ⊢
    omega
  · rintro ⟨⟨k, m⟩, i, j⟩ ht
    simp only [mem_sigma, mem_filter, mem_antidiagonal] at ht
    simp [Nat.sub_add_cancel ht.2.2]
  · rintro ⟨⟨k, m⟩, i, j⟩ ht
    simp only [mem_sigma, mem_filter, mem_antidiagonal] at ht
    obtain ⟨-, hm, i, rfl⟩ := ht
    have hi : m - i + i = m := by omega
    simp [hi]
  · rintro ⟨⟨k, m⟩, i, j⟩ ht
    simp only [mem_sigma, mem_filter, mem_antidiagonal] at ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht.2.2
    simp [pow_add, mul_assoc]

/-- **Littlewood's identity for the sum of all Schur polynomials**, in the alphabet `Fin d`, by
induction on `d`. -/
private theorem mk_sum_aeval_schurPoly_fin_mul_prod [CommRing S] [Algebra R S] {d : ℕ}
    (f : Fin d → S) :
    PowerSeries.mk (fun n => ∑ μ : n.Partition, aeval f (schurPoly (Fin d) R μ)) *
      ((∏ i, (1 - PowerSeries.C (f i) * PowerSeries.X)) *
        ∏ p : Fin d × Fin d with p.1 < p.2,
          (1 - PowerSeries.C (f p.1 * f p.2) * PowerSeries.X ^ 2)) = 1 := by
  induction f using Fin.snocInduction with
  | elim0 =>
    ext n
    cases n with
    | zero => simp
    | succ n =>
      -- A partition of `n + 1` has a part, so its Schur polynomial in no variables vanishes.
      have h0 (μ : (n + 1).Partition) : schurPoly (Fin 0) R μ = 0 :=
        schurPoly_eq_zero_of_card_lt _ <| by
          rw [Fintype.card_fin, Multiset.card_pos]
          exact fun h => n.succ_ne_zero (by simpa [h] using μ.parts_sum.symm)
      simp [h0]
  | @snoc d x y ih =>
    -- The pairs `i < j` in `Fin (d + 1)` are those in `Fin d` and those with `j` the last element.
    have hpairs (g : Fin (d + 1) × Fin (d + 1) → S⟦X⟧) :
        ∏ p : Fin (d + 1) × Fin (d + 1) with p.1 < p.2, g p =
          (∏ p : Fin d × Fin d with p.1 < p.2, g (p.1.castSucc, p.2.castSucc)) *
            ∏ i : Fin d, g (i.castSucc, Fin.last d) := by
      simp [prod_filter, Fintype.prod_prod_type, Fin.prod_univ_castSucc, prod_mul_distrib,
        Fin.castSucc_lt_last, Fin.not_lt.mpr (Fin.le_last _)]
    simp only [sum_aeval_snoc_schurPoly]
    rw [mk_sum_antidiagonal_eq_mk_pow_mul y (fun n => aeval x (hsymm _ R n))
      (fun n => ∑ ρ : n.Partition, aeval x (schurPoly _ R ρ)), hpairs, Fin.prod_univ_castSucc]
    -- The factors with the new variable `y` cancel the geometric series in `y` and the `hₙ`.
    have hy := powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one y
    have hxy := congrArg (fun F => PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale y F))
      (mk_aeval_hsymm_mul_prod_one_sub_C_mul_X (R := R) x)
    simp only [map_mul, map_prod, map_sub, map_one, PowerSeries.expand_X, PowerSeries.expand_C,
      PowerSeries.rescale_X, PowerSeries.rescale_C] at hxy
    simp only [Fin.snoc_castSucc, Fin.snoc_last, map_mul, mul_assoc] at hxy ih ⊢
    calc
      _ = _ := by ring
      _ = 1 := congr($hy * $hxy * $ih).trans (by simp only [mul_one])

variable [Fintype σ] [LinearOrder σ] [CommRing S] [Algebra R S]

/-- **Littlewood's identity for the sum of all Schur polynomials**: for a family `f` indexed by a
finite linear order `σ`, with values in a commutative `R`-algebra,

`Σ_λ s_λ(f) t^|λ| = ∏ᵢ (1 - fᵢ t)⁻¹ ∏_(i<j) (1 - fᵢ fⱼ t²)⁻¹`,

the coefficient of `tⁿ` on the left summing over the partitions `λ` of `n`. -/
theorem mk_sum_aeval_schurPoly_mul_prod_one_sub (f : σ → S) :
    PowerSeries.mk (fun n => ∑ μ : n.Partition, aeval f (schurPoly σ R μ)) *
      ((∏ i, (1 - PowerSeries.C (f i) * PowerSeries.X)) *
        ∏ p : σ × σ with p.1 < p.2,
          (1 - PowerSeries.C (f p.1 * f p.2) * PowerSeries.X ^ 2)) = 1 := by
  -- Number the letters in increasing order.
  let e : Fin (Fintype.card σ) ≃o σ := Fintype.orderIsoFinOfCardEq σ rfl
  have h := mk_sum_aeval_schurPoly_fin_mul_prod (R := R) (f ∘ e.toEquiv)
  simp only [← aeval_rename, rename_schurPoly] at h
  rw [← Equiv.prod_comp e.toEquiv, prod_filter,
    ← Equiv.prod_comp (e.toEquiv.prodCongr e.toEquiv)]
  simpa [prod_filter] using h

open scoped Classical in
/-- **Littlewood's identity for the diagrams with even columns**: for a family `f` indexed by a
finite linear order `σ`, with values in a commutative `R`-algebra,

`Σ_λ s_λ(f) t^|λ| = ∏_(i<j) (1 - fᵢ fⱼ t²)⁻¹`,

the sum running over the partitions `λ` whose diagram has all its columns of even length. -/
theorem mk_sum_aeval_schurPoly_forall_even_colLen_mul_prod_one_sub (f : σ → S) :
    PowerSeries.mk (fun n => ∑ μ : n.Partition with ∀ j, Even ((ofPartition μ).colLen j),
        aeval f (schurPoly σ R μ)) *
      ∏ p : σ × σ with p.1 < p.2,
        (1 - PowerSeries.C (f p.1 * f p.2) * PowerSeries.X ^ 2) = 1 := by
  obtain ⟨φ, hφ, hφh, -⟩ := exists_algHom_of_family (R := R) f
  -- The sum of all Schur polynomials is the sum over even columns times the series of the `hₙ`.
  have hmul : PowerSeries.mk (fun n => ∑ μ : n.Partition, aeval f (schurPoly σ R μ)) =
      PowerSeries.mk (fun n => aeval f (hsymm σ R n)) *
        PowerSeries.mk (fun n => ∑ μ : n.Partition with ∀ j, Even ((ofPartition μ).colLen j),
          aeval f (schurPoly σ R μ)) := by
    ext n
    simpa only [map_sum, map_mul, hφ, hφh, PowerSeries.coeff_mul, PowerSeries.coeff_mk] using
      congrArg φ
        (SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableHsymm_mul_sum_forall_even_colLen n)
  have h := mk_sum_aeval_schurPoly_mul_prod_one_sub (R := R) f
  rwa [hmul, mul_mul_mul_comm, mk_aeval_hsymm_mul_prod_one_sub_C_mul_X, one_mul] at h

open scoped Classical in
/-- **Littlewood's identity for the diagrams with even rows**: for a family `f` indexed by a
finite linear order `σ`, with values in a commutative `R`-algebra,

`Σ_λ s_λ(f) t^|λ| = ∏_(i≤j) (1 - fᵢ fⱼ t²)⁻¹`,

the sum running over the partitions `λ` whose diagram has all its rows of even length, that is,
whose parts are all even. -/
theorem mk_sum_aeval_schurPoly_forall_even_rowLen_mul_prod_one_sub (f : σ → S) :
    PowerSeries.mk (fun n => ∑ μ : n.Partition with ∀ i, Even ((ofPartition μ).rowLen i),
        aeval f (schurPoly σ R μ)) *
      ∏ p : σ × σ with p.1 ≤ p.2,
        (1 - PowerSeries.C (f p.1 * f p.2) * PowerSeries.X ^ 2) = 1 := by
  obtain ⟨φ, hφ, -, hφe⟩ := exists_algHom_of_family (R := R) f
  -- The sum of all Schur polynomials is the sum over even rows times `∏ᵢ (1 + fᵢ t)`.
  have hmul : PowerSeries.mk (fun n => ∑ μ : n.Partition, aeval f (schurPoly σ R μ)) =
      (∏ i, (1 + PowerSeries.C (f i) * PowerSeries.X)) *
        PowerSeries.mk (fun n => ∑ μ : n.Partition with ∀ i, Even ((ofPartition μ).rowLen i),
          aeval f (schurPoly σ R μ)) := by
    rw [← mk_multiset_esymm_eq_prod_one_add_X]
    simp only [← aeval_esymm_eq_multiset_esymm σ R]
    ext n
    simpa only [map_sum, map_mul, hφ, hφe, PowerSeries.coeff_mul, PowerSeries.coeff_mk] using
      congrArg φ
        (SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableEsymm_mul_sum_forall_even_rowLen n)
  have hsq : ∏ i, (1 - PowerSeries.C (f i * f i) * PowerSeries.X ^ 2) =
      (∏ i, (1 + PowerSeries.C (f i) * PowerSeries.X)) *
        ∏ i, (1 - PowerSeries.C (f i) * PowerSeries.X) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [map_mul]; ring
  -- The pairs `i ≤ j` are the pairs `i = j` and the pairs `i < j`.
  have hpairs (g : σ × σ → S⟦X⟧) :
      ∏ p : σ × σ with p.1 ≤ p.2, g p = (∏ i, g (i, i)) * ∏ p : σ × σ with p.1 < p.2, g p := by
    rw [← prod_filter_mul_prod_filter_not _ fun p : σ × σ => p.1 = p.2, filter_filter,
      filter_filter]
    congr 1
    · refine (prod_nbij' (fun i => (i, i)) Prod.fst ?_ ?_ ?_ ?_ fun _ _ => rfl).symm <;> aesop
    · exact prod_congr (filter_congr fun p _ => lt_iff_le_and_ne.symm) fun _ _ => rfl
  have h := mk_sum_aeval_schurPoly_mul_prod_one_sub (R := R) f
  rw [hmul] at h
  rw [hpairs, hsq]
  linear_combination h

end Finite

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

/-! ### Littlewood's identities in `d` variables, for the completion -/

section Specialization

variable {R : Type*} [CommRing R]

/-- An identity in `d` variables follows from the identity in which a variable `t` records the
degree, the value at `x₀ t, …, x_(d-1) t`. -/
private theorem specialization_mk_mul_eq_one {d : ℕ} {a : ∀ n, stableSymmetricSubmodule R n}
    {P : MvPowerSeries (Fin d) R}
    (h : PowerSeries.mk (fun n =>
        MvPolynomial.aeval (R := R) (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) R)
          (stableSymmetricProj R n d (a n) : MvPolynomial (Fin d) R)) *
      MvPowerSeries.homogeneousComponentSeries (Fin d) R P = 1) :
    specialization R d (mk a) * P = 1 := by
  have hX : MvPolynomial.aeval (R := R) (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) R) =
      MvPolynomial.coeToMvPowerSeries.algHom R :=
    MvPolynomial.algHom_ext fun i => by simp
  refine MvPowerSeries.homogeneousComponentSeries_injective ?_
  rw [map_mul, map_one, homogeneousComponentSeries_specialization, ← h, hX]
  simp [SymmetricFunction.specialization_of]

/-- Recording the degree by `t`, the polynomial `1 - xᵢ xⱼ` becomes `1 - xᵢ xⱼ t²`. -/
private theorem homogeneousComponentSeries_one_sub_X_mul_X {d : ℕ} (i j : Fin d) :
    MvPowerSeries.homogeneousComponentSeries (Fin d) R
        (1 - MvPowerSeries.X i * MvPowerSeries.X j) =
      1 - PowerSeries.C (MvPowerSeries.X i * MvPowerSeries.X j) * PowerSeries.X ^ 2 := by
  simp only [map_sub, map_one, map_mul, MvPowerSeries.homogeneousComponentSeries_X]
  ring

/-- **Littlewood's identity for the sum of all Schur functions**: in `d` variables, `Σ_λ s_λ` is the
inverse of `∏ᵢ (1 - xᵢ) ∏_(i<j) (1 - xᵢ xⱼ)`. -/
theorem specialization_mk_sum_stableSchur_mul_prod_one_sub (d : ℕ) :
    specialization R d (mk fun n => ∑ μ : n.Partition, stableSchur R μ) *
      ((∏ i : Fin d, (1 - MvPowerSeries.X i)) *
        ∏ p : Fin d × Fin d with p.1 < p.2, (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2)) =
      1 := by
  have hX (i : Fin d) : MvPowerSeries.homogeneousComponentSeries (Fin d) R (1 - MvPowerSeries.X i) =
      1 - PowerSeries.C (MvPowerSeries.X i) * PowerSeries.X := by
    rw [map_sub, map_one, MvPowerSeries.homogeneousComponentSeries_X]
  refine specialization_mk_mul_eq_one ?_
  rw [map_mul, map_prod, map_prod]
  simp only [map_sum, Submodule.coe_sum, coe_stableSymmetricProj_stableSchur, hX,
    homogeneousComponentSeries_one_sub_X_mul_X]
  exact mk_sum_aeval_schurPoly_mul_prod_one_sub (R := R)
      (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) R)

open scoped Classical in
/-- **Littlewood's identity for the diagrams with even columns**: in `d` variables, the sum
`Σ_λ s_λ` over the partitions `λ` whose diagram has all its columns of even length is the inverse of
`∏_(i<j) (1 - xᵢ xⱼ)`. -/
theorem specialization_mk_sum_forall_even_colLen_mul_prod_one_sub (d : ℕ) :
    specialization R d (mk fun n =>
        ∑ μ : n.Partition with ∀ j, Even ((ofPartition μ).colLen j), stableSchur R μ) *
      ∏ p : Fin d × Fin d with p.1 < p.2, (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2) = 1 := by
  refine specialization_mk_mul_eq_one ?_
  rw [map_prod]
  simp only [map_sum, Submodule.coe_sum, coe_stableSymmetricProj_stableSchur,
    homogeneousComponentSeries_one_sub_X_mul_X]
  exact mk_sum_aeval_schurPoly_forall_even_colLen_mul_prod_one_sub (R := R)
      (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) R)

open scoped Classical in
/-- **Littlewood's identity for the diagrams with even rows**: in `d` variables, the sum
`Σ_λ s_λ` over the partitions `λ` whose diagram has all its rows of even length, that is, whose
parts are all even, is the inverse of `∏_(i≤j) (1 - xᵢ xⱼ)`. -/
theorem specialization_mk_sum_forall_even_rowLen_mul_prod_one_sub (d : ℕ) :
    specialization R d (mk fun n =>
        ∑ μ : n.Partition with ∀ i, Even ((ofPartition μ).rowLen i), stableSchur R μ) *
      ∏ p : Fin d × Fin d with p.1 ≤ p.2, (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2) = 1 := by
  refine specialization_mk_mul_eq_one ?_
  rw [map_prod]
  simp only [map_sum, Submodule.coe_sum, coe_stableSymmetricProj_stableSchur,
    homogeneousComponentSeries_one_sub_X_mul_X]
  exact mk_sum_aeval_schurPoly_forall_even_rowLen_mul_prod_one_sub (R := R)
      (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) R)

end Specialization

end CompletedSymmetricFunction

end TauCeti
