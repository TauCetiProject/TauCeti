/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition.Complement
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Ribbon
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.JacobiTrudi
public import TauCeti.RingTheory.NoncommSymmetricFunction.Ribbon
public import TauCeti.RingTheory.NoncommSymmetricFunction.SymmetricFunction

/-!
# Ribbon Schur functions

The **ribbon Schur function** `r_α` of a composition `α` of `n` is the skew Schur function
`s_(λ/μ)` of the ribbon of `α` (`Composition.ribbonOuter` / `Composition.ribbonInner`): the skew
shape whose rows, read from the bottom, have the lengths `α₀, α₁, …`, each row starting directly
above the last cell of the row below it. It lies in the ring `Λ_R` of symmetric functions over a
commutative ring `R`, and specializes in `N` variables to the ribbon Schur polynomial
`TauCeti.ribbonSchurPoly N R α`.

The main result is that the projection `π : NSym → Λ_R` of the noncommutative symmetric functions
sends the noncommutative ribbon function `R_α` to `r_α`. Since `R_α` is defined as the signed sum
`∑_β (-1)^(ℓ(α) - ℓ(β)) H_β` over the compositions `β` that `α` refines, this gives the expansion

`r_α = ∑_β (-1)^(ℓ(α) - ℓ(β)) h_β`,

and the product rule `R_α R_β = R_(α · β) + R_(α ⊙ β)` of `NSym` becomes the product rule
`r_α r_β = r_(α · β) + r_(α ⊙ β)` of ribbon Schur functions, for nonempty `α` and `β`, where
`α · β` is the concatenation and `α ⊙ β` adds the last part of `α` to the first part of `β`.

The involution `ω` permutes the ribbon Schur functions: `ω r_α = r_(αᵗ)`, where the conjugate
`αᵗ = Composition.conjugate α` is the reverse of the complement `αᶜ`.

## Main definitions

* `TauCeti.SymmetricFunction.ribbonSchur R α`: the ribbon Schur function `r_α`.

## Main results

* `TauCeti.NoncommSymmetricFunction.toSymmetricFunction_ribbon`: `π(R_α) = r_α`.
* `TauCeti.SymmetricFunction.ribbonSchur_eq_sum_neg_one_pow_mul_prod_of_stableHsymm`: **the
  expansion of ribbon Schur functions in the complete homogeneous products**,
  `r_α = ∑_β (-1)^(ℓ(α) - ℓ(β)) h_β`.
* `TauCeti.SymmetricFunction.ribbonSchur_mul_ribbonSchur`: **the product rule**
  `r_α r_β = r_(α · β) + r_(α ⊙ β)` for nonempty `α` and `β`.
* `TauCeti.SymmetricFunction.ribbonSchur_apply_eq_zero`,
  `TauCeti.SymmetricFunction.of_ribbonSchur_apply`: `r_α` is homogeneous of degree `n`.
* `TauCeti.SymmetricFunction.ribbonSchur_single`, `TauCeti.SymmetricFunction.ribbonSchur_ones`:
  `r_(n) = h_n` and `r_(1, …, 1) = e_n`.
* `TauCeti.SymmetricFunction.ribbonSchur_of_composition_zero`: `r_∅ = 1`.
* `TauCeti.SymmetricFunction.ribbonSchur_reverse`: `r_(αʳ) = r_α`.
* `TauCeti.SymmetricFunction.omega_ribbonSchur`: `ω r_α = r_(αᵗ)`.
* `TauCeti.SymmetricFunction.specialization_ribbonSchur`: `r_α` specializes in `N` variables to
  the ribbon Schur polynomial.

## Implementation notes

The comparison of `r_α` with `π(R_α)` goes through the skew Jacobi–Trudi identity
`TauCeti.SymmetricFunction.skewSchur_eq_det_hsymmInt`. For a ribbon with `k` rows its matrix is
`(h_(S(k - i) - S(k - 1 - j)))_(i, j < k)`, where `S t = α₀ + ⋯ + α_(t-1)` are the partial sums of
`α`: the entries below the subdiagonal vanish and those on it are `h₀ = 1`. Expanding along the
first column gives `r_(α · (b)) = r_α h_b - r_(α ⊙ (b))`, which is the case `β = (b)` of the
product rule `TauCeti.NoncommSymmetricFunction.ribbon_mul_ribbon` of `NSym`, so `r_α = π(R_α)`
follows by induction on the number of parts.

The identity `ω r_α = r_(αᵗ)` is proved in the form `ω r_α = r_(αᶜ)`, using `r_(αʳ) = r_α`, by the
same induction on the number of parts: `ω` turns the product rule
`r_γ r_(b) = r_(γ · (b)) + r_(γ ⊙ (b))` into the product rule for `r_(γᶜ) r_((b)ᶜ)`, since
`(γ · (b))ᶜ = γᶜ ⊙ (b)ᶜ` and `(γ ⊙ (b))ᶜ = γᶜ · (b)ᶜ` (`Composition.complement_append`,
`Composition.complement_nearAppend`). The induction starts from `ω h_n = e_n`, that is,
`ω r_(n) = r_(1, …, 1)`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Chapter I, §5,
  (5.4): the skew Jacobi–Trudi determinant.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  §7.16, Theorem 7.16.1: the skew Jacobi–Trudi determinant.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, Theorem 2.4.6 and
  Exercise 2.9.14.
* I. M. Gelfand, D. Krob, A. Lascoux, B. Leclerc, V. S. Retakh and J.-Y. Thibon,
  *Noncommutative symmetric functions*, Adv. Math. 112 (1995), 218–348, §3.2: the ribbon Schur
  functions and their commutative images.
-/

public section

open DirectSum

namespace Composition

variable {m n : ℕ}

/-- The total size of the first `i` blocks of a composition whose blocks are `l ++ l'`: the sum of
the first `i` entries of `l` and of the first `i - ℓ(l)` entries of `l'`. -/
theorem sizeUpTo_of_blocks_eq_append {c : Composition n} {l l' : List ℕ}
    (h : c.blocks = l ++ l') (i : ℕ) :
    c.sizeUpTo i = (l.take i).sum + (l'.take (i - l.length)).sum := by
  rw [sizeUpTo, h, List.take_append, List.sum_append]

/-- **Merging a last block with a single block**: `(α · (a)) ⊙ (b)` has the blocks of `α`, then
the block `a + b`. -/
theorem append_single_nearAppend_single_blocks (α : Composition m) {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) :
    ((α.append (single a ha)).nearAppend (single b hb)).blocks = α.blocks ++ [a + b] := by
  have h := nearAppend_append_single_blocks α (ones 0) ha hb
  -- Appending the empty composition `ones 0` changes nothing.
  rwa [show (single b hb).append (ones 0) = single b hb from Composition.ext (by simp), ones_blocks,
    List.replicate_zero] at h

end Composition

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R) in
/-- The **ribbon Schur function** `r_α` of a composition `α`: the skew Schur function of the
ribbon of `α`, whose rows, read from the bottom, have the lengths of the parts of `α`. -/
noncomputable def ribbonSchur (α : Composition n) : SymmetricFunction R :=
  skewSchur R α.ribbonInner α.ribbonOuter

/-- Unfolds `TauCeti.SymmetricFunction.ribbonSchur`. -/
theorem ribbonSchur_def (α : Composition n) :
    ribbonSchur R α = skewSchur R α.ribbonInner α.ribbonOuter :=
  (rfl)

/-- **`r_α` is homogeneous of degree `n`**: its component in every degree `k ≠ n` vanishes. -/
theorem ribbonSchur_apply_eq_zero (α : Composition n) {k : ℕ} (hk : k ≠ n) :
    ribbonSchur R α k = 0 :=
  skewSchur_apply_eq_zero fun h => hk <| by
    have := α.add_card_ribbonInner_eq_card_ribbonOuter
    omega

/-- **`r_α` is its own degree-`n` component**: `r_α = (r_α)_n`, read in `Λ_R`. -/
@[simp]
theorem of_ribbonSchur_apply (α : Composition n) : of _ n (ribbonSchur R α n) = ribbonSchur R α :=
  of_skewSchur_apply α.add_card_ribbonInner_eq_card_ribbonOuter

/-! ### The Jacobi–Trudi matrix of a ribbon -/

variable (R) in
/-- The determinant `det (h_(S(k - i) - S(k - 1 - j)))_(i, j < k)`: for the partial sums `S` of a
composition with `k` parts, the Jacobi–Trudi determinant of its ribbon. -/
private noncomputable def ribbonDet (k : ℕ) (S : ℕ → ℕ) : SymmetricFunction R :=
  (Matrix.of fun i j : Fin k => hsymmInt R ((S (k - i) : ℤ) - S (k - 1 - j))).det

/-- `TauCeti.SymmetricFunction.ribbonDet R k S` only depends on `S t` for `t ≤ k`. -/
private theorem ribbonDet_congr {k : ℕ} {S S' : ℕ → ℕ} (h : ∀ t ≤ k, S t = S' t) :
    ribbonDet R k S = ribbonDet R k S' := by
  rw [ribbonDet, ribbonDet]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [Matrix.of_apply, Matrix.of_apply, h _ (by omega), h _ (by omega)]

/-- **Expansion of the ribbon determinant along its first column**, whose only nonzero entries are
`h_(S(k + 2) - S(k + 1))` and `h₀ = 1`. -/
private theorem ribbonDet_add_two {k : ℕ} {S : ℕ → ℕ} (hS : ∀ t ≤ k, S t < S (k + 1)) :
    ribbonDet R (k + 2) S =
      ribbonDet R (k + 1) S * hsymmInt R ((S (k + 2) : ℤ) - S (k + 1)) -
        ribbonDet R (k + 1) (Function.update S (k + 1) (S (k + 2))) := by
  rw [ribbonDet, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun i _ => ?_]
  · have h₀ : (Matrix.of fun i j : Fin (k + 2) =>
          hsymmInt R ((S (k + 2 - i) : ℤ) - S (k + 2 - 1 - j))).submatrix (Fin.succAbove 0)
          Fin.succ = Matrix.of fun i j : Fin (k + 1) =>
          hsymmInt R ((S (k + 1 - i) : ℤ) - S (k + 1 - 1 - j)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero, Fin.val_succ]
      rw [show k + 2 - (i + 1) = k + 1 - i by omega, show k + 2 - 1 - (j + 1) = k + 1 - 1 - j by
        omega]
    have h₁ : (Matrix.of fun i j : Fin (k + 2) =>
          hsymmInt R ((S (k + 2 - i) : ℤ) - S (k + 2 - 1 - j))).submatrix (Fin.succAbove 1)
          Fin.succ = Matrix.of fun i j : Fin (k + 1) =>
          hsymmInt R (((Function.update S (k + 1) (S (k + 2))) (k + 1 - i) : ℤ) -
            (Function.update S (k + 1) (S (k + 2))) (k + 1 - 1 - j)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.submatrix_apply, Matrix.of_apply]
      rw [Function.update_of_ne (by omega : k + 1 - 1 - j ≠ k + 1)]
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.one_succAbove_zero, Fin.val_zero, Fin.val_succ, Nat.sub_zero,
          Function.update_self]
        rw [show k + 2 - 1 - (j + 1) = k + 1 - 1 - j by omega]
      | succ i =>
        simp only [Fin.one_succAbove_succ, Fin.val_succ]
        rw [Function.update_of_ne (by omega : k + 1 - (i + 1) ≠ k + 1),
          show k + 2 - (i + 1 + 1) = k + 1 - (i + 1) by omega,
          show k + 2 - 1 - (j + 1) = k + 1 - 1 - j by omega]
    rw [Fin.succ_zero_eq_one, h₀, h₁, ribbonDet, ribbonDet]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.sub_zero,
      show k + 2 - 1 = k + 1 by omega, sub_self, hsymmInt_zero, pow_zero, pow_one, add_zero]
    ring
  · -- The entries of the first column below the subdiagonal vanish.
    rw [Matrix.of_apply, hsymmInt_of_neg, mul_zero, zero_mul]
    have := hS (k - i) (by omega)
    simp only [Fin.val_succ, Fin.val_zero]
    rw [show k + 2 - (i + 1 + 1) = k - i by omega, show k + 2 - 1 - 0 = k + 1 by omega]
    omega

/-- **The skew Jacobi–Trudi identity for a ribbon**: `r_α = det (h_(S(k - i) - S(k - 1 - j)))`
with `k = ℓ(α)` and `S` the partial sums of `α`. -/
private theorem ribbonSchur_eq_ribbonDet (α : Composition n) :
    ribbonSchur R α = ribbonDet R α.length α.sizeUpTo := by
  rw [ribbonSchur_def, skewSchur_eq_det_hsymmInt α.colLen_zero_ribbonInner_le
    α.colLen_zero_ribbonOuter.le, ribbonDet]
  congr 1
  refine Matrix.ext fun i j => ?_
  have hi := α.le_sizeUpTo (b := α.length - i) (by omega)
  have hj := α.le_sizeUpTo (b := α.length - 1 - j) (by omega)
  rw [Matrix.of_apply, Matrix.of_apply, α.rowLen_ribbonOuter i, α.rowLen_ribbonInner j]
  congr 1
  omega

/-! ### Comparison with the noncommutative ribbon functions -/

/-- **The case `β = (b)` of the product rule of `NSym`**: if the parts of `α` are those of `β`
followed by `b`, then `R_α = R_β H_b - R_(β ⊙ (b))`. -/
private theorem ribbon_eq_ribbon_mul_hsymm_sub {m m' : ℕ} {α : Composition m} (β : Composition m')
    (hβ : m' ≠ 0) {b : ℕ} (hb : 0 < b) (hα : α.blocks = β.blocks ++ [b]) :
    NoncommSymmetricFunction.ribbon R α =
      NoncommSymmetricFunction.ribbon R β * NoncommSymmetricFunction.hsymm R b -
        NoncommSymmetricFunction.ribbon R (β.nearAppend (Composition.single b hb)) := by
  -- `α = β · (b)` as elements of `Σ n, Composition n`, since they have the same parts.
  rw [congrArg (fun x : Σ n, Composition n => NoncommSymmetricFunction.ribbon R x.2)
      ((Composition.sigma_eq_iff_blocks_eq (c := ⟨m, α⟩)
        (c' := ⟨_, β.append (Composition.single b hb)⟩)).2 (by simp [hα])),
    ← NoncommSymmetricFunction.ribbon_single R hb]
  exact eq_sub_of_add_eq (NoncommSymmetricFunction.ribbon_mul_ribbon R β _ hβ hb.ne').symm

/-- **The case `β = (b)` of the product rule for the ribbon determinants**, for compositions given
by their parts: the expansion `TauCeti.SymmetricFunction.ribbonDet_add_two` along the first
column. -/
private theorem ribbonDet_eq_ribbonDet_mul_sub {m m' m'' : ℕ} {α : Composition m}
    {β : Composition m'} {δ : Composition m''} {l₀ : List ℕ} {a b : ℕ}
    (hα : α.blocks = l₀ ++ [a, b]) (hβ : β.blocks = l₀ ++ [a]) (hδ : δ.blocks = l₀ ++ [a + b]) :
    ribbonDet R (l₀.length + 2) α.sizeUpTo =
      ribbonDet R (l₀.length + 1) β.sizeUpTo * of _ b (stableHsymm R b) -
        ribbonDet R (l₀.length + 1) δ.sizeUpTo := by
  have hlen : α.length = l₀.length + 2 := by
    rw [← α.blocks_length, hα, List.length_append, List.length_cons, List.length_singleton]
  have htake₁ : l₀.take (l₀.length + 1) = l₀ := List.take_of_length_le (by omega)
  have htake₂ : l₀.take (l₀.length + 2) = l₀ := List.take_of_length_le (by omega)
  -- The partial sums of `α`, `β` and `l₀ · (a + b)` agree up to `ℓ(l₀) + 1`, except at `ℓ(l₀) + 1`
  -- itself, where the last one has `α`'s partial sum at `ℓ(l₀) + 2`.
  have hβS : ∀ t ≤ l₀.length + 1, α.sizeUpTo t = β.sizeUpTo t := fun t ht => by
    rw [α.sizeUpTo_of_blocks_eq_append hα, β.sizeUpTo_of_blocks_eq_append hβ]
    obtain h | h : t - l₀.length = 0 ∨ t - l₀.length = 1 := by omega
    all_goals simp [h]
  have hδS : ∀ t ≤ l₀.length + 1,
      Function.update α.sizeUpTo (l₀.length + 1) (α.sizeUpTo (l₀.length + 2)) t =
        δ.sizeUpTo t := fun t ht => by
    obtain ht | rfl : t ≤ l₀.length ∨ t = l₀.length + 1 := by omega
    · rw [Function.update_of_ne (by omega), α.sizeUpTo_of_blocks_eq_append hα,
        δ.sizeUpTo_of_blocks_eq_append hδ, Nat.sub_eq_zero_of_le ht]
      simp
    · rw [Function.update_self, α.sizeUpTo_of_blocks_eq_append hα,
        δ.sizeUpTo_of_blocks_eq_append hδ]
      simp [htake₁, htake₂]
  have hbS : (α.sizeUpTo (l₀.length + 2) : ℤ) - α.sizeUpTo (l₀.length + 1) = b := by
    have : α.sizeUpTo (l₀.length + 2) = α.sizeUpTo (l₀.length + 1) + b := by
      rw [α.sizeUpTo_of_blocks_eq_append hα, α.sizeUpTo_of_blocks_eq_append hα]
      simp [htake₁, htake₂, add_assoc]
    omega
  rw [ribbonDet_add_two fun t ht => (α.monotone_sizeUpTo ht).trans_lt
      (α.sizeUpTo_strict_mono (by omega)),
    ribbonDet_congr hβS, ribbonDet_congr hδS, hbS, hsymmInt_natCast]

/-- `π(R_α)` is the Jacobi–Trudi determinant of the ribbon of `α`, by induction on `ℓ(α)`. -/
private theorem toSymmetricFunction_ribbon_eq_ribbonDet (α : Composition n) :
    NoncommSymmetricFunction.toSymmetricFunction R (NoncommSymmetricFunction.ribbon R α) =
      ribbonDet R α.length α.sizeUpTo := by
  induction hL : α.length using Nat.strong_induction_on generalizing n with
  | _ L ih =>
  obtain _ | _ | k := L
  · -- The empty composition: `R_∅ = 1`, and the empty determinant is `1`.
    obtain rfl := α.length_eq_zero.1 hL
    rw [NoncommSymmetricFunction.ribbon_of_composition_zero, map_one, ribbonDet,
      Matrix.det_isEmpty]
  · -- A single part: `R_(n) = H_n`, and the determinant is `h_n`.
    have hn : 0 < n := α.length_pos_iff.1 (by omega)
    obtain rfl := (Composition.eq_single_iff_length hn).2 hL
    have h₁ : (Composition.single n hn).sizeUpTo 1 = n :=
      Composition.sizeUpTo_ofLength_le _ _ (by simp)
    rw [NoncommSymmetricFunction.ribbon_single, NoncommSymmetricFunction.toSymmetricFunction_hsymm,
      zero_add, ribbonDet, Matrix.det_unique]
    simp [h₁]
  · -- Write the parts of `α` as `l₀ · (a, b)`, and compare with `l₀ · (a)` and `l₀ · (a + b)`.
    obtain ⟨a, b, hab⟩ := List.length_eq_two.1 (by simp only [List.length_drop, hL]; omega :
      (α.blocks.drop k).length = 2)
    obtain ⟨l₀, hl₀⟩ : ∃ l₀, α.blocks = l₀ ++ [a, b] :=
      ⟨_, by rw [← hab, List.take_append_drop]⟩
    obtain rfl : l₀.length = k := by
      have := congrArg List.length hl₀
      simp only [hL, List.length_append, List.length_cons, List.length_nil] at this
      omega
    have hpos : ∀ x ∈ l₀ ++ [a, b], 0 < x := fun x hx => α.blocks_pos (hl₀ ▸ hx)
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    obtain ⟨γ, hγ⟩ : ∃ γ : Composition l₀.sum, γ.blocks = l₀ :=
      ⟨⟨l₀, fun hx => hpos _ (List.mem_append_left _ hx), rfl⟩, rfl⟩
    -- `β = l₀ · (a)` and `β ⊙ (b) = l₀ · (a + b)`.
    have hβ : (γ.append (Composition.single a ha)).blocks = l₀ ++ [a] := by simp [hγ]
    have hδ := Composition.append_single_nearAppend_single_blocks γ ha hb
    rw [hγ] at hδ
    have hlen : ∀ {p : ℕ} (x : Composition p) {l : List ℕ}, x.blocks = l → x.length = l.length :=
      fun x _ h => by rw [← x.blocks_length, h]
    rw [ribbon_eq_ribbon_mul_hsymm_sub (γ.append (Composition.single a ha)) (by omega) hb
        (by simp [hl₀, hγ]),
      map_sub, map_mul, NoncommSymmetricFunction.toSymmetricFunction_hsymm,
      ih (l₀.length + 1) (by omega) _ ((hlen _ hβ).trans (by simp)),
      ih (l₀.length + 1) (by omega) _ ((hlen _ hδ).trans (by simp))]
    exact (ribbonDet_eq_ribbonDet_mul_sub hl₀ hβ hδ).symm

end TauCeti.SymmetricFunction

namespace TauCeti.NoncommSymmetricFunction

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The projection of a ribbon function is the ribbon Schur function**: `π(R_α) = r_α`. -/
@[simp]
theorem toSymmetricFunction_ribbon (α : Composition n) :
    toSymmetricFunction R (ribbon R α) = SymmetricFunction.ribbonSchur R α := by
  rw [SymmetricFunction.toSymmetricFunction_ribbon_eq_ribbonDet,
    SymmetricFunction.ribbonSchur_eq_ribbonDet]

end TauCeti.NoncommSymmetricFunction

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The expansion of ribbon Schur functions in the complete homogeneous products**:
`r_α = ∑_β (-1)^(ℓ(α) - ℓ(β)) h_β`, the sum over the compositions `β` that `α` refines, that is,
whose boundaries are boundaries of `α`, with `h_β = h_(β₀) h_(β₁) ⋯`. -/
theorem ribbonSchur_eq_sum_neg_one_pow_mul_prod_of_stableHsymm (α : Composition n) :
    ribbonSchur R α =
      ∑ β : Composition n with β.boundaries ⊆ α.boundaries,
        (-1) ^ (α.length - β.length) *
          ∏ i, of _ (β.blocksFun i) (stableHsymm R (β.blocksFun i)) := by
  rw [← NoncommSymmetricFunction.toSymmetricFunction_ribbon, NoncommSymmetricFunction.ribbon_def,
    map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_smul, NoncommSymmetricFunction.toSymmetricFunction_hsymmComposition, Algebra.smul_def,
    map_pow, map_neg, map_one]

/-- **The product rule of ribbon Schur functions**: for nonempty compositions `α` and `β`,
`r_α r_β = r_(α · β) + r_(α ⊙ β)`, with `α · β` the concatenation and `α ⊙ β` the
near-concatenation, which adds the last part of `α` to the first part of `β`. -/
theorem ribbonSchur_mul_ribbonSchur {m : ℕ} (α : Composition m) (β : Composition n) (hm : m ≠ 0)
    (hn : n ≠ 0) :
    ribbonSchur R α * ribbonSchur R β =
      ribbonSchur R (α.append β) + ribbonSchur R (α.nearAppend β) := by
  simp only [← NoncommSymmetricFunction.toSymmetricFunction_ribbon, ← map_mul, ← map_add,
    NoncommSymmetricFunction.ribbon_mul_ribbon R α β hm hn]

/-- **The ribbon Schur function of a single part** is the complete homogeneous symmetric function:
`r_(n) = h_n`. -/
@[simp]
theorem ribbonSchur_single (h : 0 < n) :
    ribbonSchur R (Composition.single n h) = of _ n (stableHsymm R n) := by
  rw [← NoncommSymmetricFunction.toSymmetricFunction_ribbon, NoncommSymmetricFunction.ribbon_single,
    NoncommSymmetricFunction.toSymmetricFunction_hsymm]

/-- **The ribbon Schur function of `(1, …, 1)`** is the elementary symmetric function:
`r_(1, …, 1) = e_n`. -/
@[simp]
theorem ribbonSchur_ones : ribbonSchur R (Composition.ones n) = of _ n (stableEsymm R n) := by
  rw [ribbonSchur_def, skewSchur_eq_det_esymmInt (l := 1) (by simp [Composition.ribbonInner_ones])
    Composition.rowLen_ribbonOuter_ones_le, Matrix.det_unique, Matrix.of_apply,
    Composition.ribbonInner_ones]
  simp

/-- **The ribbon Schur function of the empty composition** is `1`. -/
@[simp]
theorem ribbonSchur_of_composition_zero (α : Composition 0) : ribbonSchur R α = 1 := by
  rw [← NoncommSymmetricFunction.toSymmetricFunction_ribbon,
    NoncommSymmetricFunction.ribbon_of_composition_zero, map_one]

/-- **Ribbon Schur functions are invariant under reversal**: `r_(αʳ) = r_α`, where the reverse
`αʳ` lists the parts of `α` in the opposite order. -/
@[simp]
theorem ribbonSchur_reverse (α : Composition n) : ribbonSchur R α.reverse = ribbonSchur R α := by
  -- The compositions refined by `αʳ` are the reverses of those refined by `α`, and
  -- `h_(βʳ) = h_β` since `Λ_R` is commutative.
  rw [ribbonSchur_eq_sum_neg_one_pow_mul_prod_of_stableHsymm,
    ribbonSchur_eq_sum_neg_one_pow_mul_prod_of_stableHsymm]
  refine Finset.sum_nbij' Composition.reverse Composition.reverse (fun β hβ => ?_)
    (fun β hβ => ?_) (fun β _ => β.reverse_reverse) (fun β _ => β.reverse_reverse) fun β _ => ?_
  · rw [Finset.mem_filter_univ] at hβ ⊢
    rwa [← Composition.boundaries_reverse_subset_boundaries_reverse_iff, β.reverse_reverse]
  · rw [Finset.mem_filter_univ] at hβ ⊢
    rwa [Composition.boundaries_reverse_subset_boundaries_reverse_iff]
  · rw [α.length_reverse]
    congr 1
    · rw [β.length_reverse]
    · exact (Fintype.prod_equiv ((finCongr β.length_reverse).trans Fin.revPerm) _ _ fun i =>
        congrArg (fun k => of _ k (stableHsymm R k)) (by simp)).symm

/-- **`ω r_α = r_(αᵗ)`**: the involution `ω` sends the ribbon Schur function of a composition `α`
to that of its conjugate `αᵗ`, the reverse of the complement `αᶜ`. -/
@[simp]
theorem omega_ribbonSchur (α : Composition n) :
    omega R (ribbonSchur R α) = ribbonSchur R α.conjugate := by
  -- Prove `ω r_α = r_(αᶜ)` by induction on the number of parts, using the product rule
  -- `r_γ r_(b) = r_(γ · (b)) + r_(γ ⊙ (b))`, `(γ · (b))ᶜ = γᶜ ⊙ (b)ᶜ` and `(γ ⊙ (b))ᶜ = γᶜ · (b)ᶜ`.
  rw [← Composition.reverse_complement, ribbonSchur_reverse]
  induction hL : α.length using Nat.strong_induction_on generalizing n with
  | _ L ih =>
  obtain _ | _ | k := L
  · -- The empty composition.
    obtain rfl := α.length_eq_zero.1 hL
    simp
  · -- A single part: `ω h_n = e_n`.
    have hn : 0 < n := α.length_pos_iff.1 (by omega)
    obtain rfl := (Composition.eq_single_iff_length hn).2 hL
    rw [ribbonSchur_single, omega_of_stableHsymm, Composition.complement_single, ribbonSchur_ones]
  · -- Write `α = γ · (b)`, with `γ` nonempty since `α` has at least two parts.
    induction α using Composition.recOnAppendSingle with
    | zero => simp at hL
    | append_single b' m γ _ =>
    set b := b' + 1
    have hb : b ≠ 0 := b'.succ_ne_zero
    have hγ : γ.length = k + 1 := by
      rw [Composition.length_append, Composition.single_length] at hL
      omega
    have hm : m ≠ 0 := (γ.length_pos_iff.1 (by omega)).ne'
    have hδ : (γ.nearAppend (Composition.single b b'.succ_pos)).length = k + 1 := by
      rw [Composition.length_nearAppend _ _ hm hb, hγ, Composition.single_length,
        Nat.add_sub_cancel]
    have hmul' := ribbonSchur_mul_ribbonSchur (R := R) γ.complement
      (Composition.single b b'.succ_pos).complement hm hb
    rw [← Composition.complement_append _ _ hm hb,
      ← Composition.complement_nearAppend _ _ hm hb] at hmul'
    calc omega R (ribbonSchur R (γ.append (Composition.single b b'.succ_pos)))
        = omega R (ribbonSchur R γ * ribbonSchur R (Composition.single b b'.succ_pos) -
            ribbonSchur R (γ.nearAppend (Composition.single b b'.succ_pos))) := by
          rw [eq_sub_of_add_eq (ribbonSchur_mul_ribbonSchur (R := R) γ _ hm hb).symm]
      _ = ribbonSchur R γ.complement * ribbonSchur R (Composition.single b b'.succ_pos).complement -
            ribbonSchur R (γ.nearAppend (Composition.single b b'.succ_pos)).complement := by
          rw [map_sub, map_mul, ih _ (by omega) γ hγ, ih _ (by omega) _ hδ,
            ih _ (by omega) _ (Composition.single_length _)]
      _ = ribbonSchur R (γ.append (Composition.single b b'.succ_pos)).complement := by
          rw [hmul', add_sub_cancel_left]

/-- **`r_α` specializes to the ribbon Schur polynomial** in `N` variables. -/
@[simp]
theorem specialization_ribbonSchur (N : ℕ) (α : Composition n) :
    specialization R N (ribbonSchur R α) = ribbonSchurPoly N R α := by
  rw [ribbonSchur_eq_sum_neg_one_pow_mul_prod_of_stableHsymm,
    ribbonSchurPoly_eq_sum_neg_one_pow_mul_prod_hsymm, map_sum]
  simp [map_prod]

end TauCeti.SymmetricFunction
