/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Differential
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.ReverseMap
public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Contraction
public import TauCeti.RepresentationTheory.KLR.Scalars

/-!
# The composite of the two maps of the cyclotomic induction resolution

On `n + 1` strands, let `K₁` be the partial cyclotomic quotient with the cyclotomic relations on
the last `n` strands and `K₀` the one with the cyclotomic relations on the first `n` strands. The
differential `P : K₁ → K₀` is right multiplication by `a^Λ(y₁) ψ₁ ⋯ ψₙ`, and the reverse map
`Q : K₀ → K₁` is right multiplication by the resolution word `g_n ⋯ g_1`. This file computes the
composite `Q ∘ P`: it is right multiplication by the family of polynomials
`A_i = y₁ ^ Λ(i₁) ∏_(a : iₐ ≠ i₁) Q_(i₁,iₐ)(y₁, yₐ)`, one for each colour sequence `i`.

The identity behind it is a congruence in the quiver Hecke algebra modulo the relations of `K₁`,
proved by induction on the number of strands covered by the crossing word, following
Kang–Kashiwara. On unequal colours the last crossing and intertwiner contract to a parameter
polynomial. On equal colours the braid relation reduces the computation to the two previous
lengths, using the cyclotomic relation on the second strand at the bottom of the induction.

Everything holds over every commutative coefficient ring and for all parameters.

## Main definitions

* `TauCeti.KLR.QuiverHeckeAlgebra.resolutionCompositePolynomial`: the polynomial `A_i`.

## Main statements

* `cyclotomicFactor_mul_resolutionCrossingWord_mul_resolutionIntertwinerWord_sub_mem`, in
  `TauCeti.KLR.QuiverHeckeAlgebra`: the congruence `a^Λ(y₁) ψ₁ ⋯ ψₙ g_n ⋯ g_1 ≡ ∑ᵢ A_i e(i)`
  modulo the relations of `K₁`.
* `TauCeti.KLR.BlockCyclotomicModule.resolutionIntertwinerMap_resolutionDifferential_mk`: the
  composite `Q ∘ P` is right multiplication by `∑ᵢ A_i e(i)`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Theorem 4.15.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial BraidGroup

variable {I k : Type*} [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ}

section Polynomial

variable (P Λ) in
/-- The polynomial `A_i = y₁ ^ Λ(i₁) ∏_(a : iₐ ≠ i₁) Q_(i₁,iₐ)(y₁, yₐ)` attached to a colour
sequence `i` on `n + 1` strands. Right multiplication by the family of these polynomials is the
composite of the two maps of the cyclotomic induction resolution. -/
def resolutionCompositePolynomial (i : Fin (n + 1) → I) : MvPolynomial (Fin (n + 1)) k :=
  X 0 ^ Λ (i 0) * ∏ a, if i a = i 0 then 1 else rename ![0, a] (P.Q (i 0) (i a))

variable (P Λ) in
/-- Unfolds `resolutionCompositePolynomial` to its defining product. -/
theorem resolutionCompositePolynomial_def (i : Fin (n + 1) → I) :
    resolutionCompositePolynomial P Λ i =
      X 0 ^ Λ (i 0) * ∏ a, if i a = i 0 then 1 else rename ![0, a] (P.Q (i 0) (i a)) := (rfl)

variable (P) in
/-- The factor of strand `a` in `resolutionCompositePolynomial`. -/
private def strandFactor (i : Fin (n + 1) → I) (a : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) k :=
  if i a = i 0 then 1 else rename ![0, a] (P.Q (i 0) (i a))

variable (P Λ) in
/-- The partial product of `resolutionCompositePolynomial` over the strands up to `t`. -/
private def partialPolynomial (t : ℕ) (i : Fin (n + 1) → I) : MvPolynomial (Fin (n + 1)) k :=
  X 0 ^ Λ (i 0) * ∏ a ∈ Finset.univ.filter (fun a : Fin (n + 1) ↦ (a : ℕ) ≤ t), strandFactor P i a

private theorem partialPolynomial_zero (i : Fin (n + 1) → I) :
    partialPolynomial P Λ 0 i = X 0 ^ Λ (i 0) := by
  have hs : Finset.univ.filter (fun a : Fin (n + 1) ↦ (a : ℕ) ≤ 0) = {0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero, Nat.le_zero]
  rw [partialPolynomial, hs, Finset.prod_singleton, strandFactor, ite_eq_left rfl, mul_one]

private theorem partialPolynomial_succ (t : ℕ) (ht : t + 1 ≤ n) (i : Fin (n + 1) → I) :
    partialPolynomial P Λ (t + 1) i =
      partialPolynomial P Λ t i * strandFactor P i ⟨t + 1, by omega⟩ := by
  have hs : Finset.univ.filter (fun a : Fin (n + 1) ↦ (a : ℕ) ≤ t + 1) =
      insert ⟨t + 1, by omega⟩ (Finset.univ.filter (fun a : Fin (n + 1) ↦ (a : ℕ) ≤ t)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [partialPolynomial, partialPolynomial, hs, Finset.prod_insert (by simp), mul_comm
    (strandFactor P i _), mul_assoc]

private theorem partialPolynomial_self (i : Fin (n + 1) → I) :
    partialPolynomial P Λ n i = resolutionCompositePolynomial P Λ i := by
  rw [partialPolynomial, Finset.filter_true_of_mem fun a _ ↦ Nat.lt_succ_iff.mp a.isLt]
  rfl

private theorem partialPolynomial_congr (t : ℕ) {i j : Fin (n + 1) → I}
    (h : ∀ a : Fin (n + 1), (a : ℕ) ≤ t → i a = j a) :
    partialPolynomial P Λ t i = partialPolynomial P Λ t j := by
  have h0 := h 0 (Nat.zero_le _)
  rw [partialPolynomial, partialPolynomial, h0]
  refine congrArg _ (Finset.prod_congr rfl fun a ha ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  simp only [strandFactor, h a ha, h0]

variable [Fintype I]

/-- Evaluation at the dots commutes with sequence idempotents. -/
private theorem commute_e_orderedProdEval_y (i : Fin (n + 1) → I)
    (p : MvPolynomial (Fin (n + 1)) k) : Commute (e (P := P) i) (orderedProdEval y p) := by
  simpa only [id_eq] using commute_e_orderedProdEval (P := P) i id p

/-- The parameter factor of a strand, evaluated at the dots. -/
private theorem orderedProdEval_rename_Q (a b : Fin (n + 1)) (c d : I) :
    orderedProdEval (y (P := P)) (rename ![a, b] (P.Q c d)) =
      orderedProdEval ![y a, y b] (P.Q c d) := by
  rw [orderedProdEval_rename_of_pairwise_commute (fun _ _ _ ↦ commute_y _ _)]
  exact congrArg (fun x ↦ orderedProdEval x (P.Q c d)) (funext fun s ↦ by fin_cases s <;> rfl)

/-- A crossing beyond the strands of a partial product commutes with it. -/
private theorem commute_psi_partialPolynomial (t : ℕ) (r : Fin (n + 1 - 1)) (hr : t < r)
    (i : Fin (n + 1) → I) :
    Commute (psi r) (orderedProdEval (y (P := P)) (partialPolynomial P Λ t i)) := by
  induction t with
  | zero =>
    rw [partialPolynomial_zero, orderedProdEval_X_pow]
    exact (commute_psi_y r 0 (by simp; omega) (by simp)).pow_right _
  | succ t ih =>
    rw [partialPolynomial_succ t (by omega), orderedProdEval_y_mul]
    refine (ih (by omega)).mul_right ?_
    unfold strandFactor
    split_ifs
    · rw [orderedProdEval_one]
      exact Commute.one_right _
    · rw [orderedProdEval_rename_Q]
      refine commute_orderedProdEval (fun s ↦ ?_) _
      fin_cases s
      · exact commute_psi_y r 0 (by simp; omega) (by simp)
      · exact commute_psi_y r _ (by simp; omega) (by simp; omega)

end Polynomial

variable [Fintype I]

section Transport

/-- The resolution word on the first `t + 1` strands transports polynomials and sequence
idempotents by a permutation sending the first strand to strand `t` and fixing the strands
beyond `t`. -/
private theorem exists_perm_resolutionIntertwinerWord (t : ℕ) (ht : t < n + 1) :
    ∃ ρ : Equiv.Perm (Fin (n + 1)), ρ 0 = ⟨t, ht⟩ ∧ (∀ s : Fin (n + 1), t < (s : ℕ) → ρ s = s) ∧
      (∀ p : MvPolynomial (Fin (n + 1)) k,
        orderedProdEval y (rename ρ p) * resolutionIntertwinerWord P t ht =
          resolutionIntertwinerWord P t ht * orderedProdEval y p) ∧
      ∀ i, resolutionIntertwinerWord P t ht * e i =
        e (i ∘ ⇑ρ⁻¹) * resolutionIntertwinerWord P t ht := by
  induction t with
  | zero => exact ⟨1, rfl, fun _ _ ↦ rfl, fun p ↦ by simp, fun i ↦ by simp⟩
  | succ t ih =>
    obtain ⟨ρ, h0, hs, hp, he⟩ := ih (by omega)
    set r : Fin (n + 1 - 1) := ⟨t, by omega⟩
    refine ⟨Equiv.swap (strand r) (strandSucc r) * ρ, ?_, fun s hst ↦ ?_, fun p ↦ ?_, fun i ↦ ?_⟩
    · rw [Equiv.Perm.mul_apply, h0, mk_eq_strand r, Equiv.swap_apply_left]
      ext
      simp [r]
    · rw [Equiv.Perm.mul_apply, hs s (by omega), Equiv.swap_apply_of_ne_of_ne] <;>
        simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc, r] <;> omega
    · rw [resolutionIntertwinerWord_succ, Equiv.Perm.coe_mul, ← rename_rename, ← mul_assoc,
        ← resolutionIntertwiner_mul_orderedProdEval, mul_assoc, hp, mul_assoc]
    · have hg : resolutionIntertwiner P r * e (i ∘ ⇑ρ⁻¹) =
          e (i ∘ ⇑ρ⁻¹ ∘ Equiv.swap (strand r) (strandSucc r)) * resolutionIntertwiner P r := by
        have hc : (i ∘ ⇑ρ⁻¹ ∘ Equiv.swap (strand r) (strandSucc r)) ∘
            Equiv.swap (strand r) (strandSucc r) = i ∘ ⇑ρ⁻¹ :=
          funext fun x ↦ by simp [Equiv.swap_apply_self]
        rw [e_mul_resolutionIntertwiner, hc]
      rw [resolutionIntertwinerWord_succ, mul_assoc, he, ← mul_assoc, hg, mul_assoc]
      simp only [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.coe_mul]
      rfl

end Transport

section Relations

variable (P Λ n) in
/-- The relations of `K₁`: the cyclotomic relations on the last `n` of `n + 1` strands. -/
private abbrev lastRelations :
    Submodule (QuiverHeckeAlgebra P (n + 1)) (QuiverHeckeAlgebra P (n + 1)) :=
  blockCyclotomicRelations P Λ 1 n (n + 1) (by omega)

/-- Right multiplication by a crossing away from the first strand preserves the relations
of `K₁`. -/
private theorem mul_psi_mem_lastRelations {x : QuiverHeckeAlgebra P (n + 1)}
    (hx : x ∈ lastRelations P Λ n) (r : Fin (n + 1 - 1)) (hr : 0 < (r : ℕ)) :
    x * psi r ∈ lastRelations P Λ n := by
  have h := mul_blockMap_mem_blockCyclotomicRelations P Λ 1 n (n + 1) (by omega) hx
    (psi ⟨r - 1, by have := r.isLt; omega⟩)
  rwa [blockMap_psi, show (⟨1 + (r - 1 : ℕ), by have := r.isLt; omega⟩ : Fin (n + 1 - 1)) = r
    from Fin.ext (by simp only; omega)] at h

/-- The cyclotomic relation on the second strand is one of the relations of `K₁`. -/
private theorem y_one_pow_mul_e_mem_lastRelations (hn : 0 < n) (i : Fin (n + 1) → I) :
    y ⟨1, by omega⟩ ^ Λ (i ⟨1, by omega⟩) * e i ∈ lastRelations P Λ n := by
  have h : y ⟨1, by omega⟩ ^ Λ (i ⟨1, by omega⟩) * e i = e i * blockMap P 1 n (n + 1) (by omega)
      (y ⟨0, hn⟩ ^ Λ (i ⟨1, by omega⟩) * e fun r : Fin n ↦ i ⟨1 + r, by omega⟩) := by
    rw [map_mul, map_pow, blockMap_y, ← mul_assoc, ← ((commute_y_e _ i).pow_left _).eq,
      mul_assoc, e_mul_blockMap_e]
    simp
  rw [h]
  exact Submodule.smul_mem _ _ (blockMap_mem_blockCyclotomicRelations P Λ 1 n (n + 1) _
    (y_pow_mul_e_mem_cyclotomicIdeal Λ ⟨0, hn⟩ rfl fun r : Fin n ↦ i ⟨1 + r, by omega⟩))

end Relations

section Induction

variable (P Λ n) in
/-- The congruence of Kang–Kashiwara (4.25) for the words of length `t`: modulo the relations
of `K₁`, `y₁ ^ Λ(i₁) ψ₁ ⋯ ψₜ gₜ ⋯ g₁ e(i)` is the partial product of the composite polynomial
over the strands up to `t`. -/
private def Claim (t : ℕ) (ht : t ≤ n) : Prop :=
  ∀ i : Fin (n + 1) → I, y 0 ^ Λ (i 0) * crossingPrefix P n t *
      resolutionIntertwinerWord P t (by omega) * e i -
    orderedProdEval y (partialPolynomial P Λ t i) * e i ∈ lastRelations P Λ n

private theorem strand_mk (t : ℕ) (ht : t < n + 1 - 1) :
    strand (⟨t, ht⟩ : Fin (n + 1 - 1)) = ⟨t, by omega⟩ :=
  Fin.ext (val_strand _)

private theorem strandSucc_mk (t : ℕ) (ht : t < n + 1 - 1) :
    strandSucc (⟨t, ht⟩ : Fin (n + 1 - 1)) = ⟨t + 1, by omega⟩ :=
  Fin.ext (val_strandSucc _)

/-- On equal colours at the first strand and at strand `t + 1`, the last crossing and the last
intertwiner contract to the dot difference `y_(t+1) - y_0`, Kang–Kashiwara (4.27). -/
private theorem crossingPrefix_mul_word_succ_mul_e_of_eq (t : ℕ) (ht : t + 1 ≤ n)
    (i : Fin (n + 1) → I) (hi : i ⟨t + 1, by omega⟩ = i 0) :
    crossingPrefix P n (t + 1) * resolutionIntertwinerWord P (t + 1) (by omega) * e i =
      crossingPrefix P n (t + 1) * resolutionIntertwinerWord P t (by omega) * e i *
        orderedProdEval y (X ⟨t + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨ρ, h0, hs, hp, he⟩ := exists_perm_resolutionIntertwinerWord (P := P) (n := n) t (by omega)
  have h1 : ρ⁻¹ ⟨t + 1, by omega⟩ = ⟨t + 1, by omega⟩ :=
    Equiv.Perm.inv_eq_iff_eq.mpr (hs _ (by simp)).symm
  have h0' : ρ⁻¹ ⟨t, by omega⟩ = 0 := Equiv.Perm.inv_eq_iff_eq.mpr h0.symm
  have hj : (i ∘ ⇑ρ⁻¹) (strand ⟨t, by omega⟩) = (i ∘ ⇑ρ⁻¹) (strandSucc ⟨t, by omega⟩) := by
    rw [Function.comp_apply, Function.comp_apply, strand_mk, strandSucc_mk, h0', h1, hi]
  have hd : orderedProdEval y
      (rename ρ (X ⟨t + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k)) =
      y (strandSucc (⟨t, by omega⟩ : Fin (n + 1 - 1))) -
        y (P := P) (strand (⟨t, by omega⟩ : Fin (n + 1 - 1))) := by
    rw [map_sub, rename_X, rename_X, hs _ (by simp), h0, map_sub, orderedProdEval_X,
      orderedProdEval_X, strand_mk, strandSucc_mk]
  calc crossingPrefix P n (t + 1) * resolutionIntertwinerWord P (t + 1) (by omega) * e i
      = crossingPrefix P n t * (psi ⟨t, by omega⟩ * resolutionIntertwiner P ⟨t, by omega⟩ *
          e (i ∘ ⇑ρ⁻¹)) * resolutionIntertwinerWord P t (by omega) := by
        rw [crossingPrefix_succ t ht, resolutionIntertwinerWord_succ]
        simp only [mul_assoc, he]
    _ = crossingPrefix P n t * psi ⟨t, by omega⟩ *
          (orderedProdEval y (rename ρ (X ⟨t + 1, by omega⟩ - X 0 :
            MvPolynomial (Fin (n + 1)) k)) *
            resolutionIntertwinerWord P t (by omega)) * e i := by
        rw [psi_mul_resolutionIntertwiner_mul_e_of_eq _ _ hj, hd]
        simp only [mul_assoc]
        rw [← he]
    _ = _ := by
        rw [hp, crossingPrefix_succ t ht]
        simp only [mul_assoc, (commute_e_orderedProdEval_y i _).eq]

/-- The parameter factor of strand `t + 1` moves through the resolution word to the
parameter polynomial of the two strands at the last crossing. -/
private theorem orderedProdEval_rename_perm_rename_Q (t : ℕ) (ht : t + 1 ≤ n)
    (ρ : Equiv.Perm (Fin (n + 1))) (h0 : ρ 0 = ⟨t, by omega⟩)
    (h1 : ρ ⟨t + 1, by omega⟩ = ⟨t + 1, by omega⟩) (c d : I) :
    orderedProdEval y (rename ρ (rename ![0, ⟨t + 1, by omega⟩] (P.Q c d))) =
      orderedProdEval ![y (strand (⟨t, by omega⟩ : Fin (n + 1 - 1))),
        y (P := P) (strandSucc (⟨t, by omega⟩ : Fin (n + 1 - 1)))] (P.Q c d) := by
  have hf : ⇑ρ ∘ ![0, ⟨t + 1, by omega⟩] = ![(⟨t, by omega⟩ : Fin (n + 1)), ⟨t + 1, by omega⟩] :=
    funext fun s ↦ by fin_cases s <;> simp [h0, h1]
  rw [rename_rename, hf, orderedProdEval_rename_Q, strand_mk, strandSucc_mk]

/-- The inductive step on unequal colours at the first strand and strand `t + 1`: the last
crossing and intertwiner contract to the parameter factor of strand `t + 1`. -/
private theorem claim_succ_of_ne (t : ℕ) (ht : t + 1 ≤ n) (ih : Claim P Λ n t (by omega))
    (i : Fin (n + 1) → I) (hi : i ⟨t + 1, by omega⟩ ≠ i 0) :
    y 0 ^ Λ (i 0) * crossingPrefix P n (t + 1) *
        resolutionIntertwinerWord P (t + 1) (by omega) * e i -
      orderedProdEval y (partialPolynomial P Λ (t + 1) i) * e i ∈ lastRelations P Λ n := by
  obtain ⟨ρ, h0, hs, hp, he⟩ := exists_perm_resolutionIntertwinerWord (P := P) (n := n) t
    (by omega)
  have h1 : ρ⁻¹ ⟨t + 1, by omega⟩ = ⟨t + 1, by omega⟩ :=
    Equiv.Perm.inv_eq_iff_eq.mpr (hs _ (by simp)).symm
  have h0' : ρ⁻¹ ⟨t, by omega⟩ = 0 := Equiv.Perm.inv_eq_iff_eq.mpr h0.symm
  obtain ⟨q, hq⟩ : ∃ q : MvPolynomial (Fin (n + 1)) k,
      q = rename ![0, ⟨t + 1, by omega⟩] (P.Q (i 0) (i ⟨t + 1, by omega⟩)) := ⟨_, rfl⟩
  have hj : (i ∘ ⇑ρ⁻¹) (strand ⟨t, by omega⟩) ≠ (i ∘ ⇑ρ⁻¹) (strandSucc ⟨t, by omega⟩) := by
    rw [Function.comp_apply, Function.comp_apply, strand_mk, strandSucc_mk, h0', h1]
    exact Ne.symm hi
  have hcol : (i ∘ ⇑ρ⁻¹) (strand ⟨t, by omega⟩) = i 0 ∧
      (i ∘ ⇑ρ⁻¹) (strandSucc ⟨t, by omega⟩) = i ⟨t + 1, by omega⟩ := by
    rw [Function.comp_apply, Function.comp_apply, strand_mk, strandSucc_mk, h0', h1]
    exact ⟨rfl, rfl⟩
  have key : crossingPrefix P n (t + 1) * resolutionIntertwinerWord P (t + 1) (by omega) * e i =
      crossingPrefix P n t * resolutionIntertwinerWord P t (by omega) * e i *
        orderedProdEval y q := by
    calc crossingPrefix P n (t + 1) * resolutionIntertwinerWord P (t + 1) (by omega) * e i
        = crossingPrefix P n t * (psi ⟨t, by omega⟩ * resolutionIntertwiner P ⟨t, by omega⟩ *
            e (i ∘ ⇑ρ⁻¹)) * resolutionIntertwinerWord P t (by omega) := by
          rw [crossingPrefix_succ t ht, resolutionIntertwinerWord_succ]
          simp only [mul_assoc, he]
      _ = crossingPrefix P n t * (orderedProdEval y (rename ρ q) *
            resolutionIntertwinerWord P t (by omega)) * e i := by
          rw [psi_mul_resolutionIntertwiner_mul_e_of_ne _ _ hj, hcol.1, hcol.2, hq,
            orderedProdEval_rename_perm_rename_Q t ht ρ h0 (hs _ (by simp))]
          simp only [mul_assoc]
          rw [← he]
      _ = _ := by
          rw [hp]
          simp only [mul_assoc, (commute_e_orderedProdEval_y i q).eq]
  convert mul_orderedProdEval_y_mem_blockCyclotomicRelations P Λ 1 n (n + 1) _ (ih i) q using 1
  rw [partialPolynomial_succ t ht, strandFactor, ite_eq_right hi, ← hq, orderedProdEval_y_mul,
    sub_mul]
  simp only [mul_assoc] at key ⊢
  rw [key, (commute_e_orderedProdEval_y i q).eq]

/-- The inductive step from no crossing to one crossing on equal colours: the cyclotomic
relation on the second strand absorbs the reflection term. -/
private theorem claim_one_of_eq (hn : 0 < n) (i : Fin (n + 1) → I)
    (hi : i ⟨1, by omega⟩ = i 0) :
    y 0 ^ Λ (i 0) * crossingPrefix P n 1 * resolutionIntertwinerWord P 1 (by omega) * e i -
      orderedProdEval y (partialPolynomial P Λ 1 i) * e i ∈ lastRelations P Λ n := by
  have hc : i (strand (⟨0, by omega⟩ : Fin (n + 1 - 1))) = i (strandSucc ⟨0, by omega⟩) := by
    rw [strand_mk, strandSucc_mk, hi]
    rfl
  have hA := aeval_y_mul_psi_mul_resolutionIntertwiner_mul_e (P := P) ⟨0, by omega⟩ i hc
    (Polynomial.X ^ Λ (i 0))
  have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
  simp only [Polynomial.aeval_X_pow, strand_mk, strandSucc_mk, h0, zero_add] at hA
  have hp1 : crossingPrefix P n 1 = psi ⟨0, by omega⟩ := by
    rw [crossingPrefix_succ 0 hn, crossingPrefix_zero, one_mul]
  rw [hp1, resolutionIntertwinerWord_succ, resolutionIntertwinerWord_zero, mul_one,
    partialPolynomial_succ 0 hn, partialPolynomial_zero, strandFactor, ite_eq_left hi, mul_one,
    orderedProdEval_X_pow]
  rw [hA, add_sub_cancel_left, ← hi, ← reflection_mul_e, mul_assoc,
    ← ((commute_y_e _ i).pow_left _).eq]
  exact Submodule.smul_mem _ _ (y_one_pow_mul_e_mem_lastRelations hn i)

omit [DecidableEq I] [Fintype I] in
/-- The resolution word moves the colour of the first strand to strand `u`. -/
private theorem comp_inv_apply_self {u : ℕ} (hu : u < n + 1) (i : Fin (n + 1) → I)
    {ρ : Equiv.Perm (Fin (n + 1))} (h0 : ρ 0 = ⟨u, hu⟩) : (i ∘ ⇑ρ⁻¹) ⟨u, hu⟩ = i 0 := by
  rw [Function.comp_apply, Equiv.Perm.inv_eq_iff_eq.mpr h0.symm]

omit [DecidableEq I] [Fintype I] in
/-- The resolution word does not move the colours beyond strand `u`. -/
private theorem comp_inv_apply_of_lt {u : ℕ} (i : Fin (n + 1) → I)
    {ρ : Equiv.Perm (Fin (n + 1))} (hs : ∀ s : Fin (n + 1), u < (s : ℕ) → ρ s = s)
    (s : Fin (n + 1)) (h : u < (s : ℕ)) : (i ∘ ⇑ρ⁻¹) s = i s := by
  rw [Function.comp_apply, Equiv.Perm.inv_eq_iff_eq.mpr (hs s h).symm]

/-- A crossing to the right of a crossing prefix moves past it. -/
private theorem crossingPrefix_mul_psi_mul {u : ℕ} (s : Fin (n + 1 - 1)) (hs : u < (s : ℕ))
    (x : QuiverHeckeAlgebra P (n + 1)) :
    crossingPrefix P n u * (psi s * x) = psi s * (crossingPrefix P n u * x) := by
  rw [← mul_assoc, ← (commute_psi_crossingPrefix u s hs).eq, mul_assoc]

/-- A crossing beyond the strands of a resolution word moves past it. -/
private theorem psi_mul_resolutionIntertwinerWord_mul {u : ℕ} (hu : u < n + 1)
    (s : Fin (n + 1 - 1)) (hs : u + 1 ≤ (s : ℕ)) (x : QuiverHeckeAlgebra P (n + 1)) :
    psi s * (resolutionIntertwinerWord P u hu * x) =
      resolutionIntertwinerWord P u hu * (psi s * x) := by
  rw [← mul_assoc, (commute_psi_resolutionIntertwinerWord u hu s hs).eq, mul_assoc]

/-- Evaluation at the dots moves past a sequence idempotent. -/
private theorem e_mul_orderedProdEval_mul (i : Fin (n + 1) → I)
    (p : MvPolynomial (Fin (n + 1)) k) (x : QuiverHeckeAlgebra P (n + 1)) :
    e i * (orderedProdEval y p * x) = orderedProdEval y p * (e i * x) := by
  rw [← mul_assoc, (commute_e_orderedProdEval_y i p).eq, mul_assoc]

/-- A power of the first dot moves past a crossing away from the first strand. -/
private theorem y_zero_pow_mul_psi_mul (r : Fin (n + 1 - 1)) (hr : 0 < (r : ℕ)) (m : ℕ)
    (x : QuiverHeckeAlgebra P (n + 1)) :
    y 0 ^ m * (psi r * x) = psi r * (y 0 ^ m * x) := by
  rw [← mul_assoc, ← ((commute_psi_y r 0 (by simp; omega) (by simp)).pow_right m).eq, mul_assoc]

/-- On three strands with equal outer colours and a different middle colour, the braid relation
moves the intertwiner `g_u` past the two crossings, leaving the braid defect. -/
private theorem psi_mul_psi_mul_resolutionIntertwiner_mul_e_of_ne (u : ℕ) (hu : u + 2 ≤ n)
    (j : Fin (n + 1) → I) (hne : j ⟨u, by omega⟩ ≠ j ⟨u + 1, by omega⟩)
    (heq : j ⟨u, by omega⟩ = j ⟨u + 1 + 1, by omega⟩) :
    psi ⟨u, by omega⟩ * psi ⟨u + 1, by omega⟩ *
        (resolutionIntertwiner P ⟨u, by omega⟩ * e j) =
      psi ⟨u + 1, by omega⟩ * psi ⟨u, by omega⟩ * psi ⟨u + 1, by omega⟩ * e j -
        orderedProdEval ![y ⟨u, by omega⟩, y ⟨u + 1 + 1, by omega⟩, y ⟨u + 1, by omega⟩]
          (P.braidPolynomial (j ⟨u, by omega⟩) (j ⟨u + 1, by omega⟩)) * e j := by
  have hbr := psi_braid (P := P) (r := ⟨u, by omega⟩) (s := ⟨u + 1, by omega⟩) rfl j
  rw [ite_eq_left heq, sub_mul] at hbr
  rw [resolutionIntertwiner_mul_e, ite_eq_right (by rwa [strand_mk, strandSucc_mk]),
    ← mul_assoc, ← hbr]
  abel

/-- On three strands of equal colour, the intertwiner `g_u` after the two crossings splits into
the dot difference `y_(u+1) - y_u` and the braid-rotated crossings times its square. -/
private theorem psi_mul_psi_mul_resolutionIntertwiner_mul_e_of_eq (u : ℕ) (hu : u + 2 ≤ n)
    (j : Fin (n + 1) → I) (h1 : j ⟨u, by omega⟩ = j ⟨u + 1, by omega⟩)
    (h2 : j ⟨u, by omega⟩ = j ⟨u + 1 + 1, by omega⟩) :
    psi ⟨u, by omega⟩ * psi ⟨u + 1, by omega⟩ *
        (resolutionIntertwiner P ⟨u, by omega⟩ * e j) =
      psi ⟨u, by omega⟩ * psi ⟨u + 1, by omega⟩ * (orderedProdEval y
        (X ⟨u + 1, by omega⟩ - X ⟨u, by omega⟩ : MvPolynomial (Fin (n + 1)) k) * e j) -
      psi ⟨u + 1, by omega⟩ * psi ⟨u, by omega⟩ * psi ⟨u + 1, by omega⟩ * e j *
        orderedProdEval y ((X ⟨u + 1, by omega⟩ - X ⟨u, by omega⟩) ^ 2 :
          MvPolynomial (Fin (n + 1)) k) := by
  have hbr := psi_braid (P := P) (r := ⟨u, by omega⟩) (s := ⟨u + 1, by omega⟩) rfl j
  rw [ite_eq_left h2, ← h1, P.braidPolynomial_self, map_zero, zero_mul, sub_mul,
    sub_eq_zero] at hbr
  have hsym : Commute (psi ⟨u, by omega⟩) (orderedProdEval (y (P := P))
      ((X ⟨u + 1, by omega⟩ - X ⟨u, by omega⟩) ^ 2 : MvPolynomial (Fin (n + 1)) k)) :=
    commute_psi_orderedProdEval_of_rename_swap_eq _ (by
      rw [map_pow, map_sub, rename_X, rename_X, strand_mk, strandSucc_mk, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      ring)
  have hg : resolutionIntertwiner P ⟨u, by omega⟩ * e j =
      orderedProdEval y (X ⟨u + 1, by omega⟩ - X ⟨u, by omega⟩ :
        MvPolynomial (Fin (n + 1)) k) * e j -
      orderedProdEval y ((X ⟨u + 1, by omega⟩ - X ⟨u, by omega⟩) ^ 2 :
        MvPolynomial (Fin (n + 1)) k) * psi ⟨u, by omega⟩ * e j := by
    rw [resolutionIntertwiner_mul_e, ite_eq_left (by rwa [strand_mk, strandSucc_mk]),
      reflection_def]
    simp only [← aevalOfCommute_y, map_pow, map_sub, aevalOfCommute_X, strand_mk,
      strandSucc_mk]
    noncomm_ring
  rw [hg, mul_sub, ← hsym.eq]
  congr 1
  rw [mul_assoc (psi _) (orderedProdEval y _), ← (commute_e_orderedProdEval_y _ _).eq,
    ← mul_assoc, ← mul_assoc, ← hbr]

/-- Kang–Kashiwara's reduction on equal colours at the first strand and strand `u + 2` and
unequal colours at strand `u + 1`: the braid relation splits the words of length `u + 2` into a
conjugate of the words of length `u + 1` and the braid defect. -/
private theorem crossingPrefix_mul_word_mul_e_of_ne (u : ℕ) (hu : u + 2 ≤ n)
    (i : Fin (n + 1) → I) (hne : i ⟨u + 1, by omega⟩ ≠ i 0) (heq : i ⟨u + 1 + 1, by omega⟩ = i 0) :
    crossingPrefix P n (u + 1 + 1) * resolutionIntertwinerWord P (u + 1) (by omega) * e i =
      psi ⟨u + 1, by omega⟩ * (crossingPrefix P n (u + 1) *
        resolutionIntertwinerWord P u (by omega) * psi ⟨u + 1, by omega⟩ * e i) -
      crossingPrefix P n u * resolutionIntertwinerWord P u (by omega) * e i *
        orderedProdEval y (rename ![0, ⟨u + 1 + 1, by omega⟩, ⟨u + 1, by omega⟩]
          (P.braidPolynomial (i 0) (i ⟨u + 1, by omega⟩))) := by
  have hs1 : u + 1 < n + 1 - 1 := by omega
  have hu0 : u < n + 1 := by omega
  obtain ⟨ρ, h0, hs, hp, he⟩ := exists_perm_resolutionIntertwinerWord (P := P) (n := n) u
    (by omega)
  have hB : orderedProdEval y (rename ρ (rename ![0, ⟨u + 1 + 1, by omega⟩, ⟨u + 1, by omega⟩]
      (P.braidPolynomial (i 0) (i ⟨u + 1, by omega⟩)))) =
      orderedProdEval ![y ⟨u, by omega⟩, y ⟨u + 1 + 1, by omega⟩, y (P := P) ⟨u + 1, by omega⟩]
        (P.braidPolynomial (i 0) (i ⟨u + 1, by omega⟩)) := by
    rw [rename_rename, orderedProdEval_rename_of_pairwise_commute (fun _ _ _ ↦ commute_y _ _)]
    exact congrArg (fun x ↦ orderedProdEval x _) (funext fun s ↦ by
      fin_cases s <;>
        simp [h0, hs ⟨u + 1 + 1, by omega⟩ (show u < u + 1 + 1 by omega),
          hs ⟨u + 1, by omega⟩ (show u < u + 1 by omega)])
  have hp' (p : MvPolynomial (Fin (n + 1)) k) (x : QuiverHeckeAlgebra P (n + 1)) :
      orderedProdEval y (rename ρ p) * (resolutionIntertwinerWord P u hu0 * x) =
        resolutionIntertwinerWord P u hu0 * (orderedProdEval y p * x) := by
    rw [← mul_assoc, hp, mul_assoc]
  have h0' := comp_inv_apply_self _ i h0
  have h1' := comp_inv_apply_of_lt i hs ⟨u + 1, by omega⟩ (by simp)
  have h2' := comp_inv_apply_of_lt i hs ⟨u + 1 + 1, by omega⟩ (by simp)
  have hj1 : (i ∘ ⇑ρ⁻¹) ⟨u, by omega⟩ ≠ (i ∘ ⇑ρ⁻¹) ⟨u + 1, by omega⟩ := by
    rw [h0', h1']
    exact Ne.symm hne
  have hj2 : (i ∘ ⇑ρ⁻¹) ⟨u, by omega⟩ = (i ∘ ⇑ρ⁻¹) ⟨u + 1 + 1, by omega⟩ := by
    rw [h0', h2', heq]
  rw [crossingPrefix_succ (u + 1) (by omega), crossingPrefix_succ u (by omega),
    resolutionIntertwinerWord_succ]
  calc crossingPrefix P n u * psi ⟨u, by omega⟩ * psi ⟨u + 1, by omega⟩ *
        (resolutionIntertwiner P ⟨u, by omega⟩ * resolutionIntertwinerWord P u (by omega)) * e i
      = crossingPrefix P n u * (psi ⟨u, by omega⟩ * psi ⟨u + 1, by omega⟩ *
          (resolutionIntertwiner P ⟨u, by omega⟩ * e (i ∘ ⇑ρ⁻¹))) *
          resolutionIntertwinerWord P u (by omega) := by
        simp only [mul_assoc, he]
    _ = _ := by
        rw [psi_mul_psi_mul_resolutionIntertwiner_mul_e_of_ne u hu _ hj1 hj2, h0', h1', ← hB,
          mul_sub, sub_mul]
        simp only [mul_assoc, ← he, hp', crossingPrefix_mul_psi_mul (u := u) ⟨u + 1, hs1⟩ (by simp),
          psi_mul_resolutionIntertwinerWord_mul (u := u) hu0 ⟨u + 1, hs1⟩ le_rfl,
          (commute_e_orderedProdEval_y i _).eq]

/-- Evaluation of a polynomial in three variables renamed to three strands. -/
private theorem orderedProdEval_rename_vec₃ (a b c : Fin (n + 1)) (p : MvPolynomial (Fin 3) k) :
    orderedProdEval (y (P := P)) (rename ![a, b, c] p) = orderedProdEval ![y a, y b, y c] p := by
  rw [orderedProdEval_rename_of_pairwise_commute (fun _ _ _ ↦ commute_y _ _)]
  exact congrArg (fun x ↦ orderedProdEval x p) (funext fun s ↦ by fin_cases s <;> rfl)

/-- The words of length `u + 2` in terms of the words of lengths `u + 1` and `u`, on equal
colours at the first strand and strand `u + 2` and unequal colours at strand `u + 1`. The first
term is conjugated by the crossing `ψ_(u+1)`, the second carries the braid defect. -/
private theorem lhs_succ_succ_of_ne (u : ℕ) (hu : u + 2 ≤ n) (i : Fin (n + 1) → I)
    (hne : i ⟨u + 1, by omega⟩ ≠ i 0) (heq : i ⟨u + 1 + 1, by omega⟩ = i 0) :
    y 0 ^ Λ (i 0) * crossingPrefix P n (u + 1 + 1) *
        resolutionIntertwinerWord P (u + 1 + 1) (by omega) * e i =
      psi ⟨u + 1, by omega⟩ * (y 0 ^ Λ (i 0) * crossingPrefix P n (u + 1) *
        resolutionIntertwinerWord P (u + 1) (by omega) *
          e (i ∘ Equiv.swap ⟨u + 1, by omega⟩ ⟨u + 1 + 1, by omega⟩)) * psi ⟨u + 1, by omega⟩ -
      y 0 ^ Λ (i 0) * crossingPrefix P n u * resolutionIntertwinerWord P u (by omega) * e i *
        orderedProdEval y ((X ⟨u + 1 + 1, by omega⟩ - X 0) *
          rename ![0, ⟨u + 1 + 1, by omega⟩, ⟨u + 1, by omega⟩]
            (P.braidPolynomial (i 0) (i ⟨u + 1, by omega⟩))) := by
  have hs1 : u + 1 < n + 1 - 1 := by omega
  set i' := i ∘ Equiv.swap (⟨u + 1, by omega⟩ : Fin (n + 1)) ⟨u + 1 + 1, by omega⟩ with hi'
  have hi'0 : i' ⟨u + 1, by omega⟩ = i' 0 := by
    simp only [hi', Function.comp_apply, Equiv.swap_apply_left, heq]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
  have e38 := crossingPrefix_mul_word_succ_mul_e_of_eq (P := P) (u + 1) hu i heq
  have e38' := crossingPrefix_mul_word_succ_mul_e_of_eq (P := P) u (by omega) i' hi'0
  have core := crossingPrefix_mul_word_mul_e_of_ne (P := P) u hu i hne heq
  have hpsi : psi (P := P) ⟨u + 1, hs1⟩ * e i *
      orderedProdEval y (X ⟨u + 1 + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) =
      orderedProdEval y (X ⟨u + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) * e i' *
        psi ⟨u + 1, hs1⟩ := by
    rw [mul_assoc, (commute_e_orderedProdEval_y i _).eq, ← mul_assoc,
      psi_mul_orderedProdEval_y_mul_e,
      ite_eq_right (by rw [strand_mk, strandSucc_mk, heq]; exact hne), sub_zero,
      mul_assoc _ (psi _), psi_mul_e, ← mul_assoc]
    congr 2
    simp only [map_sub, rename_X, strand_mk, strandSucc_mk, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
  calc y 0 ^ Λ (i 0) * crossingPrefix P n (u + 1 + 1) *
        resolutionIntertwinerWord P (u + 1 + 1) (by omega) * e i
      = y 0 ^ Λ (i 0) * (crossingPrefix P n (u + 1 + 1) *
          resolutionIntertwinerWord P (u + 1 + 1) (by omega) * e i) := by simp only [mul_assoc]
    _ = _ := by
      simp only [mul_assoc] at hpsi
      have e38'' (x : QuiverHeckeAlgebra P (n + 1)) :
          crossingPrefix P n (u + 1) * (resolutionIntertwinerWord P (u + 1) (by omega) *
            (e i' * x)) = crossingPrefix P n (u + 1) * (resolutionIntertwinerWord P u (by omega) *
              (e i' * (orderedProdEval y (X ⟨u + 1, by omega⟩ - X 0 :
                MvPolynomial (Fin (n + 1)) k) * x))) := by
        simpa only [mul_assoc] using congrArg (· * x) e38'
      have hbB (p q : MvPolynomial (Fin (n + 1)) k) :
          orderedProdEval (y (P := P)) p * orderedProdEval y q =
            orderedProdEval y q * orderedProdEval y p := by
        rw [← orderedProdEval_y_mul, mul_comm, orderedProdEval_y_mul]
      rw [e38, core, orderedProdEval_y_mul, hbB (X _ - X 0)]
      simp only [sub_mul, mul_sub, mul_assoc, hpsi, y_zero_pow_mul_psi_mul ⟨u + 1, hs1⟩ (by simp),
        ← e_mul_orderedProdEval_mul, e38'']

/-- The parameter polynomial is symmetric under exchanging both its colours and its
variables. -/
private theorem orderedProdEval_Q_swap (a b : Fin (n + 1)) (c d : I) :
    orderedProdEval ![y a, y b] (P.Q d c) = orderedProdEval ![y (P := P) b, y a] (P.Q c d) := by
  rw [← P.rename_swap_Q c d, orderedProdEval_rename_of_pairwise_commute
    (fun r s _ ↦ by fin_cases r <;> fin_cases s <;> exact commute_y _ _)]
  exact congrArg (fun x ↦ orderedProdEval x _) (funext fun s ↦ by fin_cases s <;> rfl)

/-- The inductive step on equal colours at the first strand and strand `u + 2` and unequal
colours at strand `u + 1`, Kang–Kashiwara's case (ii)(a): the conjugated words of length
`u + 1` and the braid defect combine to the parameter factor of strand `u + 1`. -/
private theorem claim_succ_succ_of_ne (u : ℕ) (hu : u + 2 ≤ n) (ih0 : Claim P Λ n u (by omega))
    (ih1 : Claim P Λ n (u + 1) (by omega)) (i : Fin (n + 1) → I)
    (hne : i ⟨u + 1, by omega⟩ ≠ i 0) (heq : i ⟨u + 1 + 1, by omega⟩ = i 0) :
    y 0 ^ Λ (i 0) * crossingPrefix P n (u + 1 + 1) *
        resolutionIntertwinerWord P (u + 1 + 1) (by omega) * e i -
      orderedProdEval y (partialPolynomial P Λ (u + 1 + 1) i) * e i ∈ lastRelations P Λ n := by
  have hs1 : u + 1 < n + 1 - 1 := by omega
  set i' := i ∘ Equiv.swap (⟨u + 1, by omega⟩ : Fin (n + 1)) ⟨u + 1 + 1, by omega⟩ with hi'
  have hagree (a : Fin (n + 1)) (ha : (a : ℕ) ≤ u) : i' a = i a := by
    rw [hi', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega
  have hi'0 : i' 0 = i 0 := hagree 0 (Nat.zero_le _)
  have hΦ : partialPolynomial P Λ (u + 1) i' = partialPolynomial P Λ u i := by
    rw [partialPolynomial_succ u (by omega), strandFactor, ite_eq_left (by
      rw [hi'0, hi', Function.comp_apply, Equiv.swap_apply_left, heq]), mul_one,
      partialPolynomial_congr u hagree]
  have hcΦ := commute_psi_partialPolynomial (P := P) (Λ := Λ) u ⟨u + 1, hs1⟩ (by simp) i
  have hZ : psi (P := P) ⟨u + 1, hs1⟩ *
        (orderedProdEval y (partialPolynomial P Λ (u + 1) i') * e i') *
        psi ⟨u + 1, hs1⟩ - orderedProdEval y (partialPolynomial P Λ u i) * e i *
        orderedProdEval y ((X ⟨u + 1 + 1, by omega⟩ - X 0) *
          rename ![0, ⟨u + 1 + 1, by omega⟩, ⟨u + 1, by omega⟩]
            (P.braidPolynomial (i 0) (i ⟨u + 1, by omega⟩))) =
      orderedProdEval y (partialPolynomial P Λ (u + 1 + 1) i) * e i := by
    have hee : e (P := P) i' * psi ⟨u + 1, hs1⟩ = psi ⟨u + 1, hs1⟩ * e i :=
      (psi_mul_e (P := P) ⟨u + 1, hs1⟩ i).symm
    rw [hΦ, ← mul_assoc, hcΦ.eq, mul_assoc, mul_assoc, hee, ← mul_assoc (psi _),
      psi_mul_self_mul_e, orderedProdEval_y_mul, map_sub, orderedProdEval_X, orderedProdEval_X,
      orderedProdEval_rename_vec₃, sub_mul_orderedProdEval_braidPolynomial,
      partialPolynomial_succ (u + 1) hu, partialPolynomial_succ u (by omega), strandFactor,
      strandFactor, ite_eq_right hne, ite_eq_left heq, mul_one, orderedProdEval_y_mul,
      orderedProdEval_rename_Q]
    have hc (a : Fin (n + 1)) : Commute (e i) (orderedProdEval ![y (P := P) a, y ⟨u + 1, by omega⟩]
        (P.Q (i 0) (i ⟨u + 1, by omega⟩))) := by
      rw [← orderedProdEval_rename_Q]
      exact commute_e_orderedProdEval_y i _
    rw [heq, orderedProdEval_Q_swap, mul_assoc, ((hc _).sub_right (hc 0)).eq]
    noncomm_ring
  have h1 := ih1 i'
  rw [hi'0] at h1
  have hmem := sub_mem (mul_psi_mem_lastRelations (Submodule.smul_mem _ (psi ⟨u + 1, hs1⟩) h1)
    ⟨u + 1, hs1⟩ (by simp)) (mul_orderedProdEval_y_mem_blockCyclotomicRelations P Λ 1 n (n + 1) _
      (ih0 i) ((X ⟨u + 1 + 1, by omega⟩ - X 0) *
        rename ![0, ⟨u + 1 + 1, by omega⟩, ⟨u + 1, by omega⟩]
          (P.braidPolynomial (i 0) (i ⟨u + 1, by omega⟩))))
  convert hmem using 1
  rw [lhs_succ_succ_of_ne u hu i hne heq, ← hZ, smul_eq_mul]
  noncomm_ring

/-- Kang–Kashiwara's reduction on equal colours at the first strand and strands `u + 1` and
`u + 2`: the words of length `u + 2` in terms of the words of length `u + 1` and their
conjugate by the crossing `ψ_(u+1)`. -/
private theorem crossingPrefix_mul_word_mul_e_of_eq (u : ℕ) (hu : u + 2 ≤ n)
    (i : Fin (n + 1) → I) (h1 : i ⟨u + 1, by omega⟩ = i 0) (h2 : i ⟨u + 1 + 1, by omega⟩ = i 0) :
    crossingPrefix P n (u + 1 + 1) * resolutionIntertwinerWord P (u + 1) (by omega) * e i =
      crossingPrefix P n (u + 1) * resolutionIntertwinerWord P u (by omega) *
          psi ⟨u + 1, by omega⟩ *
          orderedProdEval y (X ⟨u + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) * e i -
        psi ⟨u + 1, by omega⟩ * (crossingPrefix P n (u + 1) *
          resolutionIntertwinerWord P u (by omega) * psi ⟨u + 1, by omega⟩ *
          orderedProdEval y ((X ⟨u + 1, by omega⟩ - X 0) ^ 2 : MvPolynomial (Fin (n + 1)) k) *
            e i) := by
  have hs1 : u + 1 < n + 1 - 1 := by omega
  have hu0 : u < n + 1 := by omega
  obtain ⟨ρ, h0, hs, hp, he⟩ := exists_perm_resolutionIntertwinerWord (P := P) (n := n) u hu0
  have hρ1 : orderedProdEval (y (P := P)) (rename ρ (X ⟨u + 1, by omega⟩ - X 0 :
      MvPolynomial (Fin (n + 1)) k)) =
      orderedProdEval y (X ⟨u + 1, by omega⟩ - X ⟨u, hu0⟩ : MvPolynomial (Fin (n + 1)) k) := by
    rw [map_sub, rename_X, rename_X, h0, hs _ (by simp)]
  have hρ2 : orderedProdEval (y (P := P)) (rename ρ ((X ⟨u + 1, by omega⟩ - X 0) ^ 2 :
      MvPolynomial (Fin (n + 1)) k)) =
      orderedProdEval y ((X ⟨u + 1, by omega⟩ - X ⟨u, hu0⟩) ^ 2 :
        MvPolynomial (Fin (n + 1)) k) := by
    rw [map_pow, map_sub, rename_X, rename_X, h0, hs _ (by simp)]
  have hp' (p : MvPolynomial (Fin (n + 1)) k) (x : QuiverHeckeAlgebra P (n + 1)) :
      orderedProdEval y (rename ρ p) * (resolutionIntertwinerWord P u hu0 * x) =
        resolutionIntertwinerWord P u hu0 * (orderedProdEval y p * x) := by
    rw [← mul_assoc, hp, mul_assoc]
  have h0' := comp_inv_apply_self _ i h0
  have h1' := comp_inv_apply_of_lt i hs ⟨u + 1, by omega⟩ (by simp)
  have h2' := comp_inv_apply_of_lt i hs ⟨u + 1 + 1, by omega⟩ (by simp)
  rw [crossingPrefix_succ (u + 1) (by omega), crossingPrefix_succ u (by omega),
    resolutionIntertwinerWord_succ]
  calc crossingPrefix P n u * psi ⟨u, by omega⟩ * psi ⟨u + 1, by omega⟩ *
        (resolutionIntertwiner P ⟨u, by omega⟩ * resolutionIntertwinerWord P u (by omega)) * e i
      = crossingPrefix P n u * (psi ⟨u, by omega⟩ * psi ⟨u + 1, by omega⟩ *
          (resolutionIntertwiner P ⟨u, by omega⟩ * e (i ∘ ⇑ρ⁻¹))) *
          resolutionIntertwinerWord P u (by omega) := by
        simp only [mul_assoc, he]
    _ = _ := by
        rw [psi_mul_psi_mul_resolutionIntertwiner_mul_e_of_eq u hu _ (by rw [h0', h1', h1])
          (by rw [h0', h2', h2])]
        simp only [sub_mul, mul_sub, mul_assoc, ← hρ1, ← hρ2, e_mul_orderedProdEval_mul, ← he,
          hp', crossingPrefix_mul_psi_mul (u := u) ⟨u + 1, hs1⟩ (by simp),
          psi_mul_resolutionIntertwinerWord_mul (u := u) hu0 ⟨u + 1, hs1⟩ le_rfl]

/-- The equal-colour identity closing Kang–Kashiwara's case (ii)(b): on equal colours at
strands `s` and `s + 1`,
`((y_(s+1) - y_0) ψ_s - ψ_s (y_(s+1) - y_0) ψ_s (y_s - y_0)) e(i) = e(i)`. -/
private theorem sub_mul_psi_mul_e_of_eq (s : Fin (n + 1 - 1)) (hs : 0 < (s : ℕ))
    (i : Fin (n + 1) → I) (h : i ⟨s, by omega⟩ = i ⟨s + 1, by omega⟩) :
    orderedProdEval y (X ⟨s + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) *
        (psi s * e i) - psi s * (orderedProdEval y
          (X ⟨s + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) * (psi s *
            (orderedProdEval y (X ⟨s, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) *
              e (P := P) i))) = e i := by
  simp only [map_sub, orderedProdEval_X]
  have hc0 := commute_psi_y (P := P) s 0 (by simp; omega) (by simp)
  have F1 : psi (P := P) s * ((y ⟨s + 1, by omega⟩ - y 0) * e i) =
      (y ⟨s, by omega⟩ - y 0) * (psi s * e i) + e i := by
    have h1 := psi_mul_y (P := P) s i
    rw [ite_eq_left h, add_mul, one_mul] at h1
    rw [sub_mul, mul_sub, ← mul_assoc, h1, ← mul_assoc (psi s) (y 0), hc0.eq]
    noncomm_ring
  have F2 : psi (P := P) s * ((y ⟨s, by omega⟩ - y 0) * e i) =
      (y ⟨s + 1, by omega⟩ - y 0) * (psi s * e i) - e i := by
    have h2 := y_mul_psi (P := P) s i
    rw [ite_eq_left h, add_mul, one_mul] at h2
    have h2' : psi (P := P) s * y ⟨s, by omega⟩ * e i =
        y ⟨s + 1, by omega⟩ * psi s * e i - e i := by
      rw [h2]
      abel
    rw [sub_mul, mul_sub, ← mul_assoc, h2', ← mul_assoc (psi s) (y 0), hc0.eq]
    noncomm_ring
  have Fc := (commute_psi_e_of_eq (P := P) s h).eq
  have F3 := psi_mul_self_mul_e_of_eq (P := P) s h
  have hae : (y ⟨s, by omega⟩ - y 0) * e i = e i * (y (P := P) ⟨s, by omega⟩ - y 0) :=
    ((commute_y_e _ i).sub_left (commute_y_e _ i)).eq
  have hz : (y (P := P) ⟨s, by omega⟩ - y 0) * (psi s * e i) * psi s = 0 := by
    rw [mul_assoc, mul_assoc, ← Fc, ← mul_assoc (psi s), F3, mul_zero]
  calc (y ⟨s + 1, by omega⟩ - y 0) * (psi s * e i) - psi s * ((y ⟨s + 1, by omega⟩ - y 0) *
        (psi s * ((y ⟨s, by omega⟩ - y 0) * e i)))
      = (y ⟨s + 1, by omega⟩ - y 0) * (psi s * e i) -
          (psi s * ((y ⟨s + 1, by omega⟩ - y 0) * e i) * psi s) * (y ⟨s, by omega⟩ - y 0) := by
        rw [hae, ← mul_assoc (psi s) (e i), Fc]
        simp only [mul_assoc]
    _ = (y ⟨s + 1, by omega⟩ - y 0) * (psi s * e i) - psi s * ((y ⟨s, by omega⟩ - y 0) * e i) := by
        rw [F1, add_mul, add_mul, hz, zero_mul, zero_add, ← Fc, mul_assoc, ← hae]
    _ = e i := by rw [F2, sub_sub_cancel]

/-- The words of length `u + 2` in terms of the words of length `u + 1`, on equal colours at the
first strand and strands `u + 1` and `u + 2`. -/
private theorem lhs_succ_succ_of_eq (u : ℕ) (hu : u + 2 ≤ n) (i : Fin (n + 1) → I)
    (h1 : i ⟨u + 1, by omega⟩ = i 0) (h2 : i ⟨u + 1 + 1, by omega⟩ = i 0) :
    y 0 ^ Λ (i 0) * crossingPrefix P n (u + 1 + 1) *
        resolutionIntertwinerWord P (u + 1 + 1) (by omega) * e i =
      y 0 ^ Λ (i 0) * crossingPrefix P n (u + 1) *
          resolutionIntertwinerWord P (u + 1) (by omega) * e i *
          orderedProdEval y (X ⟨u + 1 + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) *
          psi ⟨u + 1, by omega⟩ -
        psi ⟨u + 1, by omega⟩ * (y 0 ^ Λ (i 0) * crossingPrefix P n (u + 1) *
          resolutionIntertwinerWord P (u + 1) (by omega) * e i) *
          orderedProdEval y (X ⟨u + 1 + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) *
          psi ⟨u + 1, by omega⟩ *
          orderedProdEval y (X ⟨u + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) := by
  have hs1 : u + 1 < n + 1 - 1 := by omega
  have e38 := crossingPrefix_mul_word_succ_mul_e_of_eq (P := P) (u + 1) hu i h2
  have e38' := crossingPrefix_mul_word_succ_mul_e_of_eq (P := P) u (by omega) i h1
  have core := crossingPrefix_mul_word_mul_e_of_eq (P := P) u hu i h1 h2
  have hψe := (commute_psi_e_of_eq (P := P) (r := ⟨u + 1, hs1⟩) (i := i) (h1.trans h2.symm)).eq
  have hab : Commute (psi ⟨u + 1, hs1⟩) (orderedProdEval (y (P := P))
      ((X ⟨u + 1, by omega⟩ - X 0) * (X ⟨u + 1 + 1, by omega⟩ - X 0) :
        MvPolynomial (Fin (n + 1)) k)) :=
    commute_psi_orderedProdEval_of_rename_swap_eq _ (by
      rw [map_mul, map_sub, map_sub, rename_X, rename_X, rename_X, strand_mk, strandSucc_mk,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), mul_comm])
  have h1' : psi (P := P) ⟨u + 1, hs1⟩ * (orderedProdEval y (X ⟨u + 1, by omega⟩ - X 0 :
      MvPolynomial (Fin (n + 1)) k) * (e i * orderedProdEval y (X ⟨u + 1 + 1, by omega⟩ - X 0 :
        MvPolynomial (Fin (n + 1)) k))) =
      e i * (orderedProdEval y (X ⟨u + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) *
        (orderedProdEval y (X ⟨u + 1 + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) *
          psi ⟨u + 1, hs1⟩)) := by
    rw [← e_mul_orderedProdEval_mul, ← mul_assoc, hψe, mul_assoc, ← orderedProdEval_y_mul, hab.eq,
      orderedProdEval_y_mul, mul_assoc]
  have h2' : psi (P := P) ⟨u + 1, hs1⟩ * (orderedProdEval y ((X ⟨u + 1, by omega⟩ - X 0) ^ 2 :
      MvPolynomial (Fin (n + 1)) k) * (e i * orderedProdEval y (X ⟨u + 1 + 1, by omega⟩ - X 0 :
        MvPolynomial (Fin (n + 1)) k))) =
      e i * (orderedProdEval y (X ⟨u + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) *
        (orderedProdEval y (X ⟨u + 1 + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) *
          (psi ⟨u + 1, hs1⟩ * orderedProdEval y (X ⟨u + 1, by omega⟩ - X 0 :
            MvPolynomial (Fin (n + 1)) k)))) := by
    rw [← e_mul_orderedProdEval_mul, ← mul_assoc, hψe, mul_assoc, ← orderedProdEval_y_mul,
      show ((X ⟨u + 1, by omega⟩ - X 0) ^ 2 * (X ⟨u + 1 + 1, by omega⟩ - X 0) :
        MvPolynomial (Fin (n + 1)) k) = (X ⟨u + 1, by omega⟩ - X 0) *
          (X ⟨u + 1 + 1, by omega⟩ - X 0) * (X ⟨u + 1, by omega⟩ - X 0) by ring,
      orderedProdEval_y_mul, ← mul_assoc (psi _) (orderedProdEval y _), hab.eq,
      orderedProdEval_y_mul]
    simp only [mul_assoc]
  have e38'' (x : QuiverHeckeAlgebra P (n + 1)) :
      crossingPrefix P n (u + 1) * (resolutionIntertwinerWord P (u + 1) (by omega) *
        (e i * x)) = crossingPrefix P n (u + 1) * (resolutionIntertwinerWord P u (by omega) *
          (e i * (orderedProdEval y (X ⟨u + 1, by omega⟩ - X 0 :
            MvPolynomial (Fin (n + 1)) k) * x))) := by
    simpa only [mul_assoc] using congrArg (· * x) e38'
  calc y 0 ^ Λ (i 0) * crossingPrefix P n (u + 1 + 1) *
        resolutionIntertwinerWord P (u + 1 + 1) (by omega) * e i
      = y 0 ^ Λ (i 0) * (crossingPrefix P n (u + 1 + 1) *
          resolutionIntertwinerWord P (u + 1 + 1) (by omega) * e i) := by simp only [mul_assoc]
    _ = _ := by
      rw [e38, core]
      simp only [sub_mul, mul_sub, mul_assoc, h1', h2',
        y_zero_pow_mul_psi_mul ⟨u + 1, hs1⟩ (by simp), e38'']

/-- The inductive step on equal colours at the first strand and strands `u + 1` and `u + 2`,
Kang–Kashiwara's case (ii)(b): the words of length `u + 1` and their conjugate combine to the
same partial product. -/
private theorem claim_succ_succ_of_eq (u : ℕ) (hu : u + 2 ≤ n)
    (ih1 : Claim P Λ n (u + 1) (by omega)) (i : Fin (n + 1) → I)
    (h1 : i ⟨u + 1, by omega⟩ = i 0) (h2 : i ⟨u + 1 + 1, by omega⟩ = i 0) :
    y 0 ^ Λ (i 0) * crossingPrefix P n (u + 1 + 1) *
        resolutionIntertwinerWord P (u + 1 + 1) (by omega) * e i -
      orderedProdEval y (partialPolynomial P Λ (u + 1 + 1) i) * e i ∈ lastRelations P Λ n := by
  have hs1 : u + 1 < n + 1 - 1 := by omega
  have hΦ : partialPolynomial P Λ (u + 1) i = partialPolynomial P Λ u i := by
    rw [partialPolynomial_succ u (by omega), strandFactor, ite_eq_left h1, mul_one]
  have hcΦ := commute_psi_partialPolynomial (P := P) (Λ := Λ) u ⟨u + 1, hs1⟩ (by simp) i
  have hψe := (commute_psi_e_of_eq (P := P) (r := ⟨u + 1, hs1⟩) (i := i) (h1.trans h2.symm)).eq
  have hZ : orderedProdEval (y (P := P)) (partialPolynomial P Λ (u + 1) i) * e i *
        orderedProdEval y (X ⟨u + 1 + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) *
        psi ⟨u + 1, hs1⟩ -
      psi ⟨u + 1, hs1⟩ * (orderedProdEval y (partialPolynomial P Λ (u + 1) i) * e i) *
        orderedProdEval y (X ⟨u + 1 + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) *
        psi ⟨u + 1, hs1⟩ *
        orderedProdEval y (X ⟨u + 1, by omega⟩ - X 0 : MvPolynomial (Fin (n + 1)) k) =
      orderedProdEval y (partialPolynomial P Λ (u + 1 + 1) i) * e i := by
    have hΨ (x : QuiverHeckeAlgebra P (n + 1)) :
        psi ⟨u + 1, hs1⟩ * (orderedProdEval y (partialPolynomial P Λ u i) * x) =
          orderedProdEval y (partialPolynomial P Λ u i) * (psi ⟨u + 1, hs1⟩ * x) := by
      rw [← mul_assoc, hcΦ.eq, mul_assoc]
    rw [partialPolynomial_succ (u + 1) hu, strandFactor, ite_eq_left h2, mul_one, hΦ]
    simp only [mul_assoc, hΨ, (commute_e_orderedProdEval_y i _).eq, ← hψe]
    rw [← mul_sub, sub_mul_psi_mul_e_of_eq ⟨u + 1, hs1⟩ (by simp) i (h1.trans h2.symm)]
  have hmem := sub_mem
    (mul_psi_mem_lastRelations (mul_orderedProdEval_y_mem_blockCyclotomicRelations P Λ 1 n
      (n + 1) _ (ih1 i) (X ⟨u + 1 + 1, by omega⟩ - X 0)) ⟨u + 1, hs1⟩ (by simp))
    (mul_orderedProdEval_y_mem_blockCyclotomicRelations P Λ 1 n (n + 1) _
      (mul_psi_mem_lastRelations (mul_orderedProdEval_y_mem_blockCyclotomicRelations P Λ 1 n
        (n + 1) _ (Submodule.smul_mem _ (psi ⟨u + 1, hs1⟩) (ih1 i))
          (X ⟨u + 1 + 1, by omega⟩ - X 0)) ⟨u + 1, hs1⟩ (by simp)) (X ⟨u + 1, by omega⟩ - X 0))
  convert hmem using 1
  rw [lhs_succ_succ_of_eq u hu i h1 h2, ← hZ, smul_eq_mul]
  noncomm_ring

/-- Kang–Kashiwara (4.25) for the words of every length `t ≤ n`, by strong induction on `t`. -/
private theorem claim (t : ℕ) (ht : t ≤ n) : Claim P Λ n t ht := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i
    rcases t with _ | _ | u
    · rw [crossingPrefix_zero, resolutionIntertwinerWord_zero, partialPolynomial_zero,
        orderedProdEval_X_pow, mul_one, mul_one, sub_self]
      exact zero_mem _
    · by_cases h : i ⟨1, by omega⟩ = i 0
      · exact claim_one_of_eq (by omega) i h
      · exact claim_succ_of_ne 0 ht (ih 0 (by omega) (by omega)) i h
    · by_cases h2 : i ⟨u + 1 + 1, by omega⟩ = i 0
      · by_cases h1 : i ⟨u + 1, by omega⟩ = i 0
        · exact claim_succ_succ_of_eq u ht (ih (u + 1) (by omega) (by omega)) i h1 h2
        · exact claim_succ_succ_of_ne u ht (ih u (by omega) (by omega))
            (ih (u + 1) (by omega) (by omega)) i h1 h2
      · exact claim_succ_of_ne (u + 1) ht (ih (u + 1) (by omega) (by omega)) i h2

end Induction

/-- Kang–Kashiwara (4.25): modulo the relations of `K₁`, the cyclotomic resolution differential
followed by the reverse resolution word, `a^Λ(y₁) ψ₁ ⋯ ψₙ g_n ⋯ g_1`, is the family of the
polynomials `A_i = y₁ ^ Λ(i₁) ∏_(a : iₐ ≠ i₁) Q_(i₁,iₐ)(y₁, yₐ)` cut by the sequence
idempotents. -/
theorem cyclotomicFactor_mul_resolutionCrossingWord_mul_resolutionIntertwinerWord_sub_mem :
    cyclotomicFactor P Λ n * resolutionCrossingWord P n *
        resolutionIntertwinerWord P n (by omega) -
      polynomialFamilyMap P (n + 1) (resolutionCompositePolynomial P Λ) ∈
      blockCyclotomicRelations P Λ 1 n (n + 1) (by omega) := by
  rw [← mul_one (cyclotomicFactor P Λ n * _ * _), ← mul_one (polynomialFamilyMap _ _ _), ← sum_e,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun i _ ↦ ?_
  have hw : e i * (resolutionCrossingWord P n * resolutionIntertwinerWord P n (by omega)) =
      resolutionCrossingWord P n * resolutionIntertwinerWord P n (by omega) * e i := by
    rw [← mul_assoc, e_mul_resolutionCrossingWord, mul_assoc, e_mul_resolutionIntertwinerWord,
      ← mul_assoc]
    congr 2
    ext
    simp
  convert claim n le_rfl i using 2
  · rw [crossingPrefix_self, mul_assoc (cyclotomicFactor P Λ n), mul_assoc, ← hw, ← mul_assoc,
      cyclotomicFactor_mul_e, mul_assoc, hw]
    simp only [mul_assoc]
  · rw [polynomialFamilyMap_mul_e, partialPolynomial_self]

end TauCeti.KLR.QuiverHeckeAlgebra

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n : ℕ)

/-- Kang–Kashiwara, Theorem 4.15: the cyclotomic resolution differential `P : K₁ → K₀` followed
by the reverse map `Q : K₀ → K₁` is right multiplication by the family of polynomials
`A_i = y₁ ^ Λ(i₁) ∏_(a : iₐ ≠ i₁) Q_(i₁,iₐ)(y₁, yₐ)` cut by the sequence idempotents. -/
theorem resolutionIntertwinerMap_resolutionDifferential_mk (x : QuiverHeckeAlgebra P (n + 1)) :
    resolutionIntertwinerMap P Λ n (resolutionDifferential P Λ n (mk P Λ 1 n (n + 1) _ x)) =
      mk P Λ 1 n (n + 1) (by omega)
        (x * polynomialFamilyMap P (n + 1) (resolutionCompositePolynomial P Λ)) := by
  rw [resolutionDifferential_mk, resolutionIntertwinerMap_mk, mk_eq_mk_iff, mul_assoc x,
    ← mul_sub]
  exact Submodule.smul_mem _ x
    (cyclotomicFactor_mul_resolutionCrossingWord_mul_resolutionIntertwinerWord_sub_mem)

end TauCeti.KLR.BlockCyclotomicModule
