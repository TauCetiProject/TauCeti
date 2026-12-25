/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Combinatorics.Young.SkewTableau.Reverse
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur

/-!
# The symmetry of skew Kostka numbers

The skew Schur polynomials are symmetric, being specializations of the skew Schur functions. Their
coefficients are the skew Kostka numbers `K_(λ/μ, w)`, which count the semistandard tableaux of
shape `λ/μ` using each letter `k` exactly `w k` times, so `K_(λ/μ, w)` does not change when the
letters are permuted.

Reversing the order of the letters turns the semistandard tableaux into the reverse semistandard
ones, whose entries decrease weakly along the rows and strictly down the columns. Hence the number
of tableaux of a given skew shape and content is the same for the two kinds.

## Main results

* `TauCeti.isSymmetric_skewSchurPoly`: skew Schur polynomials are symmetric.
* `TauCeti.skewKostkaNumber_comp_perm`: `K_(λ/μ, w ∘ σ) = K_(λ/μ, w)` for every permutation `σ` of
  the letters.
* `TauCeti.natCard_reverseSkewTableau_content_eq`: the reverse semistandard tableaux of shape `λ/μ`
  and content `w` are `K_(λ/μ, w)` in number.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Theorem 7.10.2, and Proposition 7.10.4,
  pp. 314–315.
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5.
* C. Defant (AxiomProver), AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0): `reverseKostka_eq_skewKostka` of
  `EnumerativeCombinatorics/SymmetricFunction/Schur/Kostka.lean`, whose route, complementation and
  the symmetry of the skew Schur polynomial, is followed here.
-/

public section

open MvPolynomial

namespace TauCeti

/-- **Skew Schur polynomials are symmetric.** -/
theorem isSymmetric_skewSchurPoly (n : ℕ) (R : Type*) [CommSemiring R]
    (inner outer : YoungDiagram) : (skewSchurPoly n R inner outer).IsSymmetric := by
  -- Over `ℤ` this is the symmetry of the specializations of a symmetric function; it descends to
  -- `ℕ`, and from there maps to every commutative semiring.
  have hℤ : (skewSchurPoly n ℤ inner outer).IsSymmetric := by
    rw [← SymmetricFunction.specialization_skewSchur]
    exact SymmetricFunction.isSymmetric_specialization n _
  have hℕ : (skewSchurPoly n ℕ inner outer).IsSymmetric := fun e =>
    map_injective (Nat.castRingHom ℤ) Nat.cast_injective <| by
      rw [map_rename, map_skewSchurPoly, hℤ e]
  rw [← map_skewSchurPoly (Nat.castRingHom R)]
  exact hℕ.map _

/-- The skew Kostka number of a weight function vanishing from `n` on is a coefficient of the skew
Schur polynomial in `n` variables. -/
private theorem skewKostkaNumber_eq_coeff {inner outer : YoungDiagram} {n : ℕ} {w : ℕ → ℕ}
    (hw : ∀ k, n ≤ k → w k = 0) : skewKostkaNumber inner outer w =
      (skewSchurPoly n ℕ inner outer).coeff (Finsupp.equivFunOnFinite.symm fun i => w i) := by
  rw [coeff_skewSchurPoly_eq_skewKostkaNumber, Nat.cast_id]
  congr 1
  ext k
  by_cases hk : k < n
  · exact (Finsupp.mapDomain_apply_of_injective Fin.val_injective
      (Finsupp.equivFunOnFinite.symm fun i : Fin n => w i) ⟨k, hk⟩).symm
  · rw [hw k (not_lt.mp hk), Finsupp.mapDomain_of_notMem_range]
    simpa using hk

/-- **Skew Kostka numbers are symmetric in the letters**: permuting the letters of the content does
not change the number of semistandard tableaux of a skew shape. -/
@[simp]
theorem skewKostkaNumber_comp_perm (inner outer : YoungDiagram) (w : ℕ → ℕ) (σ : Equiv.Perm ℕ) :
    skewKostkaNumber inner outer (w ∘ σ) = skewKostkaNumber inner outer w := by
  obtain hw | hw := (Function.support w).finite_or_infinite
  swap
  · rw [skewKostkaNumber_eq_zero_of_infinite_support _ _ hw,
      skewKostkaNumber_eq_zero_of_infinite_support]
    exact fun h => hw ((h.image σ).subset fun k hk => ⟨σ.symm k, by simpa using hk, by simp⟩)
  -- Choose an alphabet `{0, …, n - 1}` containing the letters used by `w` and by `w ∘ σ`.
  obtain ⟨n, hn⟩ : ∃ n, ∀ k, w k ≠ 0 → k < n ∧ σ.symm k < n := by
    obtain ⟨a, ha⟩ := hw.bddAbove
    obtain ⟨b, hb⟩ := (hw.image σ.symm).bddAbove
    exact ⟨max a b + 1, fun k hk =>
      ⟨Nat.lt_succ_of_le ((ha hk).trans (le_max_left _ _)),
        Nat.lt_succ_of_le ((hb ⟨k, hk, rfl⟩).trans (le_max_right _ _))⟩⟩
  -- On the letters used by `w ∘ σ`, extend `σ` to a permutation of this alphabet.
  let e : {i : Fin n // w (σ i) ≠ 0} ≃ {i : Fin n // w i ≠ 0} :=
    { toFun i := ⟨⟨σ i, (hn _ i.property).1⟩, i.property⟩
      invFun i := ⟨⟨σ.symm i, (hn _ i.property).2⟩, by simpa using i.property⟩
      left_inv i := by simp
      right_inv i := by simp }
  have he (i : Fin n) : w (e.extendSubtype i) = w (σ i) := by
    by_cases hi : w (σ i) = 0
    · simpa [hi] using e.extendSubtype_not_mem i (by simpa using hi)
    · rw [e.extendSubtype_apply_of_mem i hi, Equiv.coe_fn_mk]
  have hd : (Finsupp.equivFunOnFinite.symm fun i : Fin n => w (σ i)).mapDomain e.extendSubtype =
      Finsupp.equivFunOnFinite.symm fun i : Fin n => w i := by
    ext i
    obtain ⟨i, rfl⟩ := e.extendSubtype.surjective i
    rw [Finsupp.mapDomain_apply_of_injective (Equiv.injective _)]
    exact (he i).symm
  rw [skewKostkaNumber_eq_coeff (n := n) fun k hk => by_contra fun h => (hn k h).1.not_ge hk, ← hd,
    skewKostkaNumber_eq_coeff (n := n) fun k hk => by_contra fun h => by
      simpa using (hn _ h).2.trans_le hk]
  conv_rhs => rw [← isSymmetric_skewSchurPoly n ℕ inner outer e.extendSubtype]
  exact (coeff_rename_mapDomain _ (Equiv.injective _) _ _).symm

/-- **Reverse and ordinary semistandard tableaux of a skew shape are equinumerous for each
content**: the number of fillings of `outer / inner` with content `w` that decrease weakly along the
rows and strictly down the columns is the skew Kostka number, the number of those that increase
weakly along the rows and strictly down the columns. -/
theorem natCard_reverseSkewTableau_content_eq (inner outer : YoungDiagram) (w : ℕ → ℕ) :
    Nat.card {T : ReverseSkewTableau inner outer // ⇑T.content = w} =
      skewKostkaNumber inner outer w := by
  obtain hw | hw := (Function.support w).finite_or_infinite
  swap
  · have : IsEmpty {T : ReverseSkewTableau inner outer // ⇑T.content = w} :=
      ⟨fun T => hw (T.property ▸ T.val.content.hasFiniteSupport)⟩
    rw [Nat.card_of_isEmpty, skewKostkaNumber_eq_zero_of_infinite_support _ _ hw]
  obtain ⟨N, hN⟩ : ∃ N, ∀ k, N ≤ k → w k = 0 := by
    obtain ⟨a, ha⟩ := hw.bddAbove
    exact ⟨a + 1, fun k hk => by_contra fun h => (ha h).not_gt hk⟩
  -- Complementation in the alphabet `{0, …, N - 1}` permutes the letters of the content by `σ`.
  let σ : Equiv.Perm ℕ := Function.Involutive.toPerm (fun k => if k < N then N - 1 - k else k)
    fun k => by dsimp only; split_ifs <;> omega
  have hσ {k : ℕ} (hk : k < N) : σ k = N - 1 - k := ite_eq_left hk
  have hσ' {k : ℕ} (hk : N ≤ k) : (w ∘ σ) k = 0 := by
    rw [Function.comp_apply, show σ k = k from ite_eq_right hk.not_gt, hN k hk]
  rw [← skewKostkaNumber_comp_perm inner outer w σ, skewKostkaNumber_def]
  refine Nat.card_congr (((Equiv.subtypeSubtypeEquivSubtype fun {T} hT i j hc => ?_).symm.trans
    ((BoundedReverseSkewTableau.complEquiv N inner outer).subtypeEquiv fun T => ?_)).trans
    (Equiv.subtypeSubtypeEquivSubtype fun {T} hT i j hc => ?_))
  · refine lt_of_not_ge fun h => (T.content_apply_pos hc).ne' ?_
    rw [hT, hN _ h]
  · refine ⟨fun hT => funext fun k => ?_, fun hT => funext fun k => ?_⟩
    · obtain hk | hk := lt_or_ge k N
      · rw [T.content_complEquiv hk, hT, Function.comp_apply, hσ hk]
      · rw [BoundedSkewSSYT.content_eq_zero _ hk, hσ' hk]
    · obtain hk | hk := lt_or_ge k N
      · have h := congrFun hT (N - 1 - k)
        rwa [T.content_complEquiv (by omega), Function.comp_apply, hσ (by omega),
          show N - 1 - (N - 1 - k) = k by omega] at h
      · rw [T.content_eq_zero hk, hN k hk]
  · refine lt_of_not_ge fun h => (T.content_apply_pos hc).ne' ?_
    rw [hT, hσ' h]

end TauCeti
