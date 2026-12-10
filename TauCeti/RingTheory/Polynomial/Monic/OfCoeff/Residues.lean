/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
public import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.AdjoinRoot.ChineseRemainder
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Residues of monic polynomials of fixed degree

For a monic modulus of degree `m`, the polynomials `monicOfCoeff c` indexed by tuples
`c : Fin (m + n) → R` represent every residue `#R ^ n` times. Over a nontrivial ring these
are exactly the monic polynomials of degree `m + n`. For pairwise coprime moduli the Chinese
remainder theorem separates the sums.
-/

public section

open Finset Polynomial
open scoped Polynomial

namespace TauCeti.Polynomial

/-- As `c` ranges over coefficient tuples of length `g.natDegree + n`, the residues of
`monicOfCoeff c` modulo the monic polynomial `g` occur with common multiplicity `#R ^ n`. -/
theorem sum_monicOfCoeff_adjoinRoot {R M : Type*} [CommRing R] [Fintype R] [AddCommMonoid M]
    {g : R[X]} (hg : g.Monic) [Fintype (AdjoinRoot g)] (n : ℕ) (w : AdjoinRoot g → M) :
    (∑ c : Fin (g.natDegree + n) → R, w (AdjoinRoot.mk g (monicOfCoeff c))) =
      Fintype.card R ^ n • ∑ x : AdjoinRoot g, w x := by
  classical
  let := Fintype.ofFinite (degreeLT R g.natDegree)
  let := Fintype.ofFinite (degreeLT R n)
  let e := (sylvesterEquivOne hg n).toEquiv.trans (degreeLTEquiv R _).toEquiv
  let a := AdjoinRoot.mk g (X ^ (g.natDegree + n))
  have he (u : degreeLT R g.natDegree) (v : degreeLT R n) :
      AdjoinRoot.mk g (monicOfCoeff (e (u, v))) = a + AdjoinRoot.degreeLTEquiv hg u := by
    simp [e, a, monicOfCoeff_eq_X_pow_add, coe_sylvesterEquivOne_apply, AdjoinRoot.mk_self,
      AdjoinRoot.degreeLTEquiv_apply]
  have hcard : Fintype.card (degreeLT R n) = Fintype.card R ^ n := by
    rw [Fintype.card_congr (degreeLTEquiv R n).toEquiv, Fintype.card_fun, Fintype.card_fin]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [he, sum_const, card_univ, hcard]
  rw [← smul_sum]
  congr 1
  exact ((AdjoinRoot.degreeLTEquiv hg).toEquiv.trans (Equiv.addLeft a)).sum_comp w

/-- For pairwise coprime monic moduli, summing the product of residue weights over the
coefficient tuples gives `#R ^ n` times the product of the individual residue sums. -/
theorem sum_monicOfCoeff_prod_adjoinRoot {R T ι : Type*} [CommRing R] [Fintype R] [CommSemiring T]
    [Fintype ι] {p : ι → R[X]} (hm : ∀ i, (p i).Monic)
    (hc : Pairwise (fun i j ↦ IsCoprime (p i) (p j))) [∀ i, Fintype (AdjoinRoot (p i))]
    (n : ℕ) (w : ∀ i, AdjoinRoot (p i) → T) :
    (∑ c : Fin ((∏ i, p i).natDegree + n) → R, ∏ i, w i (AdjoinRoot.mk (p i) (monicOfCoeff c))) =
      Fintype.card R ^ n • ∏ i, ∑ x : AdjoinRoot (p i), w i x := by
  classical
  let e := AdjoinRoot.equivPiOfPairwiseCoprime hc (Associated.refl _)
  let := Fintype.ofEquiv _ e.toEquiv.symm
  let W (x : (i : ι) → AdjoinRoot (p i)) := ∏ i, w i (x i)
  have hprod : (∏ i, p i).Monic := monic_prod_of_monic _ _ fun i _ ↦ hm i
  calc
    _ = ∑ c, (W ∘ e) (AdjoinRoot.mk _ (monicOfCoeff c)) := by
      simp only [W, Function.comp_apply, e, AdjoinRoot.equivPiOfPairwiseCoprime_mk]
    _ = Fintype.card R ^ n • ∑ x, W (e x) := sum_monicOfCoeff_adjoinRoot hprod n (W ∘ e)
    _ = _ := by
      congr 1
      exact (e.toEquiv.sum_comp W).trans (Fintype.prod_sum w).symm

end TauCeti.Polynomial
