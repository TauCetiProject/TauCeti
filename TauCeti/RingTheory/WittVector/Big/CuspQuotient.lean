/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CuspTruncationSet.PTypicalIndex
public import TauCeti.RingTheory.WittVector.Big.PTypical.Decomposition
public import TauCeti.RingTheory.WittVector.Big.RestrictionKernel

/-!
# Big Witt vectors on the cusp truncation sets

Let `S = S(a,b,r)` be the cusp truncation set and `T = T(a,b,r)` its part divisible by neither `a`
nor `b`. For every commutative ring `R`, restriction induces a ring isomorphism
`W_S(R) / (V_a W_{S/a}(R) + V_b W_{S/b}(R)) ≃ W_T(R)`. By the theorem of Hesselholt and Nikolaus,
for coprime `a, b ≥ 2` and a perfect `𝔽_p`-algebra `R`, the left-hand side is the relative K-group
`K_{2r}(R[x,y]/(y^a - x^b),(x,y))` of the planar cuspidal curve; that theorem is not proved here.

If `a` and `b` are coprime and the elements of `T` not divisible by a prime `p ∤ b` are units of
`R`, for instance if `R` is an `𝔽_p`-algebra, the `p`-typical decomposition turns `W_T(R)` into the
product of the truncated `p`-typical Witt vectors `W_h(R)` of length `h = h(a,b,r,p,m)`
(`TauCeti.cuspPTypicalIndex`) over the `m ∈ T` prime to `p`. This is the form in which Hesselholt
and Nikolaus compute the K-group.

## Main definitions

* `TauCeti.BigWittVector.cuspQuotientEquiv`: the first isomorphism above.
* `TauCeti.BigWittVector.cuspQuotientPTypicalEquiv`: the quotient as a product of truncated
  `p`-typical Witt vectors.

## Main results

* `TauCeti.BigWittVector.ker_restrict_cuspCoprimeSet`: the kernel of `W_S(R) → W_T(R)` is
  `V_a W_{S/a}(R) + V_b W_{S/b}(R)`.

## References

* L. Hesselholt, *On the K-theory of planar cuspical curves and a new family of polytopes*,
  Contemp. Math. 620 (2014), Corollary 1.7.
* L. Hesselholt, T. Nikolaus, *Algebraic K-theory of planar cuspidal curves*, arXiv:1903.08295.
-/

public section

noncomputable section

namespace TauCeti.BigWittVector

open BigWitt

variable (R : Type*) [CommRing R]

/-- The kernel of the restriction from `S(a,b,r)` to its coprime part `T(a,b,r)` is the sum of the
images of `V_a` and `V_b`. -/
theorem ker_restrict_cuspCoprimeSet (a b r : ℕ) :
    RingHom.ker (restrict (R := R) (cuspCoprimeSet_le_cuspTruncationSet a b r)) =
      verschiebungIdeal (cuspTruncationSet a b r) R a ⊔
        verschiebungIdeal (cuspTruncationSet a b r) R b := by
  generalize_proofs h
  revert h
  rw [cuspCoprimeSet_def]
  exact fun _ ↦ ker_restrict_withoutMultiples_pair a b

/-- Restriction induces a ring isomorphism
`W_S(R) / (V_a W_{S/a}(R) + V_b W_{S/b}(R)) ≃ W_T(R)` for `S = S(a,b,r)` and `T = T(a,b,r)`. -/
def cuspQuotientEquiv (a b r : ℕ) :
    (BigWittVector (cuspTruncationSet a b r) R ⧸
      verschiebungIdeal (cuspTruncationSet a b r) R a ⊔
        verschiebungIdeal (cuspTruncationSet a b r) R b) ≃+*
      BigWittVector (cuspCoprimeSet a b r) R :=
  quotientRestrictEquiv _ (ker_restrict_cuspCoprimeSet R a b r)

variable {R}

@[simp]
theorem cuspQuotientEquiv_mk (a b r : ℕ) (x : BigWittVector (cuspTruncationSet a b r) R) :
    cuspQuotientEquiv R a b r (Ideal.Quotient.mk _ x) =
      restrict (cuspCoprimeSet_le_cuspTruncationSet a b r) x := by
  rw [cuspQuotientEquiv, quotientRestrictEquiv_mk]

@[simp]
theorem cuspQuotientEquiv_symm_restrict (a b r : ℕ)
    (x : BigWittVector (cuspTruncationSet a b r) R) :
    (cuspQuotientEquiv R a b r).symm
        (restrict (cuspCoprimeSet_le_cuspTruncationSet a b r) x) =
      Ideal.Quotient.mk _ x := by
  rw [cuspQuotientEquiv, quotientRestrictEquiv_symm_restrict]

/-! ### The `p`-typical form -/

section PTypical

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℕ}

/-- Let `a` and `b` be coprime and let `p ∤ b` be a prime such that the elements of
`T = T(a,b,r)` not divisible by `p` are units of `R`. Then the quotient of `W_S(R)`, for
`S = S(a,b,r)`, by the images of `V_a` and `V_b` is the product over the `m ∈ T` not divisible by
`p` of the truncated `p`-typical Witt vectors of length `h(a,b,r,p,m)`. -/
def cuspQuotientPTypicalEquiv (hb : ¬ p ∣ b) (hab : a.Coprime b) (r : ℕ)
    (hR : ∀ m ∈ (cuspCoprimeSet a b r).withoutMultiples {p}, IsUnit (m : R)) :
    (BigWittVector (cuspTruncationSet a b r) R ⧸
      verschiebungIdeal (cuspTruncationSet a b r) R a ⊔
        verschiebungIdeal (cuspTruncationSet a b r) R b) ≃+*
      ∀ m : (cuspCoprimeSet a b r).withoutMultiples {p},
        TruncatedWittVector p (cuspPTypicalIndex a b r p m) R :=
  (cuspQuotientEquiv R a b r).trans <| pTypicalTruncatedEquiv
    (fun _ hm j ↦ mul_pow_mem_cuspCoprimeSet_iff hp.out hb hab
      ((TruncationSet.mem_withoutMultiples.1 hm).2 p rfl) r j) hR

/-- The factor at `m` of the class of `x` consists of the coordinates of `F_m x` at the powers
of `p`. -/
@[simp]
theorem coeff_cuspQuotientPTypicalEquiv_mk (hb : ¬ p ∣ b) (hab : a.Coprime b) (r : ℕ)
    (hR : ∀ m ∈ (cuspCoprimeSet a b r).withoutMultiples {p}, IsUnit (m : R))
    (x : BigWittVector (cuspTruncationSet a b r) R)
    (m : (cuspCoprimeSet a b r).withoutMultiples {p}) (i : Fin (cuspPTypicalIndex a b r p m)) :
    (cuspQuotientPTypicalEquiv hb hab r hR (Ideal.Quotient.mk _ x) m).coeff i =
      (frobenius (m : ℕ) x).coeff (p ^ (i : ℕ)) := by
  have hi := (mul_pow_mem_cuspCoprimeSet_iff hp.out hb hab
    ((TruncationSet.mem_withoutMultiples.1 m.property).2 p rfl) r i).2 i.is_lt
  rw [cuspQuotientPTypicalEquiv, RingEquiv.trans_apply, cuspQuotientEquiv_mk,
    coeff_pTypicalTruncatedEquiv, frobenius_restrict,
    coeff_restrict_of_mem _ _ (TruncationSet.mem_div.2 hi)]

/-- The `i`-th ghost component of the factor at `m` of the class of `x` is the ghost component of
`x` at `m * p ^ i`. -/
@[simp]
theorem ghostComponent_cuspQuotientPTypicalEquiv_mk (hb : ¬ p ∣ b) (hab : a.Coprime b) (r : ℕ)
    (hR : ∀ m ∈ (cuspCoprimeSet a b r).withoutMultiples {p}, IsUnit (m : R))
    (x : BigWittVector (cuspTruncationSet a b r) R)
    (m : (cuspCoprimeSet a b r).withoutMultiples {p}) (i : Fin (cuspPTypicalIndex a b r p m)) :
    TruncatedWittVector.ghostComponent i
        (cuspQuotientPTypicalEquiv hb hab r hR (Ideal.Quotient.mk _ x) m) =
      ghostMap x ⟨m * p ^ (i : ℕ), cuspCoprimeSet_le_cuspTruncationSet a b r <|
        (mul_pow_mem_cuspCoprimeSet_iff hp.out hb hab
          ((TruncationSet.mem_withoutMultiples.1 m.property).2 p rfl) r i).2 i.is_lt⟩ := by
  rw [cuspQuotientPTypicalEquiv, RingEquiv.trans_apply, cuspQuotientEquiv_mk,
    ghostComponent_pTypicalTruncatedEquiv, ghostMap_restrict]

/-- The inverse of the decomposition: the element with factors `z m` is the one whose image `y` in
`W_T(R)` has the coordinates of `z m` as those of `F_m y` at the powers of `p`. -/
@[simp]
theorem coeff_frobenius_cuspQuotientPTypicalEquiv_symm (hb : ¬ p ∣ b) (hab : a.Coprime b) (r : ℕ)
    (hR : ∀ m ∈ (cuspCoprimeSet a b r).withoutMultiples {p}, IsUnit (m : R))
    (z : ∀ m : (cuspCoprimeSet a b r).withoutMultiples {p},
      TruncatedWittVector p (cuspPTypicalIndex a b r p m) R)
    (m : (cuspCoprimeSet a b r).withoutMultiples {p}) (i : Fin (cuspPTypicalIndex a b r p m)) :
    (frobenius (m : ℕ) (cuspQuotientEquiv R a b r
      ((cuspQuotientPTypicalEquiv hb hab r hR).symm z))).coeff (p ^ (i : ℕ)) = (z m).coeff i := by
  rw [cuspQuotientPTypicalEquiv, RingEquiv.symm_trans_apply, RingEquiv.apply_symm_apply,
    coeff_frobenius_pTypicalTruncatedEquiv_symm]

end PTypical

end TauCeti.BigWittVector
