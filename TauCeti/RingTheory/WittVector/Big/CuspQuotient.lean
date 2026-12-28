/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CuspTruncationSet.Basic
public import TauCeti.RingTheory.WittVector.Big.RestrictionKernel

/-!
# Big Witt vectors on the cusp truncation sets

Let `S = S(a,b,r)` be the cusp truncation set and `T = T(a,b,r)` its part divisible by neither `a`
nor `b`. For every commutative ring `R`, restriction induces a ring isomorphism
`W_S(R) / (V_a W_{S/a}(R) + V_b W_{S/b}(R)) ≃ W_T(R)`. By the theorem of Hesselholt and Nikolaus,
for coprime `a, b ≥ 2` and a perfect `𝔽_p`-algebra `R`, the left-hand side is the relative K-group
`K_{2r}(R[x,y]/(y^a - x^b),(x,y))` of the planar cuspidal curve; that theorem is not proved here.

## Main definitions

* `TauCeti.BigWittVector.cuspQuotientEquiv`: the isomorphism above.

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

end TauCeti.BigWittVector
