/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Taylor.Equalizer

/-!
# Constant families in the Taylor equalizer

Let `(A, R)` be a pair of a perfectly covered `Λ`-ring and an étale algebra
(`TauCeti.EtaleLambdaPair`), with Adams twists `R^(n) = A ⊗_{A,ψ_n} R`. Every `r ∈ R` gives a
family of constant power series, the *constant family* `TauCeti.EtaleLambdaPair.constantFamily P r`,
whose component of order `n` is `1 ⊗ r` in `T_n = R^(n)[ζ_n]⟦q - ζ_n⟧`.

In general the constant family does not lie in the Taylor equalizer `H_{R/A}`
(`TauCeti.EtaleLambdaPair.taylorEqualizer`), which models the relative Habiro ring: the
gluing equation at a prime `p` compares the constant `r` in order `m` with the image of the constant
`r` in order `p m` under the twist Frobenius, which applies the completed étale Frobenius `φ_p` of
the `p`-adic completion `R^_p`. We show that the constant family of `r` lies in `H_{R/A}` exactly
when for every prime `p` the Frobenius `φ_p` fixes the image of `r` in `R^_p`
(`TauCeti.EtaleLambdaPair.constantFamily_mem_taylorEqualizer_iff`).

So `R` is not a subring of `H_{R/A}` through the constants, unless all the `φ_p` fix `R`. For
instance, for `A = ℤ` and `R = ℤ[∛2, 1/6]` the Frobenius `φ_5` moves `∛2`, and the constant family
of `∛2` is not glued. The primes `p` with `R^_p = 0`, such as the primes inverted in `R`, impose no
condition.

## Main definitions

* `TauCeti.EtaleLambdaPair.constantFamily P`: the ring homomorphism `R →+* ∏_n T_n` sending `r` to
  its constant family.

## Main results

* `TauCeti.EtaleLambdaPair.constantFamily_mem_taylorEqualizer_iff`: the constant family of `r` is
  glued exactly when every completed Frobenius `φ_p` fixes `r`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Remark 2.8, p. 16, and
  §2.11, p. 17.
* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §1.4, footnote 1, p. 6.
-/

public section

noncomputable section

open Polynomial

universe u

namespace TauCeti.EtaleLambdaPair

variable (P : EtaleLambdaPair.{u, u})

/-- The **constant families**: the ring homomorphism sending `r ∈ R` to the family whose component
of order `n` is the constant power series `1 ⊗ r` in `T_n = R^(n)[ζ_n]⟦q - ζ_n⟧`. -/
def constantFamily : P.alg →+* ∀ n : ℕ+, P.TaylorFactor n :=
  RingHom.pi fun n ↦ PowerSeries.C.comp <|
    (AdjoinRoot.of (cyclotomic (n : ℕ) (P.Twist n))).comp (TensorAlong.includeRightRingHom _ P.alg)

variable {P}

@[simp]
theorem constantFamily_apply (r : P.alg) (n : ℕ+) :
    P.constantFamily r n = PowerSeries.C (AdjoinRoot.of _ (TensorAlong.tmul 1 r)) :=
  congrArg (fun x ↦ PowerSeries.C (AdjoinRoot.of _ x)) (TensorAlong.includeRightRingHom_apply r)

/-- The gluing equation at `p` for the orders `m` and `n = p * m` holds for the constant family of
`r` exactly when the images of `r` and of `φ_p r` in the completed twist `(R^(m))^_p` agree. -/
private theorem taylorExtend_constantFamily_eq_taylorFrobenius_iff (p : ℕ) [Fact p.Prime]
    {m n : ℕ+} (h : (n : ℕ) = p * m) (r : P.alg) :
    P.taylorExtend p h (P.constantFamily r m) = P.taylorFrobenius p h (P.constantFamily r n) ↔
      P.twistCompletionInclude p m (algebraMap P.alg _ r) =
        P.twistCompletionInclude p m
          ((P.isFrobeniusLift_adams_base p).completedEtaleFrobenius P.alg
            (algebraMap P.alg _ r)) := by
  rw [constantFamily_apply, constantFamily_apply, taylorExtend_C, taylorFrobenius_C,
    AdjoinRoot.map_of, AdjoinRoot.map_of, cyclotomicTransition_of, PowerSeries.C_injective.eq_iff,
    RingHom.coe_coe, twistFrobenius_one_tmul, ← twistCompletionInclude_algebraMap,
    ← twistCompletionInclude_eq_completion_map]
  -- `AdjoinRoot.of` is injective, as `Φ_n` is monic of positive degree over a nonzero ring.
  rcases subsingleton_or_nontrivial (P.TwistCompletion p m) with hT | hT
  · exact ⟨fun _ ↦ Subsingleton.elim _ _, congrArg _⟩
  · exact (AdjoinRoot.of.injective_of_monic_of_degree_pos (cyclotomic.monic _ _)
      (degree_cyclotomic_pos _ _ n.pos)).eq_iff

/-- **Constants in the Taylor equalizer.** The constant family of `r ∈ R` lies in the Taylor
equalizer `H_{R/A}` exactly when for every prime `p` the completed étale Frobenius `φ_p` of the
`p`-adic completion `R^_p` fixes the image of `r`. -/
theorem constantFamily_mem_taylorEqualizer_iff (r : P.alg) :
    P.constantFamily r ∈ P.taylorEqualizer ↔ ∀ (p : ℕ) [Fact p.Prime],
      (P.isFrobeniusLift_adams_base p).completedEtaleFrobenius P.alg (algebraMap P.alg _ r) =
        algebraMap P.alg _ r := by
  simp only [mem_taylorEqualizer_iff, taylorExtend_constantFamily_eq_taylorFrobenius_iff]
  refine ⟨fun H p _ ↦ ?_, fun H p _ m n _ ↦ by rw [H p]⟩
  -- The gluing equation for the orders `1` and `p` involves the completed inclusion of order `1`,
  -- which is injective.
  exact (twistCompletionInclude_one_injective P p (H p (m := 1) (n := ⟨p, (Fact.out :
    p.Prime).pos⟩) (mul_one p).symm)).symm

end TauCeti.EtaleLambdaPair
