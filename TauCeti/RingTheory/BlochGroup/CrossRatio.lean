/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.CrossRatio
public import TauCeti.RingTheory.BlochGroup.PreBloch
import Mathlib.Data.Fin.Tuple.Embedding
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# The five-term relation of the pre-Bloch group in terms of cross-ratios

Let `F` be a field. For five points `s₀, …, s₄` of the projective line `ℙ F (Fin 2 → F)`, the
faces of the configuration are the five quadruples obtained by deleting one point, and their
cross-ratios `Projectivization.crossRatio` are, in column coordinates, the arguments of the
five-term relation of the pre-Bloch group:

* for `x`, `y` nonzero and distinct, on the configuration `(0, ∞, 1, x, y)` the alternating sum
  of the symbols of the face cross-ratios `(1 - x) / (1 - y)`, `(1 - x⁻¹) / (1 - y⁻¹)`, `y / x`,
  `y` and `x` is exactly the five-term element
  `[x] - [y] + [y/x] - [(1 - x⁻¹)/(1 - y⁻¹)] + [(1 - x)/(1 - y)]`
  (`TauCeti.preBlochFiveTerm_eq_crossRatio`);
* for five pairwise distinct points, the alternating sum of the pre-Bloch symbols of the face
  cross-ratios vanishes in the pre-Bloch group `P(F)`
  (`TauCeti.preBlochSymbol_crossRatio_fiveTerm`).

So every five-term element `preBlochFiveTerm x y` with `x`, `y` nonzero and distinct is the face
sum of the configuration `(0, ∞, 1, x, y)`, and the face sum of any five pairwise distinct points
vanishes in `P(F)`, which is how the pre-Bloch group receives the symbols of configurations of
points. For an admissible pair `(x, y)` the five points `(0, ∞, 1, x, y)` are pairwise distinct, and
`TauCeti.IsFiveTermAdmissible.zeroInftyOneEmbedding` is the resulting embedding of `Fin 5`.

## References

* C. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics **145**, AMS, 2013, Chapter VI, proof of Lemma 5.6.
-/

public section

open Function Projectivization
open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {F : Type*} [Field F]

/-- The ordered quintuple `(0, ∞, 1, x, y)` of the projective line in column coordinates, for an
admissible pair `(x, y)`: the quadruple `Projectivization.zeroInftyOneEmbedding` at `x`, followed by
the point `y`. -/
def IsFiveTermAdmissible.zeroInftyOneEmbedding {x y : F} (h : IsFiveTermAdmissible x y) :
    Fin 5 ↪ ℙ F (Fin 2 → F) :=
  Fin.Embedding.snoc
    (Projectivization.zeroInftyOneEmbedding ⟨x, exceptionalUnits_eq_compl (K := F) ▸ h.left_mem⟩)
    (a := Projectivization.mk F ![1, y] (by simp)) (by
      obtain ⟨-, -, hy0, hy1, hxy⟩ := isFiveTermAdmissible_iff_ne.1 h
      simp [Fin.forall_fin_succ, hy0.symm, hy1.symm, hxy])

/-- The entries of the quintuple `(0, ∞, 1, x, y)`. -/
@[simp]
theorem IsFiveTermAdmissible.zeroInftyOneEmbedding_apply {x y : F} (h : IsFiveTermAdmissible x y)
    (i : Fin 5) :
    h.zeroInftyOneEmbedding i = ![Projectivization.mk F ![1, 0] (by simp),
      Projectivization.mk F ![0, 1] (by simp), Projectivization.mk F ![1, 1] (by simp),
      Projectivization.mk F ![1, x] (by simp), Projectivization.mk F ![1, y] (by simp)] i := by
  rw [zeroInftyOneEmbedding]
  induction i using Fin.lastCases with
  | last => exact Fin.Embedding.snoc_last
  | cast i =>
    rw [Fin.Embedding.snoc_castSucc, Projectivization.zeroInftyOneEmbedding_apply]
    fin_cases i <;> rfl

/-- **The five-term element as an alternating sum of face cross-ratios.** On the configuration
`(0, ∞, 1, x, y)` of the projective line in column coordinates, the alternating sum of the raw
symbols of the cross-ratios of the faces `(∞, 1, x, y)`, `(0, 1, x, y)`, `(0, ∞, x, y)`,
`(0, ∞, 1, y)` and `(0, ∞, 1, x)` is the five-term element of `(x, y)`. -/
theorem preBlochFiveTerm_eq_crossRatio {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    preBlochFiveTerm x y =
      preBlochRawSymbol ((mk F ![0, 1] (by simp)).crossRatio (mk F ![1, 1] (by simp))
          (mk F ![1, x] (by simp)) (mk F ![1, y] (by simp))) -
        preBlochRawSymbol ((mk F ![1, 0] (by simp)).crossRatio (mk F ![1, 1] (by simp))
          (mk F ![1, x] (by simp)) (mk F ![1, y] (by simp))) +
        preBlochRawSymbol ((mk F ![1, 0] (by simp)).crossRatio (mk F ![0, 1] (by simp))
          (mk F ![1, x] (by simp)) (mk F ![1, y] (by simp))) -
        preBlochRawSymbol ((mk F ![1, 0] (by simp)).crossRatio (mk F ![0, 1] (by simp))
          (mk F ![1, 1] (by simp)) (mk F ![1, y] (by simp))) +
        preBlochRawSymbol ((mk F ![1, 0] (by simp)).crossRatio (mk F ![0, 1] (by simp))
          (mk F ![1, 1] (by simp)) (mk F ![1, x] (by simp))) := by
  rw [Projectivization.crossRatio_infty_one hxy, Projectivization.crossRatio_zero_one hx hy,
    Projectivization.crossRatio_zero_infty, Projectivization.crossRatio_zero_infty_one,
    Projectivization.crossRatio_zero_infty_one, preBlochFiveTerm_def]
  simp only [Ring.inverse_eq_inv', div_eq_mul_inv]
  abel

/-- **The projective five-term relation.** For five pairwise distinct points `s₀, …, s₄` of the
projective line, the alternating sum over `i` of the pre-Bloch symbols of the cross-ratios of the
faces obtained by deleting `sᵢ` vanishes in the pre-Bloch group. -/
theorem preBlochSymbol_crossRatio_fiveTerm {s : Fin 5 → ℙ F (Fin 2 → F)} (hs : Injective s) :
    preBlochSymbol ((s 1).crossRatio (s 2) (s 3) (s 4)) -
          preBlochSymbol ((s 0).crossRatio (s 2) (s 3) (s 4)) +
        preBlochSymbol ((s 0).crossRatio (s 1) (s 3) (s 4)) -
        preBlochSymbol ((s 0).crossRatio (s 1) (s 2) (s 4)) +
        preBlochSymbol ((s 0).crossRatio (s 1) (s 2) (s 3)) = 0 := by
  -- Move the configuration to `(0, ∞, 1, x, y)` and use the five-term relation at `(x, y)`.
  obtain ⟨g, h0, h1, h2⟩ := exists_smul_eq_zero_infty_one_of_injective hs 0 1 2
  have h3 := smul_eq_mk_crossRatio h0 h1 h2 (hs.ne (by decide : (3 : Fin 5) ≠ 1))
    (hs.ne (by decide : (3 : Fin 5) ≠ 2))
  have h4 := smul_eq_mk_crossRatio h0 h1 h2 (hs.ne (by decide : (4 : Fin 5) ≠ 1))
    (hs.ne (by decide : (4 : Fin 5) ≠ 2))
  set x := (s 0).crossRatio (s 1) (s 2) (s 3)
  set y := (s 0).crossRatio (s 1) (s 2) (s 4)
  have hcr {i j k l : Fin 5} (hij : i ≠ j) (hkl : k ≠ l) :
      (s i).crossRatio (s j) (s k) (s l) = (g • s i).crossRatio (g • s j) (g • s k) (g • s l) :=
    (Projectivization.crossRatio_smul g (hs.ne hij) (hs.ne hkl)).symm
  have hne {i j : Fin 5} (hij : i ≠ j) : g • s i ≠ g • s j := (MulAction.injective g).ne (hs.ne hij)
  have hx0 : x ≠ 0 := by
    simpa [h0, h3] using hne (by decide : (3 : Fin 5) ≠ 0)
  have hx1 : x ≠ 1 := by
    simpa [h2, h3] using hne (by decide : (3 : Fin 5) ≠ 2)
  have hy0 : y ≠ 0 := by
    simpa [h0, h4] using hne (by decide : (4 : Fin 5) ≠ 0)
  have hy1 : y ≠ 1 := by
    simpa [h2, h4] using hne (by decide : (4 : Fin 5) ≠ 2)
  have hxy : x ≠ y := by
    simpa [h3, h4] using hne (by decide : (3 : Fin 5) ≠ 4)
  have key := preBloch.mk_preBlochFiveTerm (isFiveTermAdmissible_iff_ne.2 ⟨hx0, hx1, hy0, hy1, hxy⟩)
  rw [preBlochFiveTerm_eq_crossRatio hx0 hy0 hxy] at key
  rw [hcr (by decide : (1 : Fin 5) ≠ 2) (by decide : (3 : Fin 5) ≠ 4),
    hcr (by decide : (0 : Fin 5) ≠ 2) (by decide : (3 : Fin 5) ≠ 4),
    hcr (by decide : (0 : Fin 5) ≠ 1) (by decide : (3 : Fin 5) ≠ 4), h0, h1, h2, h3, h4]
  simpa using key

end TauCeti
