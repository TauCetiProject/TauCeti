/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Basic
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.PointCount
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Stickelberger
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Basic
import TauCeti.Algebra.Polynomial.Homogenize.ZeroLocus

/-!
# Algebraic closedness in the theory of zero-dimensional ideals

With `k = K` and at least one variable, the eigenvalue theorem
`MvPolynomial.hasEigenvalue_lmul_iff`, Stickelberger's formula
`MvPolynomial.charpoly_lmul_eq_finprod` and the weak Nullstellensatz
`MvPolynomial.zeroLocus_eq_empty_iff_of_finite_quotient`, each asserted for every ideal of
`MvPolynomial σ K` with finite-dimensional quotient, characterise algebraically closed fields, so
their algebraic-closedness hypothesis cannot be dropped. So does the point count
`TauCeti.card_zeroLocus_eq_finrank_iff_isRadical` over `K` itself: its hypotheses, `K` separably
closed and perfect, together mean that `K` is algebraically closed, and they cannot be weakened.

The common step is `IsAlgClosed.of_forall_isPrime_zeroLocus_nonempty`: if every prime ideal of
`MvPolynomial σ K` with finite-dimensional quotient has a point in `K^σ`, then `K` is algebraically
closed. For a monic irreducible `p` over `K`, the kernel of the evaluation
`MvPolynomial σ K → K[X] ⧸ (p)` sending every variable to the root of `p` is such a prime ideal,
and the coordinates of its points are roots of `p` in `K`. If `p` has no root, the ideal has no
point, while the eigenvalue theorem gives one, Stickelberger's formula makes the quotient zero, and
the point count makes the number of points the positive dimension of the quotient. For instance
`(x ^ 2 + 1)` in `ℝ[x]` is prime with a two-dimensional quotient and no real point.

## Main results

* `IsAlgClosed.of_forall_isPrime_zeroLocus_nonempty`: if, for a nonempty `σ`, every prime ideal of
  `MvPolynomial σ K` with finite-dimensional quotient has a point in `K^σ`, then `K` is
  algebraically closed.
* `TauCeti.isAlgClosed_iff_forall_zeroLocus_eq_empty_iff_eq_top`: `K` is algebraically closed
  exactly when the weak Nullstellensatz holds for the ideals of `MvPolynomial σ K`, `σ` nonempty.
* `TauCeti.isAlgClosed_iff_forall_hasEigenvalue_lmul_iff`: `K` is algebraically closed exactly
  when the eigenvalue theorem holds for the ideals of `MvPolynomial σ K`, `σ` nonempty.
* `TauCeti.isAlgClosed_iff_forall_charpoly_lmul_eq_finprod`: the same for Stickelberger's
  formula.
* `TauCeti.isAlgClosed_iff_forall_card_zeroLocus_eq_finrank_iff_isRadical`: the same for the point
  count.
* `TauCeti.exists_zeroLocus_eq_singleton_zero_and_not_moduleFinite`: over a field that is not
  algebraically closed, some ideal of `K[X₀, X₁]` has the origin as its only point in `K²` and an
  infinite-dimensional quotient.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorems 1.1 and 1.2.
* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Proposition 2.1.
* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 5, §3, Theorem 6
  (finitely many points and finite dimension).
-/

public section

open MvPolynomial

/-- If every prime ideal of `MvPolynomial σ K` with finite-dimensional quotient has a point in
`K^σ`, for a nonempty `σ`, then `K` is algebraically closed. -/
theorem IsAlgClosed.of_forall_isPrime_zeroLocus_nonempty {K : Type*} [Field K] (σ : Type*)
    [Nonempty σ]
    (h : ∀ (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)], I.IsPrime →
      (zeroLocus K I).Nonempty) :
    IsAlgClosed K := by
  -- For monic irreducible `p`, the kernel of the evaluation sending every variable to the root
  -- of `p` is prime, with quotient embedded in the finite-dimensional `AdjoinRoot p`.
  refine IsAlgClosed.of_exists_root K fun p hmon hirr ↦ ?_
  have := Fact.mk hirr
  have := (AdjoinRoot.powerBasis' hmon).finite
  let i : σ := Classical.arbitrary σ
  let φ : MvPolynomial σ K →ₐ[K] AdjoinRoot p := aeval fun _ ↦ AdjoinRoot.root p
  let φ' : MvPolynomial σ K →+* AdjoinRoot p := φ
  have : Module.Finite K (MvPolynomial σ K ⧸ RingHom.ker φ') :=
    .of_injective (Ideal.kerLiftAlg φ).toLinearMap (Ideal.kerLiftAlg_injective φ)
  obtain ⟨a, ha⟩ := h (RingHom.ker φ') (RingHom.ker_isPrime φ')
  -- `p (X i)` lies in the kernel, so it vanishes at the point `a`, and `a i` is a root of `p`.
  have hp : Polynomial.aeval (X i) p ∈ RingHom.ker φ' := by
    rw [RingHom.mem_ker, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply]
    simp [φ]
  have hroot := mem_zeroLocus_iff.mp ha _ hp
  rw [← Polynomial.aeval_algHom_apply, aeval_X] at hroot
  exact ⟨a i, by simpa using hroot⟩

namespace TauCeti

variable {K : Type*} [Field K]

/-- A field `K` is algebraically closed exactly when, for a nonempty `σ`, every ideal of
`MvPolynomial σ K` with finite-dimensional quotient and no point in `K^σ` is the unit ideal. For
example the ideal `(x ^ 2 + 1)` of `ℝ[x]` is proper with a two-dimensional quotient and no real
point. -/
theorem isAlgClosed_iff_forall_zeroLocus_eq_empty_iff_eq_top (σ : Type*) [Nonempty σ] :
    IsAlgClosed K ↔ ∀ (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)],
      zeroLocus K I = ∅ ↔ I = ⊤ := by
  refine ⟨fun _ I _ ↦ zeroLocus_eq_empty_iff_of_finite_quotient K I, fun h ↦ ?_⟩
  refine IsAlgClosed.of_forall_isPrime_zeroLocus_nonempty σ fun I _ hI ↦ ?_
  exact Set.ne_empty_iff_nonempty.mp fun h0 ↦ hI.ne_top ((h I).mp h0)

/-- A field `K` is algebraically closed exactly when the eigenvalue theorem holds over `K` for a
nonempty `σ`: for every ideal `I` of `MvPolynomial σ K` with finite-dimensional quotient, the
eigenvalues of multiplication by the class of `f` are the values of `f` at the points of `I`. For
example multiplication by `x ^ 2` on `ℝ[x] ⧸ (x ^ 2 + 1)` has the eigenvalue `-1`, and
`x ^ 2 + 1` has no real root. -/
theorem isAlgClosed_iff_forall_hasEigenvalue_lmul_iff (σ : Type*) [Nonempty σ] :
    IsAlgClosed K ↔ ∀ (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)]
      (f : MvPolynomial σ K) (μ : K),
      (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).HasEigenvalue μ ↔
        ∃ a ∈ zeroLocus K I, eval a f = μ := by
  refine ⟨fun _ I _ f μ ↦ by simpa using hasEigenvalue_lmul_iff K f I μ, fun h ↦ ?_⟩
  refine IsAlgClosed.of_forall_isPrime_zeroLocus_nonempty σ fun I _ hI ↦ ?_
  have := Ideal.Quotient.nontrivial_iff.mpr hI.ne_top
  obtain ⟨a, ha, -⟩ := (h I 0 0).mp <| by
    rw [Algebra.hasEigenvalue_lmul_iff_mem_spectrum, map_zero, spectrum.zero_eq]
    exact Set.mem_singleton 0
  exact ⟨a, ha⟩

/-- A field `K` is algebraically closed exactly when Stickelberger's formula holds over `K` for a
nonempty `σ`: for every ideal `I` of `MvPolynomial σ K` with finite-dimensional quotient, the
characteristic polynomial of multiplication by the class of `f` is the product of
`(X - f(a)) ^ μ(a)` over the points `a` of `I`. For example the characteristic polynomial of
multiplication by `x` on `ℝ[x] ⧸ (x ^ 2 + 1)` is `X ^ 2 + 1`, while the product is empty. -/
theorem isAlgClosed_iff_forall_charpoly_lmul_eq_finprod (σ : Type*) [Nonempty σ] :
    IsAlgClosed K ↔ ∀ (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)]
      (f : MvPolynomial σ K),
      (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly =
        ∏ᶠ a ∈ zeroLocus K I,
          (Polynomial.X - Polynomial.C (eval a f)) ^ pointMultiplicity I a := by
  refine ⟨fun _ I _ f ↦ charpoly_lmul_eq_finprod I f, fun h ↦ ?_⟩
  refine IsAlgClosed.of_forall_isPrime_zeroLocus_nonempty σ fun I _ hI ↦ ?_
  have := Ideal.Quotient.nontrivial_iff.mpr hI.ne_top
  refine Set.ne_empty_iff_nonempty.mp fun h0 ↦ ?_
  -- With no points the product is `1`, so the characteristic polynomial has degree
  -- `finrank K A = 0`, although `A` is nonzero.
  have hdeg := (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I 0)).charpoly_natDegree
  rw [h I 0, h0, finprod_mem_empty, Polynomial.natDegree_one] at hdeg
  exact (Module.finrank_pos (R := K) (M := MvPolynomial σ K ⧸ I)).ne hdeg

/-- A field `K` is algebraically closed exactly when the point count holds over `K` for a
nonempty `σ`: an ideal `I` of `MvPolynomial σ K` with finite-dimensional quotient has as many
points in `K^σ` as the dimension of its quotient exactly when it is radical. For example the
radical ideal `(x ^ 2 + 1)` of `ℝ[x]` has a two-dimensional quotient and no real point. -/
theorem isAlgClosed_iff_forall_card_zeroLocus_eq_finrank_iff_isRadical (σ : Type*) [Nonempty σ] :
    IsAlgClosed K ↔ ∀ (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)],
      Nat.card (zeroLocus K I) = Module.finrank K (MvPolynomial σ K ⧸ I) ↔ I.IsRadical := by
  refine ⟨fun _ I _ ↦ card_zeroLocus_eq_finrank_iff_isRadical K I, fun h ↦ ?_⟩
  refine IsAlgClosed.of_forall_isPrime_zeroLocus_nonempty σ fun I _ hI ↦ ?_
  have := Ideal.Quotient.nontrivial_iff.mpr hI.ne_top
  -- A prime ideal is radical, so it has `finrank K A > 0` points.
  have hcard : 0 < Nat.card (zeroLocus K I) := by
    rw [(h I).mpr hI.isRadical]
    exact Module.finrank_pos
  exact Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp hcard).1

/-- Over a field that is not algebraically closed, some ideal of `K[X₀, X₁]` has the origin as its
only point in `K²` and an infinite-dimensional quotient, so finitely many points do not force
finite dimension. For instance, the ideal generated by the binary form `p.homogenize p.natDegree`
of an irreducible `p` without roots. -/
theorem exists_zeroLocus_eq_singleton_zero_and_not_moduleFinite (hK : ¬IsAlgClosed K) :
    ∃ I : Ideal (MvPolynomial (Fin 2) K),
      zeroLocus K I = {0} ∧ ¬Module.Finite K (MvPolynomial (Fin 2) K ⧸ I) := by
  obtain ⟨p, -, hirr, hroot⟩ : ∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧
      ∀ a, ¬p.IsRoot a := by
    by_contra! h
    exact hK (IsAlgClosed.of_exists_root K fun p hmon hirr ↦ h p hmon hirr)
  refine ⟨_, p.zeroLocus_span_homogenize_natDegree hirr.natDegree_pos hroot, fun _ ↦ ?_⟩
  exact p.transcendental_quotient_mk_X_one_span_homogenize hirr.natDegree_pos le_rfl
    (Algebra.IsIntegral.isIntegral _).isAlgebraic

end TauCeti
