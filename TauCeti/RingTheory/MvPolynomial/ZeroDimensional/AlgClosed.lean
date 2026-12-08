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

/-!
# Algebraic closedness in the theory of zero-dimensional ideals

Let `I` be an ideal of `MvPolynomial σ k` whose quotient `A = MvPolynomial σ k ⧸ I` is
finite-dimensional over the field `k`. Over an algebraically closed extension `K` of `k`, a proper
such ideal has a point in `K^σ`: this is the weak Nullstellensatz for zero-dimensional ideals,
`Ideal.zeroLocus_eq_empty_iff_eq_top`. Unlike `MvPolynomial.zeroLocus_eq_empty_iff`, it needs no
finiteness of `σ`. It follows from the eigenvalue theorem, since `0` is an eigenvalue of
multiplication by `0` on the nonzero space `A`.

With `k = K` and at least one variable, algebraic closedness of `K` cannot be dropped from the
eigenvalue theorem `MvPolynomial.hasEigenvalue_lmul_iff`, from Stickelberger's formula
`MvPolynomial.charpoly_lmul_eq_finprod`, or from the point count
`TauCeti.card_zeroLocus_eq_finrank_iff_isRadical`: each of them, asserted for every ideal of
`MvPolynomial σ K` with finite-dimensional quotient, characterises algebraically closed fields.
For a monic irreducible `p` over `K`, the kernel of the evaluation `MvPolynomial σ K → K[X] ⧸ (p)`
sending every variable to the root of `p` is a prime ideal with finite-dimensional quotient, and
the coordinates of its points are roots of `p` in `K`. If `p` has no root, the ideal has no point,
while the eigenvalue theorem gives one, Stickelberger's formula makes the quotient zero, and the
point count makes the number of points the positive dimension of the quotient. For instance
`(x ^ 2 + 1)` in `ℝ[x]` is prime with a two-dimensional quotient and no real point.

## Main results

* `Ideal.zeroLocus_eq_empty_iff_eq_top`: over an algebraically closed extension `K` of `k`, an
  ideal of `MvPolynomial σ k` with finite-dimensional quotient has no point in `K^σ` exactly when
  it is the unit ideal.
* `TauCeti.isAlgClosed_iff_forall_zeroLocus_eq_empty_iff_eq_top`: `K` is algebraically closed
  exactly when this weak Nullstellensatz holds for the ideals of `MvPolynomial σ K`, `σ` nonempty.
* `TauCeti.isAlgClosed_iff_forall_hasEigenvalue_lmul_iff`: `K` is algebraically closed exactly
  when the eigenvalue theorem holds for the ideals of `MvPolynomial σ K`, `σ` nonempty.
* `TauCeti.isAlgClosed_iff_forall_charpoly_lmul_eq_finprod`: the same for Stickelberger's
  formula.
* `TauCeti.isAlgClosed_iff_forall_card_zeroLocus_eq_finrank_iff`: the same for the point count.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorems 1.1 and 1.2.
* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Proposition 2.1.
-/

public section

open MvPolynomial

/-- **The weak Nullstellensatz for zero-dimensional ideals.** Over an algebraically closed
extension `K` of `k`, an ideal of `MvPolynomial σ k` with finite-dimensional quotient has no point
in `K^σ` exactly when it is the unit ideal. No finiteness of `σ` is needed. -/
theorem Ideal.zeroLocus_eq_empty_iff_eq_top {σ k : Type*} [Field k] (K : Type*) [Field K]
    [IsAlgClosed K] [Algebra k K] (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] : zeroLocus K I = ∅ ↔ I = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hI
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  -- On the nonzero space `A`, multiplication by `0` has the eigenvalue `0`, which the eigenvalue
  -- theorem turns into a point of `I`.
  obtain ⟨a, ha, -⟩ := (hasEigenvalue_lmul_iff K 0 I 0).mp <| by
    rw [Algebra.hasEigenvalue_lmul_iff_mem_spectrum, map_zero, spectrum.zero_eq]
    exact Set.mem_singleton 0
  simp [h] at ha

namespace TauCeti

variable {K : Type*} [Field K]

/-- If every prime ideal of `MvPolynomial σ K` with finite-dimensional quotient has a point in
`K^σ`, for a nonempty `σ`, then `K` is algebraically closed. -/
private theorem isAlgClosed_of_forall_isPrime_nonempty_zeroLocus (σ : Type*) [Nonempty σ]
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
  have : Module.Finite K (MvPolynomial σ K ⧸ RingHom.ker φ) :=
    .of_injective (Ideal.kerLiftAlg φ).toLinearMap (Ideal.kerLiftAlg_injective φ)
  obtain ⟨a, ha⟩ := h (RingHom.ker φ) (RingHom.ker_isPrime φ)
  -- `p (X i)` lies in the kernel, so it vanishes at the point `a`, and `a i` is a root of `p`.
  have hp : Polynomial.aeval (X i) p ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, ← Polynomial.aeval_algHom_apply]
    simp [φ]
  have hroot := mem_zeroLocus_iff.mp ha _ hp
  rw [← Polynomial.aeval_algHom_apply, aeval_X] at hroot
  exact ⟨a i, by simpa using hroot⟩

/-- A field `K` is algebraically closed exactly when, for a nonempty `σ`, every ideal of
`MvPolynomial σ K` with finite-dimensional quotient and no point in `K^σ` is the unit ideal. For
example the ideal `(x ^ 2 + 1)` of `ℝ[x]` is proper with a two-dimensional quotient and no real
point. -/
theorem isAlgClosed_iff_forall_zeroLocus_eq_empty_iff_eq_top (σ : Type*) [Nonempty σ] :
    IsAlgClosed K ↔ ∀ (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)],
      zeroLocus K I = ∅ ↔ I = ⊤ := by
  refine ⟨fun _ I _ ↦ I.zeroLocus_eq_empty_iff_eq_top K, fun h ↦ ?_⟩
  refine isAlgClosed_of_forall_isPrime_nonempty_zeroLocus σ fun I _ hI ↦ ?_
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
  refine isAlgClosed_of_forall_isPrime_nonempty_zeroLocus σ fun I _ hI ↦ ?_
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
  refine isAlgClosed_of_forall_isPrime_nonempty_zeroLocus σ fun I _ hI ↦ ?_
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
theorem isAlgClosed_iff_forall_card_zeroLocus_eq_finrank_iff (σ : Type*) [Nonempty σ] :
    IsAlgClosed K ↔ ∀ (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)],
      Nat.card (zeroLocus K I) = Module.finrank K (MvPolynomial σ K ⧸ I) ↔ I.IsRadical := by
  refine ⟨fun _ I _ ↦ card_zeroLocus_eq_finrank_iff_isRadical K I, fun h ↦ ?_⟩
  refine isAlgClosed_of_forall_isPrime_nonempty_zeroLocus σ fun I _ hI ↦ ?_
  have := Ideal.Quotient.nontrivial_iff.mpr hI.ne_top
  -- A prime ideal is radical, so it has `finrank K A > 0` points.
  have hcard : 0 < Nat.card (zeroLocus K I) := by
    rw [(h I).mpr hI.isRadical]
    exact Module.finrank_pos
  exact Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp hcard).1

end TauCeti
