/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.RingTheory.PowerSeries.Frobenius.Basis
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Multiplication and trace in Frobenius coordinates

Let `p` be prime and let the commutative coefficient ring be `p`-adically complete with
`p` regular. Write `Y = 1 + X` and let `φ` substitute `Y ^ p - 1` for `X`. The powers
`Y ^ i` for `i < p` form the basis
`PowerSeries.frobeniusBasis` for the scalar action through `φ`.

Multiplication by `Y ^ k` shifts each basis index by `k` modulo `p`. Each time the index
wraps around, the relation `Y ^ p = φ Y` contributes one factor of `Y` in the base ring.
In particular every diagonal entry of the multiplication matrix of a series is its zeroth
coordinate. Thus the native algebra trace is `p` times that coordinate, integrally, even
at `p = 2`. On Frobenius scalars the trace satisfies `τ (φ a) = p * a`.
In particular the trace of a constant `C c` is `p * C c` (`trace_frobeniusAlgebra_C`).
For every natural exponent, `continuous_frobeniusSubst` gives continuity of substitution
over a commutative topological ring. For compact Hausdorff coefficients under the basis
hypotheses, the coordinates and trace are continuous for coefficientwise convergence.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  Lemma 10.8 and the trace comparison following it.
* R. F. Coleman, *Division values in local fields*, Theorem 4 and Corollary 5.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R] (p : ℕ)

-- Keep the Frobenius algebra explicit throughout, since the ordinary self-algebra has rank one.
local notation "τ" => @Algebra.trace R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p)

/-- The trace is linear for the scalar action through Frobenius substitution. -/
@[simp]
theorem trace_frobeniusAlgebra_frobeniusSubst_mul (a f : R⟦X⟧) :
    τ (frobeniusSubst R p a * f) = a * τ f := by
  rw [← frobeniusAlgebra_smul,
    @LinearMap.map_smul _ _ _ _ _ _ (frobeniusAlgebra R p).toModule _ τ, smul_eq_mul]

open scoped WithPiTopology

variable [TopologicalSpace R] [IsTopologicalRing R] in
/-- Substitution by `(1 + X)^p - 1` is continuous in the coefficient topology. -/
theorem continuous_frobeniusSubst : Continuous (frobeniusSubst R p) := by
  rw [funext (frobeniusSubst_apply (R := R) p)]
  exact continuous_id.powerSeries_subst continuous_const fun _ ↦ by simp

variable [TopologicalSpace R] [IsTopologicalRing R] in
/-- Frobenius assembly is continuous in the product of the coefficient topologies. -/
theorem continuous_frobeniusAssembly : Continuous (frobeniusAssembly R p) := by
  rw [funext (frobeniusAssembly_apply (R := R) p)]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_const.mul ((continuous_frobeniusSubst p).comp (continuous_apply i))

section Coordinates

variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]
  (hp : IsSMulRegular R (p : R))

local notation "coords" =>
  @Module.Basis.repr _ _ _ _ _ (@Algebra.toModule _ _ _ _ (frobeniusAlgebra R p))
    (frobeniusBasis R p hp)

/-- Entry `(i, j)` of multiplication by `f` in the Frobenius basis. Column `j` gives the
coordinates of `f * (1 + X) ^ j`, and addition of indices takes place in `Fin p`. -/
theorem leftMulMatrix_frobeniusBasis_apply (f : R⟦X⟧) (i j : Fin p) :
    @Algebra.leftMulMatrix _ _ _ _ (frobeniusAlgebra R p) _ _ _ (frobeniusBasis R p hp)
        f i j =
      ∑ k : Fin p, if k + j = i then
        coords f k * (1 + X) ^ ((k.val + j.val) / p) else 0 := by
  let := frobeniusAlgebra R p
  rw [Algebra.leftMulMatrix_eq_repr_mul, frobeniusBasis_apply]
  conv_lhs => rw [← frobeniusAssembly_frobeniusBasis_repr p hp f, frobeniusAssembly_apply]
  rw [Finset.sum_mul, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm ((1 + X) ^ k.val), mul_assoc, ← pow_add,
    frobeniusBasis_repr_frobeniusSubst_mul, frobeniusBasis_repr_one_add_X_pow]
  simp [mul_ite, Fin.ext_iff, Fin.val_add]

/-- Every diagonal entry is the zeroth coordinate in the Frobenius basis. -/
@[simp]
theorem leftMulMatrix_frobeniusBasis_apply_same (f : R⟦X⟧) (i : Fin p) :
    @Algebra.leftMulMatrix _ _ _ _ (frobeniusAlgebra R p) _ _ _ (frobeniusBasis R p hp)
        f i i = coords f 0 := by
  rw [leftMulMatrix_frobeniusBasis_apply]
  simp [Nat.div_eq_of_lt i.isLt]

/-- The integral trace is `p` times the zeroth Frobenius coordinate. -/
theorem trace_frobeniusAlgebra_eq_mul_repr_zero (f : R⟦X⟧) :
    τ f = p * coords f 0 := by
  let := frobeniusAlgebra R p
  rw [Algebra.trace_eq_matrix_trace (frobeniusBasis R p hp)]
  simp [Matrix.trace, nsmul_eq_mul]

include hp in
/-- The trace admits a unique integral quotient by `p`. -/
theorem existsUnique_trace_frobeniusAlgebra_eq_mul (f : R⟦X⟧) :
    ∃! g : R⟦X⟧, τ f = p * g := by
  have hreg : IsLeftRegular (p : R⟦X⟧) := by
    rw [isLeftRegular_iff, ← map_natCast C, isSMulRegular_C_iff]
    exact hp
  rw [trace_frobeniusAlgebra_eq_mul_repr_zero p hp]
  exact ⟨_, rfl, fun _ h ↦ hreg h.symm⟩

include hp in
/-- On powers of `1 + X` the trace removes exponents prime to `p` and divides the other
exponents by `p`, retaining the factor `p`. -/
theorem trace_frobeniusAlgebra_one_add_X_pow (n : ℕ) :
    τ ((1 + X) ^ n) = if p ∣ n then (p : R⟦X⟧) * (1 + X) ^ (n / p) else 0 := by
  rw [trace_frobeniusAlgebra_eq_mul_repr_zero p hp, frobeniusBasis_repr_one_add_X_pow]
  simp [mul_ite]

include hp in
/-- The trace of a Frobenius scalar is `p` times the original series. -/
@[simp] theorem trace_frobeniusAlgebra_frobeniusSubst (a : R⟦X⟧) :
    τ (frobeniusSubst R p a) = p * a := by
  let := frobeniusAlgebra R p
  simpa only [algebraMap_frobeniusAlgebra_apply, Fintype.card_fin, nsmul_eq_mul] using
    Algebra.trace_algebraMap_of_basis (frobeniusBasis R p hp) a

include hp in
/-- The trace of a constant is `p` times that constant. -/
@[simp] theorem trace_frobeniusAlgebra_C (c : R) :
    τ (C c) = p * C c := by
  simpa only [frobeniusSubst_C] using trace_frobeniusAlgebra_frobeniusSubst p hp (C c)

section Topology

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]

/-- Extracting the tuple of Frobenius coordinates is continuous for coefficientwise convergence. -/
theorem continuous_frobeniusBasis_repr :
    Continuous fun f i ↦ coords f i := by
  have he : IsHomeomorph (frobeniusAssembly R p) :=
    isHomeomorph_iff_continuous_bijective.mpr
      ⟨continuous_frobeniusAssembly p, frobeniusAssembly_bijective p hp⟩
  rw [he.isQuotientMap.continuous_iff]
  simp only [Function.comp_def, frobeniusBasis_repr_frobeniusAssembly]
  exact continuous_id

include hp in
/-- The integral Frobenius trace is continuous for coefficientwise convergence. -/
theorem continuous_trace_frobeniusAlgebra : Continuous τ := by
  have h := (continuous_apply (0 : Fin p)).comp (continuous_frobeniusBasis_repr p hp)
  exact (continuous_const.mul h).congr fun f ↦
    (trace_frobeniusAlgebra_eq_mul_repr_zero p hp f).symm

end Topology

end Coordinates

end PowerSeries
