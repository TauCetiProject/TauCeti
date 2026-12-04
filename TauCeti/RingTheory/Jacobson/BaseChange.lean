/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Semisimple.BaseChange

/-!
# The Jacobson radical under extension of scalars

Let `A` be a finite-dimensional algebra over a perfect field `k`, not necessarily commutative, and
let `L` be a field extension of `k`. This file proves that forming the Jacobson radical commutes
with extending scalars to `L`:

```text
rad(L ⊗[k] A) = L ⊗[k] rad(A).
```

The proof compares both sides with the kernel of `L ⊗[k] A → L ⊗[k] (A ⧸ rad A)`, which is
`L ⊗[k] rad(A)` by right exactness of the tensor product
(`Algebra.TensorProduct.lTensor_ker`).

* The radical of `A` is nilpotent, so every element of `L ⊗[k] rad(A)` is nilpotent: a product of
  `m` elements of `L ⊗[k] rad(A)` lies in `L ⊗[k] rad(A)^m`
  (`TauCeti.mul_mem_baseChange_mul`). The kernel is a left ideal of nilpotent elements,
  so it lies in the radical (`TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul`).
* The quotient `A ⧸ rad A` is a finite-dimensional semisimple algebra, so its base change
  `L ⊗[k] (A ⧸ rad A)` is semisimple because `k` is perfect
  (`TauCeti.isSemisimpleRing_tensorProduct_of_perfectField`). The radical lies in every two-sided
  ideal with semisimple quotient (`Ring.jacobson_le_of_eq_bot`).

Apart from the semisimplicity of `L ⊗[k] (A ⧸ rad A)`, the argument only needs `rad A` to be
nilpotent, so the intermediate results are stated for semiprimary rings `A` over a commutative
ring `k`, the product and nilpotency lemmas for an arbitrary ideal of `A`, and the kernel lemma
for a two-sided ideal of `A`.

The hypothesis that `k` is perfect is needed: over `k = 𝔽_p(t)`, the field `A = k(t^{1/p})` has
zero radical, but `A ⊗[k] A` contains the nonzero nilpotent `t^{1/p} ⊗ 1 - 1 ⊗ t^{1/p}`.

This is the scalar-extension step in Jannsen's proof that numerical motives form a semisimple
category: the algebra of homological self-correspondences is extended to the coefficient field of
a Weil cohomology, where traces are available, and the radical must be computed there.

## Main results

* `TauCeti.restrictScalars_jacobson_tensorProduct_eq_baseChange_of_isSemisimpleRing`: the
  equality `rad(L ⊗[k] A) = L ⊗[k] rad(A)` for a semiprimary `k`-algebra `A` whenever
  `L ⊗[k] (A ⧸ rad A)` is semisimple, for instance when `A ⧸ rad A` is a product of matrix
  algebras over `k` and `L` is a field.
* `TauCeti.restrictScalars_jacobson_tensorProduct_eq_baseChange`: **the Jacobson radical of
  `L ⊗[k] A` is the base change of the Jacobson radical of `A`**, for a finite-dimensional
  algebra `A` over a perfect field `k`.
* `TauCeti.jacobson_tensorProduct_eq_ker_map_quotient`: the Jacobson radical of `L ⊗[k] A` is the
  kernel of `L ⊗[k] A → L ⊗[k] (A ⧸ rad A)`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, 2016, Chapter 9, Exercises 4 and
  8(a), pp. 165–166, for the argument through the nilpotent ideal `L ⊗[k] rad(A)` and its
  semisimple quotient.
* N. Bourbaki, *Algebra, Chapter 8*, §12, no. 7, for the behaviour of the radical under extension
  of scalars.
* U. Jannsen, *Motives, numerical equivalence, and semi-simplicity*, Invent. Math. **107** (1992),
  447–452, proof of Theorem 1.
-/

public section

open scoped TensorProduct

open Algebra

namespace TauCeti

section CommSemiring

variable {k A : Type*} [CommSemiring k] [Ring A] [Algebra k A] (L : Type*) [CommSemiring L]
  [Algebra k L]

/-- For ideals `I` and `J` of `A`, a product of an element of `L ⊗[k] I` and an element of
`L ⊗[k] J` lies in `L ⊗[k] (I * J)`. -/
theorem mul_mem_baseChange_mul {I J : Ideal A} {x y : L ⊗[k] A}
    (hx : x ∈ (I.restrictScalars k).baseChange L) (hy : y ∈ (J.restrictScalars k).baseChange L) :
    x * y ∈ ((I * J).restrictScalars k).baseChange L := by
  rw [Submodule.baseChange_eq_span] at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, hs, rfl⟩ := hy
      simp only [TensorProduct.mk_apply, TensorProduct.tmul_mul_tmul, mul_one]
      refine Submodule.tmul_mem_baseChange_of_mem _ ?_
      exact Submodule.mul_mem_mul hr hs
    | zero => simp
    | add y z _ _ hy hz => simpa [mul_add] using add_mem hy hz
    | smul c y _ hy => simpa [mul_smul_comm] using Submodule.smul_mem _ c hy
  | zero => simp
  | add x z _ _ hx hz => simpa [add_mul] using add_mem hx hz
  | smul c x _ hx => simpa [smul_mul_assoc] using Submodule.smul_mem _ c hx

/-- For an ideal `I` of `A` and `m : ℕ`, the `(m + 1)`-th power of an element of `L ⊗[k] I` lies
in `L ⊗[k] I ^ (m + 1)`. -/
theorem pow_mem_baseChange_pow {I : Ideal A} {x : L ⊗[k] A}
    (hx : x ∈ (I.restrictScalars k).baseChange L) (m : ℕ) :
    x ^ (m + 1) ∈ ((I ^ (m + 1)).restrictScalars k).baseChange L := by
  induction m with
  | zero => simpa only [zero_add, pow_one, Submodule.pow_one] using hx
  | succ m ih =>
    rw [pow_succ, Submodule.pow_succ]
    exact mul_mem_baseChange_mul L ih hx

/-- For a nilpotent ideal `I` of `A`, every element of `L ⊗[k] I` is nilpotent. -/
theorem isNilpotent_of_mem_baseChange {I : Ideal A} (hI : IsNilpotent I) {x : L ⊗[k] A}
    (hx : x ∈ (I.restrictScalars k).baseChange L) : IsNilpotent x := by
  obtain ⟨n, hn⟩ := hI
  exact ⟨n + 1, by simpa [Submodule.pow_succ, hn] using pow_mem_baseChange_pow L hx n⟩

end CommSemiring

section Ring

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (L : Type*) [Ring L] [Algebra k L]

/-- For an ideal `I` of `A`, the ideal of `L ⊗[k] A` generated by `1 ⊗ I` is `L ⊗[k] I`, as
`k`-submodules. -/
theorem restrictScalars_map_includeRight_eq_baseChange (I : Ideal A) :
    (I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A)).restrictScalars k =
      ((I.restrictScalars k).baseChange L).restrictScalars k := by
  rw [Ideal.map_includeRight_eq, ← Submodule.range_subtype (I.restrictScalars k),
    ← LinearMap.range_baseChange, ← LinearMap.range_restrictScalars, Submodule.range_subtype]
  exact congrArg LinearMap.range (by ext; simp)

/-- For a two-sided ideal `I` of `A`, the kernel of `L ⊗[k] A → L ⊗[k] (A ⧸ I)` is `L ⊗[k] I`, as
`k`-submodules. -/
theorem restrictScalars_ker_map_quotient (I : Ideal A) [I.IsTwoSided] :
    (RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k L)
      (Ideal.Quotient.mkₐ k I))).restrictScalars k =
      ((I.restrictScalars k).baseChange L).restrictScalars k := by
  rw [Algebra.TensorProduct.lTensor_ker _ (Ideal.Quotient.mkₐ_surjective k _),
    ← RingHom.ker_coe_toRingHom, Ideal.Quotient.mkₐ_ker]
  exact restrictScalars_map_includeRight_eq_baseChange L I

end Ring

section Semiprimary

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] [IsSemiprimaryRing A] (L : Type*)
  [CommRing L] [Algebra k L]

/-- **The Jacobson radical of `L ⊗[k] A` is the kernel of `L ⊗[k] A → L ⊗[k] (A ⧸ rad A)`**, for
a semiprimary `k`-algebra `A` such that `L ⊗[k] (A ⧸ rad A)` is semisimple. This holds for a
finite-dimensional algebra over a perfect field `k` and a field `L`
(`TauCeti.jacobson_tensorProduct_eq_ker_map_quotient`). -/
theorem jacobson_tensorProduct_eq_ker_map_quotient_of_isSemisimpleRing
    [IsSemisimpleRing (L ⊗[k] (A ⧸ Ring.jacobson A))] :
    Ring.jacobson (L ⊗[k] A) =
      RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k L)
        (Ideal.Quotient.mkₐ k (Ring.jacobson A))) := by
  set φ := Algebra.TensorProduct.map (AlgHom.id k L) (Ideal.Quotient.mkₐ k (Ring.jacobson A))
  refine le_antisymm (Ring.jacobson_le_of_eq_bot ?_) fun x hx ↦ ?_
  · have hφ : Function.Surjective φ :=
      Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
        (Ideal.Quotient.mkₐ_surjective k _)
    have := (Ideal.quotientKerAlgEquivOfSurjective hφ).symm.toRingEquiv.isSemisimpleRing
    exact IsSemisimpleRing.jacobson_eq_bot _
  · refine Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ?_
    have hyx : y * x ∈ (RingHom.ker φ).restrictScalars k := Ideal.mul_mem_left _ y hx
    rw [restrictScalars_ker_map_quotient] at hyx
    exact isNilpotent_of_mem_baseChange L IsSemiprimaryRing.isNilpotent hyx

/-- **The Jacobson radical commutes with extension of scalars when the semisimple quotient stays
semisimple.** For a semiprimary `k`-algebra `A` such that `L ⊗[k] (A ⧸ rad A)` is semisimple, the
Jacobson radical of `L ⊗[k] A` is the base change of the Jacobson radical of `A`, as
`L`-submodules of `L ⊗[k] A`. -/
theorem restrictScalars_jacobson_tensorProduct_eq_baseChange_of_isSemisimpleRing
    [IsSemisimpleRing (L ⊗[k] (A ⧸ Ring.jacobson A))] :
    (Ring.jacobson (L ⊗[k] A)).restrictScalars L =
      ((Ring.jacobson A).restrictScalars k).baseChange L := by
  refine Submodule.restrictScalars_injective k _ _ ?_
  rw [← restrictScalars_ker_map_quotient,
    jacobson_tensorProduct_eq_ker_map_quotient_of_isSemisimpleRing,
    Submodule.restrictScalars_restrictScalars]

end Semiprimary

variable {k A : Type*} [Field k] [PerfectField k] [Ring A] [Algebra k A] [FiniteDimensional k A]
  (L : Type*) [Field L] [Algebra k L]

/-- **The Jacobson radical of `L ⊗[k] A` is the kernel of `L ⊗[k] A → L ⊗[k] (A ⧸ rad A)`**, for
a finite-dimensional algebra `A` over a perfect field `k` and a field extension `L` of `k`. -/
theorem jacobson_tensorProduct_eq_ker_map_quotient :
    Ring.jacobson (L ⊗[k] A) =
      RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k L)
        (Ideal.Quotient.mkₐ k (Ring.jacobson A))) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : IsSemisimpleRing (L ⊗[k] (A ⧸ Ring.jacobson A)) :=
    isSemisimpleRing_tensorProduct_of_perfectField L _
  exact jacobson_tensorProduct_eq_ker_map_quotient_of_isSemisimpleRing L

/-- **The Jacobson radical commutes with extension of scalars over a perfect field.** For a
finite-dimensional algebra `A` over a perfect field `k` and a field extension `L` of `k`, the
Jacobson radical of `L ⊗[k] A` is the base change of the Jacobson radical of `A`, as
`L`-subspaces of `L ⊗[k] A`. -/
theorem restrictScalars_jacobson_tensorProduct_eq_baseChange :
    (Ring.jacobson (L ⊗[k] A)).restrictScalars L =
      ((Ring.jacobson A).restrictScalars k).baseChange L := by
  refine Submodule.restrictScalars_injective k _ _ ?_
  rw [← restrictScalars_ker_map_quotient, jacobson_tensorProduct_eq_ker_map_quotient,
    Submodule.restrictScalars_restrictScalars]

end TauCeti
