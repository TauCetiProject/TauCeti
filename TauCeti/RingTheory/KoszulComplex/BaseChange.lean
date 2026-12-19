/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import TauCeti.RingTheory.KoszulComplex.Regular
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.ExteriorPower.TensorProduct
import TauCeti.LinearAlgebra.SymmetricAlgebra.RegularSequence

/-!
# The Koszul complex with coefficients in an algebra

Let `V` be a module over a commutative ring `R`, `A` a commutative `R`-algebra and `ℓ : V → A` a
linear map. The Koszul complex of `ℓ` with coefficients in `A` is `⋯ → A ⊗ ⋀² V → A ⊗ V → A`,
with differential
`a ⊗ v₀ ∧ ⋯ ∧ vₖ ↦ ∑ᵢ (-1) ^ i a ℓ(vᵢ) ⊗ v₀ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ vₖ`
(`LinearMap.baseChangeKoszulDifferential_tmul_ιMulti`). It is the Koszul complex of the `A`-linear
functional `A ⊗ V → A` extending `ℓ`, read through the base change `A ⊗ ⋀ᵏ V ≃ ⋀ᵏ_A (A ⊗ V)` of
exterior powers, so it squares to zero.

In a basis `(bᵢ)` of `V`, it is the Koszul complex of the sequence `ℓ(bᵢ)` of `A`, so it is exact
in positive degrees when that sequence is weakly regular
(`LinearMap.exact_baseChangeKoszulDifferential_of_isWeaklyRegular`). When `A` is graded and `ℓ`
takes values in degree `d`, the differential raises the degree in `A` by `d`
(`LinearMap.rTensor_proj_baseChangeKoszulDifferential`). The main example is the
symmetric algebra `A = Sym V` with its generators `ℓ = ι`: when `V` is free of finite rank, a basis
of `V` makes `Sym V` a polynomial ring in the `ι bᵢ`, so the complex `Sym V ⊗ ⋀ V` is exact in
positive degrees (`TauCeti.exact_baseChangeKoszulDifferential_symmetricAlgebra`). This complex is
the associated graded of the standard complex `U(𝔤) ⊗ ⋀ 𝔤` of a Lie algebra for the PBW
filtration, and its exactness is the input for the exactness of the standard complex.

## Main definitions

* `LinearMap.baseChangeKoszulDifferential ℓ k`: the differential `A ⊗ ⋀ᵏ⁺¹ V → A ⊗ ⋀ᵏ V`.

## Main results

* `LinearMap.baseChangeKoszulDifferential_tmul_ιMulti`: the differential on `a ⊗ v₀ ∧ ⋯ ∧ vₖ`.
* `LinearMap.baseChangeKoszulDifferential_comp_baseChangeKoszulDifferential`: it squares to zero.
* `LinearMap.exact_baseChangeKoszulDifferential_of_isWeaklyRegular`: exactness in positive degrees
  when `ℓ` sends a basis to a weakly regular sequence.
* `LinearMap.rTensor_proj_baseChangeKoszulDifferential`,
  `LinearMap.rTensor_proj_baseChangeKoszulDifferential_of_not_le`: for `ℓ` with values in degree
  `d` of a graded algebra, the differential raises degrees by `d`.
* `TauCeti.exact_baseChangeKoszulDifferential_symmetricAlgebra`: for `V` free of finite rank,
  the Koszul complex `Sym V ⊗ ⋀ V` is exact in positive degrees.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §4.5
  and §7.7.
-/

public section

noncomputable section

open scoped TensorProduct

namespace LinearMap

open TauCeti

variable {R V A : Type*} [CommRing R] [AddCommGroup V] [Module R V] [CommRing A] [Algebra R A]
  (ℓ : V →ₗ[R] A)

/-- The Koszul differential `A ⊗ ⋀ᵏ⁺¹ V → A ⊗ ⋀ᵏ V` of a linear map `ℓ : V → A` into a
commutative algebra, `a ⊗ v₀ ∧ ⋯ ∧ vₖ ↦ ∑ᵢ (-1) ^ i a ℓ(vᵢ) ⊗ v₀ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ vₖ`
(`baseChangeKoszulDifferential_tmul_ιMulti`): the Koszul differential of the `A`-linear
functional `A ⊗ V → A` extending `ℓ`, transported along the base change of exterior powers. -/
def baseChangeKoszulDifferential (k : ℕ) :
    A ⊗[R] ⋀[R]^(k + 1) V →ₗ[A] A ⊗[R] ⋀[R]^k V :=
  (exteriorPower.baseChangeEquiv R V A k).symm.toLinearMap ∘ₗ
    koszulDifferential (ℓ.liftBaseChange A) k ∘ₗ
      (exteriorPower.baseChangeEquiv R V A (k + 1)).toLinearMap

/-- The base change of exterior powers carries the differential of `ℓ` to the Koszul
differential of the functional extending `ℓ`. -/
theorem koszulDifferential_comp_baseChangeEquiv (k : ℕ) :
    koszulDifferential (ℓ.liftBaseChange A) k ∘ₗ
        (exteriorPower.baseChangeEquiv R V A (k + 1)).toLinearMap =
      (exteriorPower.baseChangeEquiv R V A k).toLinearMap ∘ₗ baseChangeKoszulDifferential ℓ k :=
  LinearMap.ext fun x ↦ by simp [baseChangeKoszulDifferential]

/-- **The Koszul differential with coefficients in `A`** on `a ⊗ v₀ ∧ ⋯ ∧ vₖ` is
`∑ᵢ (-1) ^ i a ℓ(vᵢ) ⊗ v₀ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ vₖ`. -/
theorem baseChangeKoszulDifferential_tmul_ιMulti (k : ℕ) (a : A) (v : Fin (k + 1) → V) :
    baseChangeKoszulDifferential ℓ k (a ⊗ₜ exteriorPower.ιMulti R (k + 1) v) =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        (a * ℓ (v i)) ⊗ₜ exteriorPower.ιMulti R k (i.removeNth v) := by
  simp only [baseChangeKoszulDifferential, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    exteriorPower.baseChangeEquiv_tmul_ιMulti, map_smul, koszulDifferential_ιMulti,
    LinearMap.liftBaseChange_tmul, one_smul, Finset.smul_sum, map_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := exteriorPower.baseChangeEquiv_symm_ιMulti_tmul (R := R) (fun _ ↦ (1 : A))
    (i.removeNth v)
  rw [Finset.prod_const_one] at h
  rw [Fin.removeNth_comp (fun x : V ↦ (1 : A) ⊗ₜ[R] x) i v, h]
  simp [TensorProduct.smul_tmul', mul_left_comm]

/-- The Koszul differential with coefficients in `A` squares to zero. -/
@[simp]
theorem baseChangeKoszulDifferential_comp_baseChangeKoszulDifferential (k : ℕ) :
    baseChangeKoszulDifferential ℓ k ∘ₗ baseChangeKoszulDifferential ℓ (k + 1) = 0 :=
  LinearMap.ext fun x ↦ by simp [baseChangeKoszulDifferential]

/-- The Koszul differential with coefficients in `A` squares to zero, elementwise. -/
@[simp]
theorem baseChangeKoszulDifferential_baseChangeKoszulDifferential (k : ℕ)
    (x : A ⊗[R] ⋀[R]^(k + 2) V) :
    baseChangeKoszulDifferential ℓ k (baseChangeKoszulDifferential ℓ (k + 1) x) = 0 :=
  LinearMap.congr_fun (ℓ.baseChangeKoszulDifferential_comp_baseChangeKoszulDifferential k) x

/-- Exactness of the Koszul complex of `ℓ` with coefficients in `A` is exactness of the Koszul
complex of the functional `A ⊗ V → A` extending `ℓ`. -/
theorem exact_baseChangeKoszulDifferential_iff (k : ℕ) :
    Function.Exact (baseChangeKoszulDifferential ℓ (k + 1)) (baseChangeKoszulDifferential ℓ k) ↔
      Function.Exact (koszulDifferential (ℓ.liftBaseChange A) (k + 1))
        (koszulDifferential (ℓ.liftBaseChange A) k) :=
  (Function.Exact.iff_of_ladder_linearEquiv (koszulDifferential_comp_baseChangeEquiv ℓ (k + 1))
    (koszulDifferential_comp_baseChangeEquiv ℓ k)).symm

/-- **Exactness of the Koszul complex with coefficients in `A`.** If `ℓ` sends a basis of `V`
to a weakly regular sequence of `A`, the Koszul complex of `ℓ` with coefficients in `A` is exact in
positive degrees: in the basis `1 ⊗ bᵢ` of `A ⊗ V`, it is the Koszul complex of that sequence. -/
theorem exact_baseChangeKoszulDifferential_of_isWeaklyRegular {n : ℕ}
    (b : Module.Basis (Fin n) R V)
    (hb : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn (ℓ ∘ b))) (k : ℕ) :
    Function.Exact (baseChangeKoszulDifferential ℓ (k + 1)) (baseChangeKoszulDifferential ℓ k) := by
  let e := (b.baseChange A).equivFun
  have hφ : Fintype.linearCombination A (ℓ ∘ b) ∘ₗ e.toLinearMap = ℓ.liftBaseChange A :=
    (b.baseChange A).ext fun i ↦ by
      simp [e, Fintype.linearCombination_apply, Finsupp.single_apply]
  rw [exact_baseChangeKoszulDifferential_iff]
  exact exact_koszulDifferential_of_retract e.toLinearMap e.symm.toLinearMap e.symm_comp
    (by rw [← hφ, LinearMap.comp_assoc, e.comp_symm, LinearMap.comp_id]) k
    ((koszulComplex.exactAt_succ_iff _ k).1 (koszulComplex.exactAt_of_isWeaklyRegular _ hb k))

section Graded

variable {ι : Type*} [DecidableEq ι] {𝒜 : ι → Submodule R A} {d : ι}

/-- If `ℓ` takes values in degree `d` of a graded algebra `A`, the Koszul differential with
coefficients in `A` raises the degree in `A` by `d`: the component of degree `m + d` of the
differential of `t` is the differential of the component of degree `m` of `t`. -/
theorem rTensor_proj_baseChangeKoszulDifferential [AddRightCancelMonoid ι] [GradedAlgebra 𝒜]
    (hℓ : ∀ v, ℓ v ∈ 𝒜 d) (m : ι) (k : ℕ) (t : A ⊗[R] ⋀[R]^(k + 1) V) :
    (GradedAlgebra.proj 𝒜 (m + d)).rTensor _ (baseChangeKoszulDifferential ℓ k t) =
      baseChangeKoszulDifferential ℓ k ((GradedAlgebra.proj 𝒜 m).rTensor _ t) := by
  induction t using TensorProduct.inductionOn_tmul_ιMulti with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a v =>
    simp only [rTensor_tmul, baseChangeKoszulDifferential_tmul_ιMulti, map_sum, map_zsmul,
      GradedAlgebra.proj_apply, DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 (hℓ _)]

/-- If `ℓ` takes values in degree `d` of an algebra `A` graded by a canonically ordered monoid,
the Koszul differential with coefficients in `A` has no component in the degrees `n` with
`d ≰ n`. -/
theorem rTensor_proj_baseChangeKoszulDifferential_of_not_le [AddCommMonoid ι] [PartialOrder ι]
    [CanonicallyOrderedAdd ι] [GradedAlgebra 𝒜] (hℓ : ∀ v, ℓ v ∈ 𝒜 d) {n : ι} (hn : ¬d ≤ n)
    (k : ℕ) (t : A ⊗[R] ⋀[R]^(k + 1) V) :
    (GradedAlgebra.proj 𝒜 n).rTensor _ (baseChangeKoszulDifferential ℓ k t) = 0 := by
  induction t using TensorProduct.inductionOn_tmul_ιMulti with
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | tmul a v =>
    simp only [rTensor_tmul, baseChangeKoszulDifferential_tmul_ιMulti, map_sum, map_zsmul,
      GradedAlgebra.proj_apply, DirectSum.coe_decompose_mul_of_right_mem_of_not_le 𝒜 (hℓ _) hn,
      TensorProduct.zero_tmul, smul_zero, Finset.sum_const_zero]

end Graded

end LinearMap

namespace TauCeti

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- **The Koszul complex of a symmetric algebra is exact in positive degrees.** For a module `V`
free of finite rank over `R`, the Koszul differentials
`Sym V ⊗ ⋀ᵏ⁺² V → Sym V ⊗ ⋀ᵏ⁺¹ V → Sym V ⊗ ⋀ᵏ V` of the generators `ι : V → Sym V` are exact. -/
theorem exact_baseChangeKoszulDifferential_symmetricAlgebra [Module.Free R V] [Module.Finite R V]
    (k : ℕ) :
    Function.Exact ((SymmetricAlgebra.ι R V).baseChangeKoszulDifferential (k + 1))
      ((SymmetricAlgebra.ι R V).baseChangeKoszulDifferential k) :=
  let b := (Module.Free.chooseBasis R V).reindex (Fintype.equivFin _)
  (SymmetricAlgebra.ι R V).exact_baseChangeKoszulDifferential_of_isWeaklyRegular b
    b.isWeaklyRegular_ofFn_symmetricAlgebra_ι k

end TauCeti
