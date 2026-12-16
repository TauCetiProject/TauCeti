/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import TauCeti.RingTheory.KoszulComplex.Regular
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# The Koszul complex with coefficients in an algebra

Let `V` be a module over a commutative ring `R`, `A` a commutative `R`-algebra and `ℓ : V → A` a
linear map. The Koszul complex of `ℓ` with coefficients in `A` is `⋯ → A ⊗ ⋀² V → A ⊗ V → A`,
with differential
`a ⊗ v₀ ∧ ⋯ ∧ vₖ ↦ ∑ᵢ (-1) ^ i a ℓ(vᵢ) ⊗ v₀ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ vₖ`
(`TauCeti.baseChangeKoszulDifferential_tmul_ιMulti`). It is the Koszul complex of the `A`-linear
functional `A ⊗ V → A` extending `ℓ`, read through the base change `A ⊗ ⋀ᵏ V ≃ ⋀ᵏ_A (A ⊗ V)` of
exterior powers, so it squares to zero.

In a basis `(bᵢ)` of `V`, it is the Koszul complex of the sequence `ℓ(bᵢ)` of `A`, so it is exact
in positive degrees when that sequence is weakly regular
(`TauCeti.exact_baseChangeKoszulDifferential_of_isWeaklyRegular`). The main example is the
symmetric algebra `A = Sym V` with its generators `ℓ = ι`: when `V` is free of finite rank, a basis
of `V` makes `Sym V` a polynomial ring in the `ι bᵢ`, so the complex `Sym V ⊗ ⋀ V` is exact in
positive degrees (`TauCeti.exact_baseChangeKoszulDifferential_symmetricAlgebra`). This complex is
the associated graded of the standard complex `U(𝔤) ⊗ ⋀ 𝔤` of a Lie algebra for the PBW
filtration, and its exactness is the input for the exactness of the standard complex.

## Main definitions

* `TauCeti.baseChangeKoszulDifferential ℓ k`: the differential `A ⊗ ⋀ᵏ⁺¹ V → A ⊗ ⋀ᵏ V`.

## Main results

* `TauCeti.baseChangeKoszulDifferential_tmul_ιMulti`: the differential on `a ⊗ v₀ ∧ ⋯ ∧ vₖ`.
* `TauCeti.baseChangeKoszulDifferential_comp_baseChangeKoszulDifferential`: it squares to zero.
* `TauCeti.exact_baseChangeKoszulDifferential_of_isWeaklyRegular`: exactness in positive degrees
  when `ℓ` sends a basis to a weakly regular sequence.
* `TauCeti.exact_baseChangeKoszulDifferential_symmetricAlgebra`: for `V` free of finite rank,
  the Koszul complex `Sym V ⊗ ⋀ V` is exact in positive degrees.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §4.5
  and §7.7.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable {R V A : Type*} [CommRing R] [AddCommGroup V] [Module R V] [CommRing A] [Algebra R A]

section Differential

variable (ℓ : V →ₗ[R] A)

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
  have h₀ : (i.removeNth fun j ↦ (1 : A) ⊗ₜ[R] v j) = fun j ↦ (1 : A) ⊗ₜ[R] i.removeNth v j := rfl
  rw [h₀, h, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← Int.cast_smul_eq_zsmul A,
    TensorProduct.smul_tmul', smul_eq_mul]
  congr 1
  push_cast
  ring

/-- The Koszul differential with coefficients in `A` squares to zero. -/
@[simp]
theorem baseChangeKoszulDifferential_comp_baseChangeKoszulDifferential (k : ℕ) :
    baseChangeKoszulDifferential ℓ k ∘ₗ baseChangeKoszulDifferential ℓ (k + 1) = 0 :=
  LinearMap.ext fun x ↦ by simp [baseChangeKoszulDifferential]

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
  have hφ : Fintype.linearCombination A (ℓ ∘ b) ∘ₗ e.toLinearMap = ℓ.liftBaseChange A := by
    refine (b.baseChange A).ext fun i ↦ ?_
    have he : (b.baseChange A).equivFun ((b.baseChange A) i) = Pi.single i 1 := by
      rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.coe_single]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he,
      Fintype.linearCombination_apply_single, one_smul, Module.Basis.baseChange_apply,
      LinearMap.liftBaseChange_tmul, one_smul, Function.comp_apply]
  rw [exact_baseChangeKoszulDifferential_iff]
  exact exact_koszulDifferential_of_retract e.toLinearMap e.symm.toLinearMap e.symm_comp
    (by rw [← hφ, LinearMap.comp_assoc, e.comp_symm, LinearMap.comp_id]) k
    ((koszulComplex.exactAt_succ_iff _ k).1 (koszulComplex.exactAt_of_isWeaklyRegular _ hb k))

end Differential

/-- The generators of the vectors of a basis of `V` form a weakly regular sequence of `Sym V`: the
basis identifies `Sym V` with a polynomial ring in which they are the variables. -/
private theorem isWeaklyRegular_ofFn_ι_basis {n : ℕ} (b : Module.Basis (Fin n) R V) :
    RingTheory.Sequence.IsWeaklyRegular (SymmetricAlgebra R V)
      (List.ofFn (SymmetricAlgebra.ι R V ∘ b)) := by
  let e := (SymmetricAlgebra.equivMvPolynomial b).symm
  have hcongr : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) R)
        ((List.finRange n).map MvPolynomial.X) ↔
      RingTheory.Sequence.IsWeaklyRegular (SymmetricAlgebra R V)
        (((List.finRange n).map MvPolynomial.X).map e) :=
    e.toRingEquiv.toAddEquiv.isWeaklyRegular_congr <| List.forall₂_map_right_iff.mpr <|
      List.forall₂_same.mpr fun _ _ _ ↦ map_mul e _ _
  simpa [e, List.ofFn_eq_map, List.map_map, Function.comp_def] using
    hcongr.mp (MvPolynomial.isWeaklyRegular_map_X _ (List.nodup_finRange n))

/-- **The Koszul complex of a symmetric algebra is exact in positive degrees.** For a module `V`
free of finite rank over `R`, the Koszul differentials
`Sym V ⊗ ⋀ᵏ⁺² V → Sym V ⊗ ⋀ᵏ⁺¹ V → Sym V ⊗ ⋀ᵏ V` of the generators `ι : V → Sym V` are exact. -/
theorem exact_baseChangeKoszulDifferential_symmetricAlgebra [Module.Free R V] [Module.Finite R V]
    (k : ℕ) :
    Function.Exact (baseChangeKoszulDifferential (SymmetricAlgebra.ι R V) (k + 1))
      (baseChangeKoszulDifferential (SymmetricAlgebra.ι R V) k) :=
  let b := (Module.Free.chooseBasis R V).reindex (Fintype.equivFin _)
  exact_baseChangeKoszulDifferential_of_isWeaklyRegular _ b (isWeaklyRegular_ofFn_ι_basis b) k

end TauCeti
