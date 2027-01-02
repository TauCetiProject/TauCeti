/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import TauCeti.RingTheory.KoszulComplex.Regular
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.ExteriorPower.TensorProduct
import TauCeti.LinearAlgebra.SymmetricAlgebra.ExteriorPower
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

In a finite basis `(bᵢ)` of `V`, it is the Koszul complex of the sequence `ℓ(bᵢ)` of `A`, so it is
exact in positive degrees when that sequence is weakly regular
(`LinearMap.exact_baseChangeKoszulDifferential_of_isWeaklyRegular`). For an infinite basis it is
enough that every finite set of indices lies in a finite list along which the values are weakly
regular (`LinearMap.exact_baseChangeKoszulDifferential_of_forall_exists_isWeaklyRegular`). When `A`
is graded and `ℓ` takes values in degree `d`, the differential raises the degree in `A` by `d`. If
`d` is right-regular, so that `i + d` determines `i`, it commutes with the projections to the
degrees `i` and `i + d` (`LinearMap.rTensor_proj_baseChangeKoszulDifferential`).

The main example is the symmetric algebra `A = Sym V` with its generators `ℓ = ι`. When `V` is free,
of any rank, a basis of `V` makes `Sym V` a polynomial ring in the `ι bᵢ`, so the complex
`Sym V ⊗ ⋀ V` is exact in positive degrees. The same holds for every flat module `V`
(`TauCeti.exact_baseChangeKoszulDifferential_symmetricAlgebra`), by the equational criterion for
flatness in the form
`SymmetricAlgebra.exists_comp_eq_and_tensorProduct_map_exteriorPower_map_eq_zero`. This complex is
the associated graded of the standard complex `U(𝔤) ⊗ ⋀ 𝔤` of a Lie algebra for the PBW filtration,
and its exactness is the input for the exactness of the standard complex.

## Main definitions

* `LinearMap.baseChangeKoszulDifferential ℓ k`: the differential `A ⊗ ⋀ᵏ⁺¹ V → A ⊗ ⋀ᵏ V`.

## Main results

* `LinearMap.baseChangeKoszulDifferential_tmul_ιMulti`: the differential on `a ⊗ v₀ ∧ ⋯ ∧ vₖ`.
* `LinearMap.baseChangeKoszulDifferential_zero_tmul_wedgeLeft`,
  `LinearMap.baseChangeKoszulDifferential_succ_tmul_wedgeLeft`: the differential on `a ⊗ v ∧ x`.
* `LinearMap.baseChangeKoszulDifferential_comp_baseChangeKoszulDifferential`: it squares to zero.
* `LinearMap.exact_baseChangeKoszulDifferential_of_isWeaklyRegular`: exactness in positive degrees
  when `ℓ` sends a basis to a weakly regular sequence.
* `LinearMap.exact_baseChangeKoszulDifferential_of_forall_exists_isWeaklyRegular`: the version for a
  basis of any size.
* `LinearMap.baseChangeKoszulDifferential_map`: naturality in the module and the algebra.
* `LinearMap.rTensor_proj_baseChangeKoszulDifferential`,
  `LinearMap.rTensor_proj_baseChangeKoszulDifferential_eq_zero`: for `ℓ` with values in degree `d`
  of a graded algebra, the differential raises degrees by `d`. The first assumes that `d` is
  right-regular. The second says that a boundary has no component in a degree not of the form
  `i + d`.
* `TauCeti.exact_baseChangeKoszulDifferential_symmetricAlgebra`: for `V` flat, the Koszul complex
  `Sym V ⊗ ⋀ V` is exact in positive degrees.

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

/-- **The Koszul differential on `a ⊗ v ∧ x`, in the lowest degree**: for `x` of degree zero it is
`a ℓ(v) ⊗ x`. -/
theorem baseChangeKoszulDifferential_zero_tmul_wedgeLeft (a : A) (v : V) (x : ⋀[R]^0 V) :
    ℓ.baseChangeKoszulDifferential 0 (a ⊗ₜ ExteriorAlgebra.wedgeLeft v 0 x) =
      (a * ℓ v) ⊗ₜ x := by
  have h : (ℓ.baseChangeKoszulDifferential 0).restrictScalars R ∘ₗ TensorProduct.mk R A _ a ∘ₗ
      ExteriorAlgebra.wedgeLeft v 0 = TensorProduct.mk R A _ (a * ℓ v) := by
    ext w
    simp [baseChangeKoszulDifferential_tmul_ιMulti, Fin.removeNth_zero]
  exact LinearMap.congr_fun h x

/-- **The Koszul differential on `a ⊗ v ∧ x`** is `a ℓ(v) ⊗ x - v ∧ d (a ⊗ x)`, for `x` of positive
degree. Together with `baseChangeKoszulDifferential_zero_tmul_wedgeLeft` this determines the
differentials recursively. -/
theorem baseChangeKoszulDifferential_succ_tmul_wedgeLeft (k : ℕ) (a : A) (v : V)
    (x : ⋀[R]^(k + 1) V) :
    ℓ.baseChangeKoszulDifferential (k + 1) (a ⊗ₜ ExteriorAlgebra.wedgeLeft v (k + 1) x) =
      (a * ℓ v) ⊗ₜ x - (ExteriorAlgebra.wedgeLeft v k).lTensor A
        (ℓ.baseChangeKoszulDifferential k (a ⊗ₜ x)) := by
  have h : (ℓ.baseChangeKoszulDifferential (k + 1)).restrictScalars R ∘ₗ
      TensorProduct.mk R A _ a ∘ₗ ExteriorAlgebra.wedgeLeft v (k + 1) =
        TensorProduct.mk R A _ (a * ℓ v) - (ExteriorAlgebra.wedgeLeft v k).lTensor A ∘ₗ
          (ℓ.baseChangeKoszulDifferential k).restrictScalars R ∘ₗ TensorProduct.mk R A _ a := by
    ext w
    simp [baseChangeKoszulDifferential_tmul_ιMulti, Fin.sum_univ_succ (n := k + 1),
      Fin.removeNth_succ_cons, Fin.removeNth_zero, pow_succ, sub_eq_add_neg, Finset.sum_neg_distrib]
  exact LinearMap.congr_fun h x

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

/-- **Exactness of the Koszul complex with coefficients in `A`, in any rank.** Let `b` be a basis of
`V`. Suppose that every finite set of indices is contained in a finite list `l` such that the values
`ℓ (b i)`, for `i` in `l`, form a weakly regular sequence of `A`. Then the Koszul complex of `ℓ`
with coefficients in `A` is exact in positive degrees. -/
theorem exact_baseChangeKoszulDifferential_of_forall_exists_isWeaklyRegular {ι : Type*}
    (b : Module.Basis ι R V)
    (hb : ∀ s : Finset ι, ∃ l : List ι, (∀ i ∈ s, i ∈ l) ∧
      RingTheory.Sequence.IsWeaklyRegular A (l.map (ℓ ∘ b))) (k : ℕ) :
    Function.Exact (baseChangeKoszulDifferential ℓ (k + 1)) (baseChangeKoszulDifferential ℓ k) := by
  have hℓ : ℓ.liftBaseChange A ∘ b.baseChange A = ℓ ∘ b := by
    ext i
    simp
  rw [exact_baseChangeKoszulDifferential_iff]
  exact (b.baseChange A).exact_koszulDifferential_of_forall_exists_isWeaklyRegular (by rwa [hℓ]) k

/-- **Exactness of the Koszul complex with coefficients in `A`.** If `ℓ` sends a basis of `V`
to a weakly regular sequence of `A`, the Koszul complex of `ℓ` with coefficients in `A` is exact in
positive degrees: in the basis `1 ⊗ bᵢ` of `A ⊗ V`, it is the Koszul complex of that sequence. -/
theorem exact_baseChangeKoszulDifferential_of_isWeaklyRegular {n : ℕ}
    (b : Module.Basis (Fin n) R V)
    (hb : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn (ℓ ∘ b))) (k : ℕ) :
    Function.Exact (baseChangeKoszulDifferential ℓ (k + 1)) (baseChangeKoszulDifferential ℓ k) :=
  exact_baseChangeKoszulDifferential_of_forall_exists_isWeaklyRegular ℓ b
    (fun _ ↦ ⟨List.finRange n, by simp, by rwa [← List.ofFn_eq_map]⟩) k

/-- **Naturality of the Koszul differential in the module and the coefficients.** If an algebra map
`α : A → B` and a linear map `g : V → W` satisfy `α ∘ ℓ = ℓ' ∘ g`, then the maps `α ⊗ ⋀ g` commute
with the Koszul differentials of `ℓ` and `ℓ'`. -/
theorem baseChangeKoszulDifferential_map {W B : Type*} [AddCommGroup W] [Module R W] [CommRing B]
    [Algebra R B] {ℓ : V →ₗ[R] A} {ℓ' : W →ₗ[R] B} {α : A →ₐ[R] B} {g : V →ₗ[R] W}
    (h : α.toLinearMap ∘ₗ ℓ = ℓ' ∘ₗ g) (k : ℕ) (x : A ⊗[R] ⋀[R]^(k + 1) V) :
    baseChangeKoszulDifferential ℓ' k
        (TensorProduct.map α.toLinearMap (exteriorPower.map (k + 1) g) x) =
      TensorProduct.map α.toLinearMap (exteriorPower.map k g)
        (baseChangeKoszulDifferential ℓ k x) := by
  induction x using TensorProduct.inductionOn_tmul_ιMulti with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a v =>
    have hℓ (i : Fin (k + 1)) : α (ℓ (v i)) = ℓ' (g (v i)) := LinearMap.congr_fun h (v i)
    have hg (i : Fin (k + 1)) : i.removeNth (g ∘ v) = g ∘ i.removeNth v := Fin.removeNth_comp g i v
    simp [baseChangeKoszulDifferential_tmul_ιMulti, exteriorPower.map_apply_ιMulti, hℓ, hg]

section Graded

variable {ι : Type*} [DecidableEq ι] [AddMonoid ι] {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜] {d : ι}

/-- If `ℓ` takes values in a right-regular degree `d` of a graded algebra `A`, the Koszul
differential with coefficients in `A` raises the degree in `A` by `d`: the component of degree
`m + d` of the differential of `t` is the differential of the component of degree `m` of `t`. -/
theorem rTensor_proj_baseChangeKoszulDifferential (hℓ : ∀ v, ℓ v ∈ 𝒜 d) (hd : IsAddRightRegular d)
    (m : ι) (k : ℕ) (t : A ⊗[R] ⋀[R]^(k + 1) V) :
    (GradedAlgebra.proj 𝒜 (m + d)).rTensor _ (baseChangeKoszulDifferential ℓ k t) =
      baseChangeKoszulDifferential ℓ k ((GradedAlgebra.proj 𝒜 m).rTensor _ t) := by
  have h (a : A) (v : V) : GradedAlgebra.proj 𝒜 (m + d) (a * ℓ v) =
      GradedAlgebra.proj 𝒜 m a * ℓ v := by
    simpa using DirectSum.coe_decompose_smul_add_of_isAddRightRegular 𝒜 𝒜 hd (hℓ v)
  induction t using TensorProduct.inductionOn_tmul_ιMulti with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a v =>
    simp only [rTensor_tmul, baseChangeKoszulDifferential_tmul_ιMulti, map_sum, map_zsmul, h]

/-- If `ℓ` takes values in degree `d` of a graded algebra `A` and no degree `i` satisfies
`i + d = n`, the Koszul differential with coefficients in `A` has no component of degree `n`. -/
theorem rTensor_proj_baseChangeKoszulDifferential_eq_zero (hℓ : ∀ v, ℓ v ∈ 𝒜 d) {n : ι}
    (hn : ∀ i, i + d ≠ n) (k : ℕ) (t : A ⊗[R] ⋀[R]^(k + 1) V) :
    (GradedAlgebra.proj 𝒜 n).rTensor _ (baseChangeKoszulDifferential ℓ k t) = 0 := by
  have h (a : A) (v : V) : GradedAlgebra.proj 𝒜 n (a * ℓ v) = 0 := by
    simpa [hn] using DirectSum.decompose_map_eq_sum 𝒜 𝒜 (AddMonoidHom.mulRight (ℓ v)) (· + d)
      (fun _ _ hx ↦ by simpa using SetLike.mul_mem_graded hx (hℓ v)) a n
  induction t using TensorProduct.inductionOn_tmul_ιMulti with
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | tmul a v =>
    simp only [rTensor_tmul, baseChangeKoszulDifferential_tmul_ιMulti, map_sum, map_zsmul, h,
      TensorProduct.zero_tmul, smul_zero, Finset.sum_const_zero]

end Graded

end LinearMap

namespace TauCeti

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- **The Koszul complex of a symmetric algebra is exact in positive degrees.** For a flat module
`V` over `R`, the Koszul differentials
`Sym V ⊗ ⋀ᵏ⁺² V → Sym V ⊗ ⋀ᵏ⁺¹ V → Sym V ⊗ ⋀ᵏ V` of the generators `ι : V → Sym V` are exact. -/
theorem exact_baseChangeKoszulDifferential_symmetricAlgebra [Module.Flat R V] (k : ℕ) :
    Function.Exact ((SymmetricAlgebra.ι R V).baseChangeKoszulDifferential (k + 1))
      ((SymmetricAlgebra.ι R V).baseChangeKoszulDifferential k) := by
  let p : (V →₀ R) →ₗ[R] V := Finsupp.linearCombination R id
  have hp : Function.Surjective p := Finsupp.linearCombination_id_surjective R V
  have hfree : Function.Exact
      ((SymmetricAlgebra.ι R (V →₀ R)).baseChangeKoszulDifferential (k + 1))
      ((SymmetricAlgebra.ι R (V →₀ R)).baseChangeKoszulDifferential k) :=
    LinearMap.exact_baseChangeKoszulDifferential_of_forall_exists_isWeaklyRegular _
      Finsupp.basisSingleOne (fun s ↦ ⟨s.toList, by simp,
        Module.Basis.isWeaklyRegular_map_symmetricAlgebra_ι _ _ s.nodup_toList⟩) k
  refine LinearMap.exact_of_comp_of_mem_range
    (LinearMap.baseChangeKoszulDifferential_comp_baseChangeKoszulDifferential _ k) fun z hz ↦ ?_
  -- Lift the cycle `z` to `Sym F ⊗ ⋀ᵏ⁺¹ F` for the free module `F = V →₀ R`. Some endomorphism `h`
  -- of `F` over `V` kills the differential of the lift, so it maps the lift to a boundary.
  have hS : Function.Surjective (SymmetricAlgebra.map R p).toLinearMap := by
    simpa using SymmetricAlgebra.map_surjective R p hp
  obtain ⟨z, rfl⟩ := TensorProduct.map_surjective hS (exteriorPower.map_surjective hp) z
  rw [LinearMap.baseChangeKoszulDifferential_map (SymmetricAlgebra.map_comp_ι R p)] at hz
  obtain ⟨h, hh, hz⟩ :=
    SymmetricAlgebra.exists_comp_eq_and_tensorProduct_map_exteriorPower_map_eq_zero hp hz
  rw [← LinearMap.baseChangeKoszulDifferential_map (SymmetricAlgebra.map_comp_ι R h)] at hz
  obtain ⟨y, hy⟩ := (hfree _).1 hz
  refine ⟨TensorProduct.map (SymmetricAlgebra.map R p).toLinearMap (exteriorPower.map (k + 2) p) y,
    ?_⟩
  rw [LinearMap.baseChangeKoszulDifferential_map (SymmetricAlgebra.map_comp_ι R p), hy,
    ← SymmetricAlgebra.tensorProduct_map_exteriorPower_map_comp_apply, hh]

end TauCeti
