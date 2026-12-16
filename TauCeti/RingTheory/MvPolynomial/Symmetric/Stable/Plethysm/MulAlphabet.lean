/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.InternalComul
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.SelfDual

/-!
# The substitution of a product of alphabets `f ↦ f[X·φ]`

Let `A` be a commutative ring. A specialization `φ : Λ_A →ₐ[A] A` is read as an alphabet with
letters in `A`: the evaluation at `a₀, …, a_(d-1)` is the alphabet `a₀ + ⋯ + a_(d-1)`, and the
convolution of two specializations is the sum of their alphabets. This file constructs, for every
`φ`, the endomorphism `f ↦ f[X·φ]` of the `A`-algebra `Λ_A` that multiplies the alphabet `X` of the
symmetric functions by `φ`. The internal coproduct `δ` (`TauCeti.SymmetricFunction.internalComul`)
evaluates `f` at the products of the letters of two alphabets, and `f[X·φ]` is obtained from `δ(f)`
by applying `φ` to one tensor factor. Since `δ(hₙ)` is the Cauchy element
`∑_(μ ⊢ n) m_μ ⊗ h_μ = ∑_(μ ⊢ n) h_μ ⊗ m_μ` and `δ(pₙ) = pₙ ⊗ pₙ`,

`hₙ[X·φ] = ∑_(μ ⊢ n) φ(m_μ) h_μ = ∑_(μ ⊢ n) φ(h_μ) m_μ` and `pₙ[X·φ] = φ(pₙ) pₙ`.

Multiplication of alphabets distributes over their sum, `f[X·(φ + ψ)] = ∑ f₁[X·φ] f₂[X·ψ]` for
`Δ f = ∑ f₁ ⊗ f₂`: the map `φ ↦ (f ↦ f[X·φ])` is a homomorphism from the convolution group of
specializations to the convolution group of endomorphisms, so it also turns the negative of an
alphabet into the convolution inverse. For one letter `t`, `f[t X] = tⁿ f` in degree `n`.

No λ-structure on `A` is used. When `B` is an `A`-algebra with the structure of a special λ-ring in
which the images of the letters `a₀, …, a_(d-1)` are line elements, `f[X·(a₀ + ⋯ + a_(d-1))]` is the
plethystic substitution: its plethysm with any `g ∈ B` is `f[(a₀ + ⋯ + a_(d-1)) g]`.

The distributivity is proved with the Hall inner product. The element `∑_(μ ⊢ n) φ(m_μ) h_μ`
represents `φ` on the symmetric functions of degree `n`, since the `h_μ` and the `m_μ` are dual, and
multiplication is adjoint to comultiplication.

## Main definitions

* `TauCeti.SymmetricFunction.mulAlphabet`: the homomorphism `φ ↦ (f ↦ f[X·φ])` of convolution
  groups.

## Main results

* `TauCeti.SymmetricFunction.mulAlphabet_apply`: the substitution through the internal coproduct.
* `TauCeti.SymmetricFunction.mulAlphabet_of_stableHsymm`,
  `TauCeti.SymmetricFunction.mulAlphabet_of_stableHsymm_eq_sum_stableMsymm`,
  `TauCeti.SymmetricFunction.mulAlphabet_of_stableEsymm`,
  `TauCeti.SymmetricFunction.mulAlphabet_of_stablePsum`: the values on the `hₙ`, the `eₙ` and the
  `pₙ`.
* `TauCeti.SymmetricFunction.mulAlphabet_eval_single_of`: `f[t X] = tⁿ f` for `f` of degree `n`.
* `TauCeti.SymmetricFunction.mulAlphabet_eval_eq_prod`: `f ↦ f[(a₀ + ⋯ + a_(d-1)) X]` is the
  convolution product of the scalings `f ↦ f[aᵢ X]`.
* `TauCeti.SymmetricFunction.map_mulAlphabet`: the substitution commutes with the change of
  coefficients.
* `TauCeti.SymmetricFunction.plethysm_mulAlphabet_eval_of_isLine`: the comparison with plethysm.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 4, (4.2) for the Cauchy element `∑ h_μ ⊗ m_μ`, and Section 8 for plethysm.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, J. Algebraic Combin. 33 (2011).
-/

public section

open Filter Finset TensorProduct WithConv

namespace TauCeti.SymmetricFunction

variable {A : Type*} [CommRing A]

/-- The element `∑_(μ ⊢ n) φ(m_μ) h_μ` representing `φ` on the symmetric functions of degree `n` for
the Hall inner product. -/
private noncomputable def hallRepr (φ : SymmetricFunction A →ₐ[A] A) (n : ℕ) :
    stableSymmetricSubmodule A n :=
  ∑ μ : n.Partition, φ (DirectSum.of _ n (stableMsymm A μ)) • stableHsymmPart A μ

private theorem hallInner_of_hallRepr (φ : SymmetricFunction A →ₐ[A] A) {n : ℕ}
    (f : stableSymmetricSubmodule A n) :
    hallInner A (DirectSum.of _ n (hallRepr φ n)) (DirectSum.of _ n f) =
      φ (DirectSum.of _ n f) := by
  have hf : DirectSum.of _ n f = ∑ μ, (stableMsymmBasis A n).repr f μ •
      (DirectSum.of _ n (stableMsymm A μ) : SymmetricFunction A) := by
    conv_lhs => rw [← (stableMsymmBasis A n).sum_repr f]
    simp only [← DirectSum.lof_eq_of A, map_sum, map_smul, stableMsymmBasis_apply]
  rw [hallInner_of_of, hallRepr]
  conv_rhs => rw [hf]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    stableHallInner_stableHsymmPart_left]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- On a fixed symmetric function, `φ` is the pairing with a large enough partial sum of the
elements representing it. -/
private theorem eventually_hallInner_sum_hallRepr (φ : SymmetricFunction A →ₐ[A] A)
    (x : SymmetricFunction A) :
    ∀ᶠ N in atTop, hallInner A (∑ i ∈ range N, DirectSum.of _ i (hallRepr φ i)) x = φ x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => filter_upwards [hx, hy] with N hx hy; rw [map_add, map_add, hx, hy]
  | of n f =>
    filter_upwards [eventually_gt_atTop n] with N hN
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single_of_mem n (mem_range.mpr hN)
      fun i _ hi => hallInner_of_of_of_ne hi _ _, hallInner_of_hallRepr]

/-- On a fixed element of `Λ_A ⊗ Λ_A`, `φ ⊗ ψ` is the pairing with the tensor product of large
enough partial sums of the elements representing `φ` and `ψ`. -/
private theorem eventually_tmul_hallInner (φ ψ : SymmetricFunction A →ₐ[A] A)
    (t : SymmetricFunction A ⊗[A] SymmetricFunction A) :
    ∀ᶠ N in atTop, (hallInner A).tmul (hallInner A)
        ((∑ i ∈ range N, DirectSum.of _ i (hallRepr φ i)) ⊗ₜ
          ∑ i ∈ range N, DirectSum.of _ i (hallRepr ψ i)) t =
      Algebra.TensorProduct.lift φ ψ (fun _ _ => .all _ _) t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    filter_upwards [eventually_hallInner_sum_hallRepr φ x,
      eventually_hallInner_sum_hallRepr ψ y] with N hx hy
    rw [LinearMap.BilinForm.tensorDistrib_tmul, hx, hy, Algebra.TensorProduct.lift_tmul,
      smul_eq_mul, mul_comm]
  | add t t' ht ht' => filter_upwards [ht, ht'] with N ht ht'; rw [map_add, map_add, ht, ht']

/-- The elements representing a convolution product are the convolution products of the elements
representing the factors, since multiplication is adjoint to comultiplication. -/
private theorem of_hallRepr_convMul (φ ψ : WithConv (SymmetricFunction A →ₐ[A] A)) (n : ℕ) :
    DirectSum.of _ n (hallRepr (φ * ψ).ofConv n) = ∑ p ∈ antidiagonal n,
      (DirectSum.of _ p.1 (hallRepr φ.ofConv p.1) * DirectSum.of _ p.2 (hallRepr ψ.ofConv p.2) :
        SymmetricFunction A) := by
  refine hallInner_injective (LinearMap.ext fun x => ?_)
  -- products of components of other total degrees are orthogonal to degree `n`
  have hne {i j m : ℕ} (h : i + j ≠ m) (f : stableSymmetricSubmodule A m) :
      hallInner A (DirectSum.of _ i (hallRepr φ.ofConv i) * DirectSum.of _ j (hallRepr ψ.ofConv j))
        (DirectSum.of _ m f) = 0 := by
    rw [DirectSum.of_mul_of, hallInner_of_of_of_ne h]
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | of m f =>
  rw [map_sum, LinearMap.sum_apply]
  rcases eq_or_ne n m with rfl | hnm
  · obtain ⟨N, hN, hnN⟩ := ((eventually_tmul_hallInner φ.ofConv ψ.ofConv
      (Coalgebra.comul (DirectSum.of _ n f))).and (eventually_gt_atTop n)).exists
    rw [hallInner_of_hallRepr, AlgHom.convMul_apply, ← hN, ← hallInner_mul, sum_mul_sum,
      ← sum_product', map_sum, LinearMap.sum_apply]
    refine (sum_subset (fun p hp => ?_) fun p _ hp =>
      hne (fun h => hp (mem_antidiagonal.mpr h)) f).symm
    rw [mem_antidiagonal] at hp
    simp only [mem_product, mem_range]
    omega
  · rw [hallInner_of_of_of_ne hnm]
    exact (sum_eq_zero fun p hp => hne (by rwa [mem_antidiagonal.mp hp]) f).symm

/-- The element representing `φ` in degree `n` is also `∑_(μ ⊢ n) φ(h_μ) m_μ`. -/
private theorem hallRepr_eq_sum_stableMsymm (φ : SymmetricFunction A →ₐ[A] A) (n : ℕ) :
    hallRepr φ n = ∑ μ : n.Partition, φ (DirectSum.of _ n (stableHsymmPart A μ)) •
      stableMsymm A μ := by
  -- apply `φ ⊗ id` to the Cauchy element, which is fixed by the swap
  have h := (stableCauchy_eq_sum_stableHsymmPart_tmul_stableMsymm (R := A) (n := n))
  have h' := (comm_stableCauchy (R := A) (n := n)).symm.trans
    (congrArg (TensorProduct.comm A _ _) h)
  simpa [hallRepr, DirectSum.lof_eq_of] using congrArg (fun t => TensorProduct.lid A _
    ((φ.toLinearMap ∘ₗ DirectSum.lof A ℕ (fun i => stableSymmetricSubmodule A i) n).rTensor _ t))
    (h'.symm.trans h)

/-- The algebra homomorphism `f ↦ f[X·φ]`: apply `φ` to one tensor factor of the internal coproduct,
which evaluates `f` at the products of the letters of two alphabets. -/
private noncomputable def mulAlphabetAux (φ : SymmetricFunction A →ₐ[A] A) :
    SymmetricFunction A →ₐ[A] SymmetricFunction A :=
  ((Algebra.TensorProduct.lid A _).toAlgHom.comp
    (Algebra.TensorProduct.map φ (AlgHom.id A _))).comp (internalComul A)

private theorem mulAlphabetAux_of_stableHsymm (φ : SymmetricFunction A →ₐ[A] A) (n : ℕ) :
    mulAlphabetAux φ (DirectSum.of _ n (stableHsymm A n)) = DirectSum.of _ n (hallRepr φ n) := by
  rw [mulAlphabetAux, AlgHom.comp_apply, internalComul_of_stableHsymm,
    stableCauchy_eq_sum_stableHsymmPart_tmul_stableMsymm, hallRepr_eq_sum_stableMsymm]
  simp [← DirectSum.lof_eq_of A]

/-- **Multiplication of the alphabet by a specialization**: `mulAlphabet φ` is the endomorphism
`f ↦ f[X·φ]` of the `A`-algebra `Λ_A` with `hₙ[X·φ] = ∑_(μ ⊢ n) φ(m_μ) h_μ`
(`TauCeti.SymmetricFunction.mulAlphabet_of_stableHsymm`). It is a homomorphism in `φ` for the
convolution products: `f[X·(φ + ψ)] = ∑ f₁[X·φ] f₂[X·ψ]` for `Δ f = ∑ f₁ ⊗ f₂`. -/
noncomputable def mulAlphabet : WithConv (SymmetricFunction A →ₐ[A] A) →*
    WithConv (SymmetricFunction A →ₐ[A] SymmetricFunction A) :=
  MonoidHom.mk' (fun φ => toConv (mulAlphabetAux φ.ofConv)) fun φ ψ =>
    WithConv.ext <| algHom_ext_of_stableHsymm fun r => by
      rw [convMul_apply_of_stableHsymm]
      simp only [mulAlphabetAux_of_stableHsymm, of_hallRepr_convMul]

/-- **Multiplication of the alphabet through the internal coproduct**: `f[X·φ]` is obtained from
`δ(f)` by applying `φ` to the first tensor factor. -/
theorem mulAlphabet_apply (φ : WithConv (SymmetricFunction A →ₐ[A] A)) (x : SymmetricFunction A) :
    mulAlphabet φ x = Algebra.TensorProduct.lid A _
      (Algebra.TensorProduct.map φ.ofConv (AlgHom.id A _) (internalComul A x)) :=
  (rfl)

/-- `hₙ[X·φ]` is the element representing `φ` in degree `n`. -/
private theorem mulAlphabet_of_stableHsymm_eq_hallRepr
    (φ : WithConv (SymmetricFunction A →ₐ[A] A)) (n : ℕ) :
    mulAlphabet φ (DirectSum.of _ n (stableHsymm A n)) =
      DirectSum.of _ n (hallRepr φ.ofConv n) := by
  rw [← mulAlphabetAux_of_stableHsymm, mulAlphabet_apply, mulAlphabetAux]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]

/-- **The value on `hₙ`**: `hₙ[X·φ] = ∑_(μ ⊢ n) φ(m_μ) h_μ`. -/
theorem mulAlphabet_of_stableHsymm (φ : WithConv (SymmetricFunction A →ₐ[A] A)) (n : ℕ) :
    mulAlphabet φ (DirectSum.of _ n (stableHsymm A n)) =
      ∑ μ : n.Partition, φ (DirectSum.of _ n (stableMsymm A μ)) •
        DirectSum.of _ n (stableHsymmPart A μ) := by
  rw [mulAlphabet_of_stableHsymm_eq_hallRepr]
  simp only [hallRepr, ← DirectSum.lof_eq_of A, map_sum, map_smul]

/-- **The value on `hₙ` in the monomial basis**: `hₙ[X·φ] = ∑_(μ ⊢ n) φ(h_μ) m_μ`. -/
theorem mulAlphabet_of_stableHsymm_eq_sum_stableMsymm
    (φ : WithConv (SymmetricFunction A →ₐ[A] A)) (n : ℕ) :
    mulAlphabet φ (DirectSum.of _ n (stableHsymm A n)) =
      ∑ μ : n.Partition, φ (DirectSum.of _ n (stableHsymmPart A μ)) •
        DirectSum.of _ n (stableMsymm A μ) := by
  rw [mulAlphabet_of_stableHsymm_eq_hallRepr, hallRepr_eq_sum_stableMsymm]
  simp only [← DirectSum.lof_eq_of A, map_sum, map_smul]

/-- **The value on `eₙ`**: `eₙ[X·φ] = ∑_(μ ⊢ n) φ(e_μ) m_μ`. -/
theorem mulAlphabet_of_stableEsymm (φ : WithConv (SymmetricFunction A →ₐ[A] A)) (n : ℕ) :
    mulAlphabet φ (DirectSum.of _ n (stableEsymm A n)) =
      ∑ μ : n.Partition, φ (DirectSum.of _ n (stableEsymmPart A μ)) •
        DirectSum.of _ n (stableMsymm A μ) := by
  rw [mulAlphabet_apply, internalComul_of_stableEsymm,
    stableDualCauchy_eq_sum_stableEsymmPart_tmul_stableMsymm]
  simp [← DirectSum.lof_eq_of A]

/-- **The value on `pₙ`**: `pₙ[X·φ] = φ(pₙ) pₙ` for `n ≠ 0`. -/
@[simp]
theorem mulAlphabet_of_stablePsum (φ : WithConv (SymmetricFunction A →ₐ[A] A)) {n : ℕ}
    (hn : n ≠ 0) :
    mulAlphabet φ (DirectSum.of _ n (stablePsum A hn)) =
      φ (DirectSum.of _ n (stablePsum A hn)) • DirectSum.of _ n (stablePsum A hn) := by
  simp [mulAlphabet_apply]

/-- **Scaling the alphabet by one letter**: `f[t X] = tⁿ f` for `f` of degree `n`. -/
@[simp]
theorem mulAlphabet_eval_single_of (t : A) {n : ℕ} (f : stableSymmetricSubmodule A n) :
    mulAlphabet (toConv (eval A ![t])) (DirectSum.of _ n f) = t ^ n • DirectSum.of _ n f := by
  have hh (n : ℕ) : mulAlphabet (toConv (eval A ![t])) (DirectSum.of _ n (stableHsymm A n)) =
      t ^ n • DirectSum.of _ n (stableHsymm A n) := by
    have hμ (μ : n.Partition) : eval A ![t] (DirectSum.of _ n (stableHsymmPart A μ)) = t ^ n := by
      have hpow (s : Multiset ℕ) : (s.map (t ^ ·)).prod = t ^ s.sum := by
        induction s using Multiset.induction_on <;> simp_all [pow_add]
      rw [of_stableHsymmPart, map_multiset_prod, Multiset.map_map]
      simp only [Function.comp_def, eval_single_of_stableHsymm, hpow, μ.parts_sum]
    rw [mulAlphabet_of_stableHsymm_eq_sum_stableMsymm, stableHsymm_eq_sum_stableMsymm, map_sum,
      smul_sum]
    exact sum_congr rfl fun μ _ => by rw [ofConv_toConv, hμ]
  -- `ω` exchanges the `hₙ` and the `eₙ` and preserves the degree
  have h := apply_eq_pow_mul_apply_of_stableEsymm
    (φ := (mulAlphabet (toConv (eval A ![t]))).ofConv.comp (omega A).toAlgHom)
    (ψ := (omega A).toAlgHom) (c := algebraMap A _ t)
    (fun r => by simp [hh, Algebra.smul_def]) (stableOmega A n f)
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_of, stableOmega_stableOmega] at h
  rw [h, ← map_pow, Algebra.smul_def]

/-- **Multiplication of the alphabet by the letter `1` is the identity.** -/
@[simp]
theorem mulAlphabet_eval_one : mulAlphabet (toConv (eval A ![1])) = toConv (AlgHom.id A _) :=
  WithConv.ext <| algHom_ext_of_stableHsymm fun r => by simp

/-- **Multiplication of the alphabet by finitely many letters**: `f ↦ f[(a₀ + ⋯ + a_(d-1)) X]` is
the convolution product of the scalings `f ↦ f[aᵢ X]`. -/
theorem mulAlphabet_eval_eq_prod {d : ℕ} (a : Fin d → A) :
    mulAlphabet (toConv (eval A a)) = ∏ i, mulAlphabet (toConv (eval A ![a i])) := by
  rw [toConv_eval_eq_prod, map_prod]

/-- `pₙ[(a₀ + ⋯ + a_(d-1)) X] = (a₀ⁿ + ⋯ + a_(d-1)ⁿ) pₙ` for `n ≠ 0`. -/
theorem mulAlphabet_eval_of_stablePsum {d : ℕ} (a : Fin d → A) {n : ℕ} (hn : n ≠ 0) :
    mulAlphabet (toConv (eval A a)) (DirectSum.of _ n (stablePsum A hn)) =
      (∑ i, a i ^ n) • DirectSum.of _ n (stablePsum A hn) := by
  simp [MvPolynomial.psum]

/-- **The substitution commutes with the change of coefficients**: for a ring homomorphism
`g : A → B` and specializations `φ` of `Λ_A` and `ψ` of `Λ_B` with `g(φ(hₙ)) = ψ(hₙ)` for `n ≥ 1`,
changing the coefficients of `f[X·φ]` along `g` gives the image of `f` with the alphabet multiplied
by `ψ`. -/
theorem map_mulAlphabet {B : Type*} [CommRing B] (g : A →+* B)
    {φ : WithConv (SymmetricFunction A →ₐ[A] A)} {ψ : WithConv (SymmetricFunction B →ₐ[B] B)}
    (h : ∀ r, g (φ (DirectSum.of _ (r + 1) (stableHsymm A (r + 1)))) =
      ψ (DirectSum.of _ (r + 1) (stableHsymm B (r + 1)))) (x : SymmetricFunction A) :
    map g (mulAlphabet φ x) = mulAlphabet ψ (map g x) := by
  have hφ (y : SymmetricFunction A) : g (φ y) = ψ (map g y) :=
    DFunLike.congr_fun (f := g.comp φ.ofConv.toRingHom) (g := ψ.ofConv.toRingHom.comp (map g))
      (ringHom_ext_of_stableHsymm (fun r => by simp) fun r => by simpa using h r) y
  refine DFunLike.congr_fun (f := (map g).comp (mulAlphabet φ).ofConv.toRingHom)
    (g := (mulAlphabet ψ).ofConv.toRingHom.comp (map g))
    (ringHom_ext_of_stableHsymm (fun r => by simp) fun r => ?_) x
  simp [mulAlphabet_of_stableHsymm, hφ]

/-! ### Comparison with plethysm -/

/-- **Multiplication of the alphabet by line elements is plethystic**: if the `A`-algebra `B` is a
special λ-ring in which the images of `a₀, …, a_(d-1) ∈ A` are line elements, the plethysm of
`f[(a₀ + ⋯ + a_(d-1)) X]` with `g ∈ B` is `f[(a₀ + ⋯ + a_(d-1)) g]`. -/
theorem plethysm_mulAlphabet_eval_of_isLine {B : Type*} [CommRing B] [Algebra A B]
    {Λ : PreLambdaStructure B} (hΛ : Λ.IsSpecial) {d : ℕ} {a : Fin d → A}
    (ha : ∀ i, Λ.IsLine (algebraMap A B (a i))) (g : B) (x : SymmetricFunction A) :
    plethysm A Λ g (mulAlphabet (toConv (eval A a)) x) =
      plethysm A Λ ((∑ i, algebraMap A B (a i)) * g) x := by
  have hline (i : Fin d) : AlgHom.mapValue (plethysm A Λ g)
      (mulAlphabet (toConv (eval A ![a i]))) = toConv (plethysm A Λ (algebraMap A B (a i) * g)) :=
    WithConv.ext <| algHom_ext_of_stableHsymm fun r => by
      simp [plethysm_mul_of_isLine hΛ (ha i), Algebra.smul_def]
  have h : AlgHom.mapValue (plethysm A Λ g) (mulAlphabet (toConv (eval A a))) =
      toConv (plethysm A Λ ((∑ i, algebraMap A B (a i)) * g)) := by
    rw [mulAlphabet_eval_eq_prod, map_prod, sum_mul, toConv_plethysm_sum]
    exact prod_congr rfl fun i _ => hline i
  rw [AlgHom.mapValue_apply] at h
  exact DFunLike.congr_fun (WithConv.toConv_injective h) x

end TauCeti.SymmetricFunction
