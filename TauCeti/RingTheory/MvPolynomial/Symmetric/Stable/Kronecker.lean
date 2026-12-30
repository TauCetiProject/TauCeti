/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.InternalComul
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Basic

/-!
# The internal product of the symmetric functions and the Kronecker coefficients

The **internal product** `f ∗ g` of symmetric functions over a commutative ring `R` is dual to the
internal coproduct `δ` (`TauCeti.SymmetricFunction.internalComul`) for the Hall inner product:

`⟨f ∗ g, h⟩ = ⟨f ⊗ g, δ h⟩`,

the form on `Λ_R ⊗ Λ_R` being the tensor square of the Hall inner product. Since `δ` carries the
symmetric functions of degree `n` to `Λⁿ ⊗ Λⁿ`, the internal product of symmetric functions of
different degrees is `0`, and in degree `n` it is a product on `Λⁿ`
(`TauCeti.stableInternalMul`). It is commutative, as `δ` is cocommutative, associative, as `δ` is
coassociative, and `ω (f ∗ g) = (ω f) ∗ g`, as `(id ⊗ ω) ∘ δ = δ ∘ ω`. Changing the coefficients
commutes with the internal product.

The internal product distributes over the ordinary product along the comultiplication: if
`Δ z = ∑ᵢ z₁ᵢ ⊗ z₂ᵢ`, then `(x y) ∗ z = ∑ᵢ (x ∗ z₁ᵢ) (y ∗ z₂ᵢ)`. This is dual to the distributivity
of `δ` over `Δ` (`TauCeti.SymmetricFunction.rTensor_comul_internalComul`), as `Δ` is dual to the
ordinary product. For `u` homogeneous of degree `n`, expanding `Δ z` in the Schur basis of its first
factor gives `(u x) ∗ z = ∑_(μ ⊢ n) (u ∗ s_μ) (x ∗ s_μ^⊥ z)`, with `s_μ^⊥` the skewing operator.

The **Kronecker coefficients** are the integers `g(μ, ν, ρ) = ⟨s_μ ∗ s_ν, s_ρ⟩` for partitions of
the same `n` (`Nat.Partition.kroneckerCoeff`), the structure constants of the internal product in
the Schur basis. They are symmetric in their first two arguments and `g(μᵗ, νᵗ, ρ) = g(μ, ν, ρ)`.
The results that rest on the orthogonality of the power sums, among them the symmetry of
`⟨f ∗ g, h⟩` in its three arguments, the unit `hₙ` and the values of the Kronecker coefficients,
are in `TauCeti.RepresentationTheory.Symmetric.Stable.Kronecker.Basic`.

## Main definitions

* `TauCeti.SymmetricFunction.internalMul R`: the internal product `f ∗ g`, a bilinear map.
* `TauCeti.stableInternalMul R n`: the internal product on the symmetric functions of degree `n`.
* `Nat.Partition.kroneckerCoeff μ ν ρ`: the Kronecker coefficient `⟨s_μ ∗ s_ν, s_ρ⟩`, an integer.

## Main results

* `TauCeti.SymmetricFunction.hallInner_internalMul`: `⟨f ∗ g, h⟩ = ⟨f ⊗ g, δ h⟩`, and
  `TauCeti.SymmetricFunction.eq_internalMul_iff`: this characterizes `f ∗ g`.
* `TauCeti.SymmetricFunction.internalMul_comm`: `f ∗ g = g ∗ f`.
* `TauCeti.SymmetricFunction.internalMul_assoc`: `(f ∗ g) ∗ h = f ∗ (g ∗ h)`.
* `TauCeti.SymmetricFunction.internalMul_mul_left`,
  `TauCeti.SymmetricFunction.internalMul_mul_right`: `(x y) ∗ z = ∑ᵢ (x ∗ z₁ᵢ) (y ∗ z₂ᵢ)` for
  `Δ z = ∑ᵢ z₁ᵢ ⊗ z₂ᵢ`, and the same in the second factor;
  `TauCeti.SymmetricFunction.internalMul_of_mul`:
  `(u x) ∗ z = ∑_(μ ⊢ n) (u ∗ s_μ) (x ∗ s_μ^⊥ z)` for `u` of degree `n`.
* `TauCeti.SymmetricFunction.internalMul_of_of_of_ne`: the internal product of symmetric functions
  of different degrees is `0`; `TauCeti.SymmetricFunction.of_stableInternalMul`: in degree `n` it
  is the internal product on `Λⁿ`.
* `TauCeti.SymmetricFunction.omega_internalMul`: `ω (f ∗ g) = (ω f) ∗ g`, and
  `TauCeti.SymmetricFunction.omega_internalMul_right`: `ω (f ∗ g) = f ∗ (ω g)`.
* `TauCeti.SymmetricFunction.map_internalMul`: the internal product commutes with changing the
  coefficients.
* `TauCeti.SymmetricFunction.hallInner_internalMul_of_stableSchur`: `⟨s_μ ∗ s_ν, s_ρ⟩ = g(μ, ν, ρ)`
  over every commutative ring, and
  `TauCeti.SymmetricFunction.internalMul_of_stableSchur_of_stableSchur`:
  `s_μ ∗ s_ν = ∑_ρ g(μ, ν, ρ) s_ρ`.
* `Nat.Partition.kroneckerCoeff_comm`: `g(μ, ν, ρ) = g(ν, μ, ρ)`;
  `Nat.Partition.kroneckerCoeff_conjugate_conjugate`: `g(μᵗ, νᵗ, ρ) = g(μ, ν, ρ)`.

## Implementation notes

The internal product is defined on the Schur basis, with the structure constants
`⟨s_μ ⊗ s_ν, δ s_ρ⟩`, and characterized by the duality above. Changing the coefficients commutes
with the internal product because `δ` is computed by evaluation at the products `x_i y_j` of two
alphabets, which commutes with changing coefficients, and pairing with `h_a ⊗ h_b` reads off the
coefficient of `x^a y^b`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 7: the internal product (7.12) and the Kronecker coefficients; Example 7.
* D. E. Littlewood, *The Kronecker product of symmetric group representations*, Journal of the
  London Mathematical Society 31 (1956): the internal product with an ordinary product.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Exercise 2.9.4 and Remark 2.9.5.
-/

public section

open DirectSum TensorProduct

namespace TauCeti

namespace SymmetricFunction

variable {R : Type*} [CommRing R]

/-- **`δ(f)` pairs only with tensors of its own degree**: pairing `δ(f)` for `f` of degree `n`
with a pure tensor of homogeneous symmetric functions of degrees `m` and `k` gives `0` unless
`m = k = n`. -/
theorem tmul_hallInner_internalComul_eq_zero {m k n : ℕ} (h : m ≠ n ∨ k ≠ n)
    (a : stableSymmetricSubmodule R m) (b : stableSymmetricSubmodule R k)
    (f : stableSymmetricSubmodule R n) :
    (hallInner R).tmul (hallInner R) (of _ m a ⊗ₜ of _ k b) (internalComul R (of _ n f)) = 0 := by
  obtain ⟨t, ht⟩ := internalComul_of_mem_range_map_lof n f
  rw [← ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | tmul u v => rcases h with h | h <;> simp [lof_eq_of, h]
  | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]

variable (R) in
/-- **The internal product** `f ∗ g` of symmetric functions, the bilinear map dual to the internal
coproduct `δ` for the Hall inner product: `⟨f ∗ g, h⟩ = ⟨f ⊗ g, δ h⟩`
(`TauCeti.SymmetricFunction.hallInner_internalMul`). On the Schur functions it is
`s_μ ∗ s_ν = ∑_ρ ⟨s_μ ⊗ s_ν, δ s_ρ⟩ s_ρ`, the sum over the partitions `ρ` of the degree of `μ`. -/
noncomputable def internalMul :
    SymmetricFunction R →ₗ[R] SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  (schurBasis R).constr R fun μ => (schurBasis R).constr R fun ν =>
    ∑ ρ : μ.1.Partition, (hallInner R).tmul (hallInner R) (schurBasis R μ ⊗ₜ schurBasis R ν)
      (internalComul R (of _ μ.1 (stableSchur R ρ))) • of _ μ.1 (stableSchur R ρ)

/-- The internal product of two Schur functions, by definition. -/
private theorem internalMul_schurBasis (μ ν : Σ n : ℕ, n.Partition) :
    internalMul R (schurBasis R μ) (schurBasis R ν) =
      ∑ ρ : μ.1.Partition, (hallInner R).tmul (hallInner R) (schurBasis R μ ⊗ₜ schurBasis R ν)
        (internalComul R (of _ μ.1 (stableSchur R ρ))) • of _ μ.1 (stableSchur R ρ) := by
  rw [internalMul, Module.Basis.constr_basis, Module.Basis.constr_basis]

/-- **The internal product is dual to the internal coproduct**: `⟨f ∗ g, h⟩ = ⟨f ⊗ g, δ h⟩`, the
form on `Λ_R ⊗ Λ_R` being the tensor square of the Hall inner product. -/
theorem hallInner_internalMul (x y z : SymmetricFunction R) :
    hallInner R (internalMul R x y) z =
      (hallInner R).tmul (hallInner R) (x ⊗ₜ y) (internalComul R z) := by
  have h : (internalMul R).compr₂ (hallInner R) = (TensorProduct.mk R _ _).compr₂
      (((hallInner R).tmul (hallInner R)).compl₂ (internalComul R).toLinearMap) := by
    refine (schurBasis R).ext fun μ => (schurBasis R).ext fun ν => (schurBasis R).ext fun σ => ?_
    rw [LinearMap.compr₂_apply, LinearMap.compr₂_apply, internalMul_schurBasis]
    obtain ⟨n, μ⟩ := μ
    obtain ⟨k, σ⟩ := σ
    simp only [LinearMap.compl₂_apply, TensorProduct.mk_apply, AlgHom.toLinearMap_apply,
      schurBasis_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      hallInner_of_left, smul_eq_mul]
    by_cases hnk : n = k
    · subst hnk
      simp [Finsupp.single_apply]
    · obtain ⟨m, ν⟩ := ν
      rw [of_eq_of_ne _ _ _ hnk]
      simp [tmul_hallInner_internalComul_eq_zero (Or.inl hnk)]
  exact LinearMap.congr_fun (LinearMap.congr_fun₂ h x y) z

/-- **The internal product is characterized by its duality with the internal coproduct**: `w` is
`f ∗ g` exactly when `⟨w, h⟩ = ⟨f ⊗ g, δ h⟩` for every `h`. -/
theorem eq_internalMul_iff {w x y : SymmetricFunction R} :
    w = internalMul R x y ↔
      ∀ z, hallInner R w z = (hallInner R).tmul (hallInner R) (x ⊗ₜ y) (internalComul R z) := by
  refine ⟨fun h z => h ▸ hallInner_internalMul x y z, fun h => hallInner_injective ?_⟩
  exact LinearMap.ext fun z => by rw [h, hallInner_internalMul]

/-- **The internal product is commutative**: `f ∗ g = g ∗ f`, since the internal coproduct is
cocommutative. -/
theorem internalMul_comm (x y : SymmetricFunction R) :
    internalMul R x y = internalMul R y x :=
  eq_internalMul_iff.2 fun z => by
    rw [hallInner_internalMul, ← tmul_hallInner_comm, comm_internalComul]

/-- Pairing `(f ∗ g) ⊗ h` with a tensor `t` is pairing `f ⊗ (g ⊗ h)` with `(δ ⊗ id) t`,
reassociated. -/
private theorem tmul_hallInner_internalMul_tmul (x y z : SymmetricFunction R)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R) (internalMul R x y ⊗ₜ z) t =
      (hallInner R).tmul ((hallInner R).tmul (hallInner R)) (x ⊗ₜ (y ⊗ₜ z))
        (TensorProduct.assoc R _ _ _ ((internalComul R).toLinearMap.rTensor _ t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [LinearMap.BilinForm.tensorDistrib_tmul, hallInner_internalMul, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply]
    generalize internalComul R a = s
    induction s using TensorProduct.inductionOn with
    | tmul u v => simp [mul_assoc]
    | add s s' hs hs' => simp only [map_add, TensorProduct.add_tmul, smul_add, hs, hs']
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- Pairing `f ⊗ (g ∗ h)` with a tensor `t` is pairing `f ⊗ (g ⊗ h)` with `(id ⊗ δ) t`. -/
private theorem tmul_hallInner_tmul_internalMul (x y z : SymmetricFunction R)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R) (x ⊗ₜ internalMul R y z) t =
      (hallInner R).tmul ((hallInner R).tmul (hallInner R)) (x ⊗ₜ (y ⊗ₜ z))
        ((internalComul R).toLinearMap.lTensor _ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [hallInner_internalMul]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- **The internal product is associative**: `(f ∗ g) ∗ h = f ∗ (g ∗ h)`, since the internal
coproduct is coassociative. -/
theorem internalMul_assoc (x y z : SymmetricFunction R) :
    internalMul R (internalMul R x y) z = internalMul R x (internalMul R y z) :=
  eq_internalMul_iff.2 fun w => by
    rw [hallInner_internalMul, tmul_hallInner_internalMul_tmul,
      assoc_rTensor_internalComul_internalComul, tmul_hallInner_tmul_internalMul]

/-- **The internal product of symmetric functions of different degrees is `0`.** -/
@[simp]
theorem internalMul_of_of_of_ne {m n : ℕ} (h : m ≠ n) (f : stableSymmetricSubmodule R m)
    (g : stableSymmetricSubmodule R n) : internalMul R (of _ m f) (of _ n g) = 0 := by
  refine (eq_internalMul_iff.2 fun z => ?_).symm
  rw [map_zero, LinearMap.zero_apply]
  induction z using DirectSum.induction_on with
  | zero => simp
  | of k c =>
    by_cases hk : m = k
    · subst hk
      exact (tmul_hallInner_internalComul_eq_zero (Or.inr (Ne.symm h)) f g c).symm
    · exact (tmul_hallInner_internalComul_eq_zero (Or.inl hk) f g c).symm
  | add z z' hz hz' => rw [map_add, map_add, ← hz, ← hz', add_zero]

/-- **The internal product of two symmetric functions of degree `n` has degree `n`**: its
components of every other degree vanish. -/
theorem internalMul_of_of_apply_of_ne {n k : ℕ} (h : k ≠ n) (f g : stableSymmetricSubmodule R n) :
    internalMul R (of _ n f) (of _ n g) k = 0 :=
  (stableSchurBasis R k).ext_elem fun ρ => by
    rw [← hallInner_of_stableSchur_right, hallInner_internalMul,
      tmul_hallInner_internalComul_eq_zero (Or.inl h.symm), map_zero, _root_.zero_apply]

/-- **`ω` passes into the second factor of the internal product**: `ω (f ∗ g) = f ∗ ω g`. -/
theorem omega_internalMul_right (x y : SymmetricFunction R) :
    omega R (internalMul R x y) = internalMul R x (omega R y) :=
  eq_internalMul_iff.2 fun z => by
    rw [hallInner_omega_left, hallInner_internalMul, ← map_omega_internalComul,
      tmul_hallInner_map_omega]

/-- **`ω` passes into the first factor of the internal product**: `ω (f ∗ g) = (ω f) ∗ g`. -/
theorem omega_internalMul (x y : SymmetricFunction R) :
    omega R (internalMul R x y) = internalMul R (omega R x) y := by
  rw [internalMul_comm, omega_internalMul_right, internalMul_comm]

/-- **The internal product is invariant under applying `ω` to both factors**:
`(ω f) ∗ (ω g) = f ∗ g`. -/
@[simp]
theorem internalMul_omega_omega (x y : SymmetricFunction R) :
    internalMul R (omega R x) (omega R y) = internalMul R x y := by
  rw [← omega_internalMul, ← omega_internalMul_right, omega_omega]

/-! ### The internal product with an ordinary product -/

/-- Pairing `(x y) ⊗ z` with a tensor `t` is pairing `(x ⊗ y) ⊗ z` with `(Δ ⊗ id) t`. -/
private theorem tmul_hallInner_mul_tmul (x y z : SymmetricFunction R)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R) ((x * y) ⊗ₜ z) t =
      LinearMap.BilinForm.tmul ((hallInner R).tmul (hallInner R)) (hallInner R) ((x ⊗ₜ y) ⊗ₜ z)
        ((Coalgebra.comul (R := R) (A := SymmetricFunction R)).rTensor _ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [hallInner_mul]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- Pairing `(x ⊗ y) ⊗ z` with the tensor obtained from `s ⊗ u` by multiplying the second factors
is pairing `x ⊗ z₁` with `s` and `y ⊗ z₂` with `u`, summed over `Δ z = ∑ z₁ ⊗ z₂`. -/
private theorem tmul_hallInner_lTensor_mul' {ι : Type*} {z : SymmetricFunction R}
    (𝓡 : Coalgebra.Repr R z ι) (x y : SymmetricFunction R)
    (s u : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    LinearMap.BilinForm.tmul ((hallInner R).tmul (hallInner R)) (hallInner R) ((x ⊗ₜ y) ⊗ₜ z)
        ((LinearMap.mul' R (SymmetricFunction R)).lTensor _
          (TensorProduct.tensorTensorTensorComm R _ _ _ _ (s ⊗ₜ u))) =
      ∑ i ∈ 𝓡.index, (hallInner R).tmul (hallInner R) (x ⊗ₜ 𝓡.left i) s *
        (hallInner R).tmul (hallInner R) (y ⊗ₜ 𝓡.right i) u := by
  induction s using TensorProduct.inductionOn with
  | add s s' hs hs' =>
    simp only [TensorProduct.add_tmul, map_add, hs, hs', add_mul, Finset.sum_add_distrib]
  | tmul a b =>
    induction u using TensorProduct.inductionOn with
    | add u u' hu hu' =>
      simp only [TensorProduct.tmul_add, map_add, hu, hu', mul_add, Finset.sum_add_distrib]
    | tmul c d =>
      have hz : hallInner R z (b * d) =
          ∑ i ∈ 𝓡.index, hallInner R (𝓡.left i) b * hallInner R (𝓡.right i) d := by
        rw [hallInner_comm, hallInner_mul, ← 𝓡.eq, map_sum]
        simp [hallInner_comm b, hallInner_comm d, mul_comm]
      simp only [TensorProduct.tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, LinearMap.BilinForm.tensorDistrib_tmul, hz, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- **The internal product distributes over the ordinary product along the comultiplication**: if
`Δ z = ∑ᵢ z₁ᵢ ⊗ z₂ᵢ`, then `(x y) ∗ z = ∑ᵢ (x ∗ z₁ᵢ) (y ∗ z₂ᵢ)`. It is dual to the distributivity of
the internal coproduct over the comultiplication. -/
theorem internalMul_mul_left {ι : Type*} {z : SymmetricFunction R}
    (𝓡 : Coalgebra.Repr R z ι) (x y : SymmetricFunction R) :
    internalMul R (x * y) z =
      ∑ i ∈ 𝓡.index, internalMul R x (𝓡.left i) * internalMul R y (𝓡.right i) := by
  refine (eq_internalMul_iff.2 fun w => ?_).symm
  rw [tmul_hallInner_mul_tmul, rTensor_comul_internalComul, map_sum, LinearMap.sum_apply]
  simp only [hallInner_mul]
  generalize Coalgebra.comul (R := R) w = t
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.map_tmul, tmul_hallInner_lTensor_mul' 𝓡]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.BilinForm.tensorDistrib_tmul, hallInner_internalMul, hallInner_internalMul,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, smul_eq_mul, mul_comm]
  | add t t' ht ht' => simp only [map_add, Finset.sum_add_distrib, ht, ht']

/-- **The internal product distributes over the ordinary product along the comultiplication**, in
the second factor: if `Δ x = ∑ᵢ x₁ᵢ ⊗ x₂ᵢ`, then `x ∗ (y z) = ∑ᵢ (x₁ᵢ ∗ y) (x₂ᵢ ∗ z)`. -/
theorem internalMul_mul_right {ι : Type*} {x : SymmetricFunction R}
    (𝓡 : Coalgebra.Repr R x ι) (y z : SymmetricFunction R) :
    internalMul R x (y * z) =
      ∑ i ∈ 𝓡.index, internalMul R (𝓡.left i) y * internalMul R (𝓡.right i) z := by
  simp only [internalMul_comm x, internalMul_mul_left 𝓡, internalMul_comm y, internalMul_comm z]

/-- **The internal product with a product whose first factor is homogeneous**: for `u` of degree
`n`, `(u x) ∗ y = ∑_μ (u ∗ s_μ) (x ∗ s_μ^⊥ y)`, the sum over the partitions `μ` of `n`, where
`s_μ^⊥` is the skewing operator of `s_μ`. -/
theorem internalMul_of_mul {n : ℕ} (u : stableSymmetricSubmodule R n)
    (x y : SymmetricFunction R) :
    internalMul R (of _ n u * x) y = ∑ μ : n.Partition,
      internalMul R (of _ n u) (of _ n (stableSchur R μ)) *
        internalMul R x (skew R (of _ n (stableSchur R μ)) y) := by
  obtain ⟨N, hN⟩ := exists_forall_skew_of_eq_zero y
  -- Expand `Δ y` in the Schur basis of its first factor, up to a degree `N` where `s_κ^⊥ y`
  -- vanishes; the term `u ∗ s_κ` vanishes unless `κ` is a partition of `n`.
  let 𝓡 : Coalgebra.Repr R y (Σ k : ℕ, k.Partition) :=
    { index := (Finset.range (max N (n + 1))).sigma fun _ => Finset.univ
      left := schurBasis R
      right := fun μ => skew R (schurBasis R μ) y
      eq := (comul_eq_sum_tmul_skew hallInner_schurBasis y fun ⟨k, κ⟩ hk => by
        have hNk : max N (n + 1) ≤ k := by
          simpa only [Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, and_true, not_lt]
            using hk
        rw [schurBasis_apply]
        exact hN k (le_of_max_le_left hNk) _).symm }
  rw [internalMul_mul_left 𝓡, Finset.sum_sigma, Finset.sum_eq_single_of_mem n
    (Finset.mem_range.mpr (Nat.lt_of_succ_le (le_max_right _ _)))]
  · simp [𝓡]
  · exact fun k _ hk => Finset.sum_eq_zero fun κ _ => by simp [𝓡, hk.symm]

/-! ### Changing the coefficients -/

/-- **Changing the coefficients commutes with pairing against the internal coproduct.** On the
products `h_a ⊗ h_b` the pairing reads off the coefficient of `x^a y^b` in the evaluation of a
symmetric function at the products `x_i y_j`, which commutes with changing the coefficients. -/
private theorem tmul_hallInner_map_internalComul {S : Type*} [CommRing S] (f : R →+* S)
    (x y z : SymmetricFunction R) :
    (hallInner S).tmul (hallInner S) (map f x ⊗ₜ map f y) (internalComul S (map f z)) =
      f ((hallInner R).tmul (hallInner R) (x ⊗ₜ y) (internalComul R z)) := by
  have hbasis (μ ν : Σ n : ℕ, n.Partition) :
      (hallInner S).tmul (hallInner S) (map f (hsymmPartBasis R μ) ⊗ₜ map f (hsymmPartBasis R ν))
          (internalComul S (map f z)) =
        f ((hallInner R).tmul (hallInner R) (hsymmPartBasis R μ ⊗ₜ hsymmPartBasis R ν)
          (internalComul R z)) := by
    simp only [hsymmPartBasis_eq_prod, map_prod, map_of, stableSymmetricMap_stableHsymm]
    rw [tmul_hallInner_prod_of_stableHsymm_tmul, tmul_hallInner_prod_of_stableHsymm_tmul,
      splitSpecialization_internalComul, splitSpecialization_internalComul, specialization_map,
      ← MvPolynomial.map_rename, ← MvPolynomial.coeff_map, MvPolynomial.map_aeval_eq_aeval_map_map]
    simp only [map_mul, MvPolynomial.map_X]
  induction (hsymmPartBasis R).mem_span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, rfl⟩ := hx
    induction (hsymmPartBasis R).mem_span y using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ν, rfl⟩ := hy
      exact hbasis μ ν
    | zero => simp
    | add y y' _ _ hy hy' => simp only [map_add, tmul_add, LinearMap.add_apply, hy, hy']
    | smul r y _ hy =>
      simp only [SymmetricFunction.map_smul, tmul_smul, map_smul, LinearMap.smul_apply, hy,
        smul_eq_mul, map_mul]
  | zero => simp
  | add x x' _ _ hx hx' => simp only [map_add, add_tmul, LinearMap.add_apply, hx, hx']
  | smul r x _ hx =>
    simp only [SymmetricFunction.map_smul, ← smul_tmul', map_smul, LinearMap.smul_apply, hx,
      smul_eq_mul, map_mul]

/-- **Changing the coefficients commutes with the internal product**:
`f_*(x ∗ y) = f_*(x) ∗ f_*(y)` for a ring homomorphism `f : R →+* S`. -/
@[simp]
theorem map_internalMul {S : Type*} [CommRing S] (f : R →+* S) (x y : SymmetricFunction R) :
    map f (internalMul R x y) = internalMul S (map f x) (map f y) := by
  refine (schurBasis S).ext_elem fun μ => ?_
  rw [schurBasis_repr_apply, schurBasis_repr_apply, ← hallInner_of_stableSchur_right,
    ← hallInner_of_stableSchur_right, ← stableSymmetricMap_stableSchur f, ← map_of, hallInner_map,
    hallInner_internalMul, hallInner_internalMul, tmul_hallInner_map_internalComul]

end SymmetricFunction

open SymmetricFunction

variable (R : Type*) [CommRing R]

/-- **The internal product on the symmetric functions of degree `n`**, the bilinear product on
`Λⁿ` given by `⟨f ∗ g, h⟩ = ⟨f ⊗ g, δ h⟩`: the component of degree `n` of the internal product of
`Λ_R`, which is the whole of it (`TauCeti.SymmetricFunction.of_stableInternalMul`). -/
noncomputable def stableInternalMul (n : ℕ) :
    stableSymmetricSubmodule R n →ₗ[R] stableSymmetricSubmodule R n →ₗ[R]
      stableSymmetricSubmodule R n :=
  ((internalMul R).compl₁₂ (lof R ℕ _ n) (lof R ℕ _ n)).compr₂ (component R ℕ _ n)

variable {R}

/-- **The internal product of two symmetric functions of degree `n` is their internal product in
`Λⁿ`.** -/
theorem SymmetricFunction.of_stableInternalMul {n : ℕ} (f g : stableSymmetricSubmodule R n) :
    of _ n (stableInternalMul R n f g) = internalMul R (of _ n f) (of _ n g) := by
  refine DFinsupp.ext fun k => ?_
  by_cases hk : k = n
  · subst hk
    simp [stableInternalMul, lof_eq_of, ← apply_eq_component]
  · rw [of_eq_of_ne _ _ _ hk, internalMul_of_of_apply_of_ne hk]

end TauCeti

/-! ### Kronecker coefficients -/

namespace Nat.Partition

open TauCeti TauCeti.SymmetricFunction

/-- **The Kronecker coefficient** `g(μ, ν, ρ) = ⟨s_μ ∗ s_ν, s_ρ⟩` of three partitions of `n`, the
coefficient of `s_ρ` in the internal product `s_μ ∗ s_ν` over `ℤ`
(`TauCeti.SymmetricFunction.internalMul_of_stableSchur_of_stableSchur`). It is symmetric in its
three arguments (`Nat.Partition.kroneckerCoeff_comm` and `Nat.Partition.kroneckerCoeff_rotate`). -/
noncomputable def kroneckerCoeff {n : ℕ} (μ ν ρ : n.Partition) : ℤ :=
  hallInner ℤ (internalMul ℤ (of _ n (stableSchur ℤ μ)) (of _ n (stableSchur ℤ ν)))
    (of _ n (stableSchur ℤ ρ))

/-- The Kronecker coefficient is the pairing `⟨s_μ ∗ s_ν, s_ρ⟩` over `ℤ`, by definition. -/
theorem kroneckerCoeff_def {n : ℕ} (μ ν ρ : n.Partition) :
    μ.kroneckerCoeff ν ρ =
      hallInner ℤ (internalMul ℤ (of _ n (stableSchur ℤ μ)) (of _ n (stableSchur ℤ ν)))
        (of _ n (stableSchur ℤ ρ)) :=
  (rfl)

end Nat.Partition

namespace TauCeti

namespace SymmetricFunction

variable {R : Type*} [CommRing R]

/-- **The Kronecker coefficients over every commutative ring**: `⟨s_μ ∗ s_ν, s_ρ⟩ = g(μ, ν, ρ)`. -/
theorem hallInner_internalMul_of_stableSchur {n : ℕ} (μ ν ρ : n.Partition) :
    hallInner R (internalMul R (of _ n (stableSchur R μ)) (of _ n (stableSchur R ν)))
      (of _ n (stableSchur R ρ)) = μ.kroneckerCoeff ν ρ := by
  have hs (κ : n.Partition) : of _ n (stableSchur R κ) =
      map (Int.castRingHom R) (of _ n (stableSchur ℤ κ)) := by
    simp
  rw [hs, hs, hs, ← map_internalMul, hallInner_map, Nat.Partition.kroneckerCoeff_def, eq_intCast]

/-- **The Schur expansion of the internal product of two Schur functions**:
`s_μ ∗ s_ν = ∑_ρ g(μ, ν, ρ) s_ρ`. -/
theorem internalMul_of_stableSchur_of_stableSchur {n : ℕ} (μ ν : n.Partition) :
    internalMul R (of _ n (stableSchur R μ)) (of _ n (stableSchur R ν)) =
      ∑ ρ : n.Partition, (μ.kroneckerCoeff ν ρ : R) • of _ n (stableSchur R ρ) := by
  simpa only [schurBasis_apply, ← hallInner_internalMul, hallInner_internalMul_of_stableSchur]
    using internalMul_schurBasis (R := R) ⟨n, μ⟩ ⟨n, ν⟩

end SymmetricFunction

end TauCeti

namespace Nat.Partition

open TauCeti TauCeti.SymmetricFunction

variable {n : ℕ}

/-- **The Kronecker coefficients are symmetric in their first two arguments**:
`g(μ, ν, ρ) = g(ν, μ, ρ)`. -/
theorem kroneckerCoeff_comm (μ ν ρ : n.Partition) :
    μ.kroneckerCoeff ν ρ = ν.kroneckerCoeff μ ρ := by
  rw [kroneckerCoeff_def, kroneckerCoeff_def, internalMul_comm]

/-- **Transposing two arguments of a Kronecker coefficient does not change it**:
`g(μᵗ, νᵗ, ρ) = g(μ, ν, ρ)`, since `(ω f) ∗ (ω g) = f ∗ g`. -/
@[simp]
theorem kroneckerCoeff_conjugate_conjugate (μ ν ρ : n.Partition) :
    μ.conjugate.kroneckerCoeff ν.conjugate ρ = μ.kroneckerCoeff ν ρ := by
  rw [kroneckerCoeff_def, kroneckerCoeff_def, ← omega_of_stableSchur, ← omega_of_stableSchur,
    internalMul_omega_omega]

end Nat.Partition
