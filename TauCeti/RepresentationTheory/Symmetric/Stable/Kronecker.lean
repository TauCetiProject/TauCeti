/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.InternalComul
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.SelfDual

/-!
# The internal product of the symmetric functions and the Kronecker coefficients

The **internal product** `f ∗ g` of symmetric functions over a commutative ring `R` is dual to the
internal coproduct `δ` (`TauCeti.SymmetricFunction.internalComul`) for the Hall inner product:

`⟨f ∗ g, h⟩ = ⟨f ⊗ g, δ h⟩`,

the form on `Λ_R ⊗ Λ_R` being the tensor square of the Hall inner product. Since `δ` carries the
symmetric functions of degree `n` to `Λⁿ ⊗ Λⁿ`, the internal product of symmetric functions of
different degrees is `0`, and in degree `n` it is a product on `Λⁿ`. It is commutative, as `δ` is
cocommutative; `hₙ` is its unit on `Λⁿ`, and `eₙ ∗ f = ω f`, while `ω (f ∗ g) = (ω f) ∗ g`. The
power-sum products are orthogonal idempotents up to scalars, `p_μ ∗ p_ν = δ_(μν) z_μ p_μ`, because
the power sums are group-like for `δ`, and `⟨f ∗ g, h⟩` is symmetric in its three arguments. Under
the Frobenius characteristic, which sends the class function of cycle type `μ` to `p_μ / z_μ`, the
internal product is the pointwise product of class functions, that is, the character of the inner
tensor product of representations of the symmetric group.

The **Kronecker coefficients** are the integers `g(μ, ν, ρ) = ⟨s_μ ∗ s_ν, s_ρ⟩` for partitions of
the same `n` (`TauCeti.SymmetricFunction.kroneckerCoeff`), the structure constants of the internal
product in the Schur basis. They are symmetric in their three arguments,
`g(μ, ν, (n)) = δ_(μν)`, `g(μ, ν, (1ⁿ)) = δ_(μ νᵗ)`, `g(μᵗ, νᵗ, ρ) = g(μ, ν, ρ)`, and they expand
the internal coproduct of a Schur function, `δ(s_μ) = ∑_(ν, ρ) g(μ, ν, ρ) s_ν ⊗ s_ρ`.

## Main definitions

* `TauCeti.SymmetricFunction.internalMul R`: the internal product `f ∗ g`, a bilinear map.
* `TauCeti.SymmetricFunction.kroneckerCoeff μ ν ρ`: the Kronecker coefficient `⟨s_μ ∗ s_ν, s_ρ⟩`,
  an integer.

## Main results

* `TauCeti.SymmetricFunction.hallInner_internalMul`: `⟨f ∗ g, h⟩ = ⟨f ⊗ g, δ h⟩`, and
  `TauCeti.SymmetricFunction.eq_internalMul_iff`: this characterizes `f ∗ g`.
* `TauCeti.SymmetricFunction.internalMul_comm`: `f ∗ g = g ∗ f`.
* `TauCeti.SymmetricFunction.hallInner_internalMul_right`: `⟨f, g ∗ h⟩ = ⟨f ∗ g, h⟩`.
* `TauCeti.SymmetricFunction.internalMul_of_of_of_ne`: the internal product of symmetric functions
  of different degrees is `0`.
* `TauCeti.SymmetricFunction.internalMul_of_stableHsymm`: `hₙ ∗ f` is the component of `f` of
  degree `n`; `TauCeti.SymmetricFunction.internalMul_of_stableEsymm`: `eₙ ∗ f` is its image
  under `ω`.
* `TauCeti.SymmetricFunction.omega_internalMul`: `ω (f ∗ g) = (ω f) ∗ g`.
* `TauCeti.SymmetricFunction.internalMul_of_stablePsumPart_of_stablePsumPart`:
  `p_μ ∗ p_ν = δ_(μν) z_μ p_μ`.
* `TauCeti.SymmetricFunction.map_internalMul`: the internal product commutes with changing the
  coefficients.
* `TauCeti.SymmetricFunction.kroneckerCoeff_comm`,
  `TauCeti.SymmetricFunction.kroneckerCoeff_rotate`: the Kronecker coefficients are symmetric in
  their three arguments;
  `TauCeti.SymmetricFunction.kroneckerCoeff_indiscrete`,
  `TauCeti.SymmetricFunction.kroneckerCoeff_ones`,
  `TauCeti.SymmetricFunction.kroneckerCoeff_conjugate_conjugate`: their values at `(n)` and `(1ⁿ)`
  and their invariance under transposing two arguments.
* `TauCeti.SymmetricFunction.internalComul_of_stableSchur`: `δ(s_μ) = ∑ g(μ, ν, ρ) s_ν ⊗ s_ρ`.

## Implementation notes

The internal product is defined on the Schur basis, with the structure constants
`⟨s_μ ⊗ s_ν, δ s_ρ⟩`, and characterized by the duality above. The statements that are not formal
consequences of the duality are first proved over `ℚ`, where the power-sum products form a basis,
then over `ℤ`, since changing the coefficients along the injection `ℤ → ℚ` is injective, and then
over every commutative ring `R`, along `ℤ → R`, since the Schur functions are defined over `ℤ`.
Changing the coefficients commutes with the internal product because `δ` is computed by evaluation
at the products `x_i y_j` of two alphabets, which commutes with changing coefficients, and pairing
with `h_a ⊗ h_b` reads off the coefficient of `x^a y^b`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 7: the internal product (7.12), its value on the power sums and the Kronecker
  coefficients; Example 7.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Exercise 2.9.4 and Remark 2.9.5.
-/

public section

open DirectSum TensorProduct

namespace TauCeti

namespace SymmetricFunction

variable {R : Type*} [CommRing R]

/-- Pairing `δ(f)` for `f` of degree `n` with a pure tensor of homogeneous symmetric functions gives
`0` unless both have degree `n`. -/
private theorem tmul_hallInner_internalComul_of_eq_zero {m k n : ℕ} (h : m ≠ n ∨ k ≠ n)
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
      simp [tmul_hallInner_internalComul_of_eq_zero (Or.inl hnk)]
  exact LinearMap.congr_fun (LinearMap.congr_fun₂ h x y) z

/-- **The internal product is characterized by its duality with the internal coproduct**: `w` is
`f ∗ g` exactly when `⟨w, h⟩ = ⟨f ⊗ g, δ h⟩` for every `h`. -/
theorem eq_internalMul_iff {w x y : SymmetricFunction R} :
    w = internalMul R x y ↔
      ∀ z, hallInner R w z = (hallInner R).tmul (hallInner R) (x ⊗ₜ y) (internalComul R z) := by
  refine ⟨fun h z => h ▸ hallInner_internalMul x y z, fun h => hallInner_injective ?_⟩
  exact LinearMap.ext fun z => by rw [h, hallInner_internalMul]

/-- Swapping the factors of an element of `Λ_R ⊗ Λ_R` swaps the factors of the pure tensors it is
paired with. -/
private theorem tmul_hallInner_comm (x y : SymmetricFunction R)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R) (x ⊗ₜ y) (Algebra.TensorProduct.comm R _ _ t) =
      (hallInner R).tmul (hallInner R) (y ⊗ₜ x) t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp [mul_comm]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- **The internal product is commutative**: `f ∗ g = g ∗ f`, since the internal coproduct is
cocommutative. -/
theorem internalMul_comm (x y : SymmetricFunction R) :
    internalMul R x y = internalMul R y x :=
  eq_internalMul_iff.2 fun z => by
    rw [hallInner_internalMul, ← tmul_hallInner_comm, comm_internalComul]

/-- **The internal product of symmetric functions of different degrees is `0`.** -/
theorem internalMul_of_of_of_ne {m n : ℕ} (h : m ≠ n) (f : stableSymmetricSubmodule R m)
    (g : stableSymmetricSubmodule R n) : internalMul R (of _ m f) (of _ n g) = 0 := by
  refine (eq_internalMul_iff.2 fun z => ?_).symm
  rw [map_zero, LinearMap.zero_apply]
  induction z using DirectSum.induction_on with
  | zero => simp
  | of k c =>
    by_cases hk : m = k
    · subst hk
      exact (tmul_hallInner_internalComul_of_eq_zero (Or.inr (Ne.symm h)) f g c).symm
    · exact (tmul_hallInner_internalComul_of_eq_zero (Or.inl hk) f g c).symm
  | add z z' hz hz' => rw [map_add, map_add, ← hz, ← hz', add_zero]

/-- Applying `id ⊗ ω` to an element of `Λ_R ⊗ Λ_R` applies `ω` to the second factor of the pure
tensors it is paired with. -/
private theorem tmul_hallInner_map_omega (x y : SymmetricFunction R)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R) (x ⊗ₜ y)
        (Algebra.TensorProduct.map (AlgHom.id R _) (omega R).toAlgHom t) =
      (hallInner R).tmul (hallInner R) (x ⊗ₜ omega R y) t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp [hallInner_omega_left]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- **`ω` passes into the second factor of the internal product**: `ω (f ∗ g) = f ∗ ω g`. -/
private theorem omega_internalMul_right (x y : SymmetricFunction R) :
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

/-! ### Changing the coefficients -/

/-- The complete homogeneous basis vector `h_μ` is the product `∏ᵢ h_(aᵢ)` for the exponent vector
`a` of the row lengths of `μ`, over every commutative ring. -/
private theorem hsymmPartBasis_eq_prod (T : Type*) [CommRing T] (μ : Σ n : ℕ, n.Partition) :
    hsymmPartBasis T μ = ∏ i, of _ (rowLenWeight μ.1 (YoungDiagram.ofPartition μ.2) i)
      (stableHsymm T (rowLenWeight μ.1 (YoungDiagram.ofPartition μ.2) i)) := by
  rw [hsymmPartBasis_apply,
    prod_of_stableHsymm T _ (degree_rowLenWeight_ofPartition μ.2 μ.2.card_parts_le),
    weightPartition_rowLenWeight μ.2 μ.2.card_parts_le]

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
    have hX (q : MvPolynomial (Fin μ.1 × Fin ν.1) R) :
        MvPolynomial.aeval (fun p : Fin μ.1 × Fin ν.1 =>
            (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) :
              MvPolynomial (Fin μ.1 ⊕ Fin ν.1) S)) (MvPolynomial.map f q) =
          MvPolynomial.map f (MvPolynomial.aeval (fun p : Fin μ.1 × Fin ν.1 =>
            (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) :
              MvPolynomial (Fin μ.1 ⊕ Fin ν.1) R)) q) := by
      induction q using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp [hp]
    simp only [hsymmPartBasis_eq_prod, map_prod, map_of, stableSymmetricMap_stableHsymm]
    rw [tmul_hallInner_prod_of_stableHsymm_tmul, tmul_hallInner_prod_of_stableHsymm_tmul,
      splitSpecialization_internalComul, splitSpecialization_internalComul, specialization_map,
      ← MvPolynomial.map_rename, hX, MvPolynomial.coeff_map]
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
theorem map_internalMul {S : Type*} [CommRing S] (f : R →+* S) (x y : SymmetricFunction R) :
    map f (internalMul R x y) = internalMul S (map f x) (map f y) := by
  refine (schurBasis S).ext_elem fun μ => ?_
  rw [schurBasis_repr_apply, schurBasis_repr_apply, ← hallInner_of_stableSchur_right,
    ← hallInner_of_stableSchur_right, ← stableSymmetricMap_stableSchur f, ← map_of, hallInner_map,
    hallInner_internalMul, hallInner_internalMul, tmul_hallInner_map_internalComul]

/-- Changing the coefficients along `ℤ → R` carries the integral Schur basis to the Schur basis. -/
private theorem map_intCast_schurBasis (μ : Σ n : ℕ, n.Partition) :
    map (Int.castRingHom R) (schurBasis ℤ μ) = schurBasis R μ := by
  simp

/-- A trilinear identity between pairings with internal products holds once it holds on a
basis. -/
private theorem hallInner_internalMul_right_of_basis {T ι : Type*} [CommRing T]
    (b : Module.Basis ι T (SymmetricFunction T))
    (h : ∀ i j k, hallInner T (b i) (internalMul T (b j) (b k)) =
      hallInner T (internalMul T (b i) (b j)) (b k))
    (x y z : SymmetricFunction T) :
    hallInner T x (internalMul T y z) = hallInner T (internalMul T x y) z := by
  have h2 (i : ι) (z : SymmetricFunction T) : hallInner T (b i) ∘ₗ (internalMul T).flip z =
      (hallInner T).flip z ∘ₗ internalMul T (b i) :=
    b.ext fun j => by
      have h3 : hallInner T (b i) ∘ₗ internalMul T (b j) =
          hallInner T (internalMul T (b i) (b j)) :=
        b.ext fun k => h i j k
      simpa using LinearMap.congr_fun h3 z
  have h1 : (hallInner T).flip (internalMul T y z) =
      (hallInner T).flip z ∘ₗ (internalMul T).flip y :=
    b.ext fun i => by simpa using LinearMap.congr_fun (h2 i z) y
  simpa using LinearMap.congr_fun h1 x

/-! ### The power sums -/

section Rat

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The power-sum products of all degrees are orthogonal: `⟨p_μ, p_ν⟩ = δ_(μν) z_μ`. -/
private theorem hallInner_psumPartBasis (μ ν : Σ n : ℕ, n.Partition) :
    hallInner K (psumPartBasis K μ) (psumPartBasis K ν) = if μ = ν then (zPart μ.2 : K) else 0 := by
  obtain ⟨n, μ⟩ := μ
  obtain ⟨k, ν⟩ := ν
  simp only [psumPartBasis_apply]
  by_cases hnk : n = k
  · subst hnk
    simp [stableHallInner_stablePsumPart]
  · simp [hallInner_of_of_of_ne hnk, hnk]

/-- Over a `ℚ`-algebra, `p_μ ∗ p_ν = δ_(μν) z_μ p_μ`, read off the power-sum basis. -/
private theorem internalMul_psumPartBasis (μ ν : Σ n : ℕ, n.Partition) :
    internalMul K (psumPartBasis K μ) (psumPartBasis K ν) =
      if μ = ν then (zPart μ.2 : K) • psumPartBasis K μ else 0 := by
  refine hallInner_injective ((psumPartBasis K).ext fun γ => ?_)
  have hδ : internalComul K (psumPartBasis K γ) = psumPartBasis K γ ⊗ₜ psumPartBasis K γ := by
    simp
  rw [hallInner_internalMul, hδ, LinearMap.BilinForm.tensorDistrib_tmul, hallInner_psumPartBasis,
    hallInner_psumPartBasis]
  by_cases hμν : μ = ν
  · subst hμν
    by_cases hμγ : μ = γ
    · subst hμγ
      simp [-psumPartBasis_apply, hallInner_psumPartBasis]
    · simp [-psumPartBasis_apply, hallInner_psumPartBasis, hμγ]
  · by_cases hνγ : ν = γ
    · subst hνγ
      simp [hμν]
    · simp [hμν, hνγ]

/-- Over `ℚ`, `⟨f, g ∗ h⟩ = ⟨f ∗ g, h⟩`, checked on the power-sum basis. -/
private theorem hallInner_internalMul_right_rat (x y z : SymmetricFunction ℚ) :
    hallInner ℚ x (internalMul ℚ y z) = hallInner ℚ (internalMul ℚ x y) z :=
  hallInner_internalMul_right_of_basis (psumPartBasis ℚ) (fun i j k => by
    rw [internalMul_psumPartBasis, internalMul_psumPartBasis]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik
        simp [-psumPartBasis_apply, hallInner_psumPartBasis]
      · simp [-psumPartBasis_apply, hallInner_psumPartBasis, hik]
    · by_cases hjk : j = k
      · subst hjk
        simp [-psumPartBasis_apply, hallInner_psumPartBasis, hij]
      · simp [hij, hjk]) x y z

/-- Over `ℚ`, `hₙ ∗ f` is the component of `f` of degree `n`, checked on the power-sum basis,
where `hₙ = ∑_μ z_μ⁻¹ p_μ`. -/
private theorem internalMul_of_stableHsymm_rat (n : ℕ) (x : SymmetricFunction ℚ) :
    internalMul ℚ (of _ n (stableHsymm ℚ n)) x = of _ n (x n) := by
  have h : internalMul ℚ (of _ n (stableHsymm ℚ n)) =
      lof ℚ ℕ (fun i => stableSymmetricSubmodule ℚ i) n ∘ₗ
        component ℚ ℕ (fun i => stableSymmetricSubmodule ℚ i) n := by
    refine (psumPartBasis ℚ).ext fun γ => ?_
    have hh : of _ n (stableHsymm ℚ n) =
        ∑ μ : n.Partition, ((zPart μ : ℚ))⁻¹ • psumPartBasis ℚ ⟨n, μ⟩ := by
      simp [stableHsymm_eq_sum_smul_stablePsumPart, of_smul]
    rw [hh, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, internalMul_psumPartBasis, smul_ite, smul_zero]
    obtain ⟨k, γ⟩ := γ
    rw [LinearMap.comp_apply, ← apply_eq_component]
    by_cases hnk : n = k
    · subst hnk
      simp [smul_smul, (zPart_pos γ).ne', lof_eq_of]
    · simp [hnk, of_eq_of_ne _ _ _ hnk]
  exact LinearMap.congr_fun h x

end Rat

/-- Over `ℤ`, `hₙ ∗ f` is the component of `f` of degree `n`, from `ℚ`. -/
private theorem internalMul_of_stableHsymm_int (n : ℕ) (x : SymmetricFunction ℤ) :
    internalMul ℤ (of _ n (stableHsymm ℤ n)) x = of _ n (x n) :=
  map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int <| by
    rw [map_internalMul, map_of, stableSymmetricMap_stableHsymm, internalMul_of_stableHsymm_rat,
      map_of, map_apply]

/-- `p_μ ∗ p_ν = δ_(μν) z_μ p_μ` over `ℤ`, from `ℚ`. -/
private theorem internalMul_of_stablePsumPart_of_stablePsumPart_int {n : ℕ} (μ ν : n.Partition) :
    internalMul ℤ (of _ n (stablePsumPart ℤ μ)) (of _ n (stablePsumPart ℤ ν)) =
      if μ = ν then (zPart μ : ℤ) • of _ n (stablePsumPart ℤ μ) else 0 := by
  refine map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int ?_
  have h := internalMul_psumPartBasis (K := ℚ) ⟨n, μ⟩ ⟨n, ν⟩
  simp only [psumPartBasis_apply, Sigma.mk.injEq, heq_eq_eq, true_and] at h
  rw [map_internalMul, map_of, stableSymmetricMap_stablePsumPart, map_of,
    stableSymmetricMap_stablePsumPart, h]
  split_ifs
  · simp only [SymmetricFunction.map_smul, map_of, stableSymmetricMap_stablePsumPart, eq_intCast,
      Int.cast_natCast]
  · simp

/-- **The power-sum products are orthogonal idempotents up to scalars for the internal product**:
`p_μ ∗ p_ν = δ_(μν) z_μ p_μ`, over every commutative ring. Over `𝔽₂` it gives
`p_((2)) ∗ p_((2)) = 0`, as `z_((2)) = 2`. -/
theorem internalMul_of_stablePsumPart_of_stablePsumPart {n : ℕ} (μ ν : n.Partition) :
    internalMul R (of _ n (stablePsumPart R μ)) (of _ n (stablePsumPart R ν)) =
      if μ = ν then (zPart μ : R) • of _ n (stablePsumPart R μ) else 0 := by
  have hp (ρ : n.Partition) : of _ n (stablePsumPart R ρ) =
      map (Int.castRingHom R) (of _ n (stablePsumPart ℤ ρ)) := by
    simp
  rw [hp, hp, ← map_internalMul, internalMul_of_stablePsumPart_of_stablePsumPart_int]
  split_ifs
  · simp only [SymmetricFunction.map_smul, map_of, stableSymmetricMap_stablePsumPart, eq_intCast,
      Int.cast_natCast]
  · simp

/-! ### The symmetry of the internal product and its unit -/

/-- **The pairing `⟨f ∗ g, h⟩` is symmetric in its three arguments**: `⟨f, g ∗ h⟩ = ⟨f ∗ g, h⟩`,
which with the commutativity of `∗` and of the Hall inner product gives every permutation. -/
theorem hallInner_internalMul_right (x y z : SymmetricFunction R) :
    hallInner R x (internalMul R y z) = hallInner R (internalMul R x y) z :=
  hallInner_internalMul_right_of_basis (schurBasis R) (fun i j k => by
    have hℤ : hallInner ℤ (schurBasis ℤ i) (internalMul ℤ (schurBasis ℤ j) (schurBasis ℤ k)) =
        hallInner ℤ (internalMul ℤ (schurBasis ℤ i) (schurBasis ℤ j)) (schurBasis ℤ k) :=
      (Int.castRingHom ℚ).injective_int <| by
        rw [← hallInner_map, ← hallInner_map, map_internalMul, map_internalMul,
          hallInner_internalMul_right_rat]
    rw [← map_intCast_schurBasis, ← map_intCast_schurBasis j, ← map_intCast_schurBasis k,
      ← map_internalMul, ← map_internalMul, hallInner_map, hallInner_map, hℤ]) x y z

/-- **`hₙ` is the unit of the internal product in degree `n`**: `hₙ ∗ f` is the homogeneous
component of `f` of degree `n`. -/
theorem internalMul_of_stableHsymm (n : ℕ) (x : SymmetricFunction R) :
    internalMul R (of _ n (stableHsymm R n)) x = of _ n (x n) := by
  have h : internalMul R (of _ n (stableHsymm R n)) =
      lof R ℕ (fun i => stableSymmetricSubmodule R i) n ∘ₗ
        component R ℕ (fun i => stableSymmetricSubmodule R i) n := by
    refine (schurBasis R).ext fun γ => ?_
    have hh : of _ n (stableHsymm R n) = map (Int.castRingHom R) (of _ n (stableHsymm ℤ n)) := by
      simp
    rw [LinearMap.comp_apply, ← apply_eq_component, ← map_intCast_schurBasis γ, hh,
      ← map_internalMul, internalMul_of_stableHsymm_int, map_of, map_apply, lof_eq_of]
  exact LinearMap.congr_fun h x

/-- **`eₙ ∗ f` is `ω` of the component of `f` of degree `n`.** On `Λⁿ`, the internal product with
`eₙ` is the involution `ω`. -/
theorem internalMul_of_stableEsymm (n : ℕ) (x : SymmetricFunction R) :
    internalMul R (of _ n (stableEsymm R n)) x = omega R (of _ n (x n)) := by
  rw [← omega_of_stableHsymm, ← omega_internalMul, internalMul_of_stableHsymm]

/-! ### Kronecker coefficients -/

/-- **The Kronecker coefficient** `g(μ, ν, ρ) = ⟨s_μ ∗ s_ν, s_ρ⟩` of three partitions of `n`, the
coefficient of `s_ρ` in the internal product `s_μ ∗ s_ν` over `ℤ`
(`TauCeti.SymmetricFunction.internalMul_of_stableSchur_of_stableSchur`). It is symmetric in its
three arguments. -/
noncomputable def kroneckerCoeff {n : ℕ} (μ ν ρ : n.Partition) : ℤ :=
  hallInner ℤ (internalMul ℤ (of _ n (stableSchur ℤ μ)) (of _ n (stableSchur ℤ ν)))
    (of _ n (stableSchur ℤ ρ))

/-- **The Kronecker coefficients over every commutative ring**: `⟨s_μ ∗ s_ν, s_ρ⟩ = g(μ, ν, ρ)`. -/
theorem hallInner_internalMul_of_stableSchur {n : ℕ} (μ ν ρ : n.Partition) :
    hallInner R (internalMul R (of _ n (stableSchur R μ)) (of _ n (stableSchur R ν)))
      (of _ n (stableSchur R ρ)) = kroneckerCoeff μ ν ρ := by
  have hs (κ : n.Partition) : of _ n (stableSchur R κ) =
      map (Int.castRingHom R) (of _ n (stableSchur ℤ κ)) := by
    simp
  rw [hs, hs, hs, ← map_internalMul, hallInner_map, kroneckerCoeff, eq_intCast]

/-- **The Schur expansion of the internal product of two Schur functions**:
`s_μ ∗ s_ν = ∑_ρ g(μ, ν, ρ) s_ρ`. -/
theorem internalMul_of_stableSchur_of_stableSchur {n : ℕ} (μ ν : n.Partition) :
    internalMul R (of _ n (stableSchur R μ)) (of _ n (stableSchur R ν)) =
      ∑ ρ : n.Partition, (kroneckerCoeff μ ν ρ : R) • of _ n (stableSchur R ρ) := by
  refine hallInner_injective ((schurBasis R).ext fun σ => ?_)
  obtain ⟨k, σ⟩ := σ
  rw [schurBasis_apply]
  by_cases hnk : n = k
  · subst hnk
    rw [hallInner_internalMul_of_stableSchur]
    simp [Finsupp.single_apply]
  · rw [hallInner_internalMul, tmul_hallInner_internalComul_of_eq_zero (Or.inl hnk)]
    simp [hallInner_of_of_of_ne hnk]

/-- **The Kronecker coefficients are symmetric in their first two arguments**:
`g(μ, ν, ρ) = g(ν, μ, ρ)`. -/
theorem kroneckerCoeff_comm {n : ℕ} (μ ν ρ : n.Partition) :
    kroneckerCoeff μ ν ρ = kroneckerCoeff ν μ ρ := by
  rw [kroneckerCoeff, kroneckerCoeff, internalMul_comm]

/-- **The Kronecker coefficients are invariant under rotating their arguments**:
`g(μ, ν, ρ) = g(ν, ρ, μ)`. With `TauCeti.SymmetricFunction.kroneckerCoeff_comm` this makes them
symmetric in all three arguments. -/
theorem kroneckerCoeff_rotate {n : ℕ} (μ ν ρ : n.Partition) :
    kroneckerCoeff μ ν ρ = kroneckerCoeff ν ρ μ := by
  rw [kroneckerCoeff, kroneckerCoeff, ← hallInner_internalMul_right, hallInner_comm]

/-- **The Kronecker coefficients with the trivial partition**: `g(μ, ν, (n))` is `1` when `μ = ν`
and `0` otherwise, as `hₙ = s_((n))` is the unit of the internal product. -/
@[simp]
theorem kroneckerCoeff_indiscrete {n : ℕ} (μ ν : n.Partition) :
    kroneckerCoeff μ ν (Nat.Partition.indiscrete n) = if μ = ν then 1 else 0 := by
  rw [kroneckerCoeff, stableSchur_indiscrete, ← hallInner_internalMul_right, internalMul_comm,
    internalMul_of_stableHsymm, of_eq_same, hallInner_of_of, stableHallInner_stableSchur]

/-- **The Kronecker coefficients with the sign partition**: `g(μ, ν, (1ⁿ))` is `1` when `μ = νᵗ`
and `0` otherwise, as `eₙ = s_((1ⁿ))` acts on `Λⁿ` by the involution `ω`, which sends `s_ν` to
`s_(νᵗ)`. -/
@[simp]
theorem kroneckerCoeff_ones {n : ℕ} (μ ν : n.Partition) :
    kroneckerCoeff μ ν (Nat.Partition.ones n) = if μ = ν.conjugate then 1 else 0 := by
  rw [kroneckerCoeff, stableSchur_ones, ← hallInner_internalMul_right, internalMul_comm,
    internalMul_of_stableEsymm, of_eq_same, omega_of_stableSchur, hallInner_of_of,
    stableHallInner_stableSchur]

/-- **Transposing two arguments of a Kronecker coefficient does not change it**:
`g(μᵗ, νᵗ, ρ) = g(μ, ν, ρ)`, since `(ω f) ∗ (ω g) = f ∗ g`. -/
@[simp]
theorem kroneckerCoeff_conjugate_conjugate {n : ℕ} (μ ν ρ : n.Partition) :
    kroneckerCoeff μ.conjugate ν.conjugate ρ = kroneckerCoeff μ ν ρ := by
  rw [kroneckerCoeff, kroneckerCoeff, ← omega_of_stableSchur, ← omega_of_stableSchur,
    internalMul_omega_omega]

/-- The coordinates of an element of `Λ_R ⊗ Λ_R` in the basis of tensor products of Schur
functions are its pairings with these tensor products. -/
private theorem tensorProduct_schurBasis_repr (t : SymmetricFunction R ⊗[R] SymmetricFunction R)
    (α β : Σ n : ℕ, n.Partition) :
    ((schurBasis R).tensorProduct (schurBasis R)).repr t (α, β) =
      (hallInner R).tmul (hallInner R) (schurBasis R α ⊗ₜ schurBasis R β) t := by
  have h : ((schurBasis R).tensorProduct (schurBasis R)).coord (α, β) =
      (hallInner R).tmul (hallInner R) (schurBasis R α ⊗ₜ schurBasis R β) :=
    ((schurBasis R).tensorProduct (schurBasis R)).ext fun γ => by
      obtain ⟨γ, γ'⟩ := γ
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        Module.Basis.tensorProduct_apply, LinearMap.BilinForm.tensorDistrib_tmul,
        hallInner_schurBasis, hallInner_schurBasis, smul_eq_mul]
      simp only [Prod.mk.injEq]
      split_ifs <;> simp_all
  exact LinearMap.congr_fun h t

/-- **The internal coproduct of a Schur function**: `δ(s_μ) = ∑_(ν, ρ) g(μ, ν, ρ) s_ν ⊗ s_ρ`, the
sum over the partitions `ν` and `ρ` of `n`. -/
theorem internalComul_of_stableSchur {n : ℕ} (μ : n.Partition) :
    internalComul R (of _ n (stableSchur R μ)) = ∑ ν : n.Partition, ∑ ρ : n.Partition,
      (kroneckerCoeff μ ν ρ : R) • (of _ n (stableSchur R ν) ⊗ₜ[R] of _ n (stableSchur R ρ)) := by
  refine ((schurBasis R).tensorProduct (schurBasis R)).ext_elem fun ⟨α, β⟩ => ?_
  rw [tensorProduct_schurBasis_repr, tensorProduct_schurBasis_repr]
  obtain ⟨k, α⟩ := α
  obtain ⟨l, β⟩ := β
  simp only [schurBasis_apply, map_sum, map_smul, LinearMap.BilinForm.tensorDistrib_tmul,
    smul_eq_mul]
  by_cases hk : k = n
  · subst hk
    by_cases hl : l = k
    · subst hl
      rw [← hallInner_internalMul, hallInner_internalMul_of_stableSchur, kroneckerCoeff_rotate,
        kroneckerCoeff_rotate β]
      simp [Finsupp.single_apply]
    · rw [tmul_hallInner_internalComul_of_eq_zero (Or.inr hl)]
      simp [hallInner_of_of_of_ne hl]
  · rw [tmul_hallInner_internalComul_of_eq_zero (Or.inl hk)]
    simp [hallInner_of_of_of_ne hk]

end SymmetricFunction

end TauCeti
