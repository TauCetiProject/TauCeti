/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Jet.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.RingTheory.Polynomial.Truncated.Basic

/-!
# Kernels of truncations of polynomial rings

For a commutative ring `R` and `p ≤ n`, reduction from `R[X]/(Xⁿ)` to `R[X]/(Xᵖ)` has kernel
`(Xᵖ)`. Multiplication by `Xᵖ` identifies this kernel with `R[X]/(Xⁿ⁻ᵖ)` as an `R`-module.
The construction uses `AdjoinRoot.root_X_pow_pow_mul_eq_zero_iff` to identify the annihilator
and `LinearMap.equivOfSurjectiveOfKerEq` to descend multiplication. The equivalence transports
`AdjoinRoot.rootPowBasis` to the basis of powers from `p` through `n - 1`.

For jets of order `m`, take `n = m + 1`. Passing up one order gives a square-zero extension
with a single new coefficient. The action on this kernel factors through the constant term.
A longer truncation can fail to have square-zero kernel, as quantified by
`AdjoinRoot.ker_algHomOfDvd_X_pow_pow_eq_bot_iff`.

Truncations are also compatible with surjections `π : S → T` of coefficient algebras:
`AdjoinRoot.exists_algHomOfDvd_X_pow_eq_and_mapAlgHom_eq` shows that `S[X]/(Xⁿ)` maps onto the
fibre product `S[X]/(Xᵖ) ×_{T[X]/(Xᵖ)} T[X]/(Xⁿ)`.
-/

public section

open Polynomial

noncomputable section

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {p n : ℕ}

/-- A power of the truncation kernel vanishes as soon as its generating monomial has
degree at least the length of the source. The coefficients may be any commutative `R`-algebra. -/
theorem ker_algHomOfDvd_X_pow_pow_eq_bot {S : Type*} [CommRing S] [Algebra R S] (h : p ≤ n)
    {k : ℕ} (hk : n ≤ p * k) :
    RingHom.ker (algHomOfDvd R (S := S) _ _ (pow_dvd_pow X h) :
        AdjoinRoot (X ^ n : S[X]) →+* AdjoinRoot (X ^ p : S[X])) ^ k = ⊥ := by
  rw [ker_algHomOfDvd, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, ← map_pow,
    ← pow_mul, mk_eq_zero]
  exact pow_dvd_pow X hk

/-- Over a nonzero ring the bound on the nilpotence exponent is sharp. In particular
the kernel for `R[X]/(X³) → R[X]/(X)` is not square-zero. -/
theorem ker_algHomOfDvd_X_pow_pow_eq_bot_iff [Nontrivial R] (h : p ≤ n) (k : ℕ) :
    RingHom.ker (algHomOfDvd R (S := R) _ _ (pow_dvd_pow X h) :
        AdjoinRoot (X ^ n : R[X]) →+* AdjoinRoot (X ^ p : R[X])) ^ k = ⊥ ↔
      n ≤ p * k := by
  refine ⟨fun he ↦ ?_, ker_algHomOfDvd_X_pow_pow_eq_bot h⟩
  rw [ker_algHomOfDvd_X_pow h, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot,
    ← pow_mul, ← mk_X, ← map_pow] at he
  by_contra! hlt
  exact mk_ne_zero_of_natDegree_lt (monic_X_pow n) (monic_X_pow _).ne_zero
    (by simpa using hlt) he

/-- Truncation by a single order has square-zero kernel at every positive length. -/
theorem ker_algHomOfDvd_X_pow_succ_sq_eq_bot (p : ℕ) [NeZero p] :
    RingHom.ker (algHomOfDvd R (S := R) _ _ (pow_dvd_pow X p.le_succ) :
        AdjoinRoot (X ^ (p + 1) : R[X]) →+* AdjoinRoot (X ^ p : R[X])) ^ 2 = ⊥ :=
  ker_algHomOfDvd_X_pow_pow_eq_bot p.le_succ (by have := NeZero.ne p; omega)

/-- **Truncated polynomials over a fibre product**: for a surjection `π : S → T` and `p ≤ n`, a
truncated polynomial `x` of order `p` over `S` and a truncated polynomial `y` of order `n` over `T`
with the same image in `T[X]/(Xᵖ)` are the reduction modulo `Xᵖ` and the image under `π` of a
single truncated polynomial of order `n` over `S`. That is, `S[X]/(Xⁿ)` maps onto the fibre
product `S[X]/(Xᵖ) ×_{T[X]/(Xᵖ)} T[X]/(Xⁿ)`. -/
theorem exists_algHomOfDvd_X_pow_eq_and_mapAlgHom_eq {S T : Type*} [CommRing S] [Algebra R S]
    [CommRing T] [Algebra R T] {π : S →ₐ[R] T} (hπ : Function.Surjective π) (h : p ≤ n)
    (x : AdjoinRoot (X ^ p : S[X])) (y : AdjoinRoot (X ^ n : T[X]))
    (hxy : mapAlgHom π (X ^ p) (X ^ p) (by simp) x = algHomOfDvd R _ _ (pow_dvd_pow X h) y) :
    ∃ z : AdjoinRoot (X ^ n : S[X]),
      algHomOfDvd R _ _ (pow_dvd_pow X h) z = x ∧ mapAlgHom π (X ^ n) (X ^ n) (by simp) z = y := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  obtain ⟨g, rfl⟩ := mk_surjective y
  obtain ⟨g, rfl⟩ := Polynomial.map_surjective _ hπ g
  simp only [coe_mapAlgHom, map_mk, algHomOfDvd_mk, mk_eq_mk, AlgHom.toRingHom_eq_coe] at hxy
  obtain ⟨t, ht⟩ := hxy
  obtain ⟨s, rfl⟩ := Polynomial.map_surjective _ hπ t
  -- Correct `f` by a multiple of `Xᵖ` so that its image under `π` becomes the image of `g`.
  refine ⟨mk _ (f - X ^ p * s), ?_, ?_⟩
  · rw [algHomOfDvd_mk, mk_eq_mk]
    exact ⟨-s, by ring⟩
  · simp only [AlgHom.toRingHom_eq_coe] at ht
    simp only [coe_mapAlgHom, map_mk, AlgHom.toRingHom_eq_coe, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    congr 1
    linear_combination ht

variable (R)

/-- Multiplication by `Xᵖ` identifies the quotient of length `n - p` with the kernel of
truncation to length `p`. Any lift of the input to length `n` gives the same product. -/
def truncationKerEquiv (h : p ≤ n) :
    AdjoinRoot (X ^ (n - p) : R[X]) ≃ₗ[R]
      RingHom.ker (algHomOfDvd R (S := R) _ _ (pow_dvd_pow X h) :
        AdjoinRoot (X ^ n : R[X]) →+* AdjoinRoot (X ^ p : R[X])) :=
  let q := algHomOfDvd R (X ^ n : R[X]) (X ^ (n - p)) (pow_dvd_pow X (Nat.sub_le n p))
  let μ := ((LinearMap.mulLeft _ (root (X ^ n : R[X]) ^ p)).codRestrict
    (RingHom.ker (algHomOfDvd R (S := R) _ _ (pow_dvd_pow X h) :
        AdjoinRoot (X ^ n : R[X]) →+* AdjoinRoot (X ^ p : R[X]))) (fun x ↦ by
        rw [ker_algHomOfDvd_X_pow h, Ideal.mem_span_singleton]
        exact dvd_mul_right _ x)).restrictScalars R
  LinearMap.equivOfSurjectiveOfKerEq q.toLinearMap μ
    (algHomOfDvd_surjective R (pow_dvd_pow X (Nat.sub_le n p))) (by
      rintro ⟨x, hx⟩
      rw [ker_algHomOfDvd_X_pow h, Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      exact ⟨y, rfl⟩) (by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff]
      simp only [μ, LinearMap.restrictScalars_apply, LinearMap.codRestrict_apply,
        LinearMap.mulLeft_apply, ZeroMemClass.coe_zero, root_X_pow_pow_mul_eq_zero_iff,
        AlgHom.toLinearMap_apply]
      rw [← Ideal.mem_span_singleton, ← ker_algHomOfDvd_X_pow (Nat.sub_le n p)]
      exact RingHom.mem_ker.symm)

variable {R}

/-- The identification of the truncation kernel shifts a polynomial by `p` places. -/
@[simp]
theorem truncationKerEquiv_mk (h : p ≤ n) (f : R[X]) :
    (truncationKerEquiv R h (mk _ f) : AdjoinRoot (X ^ n : R[X])) =
      root _ ^ p * mk _ f := by
  dsimp only [truncationKerEquiv]
  rw [← algHomOfDvd_mk (R := R) (pow_dvd_pow X (Nat.sub_le n p)) f,
    ← AlgHom.toLinearMap_apply]
  -- The surjectivity proof is stated for the algebra map, before passing to `toLinearMap`.
  erw [LinearMap.equivOfSurjectiveOfKerEq_apply]
  rfl

/-- The inverse removes the factor `Xᵖ` and reduces the quotient modulo `Xⁿ⁻ᵖ`. -/
@[simp]
theorem truncationKerEquiv_symm_mk (h : p ≤ n) (f : R[X])
    (hf : root (X ^ n : R[X]) ^ p * mk _ f ∈ RingHom.ker
      (algHomOfDvd R (S := R) _ _ (pow_dvd_pow X h) :
        AdjoinRoot (X ^ n : R[X]) →+* AdjoinRoot (X ^ p : R[X]))) :
    (truncationKerEquiv R h).symm ⟨_, hf⟩ = mk _ f := by
  apply (truncationKerEquiv R h).symm_apply_eq.mpr
  exact Subtype.ext (truncationKerEquiv_mk h f).symm

variable (R)

/-- The basis of the kernel of reduction modulo `Xᵖ` consisting of the powers of the root
of degrees `p, …, n - 1`, including the empty basis for `p = n`. -/
def truncationKerBasis (h : p ≤ n) :
    Module.Basis (Fin (n - p)) R
      (RingHom.ker (algHomOfDvd R (S := R) _ _ (pow_dvd_pow X h) :
        AdjoinRoot (X ^ n : R[X]) →+* AdjoinRoot (X ^ p : R[X]))) := by
  classical
  -- In the zero ring the polynomial degree drops, but every index type gives a basis.
  exact if hR : Nontrivial R then
    (rootPowBasis (monic_X_pow (n - p)) (natDegree_X_pow _)).map (truncationKerEquiv R h)
  else
    have := not_nontrivial_iff_subsingleton.mp hR
    default

@[simp]
theorem truncationKerBasis_apply (h : p ≤ n) (i : Fin (n - p)) :
    (truncationKerBasis R h i : AdjoinRoot (X ^ n : R[X])) = root _ ^ (p + i.val) := by
  unfold truncationKerBasis
  split
  · rw [Module.Basis.map_apply, rootPowBasis_apply, ← mk_X, ← map_pow, truncationKerEquiv_mk,
      map_pow, mk_X, pow_add]
  · rename_i hR
    have := not_nontrivial_iff_subsingleton.mp hR
    have := Module.subsingleton R (AdjoinRoot (X ^ n : R[X]))
    exact Subsingleton.elim _ _

/-- The coordinates in the kernel basis are the coefficients from degree `p` onwards. -/
@[simp]
theorem truncationKerBasis_repr_mk (h : p ≤ n) (f : R[X])
    (hf : mk (X ^ n) f ∈ RingHom.ker (algHomOfDvd R (S := R) _ _ (pow_dvd_pow X h) :
        AdjoinRoot (X ^ n : R[X]) →+* AdjoinRoot (X ^ p : R[X]))) (i : Fin (n - p)) :
    (truncationKerBasis R h).repr ⟨_, hf⟩ i = f.coeff (p + i.val) := by
  let b := truncationKerBasis R h
  let c := b.repr ⟨_, hf⟩
  have he : mk (X ^ n) (∑ j, C (c j) * X ^ (p + j.val)) = mk (X ^ n) f := by
    simpa only [map_sum, map_mul, mk_C, map_pow, mk_X, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, c, b, truncationKerBasis_apply, Algebra.smul_def,
      algebraMap_eq] using congrArg Subtype.val (b.sum_repr ⟨_, hf⟩)
  simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_eq_val, c, b] using
    mk_X_pow_eq_mk_iff.mp he (p + i.val) (by omega)

variable (p)

/-- The new coefficient in a one-step truncation identifies its kernel with the base
ring, linearly over that ring. -/
def truncationKerSuccEquiv :
    R ≃ₗ[R] RingHom.ker (algHomOfDvd R (S := R) _ _ (pow_dvd_pow X p.le_succ) :
        AdjoinRoot (X ^ (p + 1) : R[X]) →+* AdjoinRoot (X ^ p : R[X])) :=
  (PowerSeries.jetOneAlgEquiv R).symm.toLinearEquiv.trans <|
    (algEquivOfEq R _ _ (by rw [Nat.succ_eq_add_one, Nat.add_sub_cancel_left])).toLinearEquiv.trans
      (truncationKerEquiv R p.le_succ)

variable {R p}

@[simp]
theorem truncationKerSuccEquiv_apply (p : ℕ) (r : R) :
    (truncationKerSuccEquiv R p r : AdjoinRoot (X ^ (p + 1) : R[X])) = r • root _ ^ p := by
  simp only [truncationKerSuccEquiv, LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply,
    PowerSeries.jetOneAlgEquiv_symm_apply, ← algebraMap_eq, AlgEquiv.commutes]
  rw [algebraMap_eq, ← mk_C, truncationKerEquiv_mk, mk_C, mul_comm, Algebra.smul_def,
    algebraMap_eq]

/-- The inverse of the one-step equivalence reads off the new coefficient. -/
@[simp]
theorem truncationKerSuccEquiv_symm_mk (p : ℕ) (f : R[X])
    (hf : mk (X ^ (p + 1)) f ∈ RingHom.ker (algHomOfDvd R (S := R) _ _ (pow_dvd_pow X p.le_succ) :
        AdjoinRoot (X ^ (p + 1) : R[X]) →+* AdjoinRoot (X ^ p : R[X]))) :
    (truncationKerSuccEquiv R p).symm ⟨_, hf⟩ = f.coeff p := by
  let r := (truncationKerSuccEquiv R p).symm ⟨_, hf⟩
  have he : mk (X ^ (p + 1)) (C r * X ^ p) = mk (X ^ (p + 1)) f := by
    simpa only [map_mul, mk_C, map_pow, mk_X, r, truncationKerSuccEquiv_apply,
      Algebra.smul_def, algebraMap_eq] using
      congrArg Subtype.val ((truncationKerSuccEquiv R p).apply_symm_apply ⟨_, hf⟩)
  simpa [coeff_C_mul_X_pow] using mk_X_pow_eq_mk_iff.mp he p p.lt_succ_self

/-- On the kernel of one-step truncation every truncated polynomial acts by its constant
term. This gives the scalar action on differences of lifts of a jet. -/
theorem mul_eq_jetConstantCoeff_smul_of_mem_ker
    (x : AdjoinRoot (X ^ (p + 1) : R[X])) {y : AdjoinRoot (X ^ (p + 1) : R[X])}
    (hy : y ∈ RingHom.ker (algHomOfDvd R (S := R) _ _ (pow_dvd_pow X p.le_succ) :
        AdjoinRoot (X ^ (p + 1) : R[X]) →+* AdjoinRoot (X ^ p : R[X]))) :
    x * y = PowerSeries.jetConstantCoeff R p x • y := by
  rw [ker_algHomOfDvd_X_pow p.le_succ, Ideal.mem_span_singleton] at hy
  obtain ⟨z, rfl⟩ := hy
  rw [Algebra.smul_def, ← sub_eq_zero, ← sub_mul, ← mul_assoc]
  suffices (x - algebraMap R _ (PowerSeries.jetConstantCoeff R p x)) * root _ ^ p = 0 by
    rw [this, zero_mul]
  rw [mul_comm, root_X_pow_pow_mul_eq_zero_iff, Nat.add_sub_cancel_left, pow_one,
    ← Ideal.mem_span_singleton, ← PowerSeries.ker_jetConstantCoeff, RingHom.mem_ker]
  simp [algebraMap_eq]

end AdjoinRoot
