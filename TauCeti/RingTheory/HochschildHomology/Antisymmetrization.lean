/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import TauCeti.RingTheory.HochschildHomology.Commutative
public import TauCeti.RingTheory.HochschildHomology.Functoriality
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Fin
import TauCeti.RingTheory.CyclicCohomology.Cochain

/-!
# Antisymmetrized Hochschild chains

For a commutative `k`-algebra `R`, the antisymmetrized Hochschild chain of `r₀; r₁, …, rₙ` is

`Alt(r₀; r₁, …, rₙ) = ∑_σ sgn(σ) r₀ ⊗ r_σ(1) ⊗ ⋯ ⊗ r_σ(n)`

in `Cₙ(R, R) = R ⊗[k] R^{⊗n}`. This file proves the two facts which make `Alt` descend to a map from
the differential `n`-forms of `R` to the Hochschild homology `HHₙ(R, R)`, with no hypothesis on
`k` or `R`: the chain `Alt(r₀; r₁, …, rₙ)` is a cycle, and in each of its last `n` arguments it
satisfies the Leibniz rule up to a Hochschild boundary.

The first is a case of a formula valid with coefficients in any bimodule `M`: for a commutative
algebra the inner faces of `b(Alt(m; a₀, …, aₙ))` cancel in pairs, and the two outer faces leave
`∑ⱼ (-1)ʲ Alt(m aⱼ - aⱼ m; a₀, …, âⱼ, …, aₙ)`, which vanishes when `M = R`. For the second,
expanding the signed sum along its first entry writes `Alt(r₀; x, r₁, …, rₙ)` as the insertion of
`x` into `Alt(r₀; r₁, …, rₙ)`, with alternating signs, at all positions, and for a commutative
algebra signed insertion anticommutes with the Hochschild boundary
(`TauCeti.sum_sum_neg_one_pow_zsmul_hochschildFace_insertNth`).

## Main definitions

* `TauCeti.antisymmetrizedHochschildChain`: the antisymmetrized chain, for any algebra and any
  module of coefficients.
* `TauCeti.hochschildSignedInsertion`: the signed sum of the insertions of an element at all
  positions of a chain, for any algebra and any module of coefficients.
* `TauCeti.hochschildCommAntisymmetrizedCycle`: the antisymmetrized chain of a commutative algebra
  as a cycle of the Hochschild chain complex of `R`-modules.

## Main results

* `TauCeti.hochschildBoundary_antisymmetrizedHochschildChain_eq_sum`: the Hochschild boundary of an
  antisymmetrized chain of a commutative algebra, with coefficients in any bimodule.
* `TauCeti.hochschildBoundary_antisymmetrizedHochschildChain`: antisymmetrized chains are cycles.
* `TauCeti.antisymmetrizedHochschildChain_update_mul_sub_mem_range`: the Leibniz rule up to a
  boundary.
* `TauCeti.hochschildBoundary_hochschildSignedInsertion`: signed insertion anticommutes with the
  Hochschild boundary of a commutative algebra.
* `TauCeti.antisymmetrizedHochschildChain_cons`, `TauCeti.antisymmetrizedHochschildChain_snoc`:
  expansion of an antisymmetrized chain along its first and its last entry, by signed insertion.
* `hochschildCommHomologyRestrictScalarsIso_hom_homologyπ_hochschildCommAntisymmetrizedCycle_zero`:
  the antisymmetrized class of degree zero with coefficient `r₀` is the class of `r₀`.

## References

* J.-L. Loday, *Cyclic Homology*, §1.3.
* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §9.2.
-/

public section

open CategoryTheory Function MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

section Chains

variable (k A M : Type u) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]

/-- The antisymmetrized Hochschild chain `∑_σ sgn(σ) m ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n)` with coefficient
`m`, as a `k`-alternating map of `(a₁, …, aₙ)`. -/
noncomputable def antisymmetrizedHochschildChain (n : ℕ) (m : M) :
    A [⋀^Fin n]→ₗ[k] hochschildChains k A M n :=
  (TensorProduct.mk k M (⨂[k]^n A) m).compAlternatingMap (MultilinearMap.alternatization (tprod k))

variable {k A M}

/-- The antisymmetrized chain is the signed sum over all orders of its entries. -/
theorem antisymmetrizedHochschildChain_apply {n : ℕ} (m : M) (a : Fin n → A) :
    antisymmetrizedHochschildChain k A M n m a =
      ∑ σ : Equiv.Perm (Fin n), σ.sign • m ⊗ₜ[k] tprod k (a ∘ σ) := by
  simp [antisymmetrizedHochschildChain, MultilinearMap.alternatization_apply, Units.smul_def,
    Function.comp_def]

/-- In degrees zero and one there is only one order of the entries, and the antisymmetrized chain
is the pure tensor. -/
theorem antisymmetrizedHochschildChain_of_le_one {n : ℕ} (hn : n ≤ 1) (m : M) (a : Fin n → A) :
    antisymmetrizedHochschildChain k A M n m a = m ⊗ₜ tprod k a := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  rw [antisymmetrizedHochschildChain_apply, Fintype.sum_unique]
  simp [Subsingleton.elim (default : Equiv.Perm (Fin n)) 1]

/-- The map of Hochschild chains induced by a ring homomorphism `φ : A → A'` over a homomorphism
`σ : k → k'` of the ground rings and a `σ`-semilinear map `f` of the coefficients sends the
antisymmetrized chain of `m; a₁, …, aₙ` to that of `f m; φ a₁, …, φ aₙ`. -/
@[simp]
theorem hochschildChainsSemilinearMap_antisymmetrizedHochschildChain {k' A' M' : Type u}
    [CommRing k'] [Ring A'] [Algebra k' A'] [AddCommGroup M'] [Module k' M'] (σ : k →+* k')
    (φ : A →+* A') (hφ : φ.comp (algebraMap k A) = (algebraMap k' A').comp σ) (f : M →ₛₗ[σ] M')
    {n : ℕ} (m : M) (a : Fin n → A) :
    hochschildChainsSemilinearMap σ φ hφ f n (antisymmetrizedHochschildChain k A M n m a) =
      antisymmetrizedHochschildChain k' A' M' n (f m) (φ ∘ a) := by
  simp [antisymmetrizedHochschildChain_apply, Units.smul_def, Function.comp_assoc]

/-- The map of Hochschild chains induced by an algebra homomorphism `φ` and a map `f` of the
coefficients sends the antisymmetrized chain of `m; a₁, …, aₙ` to that of
`f m; φ a₁, …, φ aₙ`. -/
@[simp]
theorem hochschildChainsMap_antisymmetrizedHochschildChain {B N : Type u} [Ring B] [Algebra k B]
    [AddCommGroup N] [Module k N] (φ : A →ₐ[k] B) (f : M →ₗ[k] N) {n : ℕ} (m : M)
    (a : Fin n → A) :
    hochschildChainsMap φ f n (antisymmetrizedHochschildChain k A M n m a) =
      antisymmetrizedHochschildChain k B N n (f m) (φ ∘ a) := by
  rw [← hochschildChainsSemilinearMap_id_eq_hochschildChainsMap φ f φ.comp_algebraMap,
    hochschildChainsSemilinearMap_antisymmetrizedHochschildChain, AlgHom.coe_toRingHom]

/-- Antisymmetrized chains are linear in the coefficient, for the action of the algebra on chains
through the coefficients. -/
@[simp]
theorem smul_antisymmetrizedHochschildChain [Module A M] [IsScalarTower k A M] {n : ℕ} (b : A)
    (m : M) (a : Fin n → A) :
    b • antisymmetrizedHochschildChain k A M n m a =
      antisymmetrizedHochschildChain k A M n (b • m) a := by
  simp [antisymmetrizedHochschildChain, TensorProduct.smul_tmul']

/-- The antisymmetrized chain with coefficient zero vanishes. -/
@[simp]
theorem antisymmetrizedHochschildChain_zero {n : ℕ} (a : Fin n → A) :
    antisymmetrizedHochschildChain k A M n 0 a = 0 := by
  simp [antisymmetrizedHochschildChain]

/-- Antisymmetrized chains are additive in the coefficient. -/
@[simp]
theorem antisymmetrizedHochschildChain_add {n : ℕ} (m m' : M) (a : Fin n → A) :
    antisymmetrizedHochschildChain k A M n (m + m') a =
      antisymmetrizedHochschildChain k A M n m a + antisymmetrizedHochschildChain k A M n m' a := by
  simp [antisymmetrizedHochschildChain]

/-- Antisymmetrized chains commute with negating the coefficient. -/
@[simp]
theorem antisymmetrizedHochschildChain_neg {n : ℕ} (m : M) (a : Fin n → A) :
    antisymmetrizedHochschildChain k A M n (-m) a =
      -antisymmetrizedHochschildChain k A M n m a := by
  simp [antisymmetrizedHochschildChain]

/-- Antisymmetrized chains are additive in the coefficient: the difference of coefficients. -/
@[simp]
theorem antisymmetrizedHochschildChain_sub {n : ℕ} (m m' : M) (a : Fin n → A) :
    antisymmetrizedHochschildChain k A M n (m - m') a =
      antisymmetrizedHochschildChain k A M n m a - antisymmetrizedHochschildChain k A M n m' a := by
  simp [antisymmetrizedHochschildChain]

variable (k A M) in
/-- The `k`-linear map `m ⊗ a₁ ⊗ ⋯ ⊗ aₙ ↦ ∑ₚ (-1)ᵖ m ⊗ a₁ ⊗ ⋯ ⊗ x ⊗ ⋯ ⊗ aₙ`, with `x` inserted at
position `p`. -/
noncomputable def hochschildSignedInsertion (n : ℕ) (x : A) :
    hochschildChains k A M n →ₗ[k] hochschildChains k A M (n + 1) :=
  (∑ p : Fin (n + 1), (-1 : ℤ) ^ p.val • PiTensorProduct.insertNth k (fun _ ↦ A) p x).lTensor M

/-- The value of signed insertion on a pure tensor. -/
theorem hochschildSignedInsertion_tmul_tprod {n : ℕ} (x : A) (m : M) (a : Fin n → A) :
    hochschildSignedInsertion k A M n x (m ⊗ₜ tprod k a) =
      ∑ p : Fin (n + 1), (-1 : ℤ) ^ p.val •
        m ⊗ₜ[k] tprod k (p.insertNth (α := fun _ ↦ A) x a) := by
  rw [hochschildSignedInsertion, LinearMap.lTensor_tmul, LinearMap.sum_apply,
    TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases neg_one_pow_eq_or ℤ p.val with h | h <;> simp [h, TensorProduct.tmul_neg]

/-- Signed insertion commutes with the action of the algebra on chains through the coefficients. -/
@[simp]
theorem hochschildSignedInsertion_smul [Module A M] [IsScalarTower k A M] {n : ℕ} (x b : A)
    (c : hochschildChains k A M n) :
    hochschildSignedInsertion k A M n x (b • c) = b • hochschildSignedInsertion k A M n x c :=
  (TensorProduct.AlgebraTensorModule.lTensor A M _).map_smul b c

/-- The antisymmetrized chain with first entry `x` is the signed insertion of `x` into the
antisymmetrized chain of the remaining entries. -/
theorem antisymmetrizedHochschildChain_cons {n : ℕ} (m : M) (x : A) (a : Fin n → A) :
    antisymmetrizedHochschildChain k A M (n + 1) m (Fin.cons x a) =
      hochschildSignedInsertion k A M n x (antisymmetrizedHochschildChain k A M n m a) := by
  rw [antisymmetrizedHochschildChain_apply, antisymmetrizedHochschildChain_apply, map_sum,
    sum_sign_smul_cons_comp_eq_sum_insertNth (fun u ↦ m ⊗ₜ[k] tprod k u) x a]
  simp only [Units.smul_def, map_zsmul, hochschildSignedInsertion_tmul_tprod]
  simp_rw [← Finset.sum_zsmul, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The antisymmetrized chain with last entry `x` is, up to the sign `(-1)ⁿ`, the signed insertion
of `x` into the antisymmetrized chain of the remaining entries. -/
theorem antisymmetrizedHochschildChain_snoc {n : ℕ} (m : M) (x : A) (a : Fin n → A) :
    antisymmetrizedHochschildChain k A M (n + 1) m (Fin.snoc a x) =
      (-1 : ℤ) ^ n •
        hochschildSignedInsertion k A M n x (antisymmetrizedHochschildChain k A M n m a) := by
  rw [← Fin.insertNth_last', AlternatingMap.map_insertNth_of_semiring, Fin.val_last,
    Matrix.vecCons, antisymmetrizedHochschildChain_cons]

end Chains

section Boundary

variable {k R M : Type u} [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]
  [Module R M] [Module Rᵐᵒᵖ M] [IsScalarTower k R M] [IsScalarTower k Rᵐᵒᵖ M]

/-- **The Hochschild boundary of an antisymmetrized chain** of a commutative algebra, with
coefficients in any bimodule `M`: the faces inside the tensor cancel in pairs, and the two outer
faces leave

`b(Alt(m; a₀, …, aₙ)) = ∑ⱼ (-1)ʲ Alt(m aⱼ - aⱼ m; a₀, …, âⱼ, …, aₙ)`.

For a symmetric bimodule such as `R` itself the right-hand side vanishes
(`TauCeti.hochschildBoundary_antisymmetrizedHochschildChain`); for the two-sided bar construction
this is the compatibility of the antisymmetrization with the Koszul differential. -/
theorem hochschildBoundary_antisymmetrizedHochschildChain_eq_sum (n : ℕ) (m : M)
    (a : Fin (n + 1) → R) :
    hochschildBoundary k R M n (antisymmetrizedHochschildChain k R M (n + 1) m a) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        antisymmetrizedHochschildChain k R M n (op (a j) • m - a j • m) (j.removeNth a) := by
  -- The first face is expanded along the entry moved to the front.
  have h₁ : ∑ σ : Equiv.Perm (Fin (n + 1)), σ.sign •
      (op ((a ∘ σ) 0) • m) ⊗ₜ[k] tprod k (Fin.tail (a ∘ σ)) =
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
          antisymmetrizedHochschildChain k R M n (op (a j) • m) (j.removeNth a) := by
    rw [sum_sign_smul_comp_eq_sum_cons_removeNth
      (fun w ↦ (op (w 0) • m) ⊗ₜ[k] tprod k (Fin.tail w)) a]
    simp [antisymmetrizedHochschildChain_apply]
  -- The inner faces cancel in pairs: exchanging the two entries they multiply fixes them.
  have h₂ (j : Fin n) : ∑ σ : Equiv.Perm (Fin (n + 1)), σ.sign •
      m ⊗ₜ[k] tprod k (Fin.contractNth j.castSucc (· * ·) (a ∘ σ)) = 0 :=
    sum_sign_smul_eq_zero_of_mul_swap _ j.castSucc j.succ Fin.castSucc_lt_succ.ne fun σ ↦ by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc,
        Fin.contractNth_castSucc_comp_swap (· * ·) j (a ∘ σ) (mul_comm _ _)]
  -- The last face is expanded along the entry moved to the back.
  have h₃ : ∑ σ : Equiv.Perm (Fin (n + 1)), σ.sign •
      ((a ∘ σ) (Fin.last n) • m) ⊗ₜ[k] tprod k (Fin.init (a ∘ σ)) =
        (-1 : ℤ) ^ n • ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
          antisymmetrizedHochschildChain k R M n (a j • m) (j.removeNth a) := by
    rw [sum_sign_smul_comp_eq_sum_insertNth_removeNth
      (fun w ↦ (w (Fin.last n) • m) ⊗ₜ[k] tprod k (Fin.init w)) a (Fin.last n)]
    simp [antisymmetrizedHochschildChain_apply, Fin.insertNth_last']
  calc hochschildBoundary k R M n (antisymmetrizedHochschildChain k R M (n + 1) m a)
      = ∑ σ : Equiv.Perm (Fin (n + 1)), σ.sign •
            (op ((a ∘ σ) 0) • m) ⊗ₜ[k] tprod k (Fin.tail (a ∘ σ)) +
          ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • ∑ σ : Equiv.Perm (Fin (n + 1)), σ.sign •
            m ⊗ₜ[k] tprod k (Fin.contractNth j.castSucc (· * ·) (a ∘ σ)) +
          (-1 : ℤ) ^ (n + 1) • ∑ σ : Equiv.Perm (Fin (n + 1)), σ.sign •
            ((a ∘ σ) (Fin.last n) • m) ⊗ₜ[k] tprod k (Fin.init (a ∘ σ)) := by
        rw [antisymmetrizedHochschildChain_apply, map_sum]
        simp only [map_zsmul_unit, hochschildBoundary_tmul_tprod, smul_add,
          Finset.sum_add_distrib, Finset.smul_sum]
        rw [Finset.sum_comm (s := Finset.univ (α := Equiv.Perm (Fin (n + 1))))]
        simp only [smul_comm (Equiv.Perm.sign _) ((-1 : ℤ) ^ _)]
    _ = _ := by
        simp only [h₁, h₂, h₃, smul_zero, Finset.sum_const_zero, add_zero, smul_smul, pow_succ,
          ← mul_pow, mul_neg, mul_one, neg_mul, neg_neg, one_pow, neg_smul, one_smul,
          ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← smul_sub,
          antisymmetrizedHochschildChain_sub]

end Boundary

section Commutative

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- Signed insertion anticommutes with the Hochschild boundary of a commutative algebra. -/
theorem hochschildBoundary_hochschildSignedInsertion {n : ℕ} (x : R)
    (c : hochschildChains k R R (n + 1)) :
    hochschildBoundary k R R (n + 1) (hochschildSignedInsertion k R R (n + 1) x c) =
      -hochschildSignedInsertion k R R n x (hochschildBoundary k R R n c) := by
  suffices h : hochschildBoundary k R R (n + 1) ∘ₗ hochschildSignedInsertion k R R (n + 1) x =
      -(hochschildSignedInsertion k R R n x ∘ₗ hochschildBoundary k R R n) from
    LinearMap.congr_fun h c
  refine hochschildChains_hom_ext fun r₀ a ↦ ?_
  -- Both sides are signed sums of the values of `w ↦ w₀ ⊗ w₁ ⊗ ⋯` on faces of insertions.
  have h := sum_sum_neg_one_pow_zsmul_hochschildFace_insertNth
    (fun w : Fin (n + 2) → R ↦ w 0 ⊗ₜ[k] tprod k (Fin.tail w)) x (Fin.cons r₀ a)
  have hg (q : Fin (n + 1)) (w : Fin (n + 1) → R) :
      (q.succ.insertNth x w : Fin (n + 2) → R) 0 ⊗ₜ[k]
          tprod k (Fin.tail (q.succ.insertNth x w : Fin (n + 2) → R)) =
        w 0 ⊗ₜ[k] tprod k (q.insertNth x (Fin.tail w)) := by
    rw [← Fin.cons_self_tail w, Fin.insertNth_succ_cons]
    simp only [Fin.cons_zero, Fin.tail_cons]
  simpa only [LinearMap.comp_apply, LinearMap.neg_apply, hochschildSignedInsertion_tmul_tprod,
    hochschildBoundary_self_tmul_tprod, map_sum, map_zsmul, Fin.insertNth_succ_cons, hg] using h

/-- **Antisymmetrized Hochschild chains are cycles**: for a commutative algebra,
`b(∑_σ sgn(σ) r₀ ⊗ r_σ(1) ⊗ ⋯ ⊗ r_σ(n)) = 0`. -/
@[simp]
theorem hochschildBoundary_antisymmetrizedHochschildChain (n : ℕ) (r₀ : R) (a : Fin (n + 1) → R) :
    hochschildBoundary k R R n (antisymmetrizedHochschildChain k R R (n + 1) r₀ a) = 0 := by
  rw [hochschildBoundary_antisymmetrizedHochschildChain_eq_sum]
  simp [mul_comm, antisymmetrizedHochschildChain_apply]

/-- Exchanging the first two entries of an antisymmetrized chain, of which the first is `z`, changes
its sign and moves `z` to the second position. -/
private theorem antisymmetrizedHochschildChain_update_zero {n : ℕ} (r₀ z : R)
    (a : Fin (n + 2) → R) :
    antisymmetrizedHochschildChain k R R (n + 2) r₀ (update a 0 z) =
      -antisymmetrizedHochschildChain k R R (n + 2) r₀
        (update (a ∘ Equiv.swap 0 1) (Fin.succ 0) z) := by
  rw [← AlternatingMap.map_swap _ _ (i := 0) (j := 1) (by simp), update_comp_equiv, comp_assoc,
    ← Equiv.Perm.coe_mul, Equiv.swap_mul_self, Equiv.Perm.coe_one, comp_id, Equiv.symm_swap,
    Fin.succ_zero_eq_one, Equiv.swap_apply_right]

/-- **The Leibniz rule up to a boundary**: for a commutative algebra, the defect
`Alt(r₀; …, x y, …) - x Alt(r₀; …, y, …) - y Alt(r₀; …, x, …)` of the antisymmetrized Hochschild
chain is a Hochschild boundary. -/
theorem antisymmetrizedHochschildChain_update_mul_sub_mem_range {n : ℕ} (r₀ x y : R)
    (a : Fin n → R) (i : Fin n) :
    antisymmetrizedHochschildChain k R R n r₀ (update a i (x * y)) -
        x • antisymmetrizedHochschildChain k R R n r₀ (update a i y) -
        y • antisymmetrizedHochschildChain k R R n r₀ (update a i x) ∈
      LinearMap.range (hochschildBoundary k R R n) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    -- In a slot other than the first, the defect is the signed insertion of the first entry into
    -- a defect of smaller degree, and signed insertion preserves boundaries.
    have hsucc (a : Fin (n + 1) → R) (j : Fin n) :
        antisymmetrizedHochschildChain k R R (n + 1) r₀ (update a j.succ (x * y)) -
            x • antisymmetrizedHochschildChain k R R (n + 1) r₀ (update a j.succ y) -
            y • antisymmetrizedHochschildChain k R R (n + 1) r₀ (update a j.succ x) ∈
          LinearMap.range (hochschildBoundary k R R (n + 1)) := by
      obtain ⟨c, hc⟩ := ih (Fin.tail a) j
      refine ⟨-hochschildSignedInsertion k R R (n + 1) (a 0) c, ?_⟩
      rw [map_neg, hochschildBoundary_hochschildSignedInsertion, neg_neg, hc]
      simp only [map_sub, hochschildSignedInsertion_smul, ← antisymmetrizedHochschildChain_cons,
        Fin.cons_update, Fin.cons_self_tail]
    induction i using Fin.cases with
    | succ j => exact hsucc a j
    | zero =>
      cases n with
      | zero =>
        -- In degree one the defect is the boundary of `-r₀ ⊗ x ⊗ y`.
        have hu (z : R) : update a 0 z = ![z] := by ext j; fin_cases j; simp
        refine ⟨-(r₀ ⊗ₜ tprod k ![x, y]),
          (map_neg _ _).trans ((congrArg _ (hochschildBoundary_one_tmul_tprod r₀ x y)).trans ?_)⟩
        simp only [hu, antisymmetrizedHochschildChain_of_le_one le_rfl, op_smul_eq_smul,
          TensorProduct.smul_tmul']
        abel
      | succ n =>
        -- Exchanging the first two entries changes the sign of all three chains.
        have h := neg_mem (hsucc (a ∘ Equiv.swap 0 1) 0)
        simp only [antisymmetrizedHochschildChain_update_zero r₀ _ a]
        convert h using 1
        simp only [smul_neg]
        abel

variable (k) in
/-- The antisymmetrized Hochschild chain `∑_σ sgn(σ) r₀ ⊗ r_σ(1) ⊗ ⋯ ⊗ r_σ(n)` of a commutative
algebra, as a cycle of the Hochschild chain complex of `R`-modules. -/
noncomputable def hochschildCommAntisymmetrizedCycle {n : ℕ} (r₀ : R) (a : Fin n → R) :
    (hochschildCommChainComplex k R R).cycles n :=
  (hochschildCommChainComplex k R R).moduleCatCyclesMk
    (antisymmetrizedHochschildChain k R R n r₀ a) _ rfl <| by
      cases n with
      | zero => rw [HomologicalComplex.shape _ _ _ (by simp)]; rfl
      | succ n =>
        rw [ChainComplex.next_nat_succ]
        -- The two sides live in `(hochschildCommChainComplex k R R).X n` and in
        -- `hochschildChains k R R n`, which agree by unfolding, hence `exact` and not `rw`.
        exact (hochschildCommChainComplex_d_apply n _).trans
          (hochschildBoundary_antisymmetrizedHochschildChain n r₀ a)

/-- The underlying chain of `hochschildCommAntisymmetrizedCycle k r₀ a` is the antisymmetrized
chain. -/
@[simp]
theorem iCycles_hochschildCommAntisymmetrizedCycle {n : ℕ} (r₀ : R) (a : Fin n → R) :
    (hochschildCommChainComplex k R R).iCycles n (hochschildCommAntisymmetrizedCycle k r₀ a) =
      antisymmetrizedHochschildChain k R R n r₀ a :=
  HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _

/-- The action of `r` on a cycle is the action of `r` on the coefficient. -/
theorem smul_hochschildCommAntisymmetrizedCycle {n : ℕ} (r r₀ : R) (a : Fin n → R) :
    r • hochschildCommAntisymmetrizedCycle k r₀ a =
      hochschildCommAntisymmetrizedCycle k (r * r₀) a := by
  refine HomologicalComplex.moduleCat_iCycles_injective _ _ ?_
  rw [map_smul, iCycles_hochschildCommAntisymmetrizedCycle,
    iCycles_hochschildCommAntisymmetrizedCycle]
  exact smul_antisymmetrizedHochschildChain r r₀ a

/-- **The Leibniz rule for antisymmetrized classes** in every argument after the coefficient. -/
theorem homologyπ_hochschildCommAntisymmetrizedCycle_update_mul {n : ℕ} (r₀ x y : R)
    (a : Fin n → R) (i : Fin n) :
    (hochschildCommChainComplex k R R).homologyπ n
        (hochschildCommAntisymmetrizedCycle k r₀ (update a i (x * y))) =
      x • (hochschildCommChainComplex k R R).homologyπ n
          (hochschildCommAntisymmetrizedCycle k r₀ (update a i y)) +
        y • (hochschildCommChainComplex k R R).homologyπ n
          (hochschildCommAntisymmetrizedCycle k r₀ (update a i x)) := by
  rw [← map_smul, ← map_smul, ← map_add,
    (hochschildCommChainComplex k R R).moduleCat_homologyπ_eq_iff (ChainComplex.prev ℕ n)]
  obtain ⟨c, hc⟩ := antisymmetrizedHochschildChain_update_mul_sub_mem_range (k := k) r₀ x y a i
  refine ⟨c, ?_⟩
  rw [hochschildCommChainComplex_d_apply, hc, map_add, map_smul, map_smul,
    iCycles_hochschildCommAntisymmetrizedCycle, iCycles_hochschildCommAntisymmetrizedCycle,
    iCycles_hochschildCommAntisymmetrizedCycle]
  exact sub_sub _ _ _

/-- **The antisymmetrized class of degree zero** with coefficient `r₀` is the class of `r₀`, in
Hochschild homology over `k`. -/
@[simp]
theorem
    hochschildCommHomologyRestrictScalarsIso_hom_homologyπ_hochschildCommAntisymmetrizedCycle_zero
    (r₀ : R) (a : Fin 0 → R) :
    (hochschildCommHomologyRestrictScalarsIso k R R 0).hom
        ((hochschildCommChainComplex k R R).homologyπ 0
          (hochschildCommAntisymmetrizedCycle k r₀ a)) = hochschildHomologyZeroMk k R R r₀ := by
  rw [hochschildHomologyZeroMk_apply]
  refine hochschildCommHomologyRestrictScalarsIso_hom_homologyπ _ _ ?_
  rw [iCycles_hochschildCommAntisymmetrizedCycle,
    antisymmetrizedHochschildChain_of_le_one zero_le_one]
  -- not rewrites, since the terms of the complexes are the modules of chains only by definition
  exact (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _).trans
    ((hochschildChainsZeroEquiv_symm_apply r₀).trans
      (congrArg (fun c : Fin 0 → R ↦ r₀ ⊗ₜ[k] tprod k c) (Subsingleton.elim _ _)))

/-- In degree one the antisymmetrized cycle is the cycle `r₀ ⊗ r`. -/
theorem hochschildCommAntisymmetrizedCycle_one (r₀ : R) (a : Fin 1 → R) :
    hochschildCommAntisymmetrizedCycle k r₀ a = hochschildCommTmulCycle k r₀ (a 0) := by
  have ha : a = ![a 0] := by
    ext j
    fin_cases j
    rfl
  refine HomologicalComplex.moduleCat_iCycles_injective _ _ ?_
  rw [iCycles_hochschildCommAntisymmetrizedCycle, iCycles_hochschildCommTmulCycle,
    antisymmetrizedHochschildChain_of_le_one le_rfl]
  exact congrArg (fun b ↦ r₀ ⊗ₜ[k] tprod k b) ha

end Commutative

end TauCeti
