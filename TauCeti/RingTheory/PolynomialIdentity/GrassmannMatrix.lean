/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import TauCeti.RingTheory.PolynomialIdentity.StandardPolynomial
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Data.Fintype.Sort
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# The Grassmann matrix of a family of matrices

Let `x : Fin m → Matrix n n C` be a family of `m` square matrices over a commutative ring `C`,
and let `ε₀, …, ε_{m-1}` be the standard generators `ExteriorAlgebra.ι C (Pi.single i 1)` of the
exterior algebra `E` of `C^m`. The *Grassmann matrix* of `x` (`TauCeti.grassmannMatrix`) is the
square matrix `G = ∑ᵢ xᵢ εᵢ` over `E`, where `xᵢ` is mapped entrywise into `E` and `εᵢ` acts as a
scalar matrix.

The powers of `G` are governed by the standard polynomials (`TauCeti.grassmannMatrix_pow`):
`Gᵏ = ∑_s S_k(x ∘ s.orderEmbOfFin _) ε_s`, the sum over the `k`-element subsets `s` of `Fin m`,
where `x ∘ s.orderEmbOfFin _` lists the matrices indexed by `s` in increasing order and `ε_s` is
the product of the `εᵢ`, `i ∈ s`, in increasing order. Indeed, the scalar matrices `εᵢ` commute
with the matrices with entries in `C`, so `Gᵏ` is the sum over all words `w` of length `k` of
`x_{w 0} ⋯ x_{w (k-1)} ε_{w 0} ⋯ ε_{w (k-1)}`. The product of the `ε`'s vanishes unless `w` is
injective, and an injective word is the increasing enumeration of a subset `s` reordered by a
permutation `σ`, which changes `ε_s` by the sign of `σ`.

The products `ε_s` form a basis of `E`, so `Gᵏ = 0` exactly when `S_k` vanishes at every choice of
`k` of the matrices in increasing order (`TauCeti.grassmannMatrix_pow_eq_zero_iff`).

Consequently `Gᵏ = 0` for `k > m` (`TauCeti.grassmannMatrix_pow_eq_zero_of_lt`),
`Gᵐ = S_m(x) ε₀ ⋯ ε_{m-1}` (`TauCeti.grassmannMatrix_pow_self`), which vanishes exactly when
`S_m(x)` does (`TauCeti.grassmannMatrix_pow_self_eq_zero_iff`), the entries of `Gᵏ` lie in the
`k`-th exterior power (`TauCeti.grassmannMatrix_pow_apply_mem_exteriorPower`), hence in the center
of `E` when `k` is even (`TauCeti.grassmannMatrix_pow_apply_mem_center`). The trace of `Gᵏ` is
`∑_s trace(S_k(x ∘ s.orderEmbOfFin _)) ε_s` (`TauCeti.trace_grassmannMatrix_pow`), and, since the
standard polynomials of positive even degree are traceless, the even powers of `G` have trace zero
(`TauCeti.trace_grassmannMatrix_pow_two_mul_eq_zero`). These are the ingredients of Rosset's
proof of the Amitsur–Levitzki theorem: for `m = 2n` and `n × n` matrices, `G²` is a matrix over
the commutative center of `E` whose powers are traceless, and when `n!` is a non-zero-divisor
this forces `G^{2n} = S_{2n}(x) ε₀ ⋯ ε_{2n-1}` to vanish.

## References

* C. Procesi, *On the theorem of Amitsur–Levitzki*, arXiv:1308.2421, Proposition 2.1, p. 2.
* R. Bezrukavnikov, *Noncommutative algebra*, lecture notes, MIT 18.706, Spring 2023,
  Lecture 23, §23.1.
* S. Rosset, *A new proof of the Amitsur–Levitski identity*, Israel J. Math. 23 (1976), 187–188.
-/

public section

open Equiv FreeAlgebra

namespace TauCeti

variable {C : Type*} [CommRing C] {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}

/-- The *Grassmann matrix* `∑ᵢ xᵢ εᵢ` of a family `x` of `m` square matrices over `C`, a square
matrix over the exterior algebra of `C^m`: each `xᵢ` is mapped entrywise into the exterior
algebra, and the standard generator `εᵢ = ExteriorAlgebra.ι C (Pi.single i 1)` acts as a scalar
matrix. -/
noncomputable def grassmannMatrix (x : Fin m → Matrix n n C) :
    Matrix n n (ExteriorAlgebra C (Fin m → C)) :=
  ∑ i, (x i).map (algebraMap C (ExteriorAlgebra C (Fin m → C))) *
    Matrix.scalar n (ExteriorAlgebra.ι C (Pi.single i 1 : Fin m → C))

/-- Unfolding `TauCeti.grassmannMatrix`. -/
theorem grassmannMatrix_def (x : Fin m → Matrix n n C) :
    grassmannMatrix x = ∑ i, (x i).map (algebraMap C (ExteriorAlgebra C (Fin m → C))) *
      Matrix.scalar n (ExteriorAlgebra.ι C (Pi.single i 1 : Fin m → C)) :=
  (rfl)

/-- The entries of the Grassmann matrix: the `(a, b)` entry of `∑ᵢ xᵢ εᵢ` is `∑ᵢ (xᵢ)_{a b} εᵢ`. -/
@[simp]
theorem grassmannMatrix_apply (x : Fin m → Matrix n n C) (a b : n) :
    grassmannMatrix x a b =
      ∑ i, algebraMap C (ExteriorAlgebra C (Fin m → C)) (x i a b) *
        ExteriorAlgebra.ι C (Pi.single i 1 : Fin m → C) := by
  simp [grassmannMatrix_def, Matrix.sum_apply, Matrix.scalar_apply]

/-- The `k`-th power of the Grassmann matrix is the sum, over all words `w` of length `k`, of
`x_{w 0} ⋯ x_{w (k-1)} ε_{w 0} ⋯ ε_{w (k-1)}`. -/
private theorem grassmannMatrix_pow_eq_sum_words (x : Fin m → Matrix n n C) (k : ℕ) :
    grassmannMatrix x ^ k =
      ∑ w : Fin k → Fin m,
        (List.ofFn fun j => x (w j)).prod.map (algebraMap C (ExteriorAlgebra C (Fin m → C))) *
          Matrix.scalar n
            (ExteriorAlgebra.ιMulti C k fun j => (Pi.single (w j) 1 : Fin m → C)) := by
  -- A scalar matrix commutes with every matrix whose entries come from `C`.
  have hcomm (M : Matrix n n C) (e : ExteriorAlgebra C (Fin m → C)) :
      Commute (Matrix.scalar n e) (M.map (algebraMap C (ExteriorAlgebra C (Fin m → C)))) := by
    ext a b
    simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Algebra.commutes]
  rw [grassmannMatrix_def, sum_pow_eq_sum_prod_ofFn]
  refine Finset.sum_congr rfl fun w _ => ?_
  -- Pull the product of the `x`'s apart from the product of the `ε`'s.
  rw [List.ofFn_eq_map, List.prod_map_mul_of_pairwise_commute
    (List.pairwise_of_forall fun _ _ => hcomm _ _)]
  simp [ExteriorAlgebra.ιMulti_apply, ← RingHom.mapMatrix_apply, map_list_prod, List.ofFn_eq_map,
    List.map_map, Function.comp_def]

/-- **The powers of the Grassmann matrix.** The `k`-th power of `G = ∑ᵢ xᵢ εᵢ` is
`∑_s S_k(x ∘ s.orderEmbOfFin _) ε_s`, the sum over the `k`-element subsets `s` of `Fin m`, where
`S_k(x ∘ s.orderEmbOfFin _)` is the standard polynomial evaluated at the matrices indexed by `s`
in increasing order, mapped entrywise into the exterior algebra, and `ε_s` is the product of the
generators indexed by `s` in increasing order, acting as a scalar matrix. -/
theorem grassmannMatrix_pow (x : Fin m → Matrix n n C) (k : ℕ) :
    grassmannMatrix x ^ k =
      ∑ s : {s : Finset (Fin m) // s.card = k},
        (lift C (x ∘ s.val.orderEmbOfFin s.prop) (standardPolynomial C k)).map
            (algebraMap C (ExteriorAlgebra C (Fin m → C))) *
          Matrix.scalar n (ExteriorAlgebra.ιMulti C k
            fun j => (Pi.single (s.val.orderEmbOfFin s.prop j) 1 : Fin m → C)) := by
  -- Only the injective words contribute; group them by their image `s`.
  rw [grassmannMatrix_pow_eq_sum_words, Fintype.sum_eq_sum_orderEmbOfFin_comp_perm]
  · refine Finset.sum_congr rfl fun s _ => ?_
    -- Reordering the letters of `ε_s` by `σ` multiplies it by the sign of `σ`.
    have hperm (σ : Perm (Fin k)) :
        ExteriorAlgebra.ιMulti C k (fun j => (Pi.single (s.val.orderEmbOfFin s.prop (σ j)) 1 :
          Fin m → C)) = (Perm.sign σ : ℤ) • ExteriorAlgebra.ιMulti C k
            (fun j => (Pi.single (s.val.orderEmbOfFin s.prop j) 1 : Fin m → C)) := by
      rw [← Units.smul_def]
      exact AlternatingMap.map_perm _ (fun j => (Pi.single (s.val.orderEmbOfFin s.prop j) 1 :
        Fin m → C)) σ
    simp only [Function.comp_apply, hperm, map_zsmul, Matrix.mul_smul, ← Matrix.smul_mul,
      ← Finset.sum_mul, lift_standardPolynomial]
    rw [← RingHom.mapMatrix_apply, map_sum]
    simp only [map_zsmul, RingHom.mapMatrix_apply]
  · intro w hw
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hw
    rw [AlternatingMap.map_eq_zero_of_eq _ _ (by simp [hab]) hne, map_zero, mul_zero]

/-- **When a power of the Grassmann matrix vanishes.** The `k`-th power of the Grassmann matrix of
`x` is zero if and only if the standard polynomial `S_k` vanishes at every choice of `k` of the
matrices, listed in increasing order of their indices. -/
theorem grassmannMatrix_pow_eq_zero_iff (x : Fin m → Matrix n n C) (k : ℕ) :
    grassmannMatrix x ^ k = 0 ↔
      ∀ f : Fin k ↪o Fin m, lift C (x ∘ f) (standardPolynomial C k) = 0 := by
  rw [grassmannMatrix_pow]
  constructor
  · intro h f
    -- The `ε_s` are part of a basis, so the coefficient of each of them vanishes.
    have hli : LinearIndependent C fun s : {s : Finset (Fin m) // s.card = k} =>
        ExteriorAlgebra.ιMulti C k
          fun j => (Pi.single (s.val.orderEmbOfFin s.prop j) 1 : Fin m → C) := by
      have hb := ((exteriorPower.ιMulti_family_linearIndependent_ofBasis C k
        (Pi.basisFun C (Fin m))).map' (Submodule.subtype _) (Submodule.ker_subtype _)).comp
          (fun s : {s : Finset (Fin m) // s.card = k} =>
            (⟨s.val, Set.powersetCard.mem_iff.2 s.prop⟩ : Set.powersetCard (Fin m) k))
          fun _ _ h => Subtype.ext (congrArg Subtype.val h)
      simpa only [Function.comp_def, Submodule.subtype_apply, exteriorPower.ιMulti_family,
        exteriorPower.ιMulti_apply_coe, Set.powersetCard.ofFinEmbEquiv_symm_apply,
        Pi.basisFun_apply] using hb
    ext a b
    have hs := Fintype.linearIndependent_iff.1 hli
      (fun s => lift C (x ∘ s.val.orderEmbOfFin s.prop) (standardPolynomial C k) a b)
      (by simpa [Matrix.sum_apply, Matrix.scalar_apply, Matrix.mul_diagonal, Algebra.smul_def]
        using congrFun₂ h a b) ⟨Finset.univ.map f.toEmbedding, by simp⟩
    rwa [← Finset.orderEmbOfFin_unique _ (by simp) f.strictMono] at hs
  · intro h
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [h]

/-- The entries of the `k`-th power of the Grassmann matrix lie in the `k`-th exterior power. -/
theorem grassmannMatrix_pow_apply_mem_exteriorPower (x : Fin m → Matrix n n C) (k : ℕ)
    (a b : n) : (grassmannMatrix x ^ k) a b ∈ ⋀[C]^k (Fin m → C) := by
  rw [grassmannMatrix_pow, Matrix.sum_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.map_apply, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (ExteriorAlgebra.ιMulti_range C k ⟨_, rfl⟩)

/-- The entries of an even power of the Grassmann matrix are central in the exterior algebra. -/
theorem grassmannMatrix_pow_apply_mem_center (x : Fin m → Matrix n n C) {k : ℕ} (hk : Even k)
    (a b : n) :
    (grassmannMatrix x ^ k) a b ∈ Subalgebra.center C (ExteriorAlgebra C (Fin m → C)) :=
  ExteriorAlgebra.mem_center_of_mem_of_even
    (grassmannMatrix_pow_apply_mem_exteriorPower x k a b) hk

/-- The Grassmann matrix of `m` matrices is nilpotent: its `k`-th power vanishes for `k > m`. -/
theorem grassmannMatrix_pow_eq_zero_of_lt (x : Fin m → Matrix n n C) {k : ℕ} (hk : m < k) :
    grassmannMatrix x ^ k = 0 := by
  rw [grassmannMatrix_pow]
  refine Finset.sum_eq_zero fun s _ => absurd s.val.card_le_univ ?_
  simp [s.prop, hk]

/-- The `m`-th power of the Grassmann matrix of `m` matrices is `S_m(x) ε₀ ⋯ ε_{m-1}`: the
standard polynomial evaluated at `x`, mapped entrywise into the exterior algebra, times the scalar
matrix of the product of all the generators. -/
theorem grassmannMatrix_pow_self (x : Fin m → Matrix n n C) :
    grassmannMatrix x ^ m =
      (lift C x (standardPolynomial C m)).map (algebraMap C (ExteriorAlgebra C (Fin m → C))) *
        Matrix.scalar n (ExteriorAlgebra.ιMulti C m fun j => (Pi.single j 1 : Fin m → C)) := by
  -- The only `m`-element subset of `Fin m` is `univ`, enumerated by the identity.
  have huniv : (Finset.univ : Finset (Fin m)).card = m := by simp
  have hid : ⇑(Finset.univ.orderEmbOfFin huniv) = id :=
    (Finset.orderEmbOfFin_unique huniv (fun _ => Finset.mem_univ _) strictMono_id).symm
  rw [grassmannMatrix_pow, Fintype.sum_eq_single ⟨Finset.univ, huniv⟩]
  · simp [hid]
  · intro s hs
    exact absurd (Subtype.ext (Finset.eq_univ_of_card _ (by simp [s.prop]))) hs

/-- The `m`-th power of the Grassmann matrix of `m` matrices vanishes if and only if the standard
polynomial `S_m` vanishes at them. -/
theorem grassmannMatrix_pow_self_eq_zero_iff (x : Fin m → Matrix n n C) :
    grassmannMatrix x ^ m = 0 ↔ lift C x (standardPolynomial C m) = 0 := by
  rw [grassmannMatrix_pow_eq_zero_iff]
  -- The only order embedding of `Fin m` into itself is the identity.
  refine ⟨fun h => h (RelEmbedding.refl _), fun h f => ?_⟩
  rwa [f.strictMono.eq_id, Function.comp_id]

/-- **The traces of the powers of the Grassmann matrix.** The trace of `Gᵏ` is
`∑_s trace(S_k(x ∘ s.orderEmbOfFin _)) ε_s`, the sum over the `k`-element subsets `s` of `Fin m`. -/
theorem trace_grassmannMatrix_pow (x : Fin m → Matrix n n C) (k : ℕ) :
    Matrix.trace (grassmannMatrix x ^ k) =
      ∑ s : {s : Finset (Fin m) // s.card = k},
        Matrix.trace (lift C (x ∘ s.val.orderEmbOfFin s.prop) (standardPolynomial C k)) •
          ExteriorAlgebra.ιMulti C k
            fun j => (Pi.single (s.val.orderEmbOfFin s.prop j) 1 : Fin m → C) := by
  simp only [grassmannMatrix_pow, Matrix.trace_sum, Matrix.trace_map_mul_scalar, Algebra.smul_def]

/-- **The even powers of the Grassmann matrix are traceless.** For `k ≥ 1` the trace of
`G^{2k}` vanishes, in every characteristic. -/
theorem trace_grassmannMatrix_pow_two_mul_eq_zero (x : Fin m → Matrix n n C) {k : ℕ}
    (hk : 0 < k) : Matrix.trace (grassmannMatrix x ^ (2 * k)) = 0 := by
  simp only [trace_grassmannMatrix_pow, trace_lift_standardPolynomial_eq_zero hk, zero_smul,
    Finset.sum_const_zero]

end TauCeti
