/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.WittVector.Isocrystal
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Algebra.Ring.Hom
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.ZPow

/-!
# The standard Frobenius blocks `D(s, r)`

Let `L` be a field with a field automorphism `σ`, and let `π ∈ L`. For `s : ℤ` and `r : ℕ`, the
standard block `D(s, r)` is the `L`-vector space `L^r` with the `σ`-semilinear Frobenius which
cycles through the standard basis and multiplies the wraparound by `π ^ s`:
`Φ(e_i) = e_(i+1)` for `i < r - 1` and `Φ(e_(r-1)) = π ^ s • e_0`. This file defines that
Frobenius, `TauCeti.standardBlockFrobenius σ π s r`, and proves its basic properties.

In the motivating case `L` is the completion of the maximal unramified extension of a
nonarchimedean local field `E` with uniformizer `π`, or `k((π))` in equal characteristic, and `σ`
is the arithmetic `q`-Frobenius, which fixes `π`. The block `D(s, r)` is then an isocrystal of
slope `s / r`, and the Dieudonné–Manin classification says that over an algebraically closed
residue field every finite isocrystal is a direct sum of blocks `D(s, r)` with `s` and `r`
coprime. Under the functor from isocrystals to vector bundles on the Fargues–Fontaine curve,
`D(-d, h)` goes to the standard bundle `𝒪(d / h)`.

## Main definitions

* `TauCeti.standardBlockFrobenius σ π s r`: the `σ`-semilinear Frobenius of `D(s, r)` on
  `Fin r → L`.

## Main results

* `TauCeti.standardBlockFrobenius_single`, `TauCeti.standardBlockFrobenius_single_castSucc`,
  `TauCeti.standardBlockFrobenius_single_last`:
  the Frobenius on the standard basis, including the `π ^ s` wraparound.
* `TauCeti.map_standardBlockFrobenius_apply`: a map of fields which commutes with the automorphisms
  takes `D(s, r)`, for `π`, to `D(s, r)`, for the image of `π`.
* `TauCeti.standardBlockFrobenius_iterate_rank_single`: `Φ ^ r e_i = σ ^ i (π ^ s) • e_i`.
* `TauCeti.standardBlockFrobenius_bijective`: the Frobenius is bijective when `π ≠ 0`, so `D(s, r)`
  is an isocrystal.
* `TauCeti.standardBlockFrobenius_neg_dotProduct`: the dot product pairs `D(-s, r)` with
  `D(s, r)` compatibly with the Frobenii, `Φ x ⬝ᵥ Φ y = σ (x ⬝ᵥ y)`.
* `TauCeti.standardBlockFrobenius_iterate_rank_apply`: if `σ` fixes `π`, then
  `Φ ^ r = π ^ s • σ ^ r`, with `σ ^ r` acting on coordinates.
* `TauCeti.standardBlockFrobenius_iterate_single_zero_eq_single_natCast`: if `σ` fixes `π`, then
  `Φ ^ k e_0 = π ^ (s * (k / r)) • e_(k mod r)`.
* `TauCeti.standardBlockFrobenius_one_iterate`: if `σ` fixes `π`, then the `f`-th power of the
  Frobenius of `D(s, 1)` over `σ` is the Frobenius of `D(s * f, 1)` over `σ ^ f`.
* `TauCeti.eq_zero_of_intertwines_standardBlock`: if `σ` fixes `π ≠ 0` and preserves a valuation
  `v` with `v π ≠ 1`, there is no nonzero Frobenius-equivariant `L`-linear map `D(s, r) → D(s', r')`
  between blocks of different slopes `s / r ≠ s' / r'`.
* `TauCeti.standardBlockFrobenius_one_apply_zero_eq_frobenius`: for Witt vectors, the rank-one block
  `D(m, 1)` with `π = p` is Mathlib's `WittVector.StandardOneDimIsocrystal p k m`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, before Proposition 8.2.6.
* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), Definition 4.1.1
  and Lemma 4.1.2.
-/

public section

open Finset Function

namespace TauCeti

variable {L : Type*} [Field L] (σ : L ≃+* L) (π : L) (s : ℤ) (r : ℕ)

/-- The Frobenius of the standard block `D(s, r)`: the `σ`-semilinear map on `L^r` sending the
standard basis vector `e_i` to `e_(i+1)` for `i < r - 1` and `e_(r-1)` to `π ^ s • e_0`. In
coordinates, `(Φ x)_0 = π ^ s * σ (x_(r-1))` and `(Φ x)_i = σ (x_(i-1))` for `0 < i`. -/
def standardBlockFrobenius : (Fin r → L) →ₛₗ[(σ : L →+* L)] (Fin r → L) where
  toFun x i := (if (i : ℕ) = 0 then π ^ s else 1) * σ (x ((finRotate r).symm i))
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe]
    ring

variable {σ π s r}

theorem standardBlockFrobenius_apply (x : Fin r → L) (i : Fin r) :
    standardBlockFrobenius σ π s r x i =
      (if (i : ℕ) = 0 then π ^ s else 1) * σ (x ((finRotate r).symm i)) := (rfl)

@[simp]
theorem standardBlockFrobenius_apply_zero {n : ℕ} (x : Fin (n + 1) → L) :
    standardBlockFrobenius σ π s (n + 1) x 0 = π ^ s * σ (x (Fin.last n)) := by
  rw [standardBlockFrobenius_apply, (finRotate _).symm_apply_eq.2 finRotate_last.symm]
  simp

@[simp]
theorem standardBlockFrobenius_apply_succ {n : ℕ} (x : Fin (n + 1) → L) (i : Fin n) :
    standardBlockFrobenius σ π s (n + 1) x i.succ = σ (x i.castSucc) := by
  have hi : (finRotate (n + 1)).symm i.succ = i.castSucc :=
    (finRotate _).symm_apply_eq.2 (by rw [finRotate_apply, Fin.coeSucc_eq_succ])
  simp [standardBlockFrobenius_apply, hi]

/-- The Frobenius of `D(s, r)` at the cyclic successor of an index: `(Φ x)_(i+1) = σ (x_i)`, times
`π ^ s` at the wraparound `i = r - 1`. -/
theorem standardBlockFrobenius_apply_finRotate (x : Fin r → L) (i : Fin r) :
    standardBlockFrobenius σ π s r x (finRotate r i) =
      (if (i : ℕ) + 1 = r then π ^ s else 1) * σ (x i) := by
  rw [standardBlockFrobenius_apply, Equiv.symm_apply_apply, Fin.coe_finRotate_eq_ite]
  split_ifs <;> simp_all

/-- The Frobenius of `D(s, r)` moves the basis vector `e_i` to its cyclic successor `e_(i+1)`, times
`π ^ s` at the wraparound `i = r - 1`. -/
theorem standardBlockFrobenius_single (i : Fin r) (c : L) :
    standardBlockFrobenius σ π s r (Pi.single i c) =
      Pi.single (finRotate r i) ((if (i : ℕ) + 1 = r then π ^ s else 1) * σ c) := by
  ext j
  obtain ⟨j, rfl⟩ := (finRotate r).surjective j
  rw [standardBlockFrobenius_apply_finRotate]
  obtain rfl | hj := eq_or_ne j i
  · simp
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne ((finRotate r).injective.ne hj), map_zero,
      mul_zero]

/-- The Frobenius of `D(s, r)` moves the basis vector `e_i` to `e_(i+1)` below the last index. -/
@[simp]
theorem standardBlockFrobenius_single_castSucc {n : ℕ} (i : Fin n) (c : L) :
    standardBlockFrobenius σ π s (n + 1) (Pi.single i.castSucc c) = Pi.single i.succ (σ c) := by
  rw [standardBlockFrobenius_single, finRotate_apply, Fin.coeSucc_eq_succ,
    ite_eq_right (by simpa using i.isLt.ne), one_mul]

/-- The Frobenius of `D(s, r)` sends the last basis vector to `π ^ s` times the first one. -/
@[simp]
theorem standardBlockFrobenius_single_last {n : ℕ} (c : L) :
    standardBlockFrobenius σ π s (n + 1) (Pi.single (Fin.last n) c) =
      Pi.single 0 (π ^ s * σ c) := by
  rw [standardBlockFrobenius_single, finRotate_last, Fin.val_last, ite_eq_left rfl]

/-- The standard basis vectors of `D(s, r)` are the iterates of the Frobenius on `e_0`:
`Φ^i e_0 = e_i` for `i < r`. -/
@[simp]
theorem standardBlockFrobenius_iterate_single_zero [NeZero r] (i : Fin r) :
    (standardBlockFrobenius σ π s r)^[i] (Pi.single 0 1) = Pi.single i 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne r)
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [Fin.val_succ, iterate_succ_apply', ← Fin.val_castSucc, ih,
      standardBlockFrobenius_single_castSucc, map_one]

/-- The `r`-th iterate of the Frobenius of `D(s, r)` sends `e_0` to `π ^ s • e_0`. -/
theorem standardBlockFrobenius_iterate_rank_single_zero [NeZero r] :
    (standardBlockFrobenius σ π s r)^[r] (Pi.single 0 1) = Pi.single 0 (π ^ s) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne r)
  have h := standardBlockFrobenius_iterate_single_zero (σ := σ) (π := π) (s := s) (Fin.last n)
  rw [Fin.val_last] at h
  rw [iterate_succ_apply', h, standardBlockFrobenius_single_last, map_one, mul_one]

/-- The `r`-th iterate of the Frobenius of `D(s, r)` multiplies `e_i` by `σ ^ i (π ^ s)`. If `σ`
fixes `π`, the factor is `π ^ s`; see `TauCeti.standardBlockFrobenius_iterate_single_of_dvd`. -/
@[simp]
theorem standardBlockFrobenius_iterate_rank_single (i : Fin r) :
    (standardBlockFrobenius σ π s r)^[r] (Pi.single i 1) = σ^[i] (π ^ s) • Pi.single i 1 := by
  have := i.neZero
  rw [← standardBlockFrobenius_iterate_single_zero i, ← iterate_add_apply, add_comm,
    iterate_add_apply, standardBlockFrobenius_iterate_rank_single_zero, ← Pi.smul_single_one,
    iterate_map_smulₛₗ, RingHom.coe_coe]

/-- A map of fields `e : L → L'` with `e ∘ σ = σ' ∘ e`, applied to each coordinate, takes the
Frobenius of `D(s, r)` over `(L, σ)`, for `π`, to that of `D(s, r)` over `(L', σ')`, for `e π`. -/
theorem map_standardBlockFrobenius_apply {L' : Type*} [Field L'] {σ' : L' ≃+* L'} (e : L →+* L')
    (he : ∀ a, e (σ a) = σ' (e a)) (x : Fin r → L) (i : Fin r) :
    e (standardBlockFrobenius σ π s r x i) =
      standardBlockFrobenius σ' (e π) s r (fun j => e (x j)) i := by
  simp only [standardBlockFrobenius_apply, map_mul, he, apply_ite e, map_zpow₀, map_one]

/-- For `π ≠ 0` the Frobenius of `D(s, r)` is bijective, so `D(s, r)` is an isocrystal. -/
theorem standardBlockFrobenius_bijective (hπ : π ≠ 0) :
    Bijective (standardBlockFrobenius σ π s r) := by
  have hw (i : Fin r) : (if (i : ℕ) = 0 then π ^ s else 1) ≠ 0 := by
    split_ifs
    exacts [zpow_ne_zero s hπ, one_ne_zero]
  refine bijective_iff_has_inverse.2 ⟨fun y j => σ.symm
    ((if (finRotate r j : ℕ) = 0 then π ^ s else 1)⁻¹ * y (finRotate r j)), ?_, ?_⟩
  · intro x
    ext j
    simp only [standardBlockFrobenius_apply, Equiv.symm_apply_apply, inv_mul_cancel_left₀ (hw _),
      RingEquiv.symm_apply_apply]
  · intro y
    ext i
    simp only [standardBlockFrobenius_apply, Equiv.apply_symm_apply, RingEquiv.apply_symm_apply,
      mul_inv_cancel_left₀ (hw _)]

/-- The dot product pairs `D(-s, r)` with `D(s, r)` compatibly with the Frobenii:
`Φ x ⬝ᵥ Φ y = σ (x ⬝ᵥ y)`. So the standard basis of `D(-s, r)` is dual to that of `D(s, r)`
under a Frobenius-equivariant perfect pairing. -/
theorem standardBlockFrobenius_neg_dotProduct (hπ : π ≠ 0) (x y : Fin r → L) :
    standardBlockFrobenius σ π (-s) r x ⬝ᵥ standardBlockFrobenius σ π s r y = σ (x ⬝ᵥ y) := by
  simp only [dotProduct, map_sum, map_mul]
  rw [← Equiv.sum_comp (finRotate r)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [standardBlockFrobenius_apply_finRotate, standardBlockFrobenius_apply_finRotate]
  split_ifs
  · rw [zpow_neg]
    field_simp
  · ring

/-! ### Powers of the Frobenius -/

section Iterate

open Fin.NatCast

/-- The `k`-th power of the Frobenius of `D(s, r)` in coordinates: its `i`-th coordinate is
`σ ^ k` of the `(i - k)`-th one, times `π ^ s` for each wraparound. -/
private theorem standardBlockFrobenius_iterate_apply [NeZero r] (hσπ : σ π = π) (k : ℕ)
    (x : Fin r → L) (i : Fin r) :
    (standardBlockFrobenius σ π s r)^[k] x i =
      (∏ t ∈ range k, if ((i - t : Fin r) : ℕ) = 0 then π ^ s else 1) *
        σ^[k] (x (i - k)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hσw (j : Fin r) :
        σ (if (j : ℕ) = 0 then π ^ s else 1) = if (j : ℕ) = 0 then π ^ s else 1 := by
      split_ifs <;> simp [hσπ]
    have hidx (t : ℕ) : i - 1 - (t : Fin r) = i - ((t + 1 : ℕ) : Fin r) := by
      push_cast
      abel
    rw [iterate_succ_apply', standardBlockFrobenius_apply, finRotate_symm_apply, ih, map_mul,
      map_prod, prod_range_succ', ← iterate_succ_apply' σ]
    simp only [hσw, hidx, Nat.cast_zero, sub_zero]
    ring

/-- If `σ` fixes `π`, then the `r`-th power of the Frobenius of `D(s, r)` is `π ^ s • σ ^ r`,
with `σ ^ r` acting on coordinates. -/
theorem standardBlockFrobenius_iterate_rank_apply (hσπ : σ π = π) (x : Fin r → L)
    (i : Fin r) :
    (standardBlockFrobenius σ π s r)^[r] x i = π ^ s * σ^[r] (x i) := by
  have := i.neZero
  rw [standardBlockFrobenius_iterate_apply hσπ, Fin.natCast_self, sub_zero]
  -- Over a full cycle only the step `t = i` wraps around, so the product of factors is `π ^ s`.
  rw [prod_eq_single (i : ℕ)]
  · simp
  · intro t ht hti
    rw [ite_eq_right_iff]
    intro h
    rw [Fin.val_eq_zero_iff, sub_eq_zero] at h
    exact (hti (by rw [h, Fin.val_natCast, Nat.mod_eq_of_lt (mem_range.1 ht)])).elim
  · simp

/-- If `σ` fixes `π`, then the `(r * m)`-th power of the Frobenius of `D(s, r)` is
`π ^ (s * m) • σ ^ (r * m)`, with `σ ^ (r * m)` acting on coordinates. -/
theorem standardBlockFrobenius_iterate_rank_mul_apply (hσπ : σ π = π) (m : ℕ) (x : Fin r → L)
    (i : Fin r) :
    (standardBlockFrobenius σ π s r)^[r * m] x i = π ^ (s * m) * σ^[r * m] (x i) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hσs : σ (π ^ s) = π ^ s := by rw [map_zpow₀, hσπ]
    rw [Nat.mul_succ, iterate_add_apply, ih, standardBlockFrobenius_iterate_rank_apply hσπ,
      iterate_map_mul, iterate_fixed hσs, ← iterate_add_apply σ]
    simp only [zpow_mul, zpow_natCast, pow_succ]
    ring

/-- If `σ` fixes `π` and `r` divides `n`, then the `n`-th power of the Frobenius of `D(s, r)`
multiplies every standard basis vector by `π ^ (s * (n / r))`. -/
theorem standardBlockFrobenius_iterate_single_of_dvd (hσπ : σ π = π) {n : ℕ} (hn : r ∣ n)
    (i : Fin r) :
    (standardBlockFrobenius σ π s r)^[n] (Pi.single i 1) =
      π ^ (s * (n / r : ℕ)) • Pi.single i 1 := by
  have := i.neZero
  obtain ⟨m, rfl⟩ := hn
  rw [Nat.mul_div_cancel_left m (NeZero.pos r)]
  ext l
  rw [standardBlockFrobenius_iterate_rank_mul_apply hσπ, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  split_ifs <;> simp

/-- If `σ` fixes `π`, then the `k`-th power of the Frobenius of `D(s, r)` sends `e_0` to
`π ^ (s * (k / r))` times `e_(k mod r)`: one factor `π ^ s` for each full turn of the cycle. -/
theorem standardBlockFrobenius_iterate_single_zero_eq_single_natCast [NeZero r]
    (hσπ : σ π = π) (k : ℕ) :
    (standardBlockFrobenius σ π s r)^[k] (Pi.single 0 1) =
      Pi.single (k : Fin r) (π ^ (s * (k / r : ℕ))) := by
  have hσs : σ (π ^ (s * (k / r : ℕ))) = π ^ (s * (k / r : ℕ)) := by rw [map_zpow₀, hσπ]
  calc (standardBlockFrobenius σ π s r)^[k] (Pi.single 0 1)
      = (standardBlockFrobenius σ π s r)^[(k : Fin r)]
          ((standardBlockFrobenius σ π s r)^[r * (k / r)] (Pi.single 0 1)) := by
        rw [← iterate_add_apply, Fin.val_natCast, Nat.mod_add_div]
    _ = Pi.single (k : Fin r) (π ^ (s * (k / r : ℕ))) := by
        rw [standardBlockFrobenius_iterate_single_of_dvd hσπ (dvd_mul_right r _),
          Nat.mul_div_cancel_left _ (NeZero.pos r), iterate_map_smulₛₗ,
          standardBlockFrobenius_iterate_single_zero, RingHom.coe_coe, iterate_fixed hσs,
          Pi.smul_single_one]

/-- If `σ` fixes `π` and `ρ = σ ^ f`, then the `f`-th power of the Frobenius of `D(s, 1)` over `σ`
is the Frobenius of `D(s * f, 1)` over `ρ`. -/
theorem standardBlockFrobenius_one_iterate {ρ : L ≃+* L} {f : ℕ}
    (hρ : (ρ : L →+* L) = (σ : L →+* L) ^ f) (hσπ : σ π = π) (x : Fin 1 → L) :
    (standardBlockFrobenius σ π s 1)^[f] x = standardBlockFrobenius ρ π (s * f) 1 x := by
  ext i
  have h := standardBlockFrobenius_iterate_rank_mul_apply (s := s) hσπ f x i
  rw [one_mul] at h
  rw [h, Subsingleton.elim i 0, standardBlockFrobenius_apply,
    Subsingleton.elim ((finRotate 1).symm 0) 0, ← RingHom.coe_coe ρ,
    apply_eq_iterate_of_eq_pow hρ]
  simp

end Iterate

/-! ### Morphisms between blocks of different slopes -/

/-- **Morphisms between blocks of different slopes vanish.** Suppose `σ` fixes `π ≠ 0` and
preserves a valuation `v` with `v π ≠ 1`. If `s / r ≠ s' / r'`, then every `L`-linear map
`D(s, r) → D(s', r')` intertwining the Frobenii is zero. -/
theorem eq_zero_of_intertwines_standardBlock {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hσπ : σ π = π) {s' : ℤ} {r' : ℕ} (hslope : (s : ℚ) / r ≠ (s' : ℚ) / r')
    {f : (Fin r → L) →ₗ[L] (Fin r' → L)}
    (hf : ∀ x, f (standardBlockFrobenius σ π s r x) = standardBlockFrobenius σ π s' r' (f x)) :
    f = 0 := by
  refine (Pi.basisFun L (Fin r)).ext fun j => funext fun i => ?_
  have := j.neZero
  have := i.neZero
  have hexp : s * (r' : ℤ) ≠ s' * r := by
    intro h
    apply hslope
    rw [div_eq_div_iff (by exact_mod_cast NeZero.ne r) (by exact_mod_cast NeZero.ne r')]
    exact_mod_cast h
  set y := f (Pi.basisFun L (Fin r) j)
  -- Compare the `(r * r')`-th powers of the two Frobenii on `e_j`: they are `π ^ (s * r')` and
  -- `π ^ (s' * r)` times the coordinatewise action of `σ ^ (r * r')`, which fixes `e_j`.
  have hx : (standardBlockFrobenius σ π s r)^[r * r'] (Pi.basisFun L (Fin r) j) =
      π ^ (s * r') • Pi.basisFun L (Fin r) j := by
    rw [Pi.basisFun_apply, standardBlockFrobenius_iterate_single_of_dvd hσπ (dvd_mul_right r r'),
      Nat.mul_div_cancel_left r' (NeZero.pos r)]
  have hsc : Semiconj f (standardBlockFrobenius σ π s r) (standardBlockFrobenius σ π s' r') := hf
  have hy : π ^ (s * r') * y i = π ^ (s' * r) * σ^[r * r'] (y i) := by
    have := congrFun (hsc.iterate_right (r * r') (Pi.basisFun L (Fin r) j)) i
    rw [hx, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm r r',
      standardBlockFrobenius_iterate_rank_mul_apply hσπ] at this
    rwa [mul_comm r' r] at this
  -- Taking valuations, a nonzero coordinate of `y` would force `s * r' = s' * r`.
  by_contra hyi
  apply hexp
  have hvσ : v (σ^[r * r'] (y i)) = v (y i) := v.map_iterate_eq_of_forall_map_eq hv _ _
  exact (v.eq_of_mul_eq_mul_of_map_eq_zpow ((map_ne_zero v).2 hπ) hvπ hyi hvσ (map_zpow₀ v π _)
    (map_zpow₀ v π _) (by rw [hy, mul_comm])).symm

/-! ### Comparison with Mathlib's rank-one Witt isocrystals -/

open WittVector Isocrystal

/-- Mathlib's standard one-dimensional isocrystal is a finite `K(p, k)`-module. -/
instance (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (m : ℤ) :
    Module.Finite K(p, k) (StandardOneDimIsocrystal p k m) :=
  -- `StandardOneDimIsocrystal p k m` is a type synonym for `K(p, k)`.
  inferInstanceAs (Module.Finite K(p, k) K(p, k))

/-- Over the fraction field of the Witt vectors of a perfect field `k` of characteristic `p`,
with `σ` the Witt vector Frobenius and `π = p`, the rank-one block `D(m, 1)` is Mathlib's standard
one-dimensional isocrystal `StandardOneDimIsocrystal p k m`: the identification `L^1 ≅ L` given by
the only coordinate intertwines the two Frobenii. -/
theorem standardBlockFrobenius_one_apply_zero_eq_frobenius (p : ℕ) [Fact p.Prime] (k : Type*)
    [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p] (m : ℤ) (x : Fin 1 → K(p, k)) :
    standardBlockFrobenius (FractionRing.frobenius p k) (p : K(p, k)) m 1 x 0 =
      Isocrystal.frobenius p k (V := StandardOneDimIsocrystal p k m) (x 0) := by
  -- `StandardOneDimIsocrystal p k m` is a type synonym for `K(p, k)`, and its scalar action is
  -- multiplication in `K(p, k)`.
  rw [standardBlockFrobenius_apply_zero]
  exact (StandardOneDimIsocrystal.frobenius_apply p k m (x 0)).symm

end TauCeti
