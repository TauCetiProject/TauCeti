/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.RingInvo
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Character
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Map

/-!
# Unital based rings and fusion rings

A **unital based ring** is a ring `R` with a `ℤ`-basis `b : ι → R` containing the unit, `b e = 1`,
whose structure constants `N_{ij}^k` (the coordinate of `b i * b j` at `b k`) are nonnegative, and
with a map `i ↦ i*` of the index set which reverses products, `N_{i* j*}^{k*} = N_{ji}^k`, and
detects the unit: `N_{ij}^e` is `1` if `j = i*` and `0` otherwise. A unital based ring with a finite
basis is a **fusion ring**. The Grothendieck ring of a fusion category is one, with basis the
simple classes, and so is the integral group ring of a finite group, with basis the group elements
and `g* = g⁻¹`.

Here this is a predicate `Module.Basis.IsBasedRing b e dual` on a basis, so that it applies to a
ring which already carries a basis. The map `i ↦ i*` is an involution fixing `e`; this follows from
the other axioms (`Module.Basis.IsBasedRing.dual_dual`), so it is not one of them.

A fusion ring is transitive: every `b l` occurs in `b j * b k` for some `k`. So it has exactly one
character `R →+* ℝ` which is nonnegative on the basis, its **Frobenius–Perron character**, whose
value at `b i` is the dimension of `i`. The dimension is invariant under `i ↦ i*`, and
`d i ^ 2 = 1 + ∑_{k ≠ e} N_{i i*}^k d k`; in particular every dimension is at least `1`. The
**Frobenius–Perron dimension** of the fusion ring is `∑ i, d i ^ 2`.

A fusion ring is **half-Frobenius** if the quotient of its dimension by each `d i ^ 2` is an
algebraic integer. This holds for the Grothendieck ring of a modular fusion category.

## Main definitions

* `Module.Basis.IsBasedRing`: a basis makes a ring a unital based ring.
* `Module.Basis.IsBasedRing.ringInvo`: the anti-involution `b i ↦ b i*`.
* `Module.Basis.IsBasedRing.frobeniusPerronChar`: the Frobenius–Perron character.
* `Module.Basis.IsBasedRing.frobeniusPerronGlobalDim`: the sum of the squares of the dimensions.
* `Module.Basis.IsBasedRing.IsHalfFrobenius`: the half-Frobenius property.

## Main results

* `Module.Basis.IsBasedRing.dual_dual`, `Module.Basis.IsBasedRing.dual_unit`: `i ↦ i*` is an
  involution fixing the unit.
* `Module.Basis.IsBasedRing.sum_repr_mul_pos`: a fusion ring is transitive.
* `Module.Basis.IsBasedRing.eq_frobeniusPerronChar`: uniqueness of the character.
* `Module.Basis.IsBasedRing.frobeniusPerronChar_dual`: dual basis elements have equal dimensions.
* `Module.Basis.IsBasedRing.frobeniusPerronChar_sq`: the expansion of the square of a dimension.
* `MonoidAlgebra.isBasedRing_basis`: integral group rings are unital based rings, with all
  dimensions equal to `1`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs **205**, AMS (2015), Definitions 3.1.1, 3.1.3 and 3.1.7 and Section 3.3.
* M. A. Alekseyev, W. Bruns, S. Palcoux, F. V. Petrov, *Classification of integral modular data up
  to rank 13*, arXiv:2302.01613v10, §1 and §2.1.
-/

public section

noncomputable section

namespace Module.Basis

variable {ι R : Type*} [Ring R]

/-- The basis `b` makes `R` a **unital based ring** with unit index `e` and duality `i ↦ dual i`:
the unit is the basis element `b e`, the structure constants are nonnegative, `dual` reverses
products, and `b e` occurs in `b i * b j` exactly when `j = dual i`, and then exactly once. When `ι`
is finite, this is a **fusion ring**. -/
structure IsBasedRing (b : Basis ι ℤ R) (e : ι) (dual : ι → ι) : Prop where
  /-- The unit of the ring is the basis element at `e`. -/
  apply_unit : b e = 1
  /-- The structure constants are nonnegative. -/
  repr_mul_nonneg : ∀ i j k, 0 ≤ b.repr (b i * b j) k
  /-- Duality reverses products. -/
  repr_dual_mul_dual : ∀ i j k, b.repr (b (dual i) * b (dual j)) (dual k) = b.repr (b j * b i) k
  /-- The unit occurs exactly once in the product of a basis element with its dual. -/
  repr_mul_dual_unit : ∀ i, b.repr (b i * b (dual i)) e = 1
  /-- The unit does not occur in any other product of two basis elements. -/
  repr_mul_unit_of_ne : ∀ i j, j ≠ dual i → b.repr (b i * b j) e = 0

namespace IsBasedRing

/-- The linear map sending the basis element `b i` to `b (dual i)`, which underlies
`Module.Basis.IsBasedRing.ringInvo`. -/
private def dualMap (b : Basis ι ℤ R) (dual : ι → ι) : R →ₗ[ℤ] R :=
  b.constr ℤ (b ∘ dual)

private theorem dualMap_apply_basis (b : Basis ι ℤ R) (dual : ι → ι) (i : ι) :
    dualMap b dual (b i) = b (dual i) :=
  b.constr_basis ℤ _ i

variable {b : Basis ι ℤ R} {e : ι} {dual : ι → ι} (h : b.IsBasedRing e dual)

include h

/-- The unit is self-dual. -/
theorem dual_unit : dual e = e := by
  by_contra hne
  have h1 := h.repr_mul_dual_unit e
  rw [h.apply_unit, one_mul, b.repr_self, Finsupp.single_eq_of_ne' hne] at h1
  exact zero_ne_one h1

/-- The coordinate at the unit of the product of two basis elements. -/
theorem repr_mul_unit [DecidableEq ι] (i j : ι) :
    b.repr (b i * b j) e = if j = dual i then 1 else 0 := by
  split_ifs with hij
  · rw [hij, h.repr_mul_dual_unit]
  · exact h.repr_mul_unit_of_ne i j hij

/-- Taking the dual index twice gives back the index. -/
theorem dual_dual (i : ι) : dual (dual i) = i := by
  by_contra hne
  have h1 := h.repr_dual_mul_dual i (dual i) e
  rw [h.dual_unit, h.repr_mul_dual_unit, h.repr_mul_unit_of_ne _ _ (Ne.symm hne)] at h1
  exact one_ne_zero h1

/-- Duality is an involution of the basis. -/
theorem dual_involutive : Function.Involutive dual :=
  h.dual_dual

/-- The unit is the only index whose dual is the unit. -/
theorem dual_eq_unit_iff {i : ι} : dual i = e ↔ i = e := by
  rw [h.dual_involutive.eq_iff, h.dual_unit]

/-- The **anti-involution** of a unital based ring: the ring involution `R ≃+* Rᵐᵒᵖ` sending the
basis element `b i` to `b i*`. -/
def ringInvo : RingInvo R :=
  let φ : R →ₗ[ℤ] R := dualMap b dual
  have hφ (i : ι) : φ (b i) = b (dual i) := dualMap_apply_basis b dual i
  have hrepr (x : R) (k : ι) : b.repr (φ x) (dual k) = b.repr x k := by
    rw [← b.repr_map_eq_of_map_basis (b.reindex h.dual_involutive.toPerm) φ (by simp [hφ]) x]
    simp
  have hmul (x y : R) : φ (x * y) = φ y * φ x := by
    have : (LinearMap.mul ℤ R).compr₂ φ = (LinearMap.mul ℤ R).flip.compl₁₂ φ φ :=
      b.ext fun i ↦ b.ext fun j ↦ b.ext_elem fun k ↦ by
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
          LinearMap.mul_apply', hφ]
        rw [← h.dual_dual k, hrepr, h.repr_dual_mul_dual]
    exact LinearMap.congr_fun₂ this x y
  RingInvo.mk'
    { toFun x := .op (φ x)
      map_one' := by rw [← h.apply_unit, hφ, h.dual_unit, h.apply_unit, MulOpposite.op_one]
      map_mul' x y := by rw [hmul, MulOpposite.op_mul]
      map_zero' := by rw [map_zero, MulOpposite.op_zero]
      map_add' x y := by rw [map_add, MulOpposite.op_add] }
    fun x ↦ LinearMap.congr_fun
      (b.ext (f₁ := φ ∘ₗ φ) (f₂ := .id) fun i ↦ by simp [hφ, h.dual_dual]) x

/-- The anti-involution sends a basis element to the dual basis element. -/
@[simp]
theorem ringInvo_apply_basis (i : ι) : h.ringInvo (b i) = .op (b (dual i)) := by
  -- The underlying function of `RingInvo.mk'` is by definition the given ring homomorphism.
  change MulOpposite.op (dualMap b dual (b i)) = _
  rw [dualMap_apply_basis]

/-- `b l` occurs in `b j * (b j* * b l)`, hence in `b j * b k` for some `k`. -/
theorem repr_mul_dual_mul_pos (j l : ι) : 0 < b.repr (b j * (b (dual j) * b l)) l := by
  classical
  -- `b j * b j*` is `1` plus an element with nonnegative coordinates.
  have hx (k : ι) : 0 ≤ b.repr (b j * b (dual j) - 1) k := by
    rw [← h.apply_unit, map_sub, sub_apply, b.repr_self, Finsupp.single_apply]
    split_ifs with hk
    · rw [hk, h.repr_mul_dual_unit, sub_self]
    · simpa using h.repr_mul_nonneg j (dual j) k
  have hy := b.repr_mul_nonneg h.repr_mul_nonneg hx (b.repr_self_nonneg l) l
  rw [sub_mul, one_mul, map_sub, sub_apply, b.repr_self, Finsupp.single_eq_same,
    mul_assoc] at hy
  lia

section Fintype

variable [Fintype ι]

/-- **Transitivity** of a fusion ring: every basis element occurs in the product of any basis
element with the sum of the basis. -/
theorem sum_repr_mul_pos (j l : ι) : 0 < ∑ k, b.repr (b j * b k) l := by
  refine Finset.sum_pos' (fun k _ ↦ h.repr_mul_nonneg j k l) ?_
  by_contra! hc
  have hz (k : ι) : b.repr (b j * b k) l = 0 :=
    (hc k (Finset.mem_univ k)).antisymm (h.repr_mul_nonneg j k l)
  refine (h.repr_mul_dual_mul_pos j l).ne' ?_
  have := b.repr_apply_eq_sum b (LinearMap.mulLeft ℤ (b j)) (b (dual j) * b l) l
  simpa [hz] using this

end Fintype

section FrobeniusPerron

variable [Finite ι]

/-- A fusion ring has exactly one character to `ℝ` which is nonnegative on the basis. -/
theorem existsUnique_ringHom_nonneg : ∃! χ : R →+* ℝ, ∀ i, 0 ≤ χ (b i) :=
  have := Fintype.ofFinite ι
  have : Nonempty ι := ⟨e⟩
  b.existsUnique_ringHom_nonneg h.repr_mul_nonneg h.sum_repr_mul_pos

/-- The **Frobenius–Perron character** of a fusion ring: the only ring homomorphism to `ℝ` which is
nonnegative on the basis (`Module.Basis.IsBasedRing.eq_frobeniusPerronChar`). Its value at `b i` is
the dimension of `i`. -/
def frobeniusPerronChar : R →+* ℝ :=
  h.existsUnique_ringHom_nonneg.exists.choose

/-- The Frobenius–Perron character is nonnegative on the basis. -/
theorem frobeniusPerronChar_nonneg (i : ι) : 0 ≤ h.frobeniusPerronChar (b i) :=
  h.existsUnique_ringHom_nonneg.exists.choose_spec i

/-- The Frobenius–Perron character is the only character which is nonnegative on the basis. -/
theorem eq_frobeniusPerronChar {χ : R →+* ℝ} (hχ : ∀ i, 0 ≤ χ (b i)) :
    χ = h.frobeniusPerronChar :=
  h.existsUnique_ringHom_nonneg.unique hχ h.frobeniusPerronChar_nonneg

/-- The dimension of the unit is `1`. -/
@[simp]
theorem frobeniusPerronChar_unit : h.frobeniusPerronChar (b e) = 1 := by
  rw [h.apply_unit, map_one]

/-- Dual basis elements have the same dimension. -/
@[simp]
theorem frobeniusPerronChar_dual (i : ι) :
    h.frobeniusPerronChar (b (dual i)) = h.frobeniusPerronChar (b i) := by
  -- Composing the character with the anti-involution gives another character which is nonnegative
  -- on the basis.
  let χ : R →+* ℝ := (RingEquiv.toOpposite ℝ).symm.toRingHom.comp
    (h.frobeniusPerronChar.op.comp h.ringInvo.toRingEquiv.toRingHom)
  have hχ (j : ι) : χ (b j) = h.frobeniusPerronChar (b (dual j)) := by
    simp [χ, RingInvo.toRingEquiv_apply]
  rw [← hχ, h.eq_frobeniusPerronChar (χ := χ) fun j ↦ hχ j ▸ h.frobeniusPerronChar_nonneg _]

/-- The product of two dimensions, expanded in the structure constants. -/
theorem frobeniusPerronChar_mul_frobeniusPerronChar_eq_sum [Fintype ι] (i j : ι) :
    h.frobeniusPerronChar (b i) * h.frobeniusPerronChar (b j) =
      ∑ k, (b.repr (b i * b j) k : ℝ) * h.frobeniusPerronChar (b k) := by
  rw [← map_mul, b.apply_eq_sum_repr_zsmul h.frobeniusPerronChar]
  simp [zsmul_eq_mul]

/-- **The square of a dimension.** The product `b i * b i*` contains the unit exactly once, so
`d i ^ 2 = 1 + ∑_{k ≠ e} N_{i i*}^k d k`. -/
theorem frobeniusPerronChar_sq [Fintype ι] [DecidableEq ι] (i : ι) :
    h.frobeniusPerronChar (b i) ^ 2 =
      1 + ∑ k ∈ Finset.univ.erase e,
        (b.repr (b i * b (dual i)) k : ℝ) * h.frobeniusPerronChar (b k) := by
  calc h.frobeniusPerronChar (b i) ^ 2
      = h.frobeniusPerronChar (b i) * h.frobeniusPerronChar (b (dual i)) := by
        rw [h.frobeniusPerronChar_dual, sq]
    _ = _ := by
      rw [h.frobeniusPerronChar_mul_frobeniusPerronChar_eq_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ e), h.repr_mul_dual_unit,
        h.frobeniusPerronChar_unit, Int.cast_one, one_mul]

/-- Every dimension of a fusion ring is at least `1`. -/
theorem one_le_frobeniusPerronChar (i : ι) : 1 ≤ h.frobeniusPerronChar (b i) := by
  classical
  have := Fintype.ofFinite ι
  rw [← one_le_sq_iff₀ (h.frobeniusPerronChar_nonneg i), h.frobeniusPerronChar_sq,
    le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg
    (Int.cast_nonneg (h.repr_mul_nonneg i (dual i) k)) (h.frobeniusPerronChar_nonneg k)

/-- The dimensions of a fusion ring are positive. -/
theorem frobeniusPerronChar_pos (i : ι) : 0 < h.frobeniusPerronChar (b i) :=
  zero_lt_one.trans_le (h.one_le_frobeniusPerronChar i)

end FrobeniusPerron

section GlobalDim

variable [Fintype ι]

/-- The **Frobenius–Perron dimension** of a fusion ring: the sum of the squares of the dimensions of
its basis elements. -/
def frobeniusPerronGlobalDim : ℝ :=
  ∑ i, h.frobeniusPerronChar (b i) ^ 2

/-- The defining formula of `Module.Basis.IsBasedRing.frobeniusPerronGlobalDim`. -/
theorem frobeniusPerronGlobalDim_def :
    h.frobeniusPerronGlobalDim = ∑ i, h.frobeniusPerronChar (b i) ^ 2 :=
  (rfl)

/-- The Frobenius–Perron dimension of a fusion ring is at least `1`. -/
theorem one_le_frobeniusPerronGlobalDim : 1 ≤ h.frobeniusPerronGlobalDim := by
  rw [frobeniusPerronGlobalDim_def]
  refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ e))
  rw [h.frobeniusPerronChar_unit, one_pow]

/-- A fusion ring is **half-Frobenius** if the quotient of its Frobenius–Perron dimension by the
square of the dimension of each basis element is an algebraic integer; equivalently, the square root
of the Frobenius–Perron dimension is divisible by every dimension in the algebraic integers. -/
def IsHalfFrobenius : Prop :=
  ∀ i, IsIntegral ℤ (h.frobeniusPerronGlobalDim / h.frobeniusPerronChar (b i) ^ 2)

/-- The defining property of `Module.Basis.IsBasedRing.IsHalfFrobenius`. -/
theorem isHalfFrobenius_iff :
    h.IsHalfFrobenius ↔
      ∀ i, IsIntegral ℤ (h.frobeniusPerronGlobalDim / h.frobeniusPerronChar (b i) ^ 2) :=
  Iff.rfl

end GlobalDim

end IsBasedRing

end Module.Basis

namespace MonoidAlgebra

variable (G : Type*) [Group G]

/-- The integral group ring of a group is a unital based ring: its basis is the group, with unit
index `1` and duality `g ↦ g⁻¹`. -/
theorem isBasedRing_basis : (MonoidAlgebra.basis G ℤ).IsBasedRing 1 fun g ↦ g⁻¹ := by
  classical
  have hrepr (g₁ g₂ k : G) : (MonoidAlgebra.basis G ℤ).repr
      (MonoidAlgebra.basis G ℤ g₁ * MonoidAlgebra.basis G ℤ g₂) k =
        if g₁ * g₂ = k then 1 else 0 := by
    rw [basis_apply, basis_apply, single_mul_single, one_mul, ← basis_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  refine ⟨by rw [basis_apply, one_def], fun i j k ↦ ?_, fun i j k ↦ ?_, fun i ↦ ?_,
    fun i j hij ↦ ?_⟩
  · rw [hrepr]
    positivity
  · simp only [hrepr, ← mul_inv_rev, inv_inj]
  · rw [hrepr, ite_eq_left (mul_inv_cancel i)]
  · rw [hrepr, ite_eq_right (mt eq_inv_of_mul_eq_one_right hij)]

/-- The Frobenius–Perron character of the integral group ring of a finite group is the
augmentation: it sends `n • g` to `n`, so every group element has dimension `1`. -/
@[simp]
theorem frobeniusPerronChar_single [Finite G] (g : G) (n : ℤ) :
    (isBasedRing_basis G).frobeniusPerronChar (single g n) = n := by
  have h : ((MonoidAlgebra.lift ℤ ℝ G (1 : G →* ℝ)).toRingHom : MonoidAlgebra ℤ G →+* ℝ) =
      (isBasedRing_basis G).frobeniusPerronChar :=
    (isBasedRing_basis G).eq_frobeniusPerronChar fun g ↦ by simp
  rw [← h]
  simp

/-- The Frobenius–Perron dimension of the integral group ring of a finite group is the order of the
group. -/
@[simp]
theorem frobeniusPerronGlobalDim_basis [Fintype G] :
    (isBasedRing_basis G).frobeniusPerronGlobalDim = Fintype.card G := by
  simp [Module.Basis.IsBasedRing.frobeniusPerronGlobalDim_def]

end MonoidAlgebra
