/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.GradedMonoid
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Multiplication by powers between homogeneous pieces

For a multiplicative family of submodules and an element `ℓ` of degree one,
`TauCeti.Lefschetz.powMul` maps degree `p` to degree `q ≥ p` by multiplying on the left
by `ℓ ^ (q - p)`. These maps compose through intermediate degrees. Injectivity from
degree `p` to degree `s` implies injectivity from `p` to every `q` with `p ≤ q ≤ s`.

`powMul_bijective_iff_bijOn` expresses bijectivity using the ambient product.
For complementary degrees `q` and `r - q` with `2 * q ≤ r`, `coe_powMul_lefschetz`
gives the exponent `r - 2 * q`. Below the middle degree,
`powMul_succ_injective_of_powMul_injective` gives injectivity of multiplication by `ℓ`
from injectivity of the map to the complementary degree, and `powMul_injective_of_le_min`
gives injectivity from degree `i` to every degree `n ≤ r` with `i ≤ min n (r - n)`.

Suppose the scalars form a division ring and left multiplication commutes with scalars.
Assume the power map from degree `a` to degree `b` is injective.
For `a ≤ i ≤ b`, `powMul_bijective_of_powMul_injective_of_finrank_le` gives a bijection
from `A a` to `A i` if `A i` is finite-dimensional of dimension at most that of `A a`.
Then `powMul_bijective_of_finrank_le` gives a bijection between any two such pieces
in increasing order.

For the truncated polynomial algebra in Adiprasito, Huh and Katz,
*Hodge theory for combinatorial geometries*, Lemma 7.8, this gives the intermediate
isomorphisms on the interval of constant dimension.
-/

public noncomputable section

open LinearMap Function

namespace TauCeti.Lefschetz

section Semiring

variable {K R : Type*} [Semiring K] [Semiring R] [Module K R] [SMulCommClass K R R]
  {A : ℕ → Submodule K R} [SetLike.GradedMul A] (ℓ : A 1) {p q s : ℕ}

/-- Multiplication from degree `p` to degree `q` by the corresponding power of `ℓ`. -/
def powMul (p q : ℕ) (h : p ≤ q) : A p →ₗ[K] A q :=
  (mulLeft K ((ℓ : R) ^ (q - p))).restrict
    (fun _ hx ↦ by simpa only [mulLeft_apply] using SetLike.pow_mul_mem_graded ℓ.property h hx)

/-- The power map is left multiplication restricted to the source and target pieces. -/
theorem powMul_def (p q : ℕ) (h : p ≤ q) :
    powMul ℓ p q h =
      (mulLeft K ((ℓ : R) ^ (q - p))).restrict
        (fun _ hx ↦ by
          simpa only [mulLeft_apply] using SetLike.pow_mul_mem_graded ℓ.property h hx) := (rfl)

/-- The underlying product in the algebra. -/
@[simp] theorem coe_powMul (h : p ≤ q) (x : A p) :
    (powMul ℓ p q h x : R) = (ℓ : R) ^ (q - p) * x := by
  simp only [powMul_def, LinearMap.coe_restrict_apply, LinearMap.mulLeft_apply]

/-- Between complementary degrees the power map multiplies by the Lefschetz power. -/
theorem coe_powMul_lefschetz {r : ℕ} (h : q ≤ r - q) (x : A q) :
    (powMul ℓ q (r - q) h x : R) = (ℓ : R) ^ (r - 2 * q) * x := by
  rw [coe_powMul, Nat.sub_sub, two_mul]

/-- The power map is bijective exactly when the ambient product gives a bijection
between the two homogeneous pieces. -/
theorem powMul_bijective_iff_bijOn (h : p ≤ q) :
    Bijective (powMul ℓ p q h) ↔
      Set.BijOn (fun a ↦ (ℓ : R) ^ (q - p) * a) (A p) (A q) := by
  have hm : Set.MapsTo (fun a ↦ (ℓ : R) ^ (q - p) * a) (A p) (A q) :=
    fun _ hx ↦ SetLike.pow_mul_mem_graded ℓ.property h hx
  have he : ⇑(powMul ℓ p q h) = hm.restrict _ _ _ := by
    funext x
    apply Subtype.ext
    rw [coe_powMul, Set.MapsTo.val_restrict_apply]
  rw [he, Bijective, hm.restrict_inj, hm.restrict_surjective_iff, Set.BijOn, and_iff_right hm]

/-- Multiplication by `ℓ ^ 0` from a degree to itself is the identity. -/
@[simp] theorem powMul_refl (q : ℕ) : powMul ℓ q q (le_refl q) = LinearMap.id := by
  ext
  simp

/-- Powers between successive pieces compose. -/
@[simp] theorem powMul_comp_powMul (h : p ≤ q) (h' : q ≤ s) :
    powMul ℓ q s h' ∘ₗ powMul ℓ p q h = powMul ℓ p s (h.trans h') := by
  ext
  simp only [LinearMap.comp_apply, coe_powMul, ← mul_assoc, ← pow_add, Nat.sub_add_sub_cancel h' h]

/-- Applying two successive powers gives the power between the outer degrees. -/
@[simp] theorem powMul_powMul (h : p ≤ q) (h' : q ≤ s) (x : A p) :
    powMul ℓ q s h' (powMul ℓ p q h x) = powMul ℓ p s (h.trans h') x := by
  rw [← LinearMap.comp_apply, powMul_comp_powMul]

variable {ℓ}

/-- Injectivity of a Lefschetz power implies injectivity up to every intermediate degree. -/
theorem powMul_injective_of_powMul_injective (hp : p ≤ q) (hs : q ≤ s)
    (hl : Injective (powMul ℓ p s (hp.trans hs))) : Injective (powMul ℓ p q hp) := by
  rw [← powMul_comp_powMul ℓ hp hs, LinearMap.coe_comp] at hl
  exact hl.of_comp

/-- Below the middle degree, injectivity of the power map from degree `q` to degree `r - q`
implies injectivity of multiplication by `ℓ` from degree `q` to degree `q + 1`. -/
theorem powMul_succ_injective_of_powMul_injective {r : ℕ} (hq : 2 * q < r)
    (hl : Injective (powMul ℓ q (r - q) (by omega))) :
    Injective (powMul ℓ q (q + 1) (Nat.le_succ q)) :=
  powMul_injective_of_powMul_injective (Nat.le_succ q) (by omega) hl

/-- Multiplication by `ℓ ^ (n - i)` from degree `i` to degree `n ≤ r` is injective for
`i ≤ min n (r - n)` whenever, for `i < n`, the power map from degree `i` to the complementary
degree `r - i` is injective. -/
theorem powMul_injective_of_le_min {r n i : ℕ} (hn : n ≤ r) (hi : i ≤ min n (r - n))
    (hl : i < n → Injective (powMul ℓ i (r - i) (by omega))) :
    Injective (powMul ℓ i n (by omega)) := by
  obtain ⟨hin, hir⟩ := le_min_iff.mp hi
  rcases hin.lt_or_eq with hin | rfl
  · exact powMul_injective_of_powMul_injective (s := r - i) hin.le (by omega) (hl hin)
  · rw [powMul_refl]
    exact injective_id

end Semiring

variable {K R : Type*} [DivisionRing K] [Semiring R] [Module K R] [SMulCommClass K R R]
  {A : ℕ → Submodule K R} [SetLike.GradedMul A] {ℓ : A 1} {a b i j : ℕ}

/-- If the power from degree `a` to degree `b` is injective, the power from `a` to an
intermediate degree `i` is bijective when `A i` is finite-dimensional and its dimension
is at most that of `A a`. -/
theorem powMul_bijective_of_powMul_injective_of_finrank_le [Module.Finite K (A i)]
    (hai : a ≤ i) (hib : i ≤ b) (hl : Injective (powMul ℓ a b (hai.trans hib)))
    (hi : Module.finrank K (A i) ≤ Module.finrank K (A a)) :
    Bijective (powMul ℓ a i hai) := by
  let : AddCommGroup R := Module.addCommMonoidToAddCommGroup K
  have hinj := powMul_injective_of_powMul_injective hai hib hl
  refine ⟨hinj, range_eq_top.mp (Submodule.eq_of_le_of_finrank_le le_top ?_)⟩
  rwa [finrank_top, finrank_range_of_inj hinj]

/-- If the power from `a` to `b` is injective, the power between any two degrees
`a ≤ i ≤ j ≤ b` is bijective provided both pieces are finite-dimensional and have
dimension at most that of `A a`. -/
theorem powMul_bijective_of_finrank_le [Module.Finite K (A i)] [Module.Finite K (A j)]
    (hai : a ≤ i) (hij : i ≤ j) (hjb : j ≤ b)
    (hl : Injective (powMul ℓ a b (hai.trans (hij.trans hjb))))
    (hi : Module.finrank K (A i) ≤ Module.finrank K (A a))
    (hj : Module.finrank K (A j) ≤ Module.finrank K (A a)) :
    Bijective (powMul ℓ i j hij) := by
  have hbij := powMul_bijective_of_powMul_injective_of_finrank_le hai (hij.trans hjb) hl hi
  rw [← Bijective.of_comp_iff _ hbij, ← LinearMap.coe_comp, powMul_comp_powMul]
  exact powMul_bijective_of_powMul_injective_of_finrank_le (hai.trans hij) hjb hl hj

end TauCeti.Lefschetz
