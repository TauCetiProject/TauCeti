/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Multiplication by powers between homogeneous pieces

For a multiplicative family of submodules and an element `ℓ` of degree one,
`TauCeti.Lefschetz.powMul` maps degree `p` to degree `q ≥ p` by multiplying on the left
by `ℓ ^ (q - p)`. These maps compose through intermediate degrees. Injectivity from
degree `p` to degree `s` implies injectivity from `p` to every `q` with `p ≤ q ≤ s`.
No unit in degree zero is needed.

`powMul_bijective_iff_bijOn` expresses bijectivity using the ambient product.
For complementary degrees `q` and `r - q` with `2 * q ≤ r`, `coe_powMul_lefschetz`
gives the exponent `r - 2 * q`.
-/

public noncomputable section

open LinearMap Function

namespace TauCeti.Lefschetz

/-- Multiplication by the power with exponent `q - p` takes degree `p` to degree `q`. -/
theorem pow_mul_mem_graded {R S : Type*} [Monoid R] [SetLike S R] {A : ℕ → S}
    [SetLike.GradedMul A] (ℓ : A 1) {p q : ℕ} (h : p ≤ q) (x : R) (hx : x ∈ A p) :
    (ℓ : R) ^ (q - p) * x ∈ A q := by
  induction q, h using Nat.le_induction with
  | base => simpa using hx
  | succ q h ih =>
    rw [Nat.succ_sub h, pow_succ', mul_assoc]
    have hm := SetLike.mul_mem_graded ℓ.property ih
    rwa [add_comm 1 q] at hm

variable {K R : Type*} [Semiring K] [Semiring R] [Module K R] [SMulCommClass K R R]
  {A : ℕ → Submodule K R} [SetLike.GradedMul A] (ℓ : A 1) {p q s : ℕ}

/-- Multiplication from degree `p` to degree `q` by the corresponding power of `ℓ`. -/
def powMul (p q : ℕ) (h : p ≤ q) : A p →ₗ[K] A q :=
  (mulLeft K ((ℓ : R) ^ (q - p))).restrict
    (by simpa only [mulLeft_apply] using pow_mul_mem_graded ℓ h)

/-- The power map is left multiplication restricted to the source and target pieces. -/
theorem powMul_def (p q : ℕ) (h : p ≤ q) :
    powMul ℓ p q h =
      (mulLeft K ((ℓ : R) ^ (q - p))).restrict
        (by simpa only [mulLeft_apply] using pow_mul_mem_graded ℓ h) := (rfl)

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
    fun x hx ↦ pow_mul_mem_graded ℓ h x hx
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

end TauCeti.Lefschetz
