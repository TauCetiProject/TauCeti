/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic

/-!
# Determination of Weil-group representations from linear extensions on Weil pairs

Let `W` be a group equipped with an integer degree map `α : W → ℤ` satisfying `α w⁻¹ = -α w`
(modeling the Weil group `W_K` with the exponent of arithmetic Frobenius), and call `(s, m)` with
`s : W` and `m : ℕ` a *Weil pair* when `α s = -(m : ℤ)`. Every `w : W` either has `α w ≤ 0`,
giving the Weil pair `(w, (-α w).toNat)`, or has `0 < α w`, giving the Weil pair
`(w⁻¹, (α w).toNat)` for `w⁻¹`.

Consequently, for any `E`-submodule `D : Submodule E (B ⊗[F] V)` (such as `D_pst(V) = D_pcris(V)`
or `D_B(V)`), a representation `r : Representation E W D` is uniquely determined on all of `W` by
any family of `B`-linear extensions `β s m h : Module.End B (B ⊗[F] V)` agreeing with `r s` on `D`
over all Weil pairs `(s, m)`: for `α w ≤ 0`, `r w` is the restriction of `β w (-α w).toNat`, and
for `0 ≤ α w`, `r w` is the inverse of the restriction of `β w⁻¹ (α w).toNat`.

## Main results

* `Representation.eq_of_linearExt_eq_on_weilPairs`: two representations `r₁, r₂` of `W` on
  `D : Submodule E (B ⊗[F] V)` whose `B`-linear extensions agree on all Weil pairs `(s, m)` are
  equal on all of `W`.
* `Representation.eq_of_periodLinearExt_eq_on_weilPairs`: specialization to
  `Representation.periodLinearExt` when `ρ.periodComparison B E` is bijective.
* `Representation.exists_weilPair_apply_eq_of_nonpos`: for `α w ≤ 0`, `r w` agrees on `D` with
  `β w m h` for `m = (-α w).toNat`.
* `Representation.exists_weilPair_inv_apply_eq_of_nonneg`: for `0 ≤ α w`, `β w⁻¹ m h` is a left
  inverse to `r w` on `D` for `m = (α w).toNat`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque **223**
  (1994), Exp. VIII.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

section Submodule

variable {F B E V W : Type*} [CommSemiring F] [CommSemiring B] [Algebra F B]
  [AddCommMonoid V] [Module F V] [CommSemiring E] [Algebra E B] [SMulCommClass F E B]
  [Group W]

/-- **Determination of a Weil-group representation from `B`-linear extensions on Weil pairs.**
If `α : W → ℤ` satisfies `α w⁻¹ = -α w`, and two representations `r₁, r₂ : Representation E W D`
on an `E`-submodule `D ≤ B ⊗[F] V` admit `B`-linear extensions `β₁, β₂` over all Weil pairs
`(s, m)` (`α s = -(m : ℤ)`) that coincide on every Weil pair, then `r₁ = r₂` on all of `W`. -/
theorem eq_of_linearExt_eq_on_weilPairs (α : W → ℤ) (hα_inv : ∀ w : W, α w⁻¹ = -α w)
    {D : Submodule E (B ⊗[F] V)} {r₁ r₂ : Representation E W D}
    (β₁ β₂ : (s : W) → (m : ℕ) → α s = -(m : ℤ) → Module.End B (B ⊗[F] V))
    (hβ₁ : ∀ (s : W) (m : ℕ) (h : α s = -(m : ℤ)) (x : D), β₁ s m h x = r₁ s x)
    (hβ₂ : ∀ (s : W) (m : ℕ) (h : α s = -(m : ℤ)) (x : D), β₂ s m h x = r₂ s x)
    (heq : ∀ (s : W) (m : ℕ) (h : α s = -(m : ℤ)), β₁ s m h = β₂ s m h) :
    r₁ = r₂ := by
  have hnonpos : ∀ s : W, α s ≤ 0 → r₁ s = r₂ s := fun s hs ↦ by
    have hm : α s = -((-α s).toNat : ℤ) := by omega
    ext x
    have h := LinearMap.congr_fun (heq s (-α s).toNat hm) (x : B ⊗[F] V)
    rw [hβ₁ s (-α s).toNat hm x, hβ₂ s (-α s).toNat hm x] at h
    exact h
  ext w : 1
  rcases le_or_gt (α w) 0 with hw | hw
  · exact hnonpos w hw
  · have hinv : r₁ w⁻¹ = r₂ w⁻¹ := hnonpos w⁻¹ (by rw [hα_inv]; omega)
    calc r₁ w = r₁ w * (r₂ w⁻¹ * r₂ w) := by rw [← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = (r₁ w * r₁ w⁻¹) * r₂ w := by rw [← mul_assoc, hinv]
      _ = r₂ w := by rw [← map_mul, mul_inv_cancel, map_one, one_mul]

/-- When `α w ≤ 0`, `w` forms a Weil pair `(w, m)` with `m = (-α w).toNat`, and `r w` agrees on
`D` with `β w m h`. -/
theorem exists_weilPair_apply_eq_of_nonpos (α : W → ℤ) {D : Submodule E (B ⊗[F] V)}
    (r : Representation E W D)
    (β : (s : W) → (m : ℕ) → α s = -(m : ℤ) → Module.End B (B ⊗[F] V))
    (hβ : ∀ (s : W) (m : ℕ) (h : α s = -(m : ℤ)) (x : D), β s m h x = r s x)
    {w : W} (hw : α w ≤ 0) :
    ∃ (m : ℕ) (h : α w = -(m : ℤ)), ∀ x : D, (r w x : B ⊗[F] V) = β w m h x := by
  have hm : α w = -((-α w).toNat : ℤ) := by omega
  exact ⟨(-α w).toNat, hm, fun x ↦ (hβ w (-α w).toNat hm x).symm⟩

/-- When `0 ≤ α w`, `w⁻¹` forms a Weil pair `(w⁻¹, m)` with `m = (α w).toNat`, and `β w⁻¹ m h`
acts as a left inverse to `r w` on `D` (identifying `r w` as `(r w⁻¹)⁻¹`). -/
theorem exists_weilPair_inv_apply_eq_of_nonneg (α : W → ℤ) (hα_inv : ∀ w : W, α w⁻¹ = -α w)
    {D : Submodule E (B ⊗[F] V)} (r : Representation E W D)
    (β : (s : W) → (m : ℕ) → α s = -(m : ℤ) → Module.End B (B ⊗[F] V))
    (hβ : ∀ (s : W) (m : ℕ) (h : α s = -(m : ℤ)) (x : D), β s m h x = r s x)
    {w : W} (hw : 0 ≤ α w) :
    ∃ (m : ℕ) (h : α w⁻¹ = -(m : ℤ)), ∀ x : D, β w⁻¹ m h (r w x) = x := by
  have hm : α w⁻¹ = -((α w).toNat : ℤ) := by rw [hα_inv]; omega
  refine ⟨(α w).toNat, hm, fun x ↦ ?_⟩
  rw [hβ w⁻¹ (α w).toNat hm (r w x), ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
    one_apply_eq_self]

end Submodule

section PeriodLinearExt

variable {F G B E V W : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B] [Group W]

/-- When Fontaine's comparison map `ρ.periodComparison B E` is bijective, two representations
`r₁, r₂ : Representation E W (ρ.periodInvariants B E)` whose `B`-linear extensions
`ρ.periodLinearExt B E hbij (rᵢ s)` agree on all Weil pairs `(s, m)` are equal on all of `W`. -/
theorem eq_of_periodLinearExt_eq_on_weilPairs (ρ : Representation F G V)
    (hbij : Function.Bijective (ρ.periodComparison B E)) (α : W → ℤ)
    (hα_inv : ∀ w : W, α w⁻¹ = -α w) {r₁ r₂ : Representation E W (ρ.periodInvariants B E)}
    (heq : ∀ (s : W) (m : ℕ), α s = -(m : ℤ) →
      ρ.periodLinearExt B E hbij (r₁ s) = ρ.periodLinearExt B E hbij (r₂ s)) :
    r₁ = r₂ :=
  eq_of_linearExt_eq_on_weilPairs α hα_inv
    (fun s _ _ ↦ ρ.periodLinearExt B E hbij (r₁ s))
    (fun s _ _ ↦ ρ.periodLinearExt B E hbij (r₂ s))
    (fun s _ _ x ↦ ρ.periodLinearExt_apply_coe hbij (r₁ s) x)
    (fun s _ _ x ↦ ρ.periodLinearExt_apply_coe hbij (r₂ s) x)
    (fun s m h ↦ heq s m h)

end PeriodLinearExt

end Representation
