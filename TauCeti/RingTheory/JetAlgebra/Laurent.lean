/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
public import TauCeti.RingTheory.JetAlgebra.Basic
import TauCeti.RingTheory.HahnSeries.PowerSeries
import TauCeti.RingTheory.LaurentSeries.HasseDeriv

/-!
# Functions on arcs along Laurent series

Let `A` be a commutative algebra over `R` and let `φ : A → T⸨X⸩` be a homomorphism of algebras, that
is, a point of `Spec A` over the Laurent series, or an arc `t ↦ φ(t)` on the punctured disc. The
Taylor expansion `u ↦ φ(t + u) = ∑ₖ D⁽ᵏ⁾φ(t) uᵏ`, with the Hasse derivatives `D⁽ᵏ⁾`, is an arc in
`Spec A` over the ring `T⸨X⸩`. A function `G` on arcs, that is, an element of the arc algebra of
`A`, has a value on it. This gives a homomorphism of algebras
`TauCeti.ArcAlgebra.laurentLift φ : ArcAlgebra R A → T⸨X⸩`, with `a⁽ᵏ⁾ ↦ D⁽ᵏ⁾(φ a)`.

For the symmetric algebra `S(M)` of a module there is, for each integer `N`, the universal arc with
a pole of order `N`: it is `t ↦ t⁻ᴺ A(t)`, where `A(t) = ∑ₖ x⁽ᵏ⁾ tᵏ` is the universal arc without
poles. This is a homomorphism `TauCeti.ArcAlgebra.poleArc R M N` from `S(M)` to the Laurent series
over the arc algebra. On homogeneous elements of degree `d` it is `p ↦ t⁻ᵈᴺ ∑ₖ p⁽ᵏ⁾ tᵏ`.

## Main definitions

* `LaurentSeries.hasseSchmidtDerivation`: the Hasse derivatives of Laurent series over a commutative
  ring as a Hasse--Schmidt derivation.
* `TauCeti.ArcAlgebra.laurentLift`: the values of functions on arcs along a Laurent series.
* `TauCeti.ArcAlgebra.poleArc`: the universal arc with a pole of given order.

## Main results

* `TauCeti.ArcAlgebra.laurentLift_jetCoord`: the values of the jet coordinates.
* `TauCeti.ArcAlgebra.coeff_poleArc_of_mem_homogeneousSubmodule`: the value of a homogeneous
  element on the universal arc with a pole.
-/

public section

noncomputable section

open TauCeti
open scoped LaurentSeries PowerSeries

-- Match the coefficientwise algebra structure used by formal currents.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace LaurentSeries

variable (R T : Type*) [CommRing R] [CommRing T] [Algebra R T]

/-- The Hasse derivatives of Laurent series over a commutative ring, as a Hasse--Schmidt derivation
of infinite order. -/
def hasseSchmidtDerivation : HasseSchmidtDerivation R T⸨X⸩ T⸨X⸩ ⊤ where
  toFun k := hasseDeriv R k
  zeroth_map_one' := by ext n; simp
  leibniz' k _ f g := by
    have h (k : ℕ) (f : T⸨X⸩) : hasseDeriv R k f = hasseDeriv T k f := by ext n; simp
    simp only [h]
    exact hasseDeriv_mul k f g
  eq_zero_of_lt' k hk := by simp at hk

@[simp]
theorem hasseSchmidtDerivation_apply (k : ℕ) (f : T⸨X⸩) :
    hasseSchmidtDerivation R T k f = hasseDeriv R k f := (rfl)

end LaurentSeries

namespace TauCeti.ArcAlgebra

open HasseSchmidtAlgebra

/-! ### Values along a Laurent series -/

section Lift

variable {R A T : Type*} [CommRing R] [CommSemiring A] [Algebra R A] [CommRing T] [Algebra R T]

/-- **Functions on arcs along a Laurent series.** For a homomorphism `φ : A → T⸨X⸩`, the value of a
function `G` on arcs of `Spec A` at the arc `u ↦ φ(t + u)` over `T⸨X⸩`. It sends the jet coordinate
`a⁽ᵏ⁾` to the Hasse derivative `D⁽ᵏ⁾(φ a)`. -/
def laurentLift (φ : A →ₐ[R] T⸨X⸩) : ArcAlgebra R A →ₐ[R] T⸨X⸩ :=
  (HasseSchmidtAlgebra.homEquiv R A ⊤ _).symm
    ((LaurentSeries.hasseSchmidtDerivation R T).compAlgHom φ)

@[simp]
theorem laurentLift_jetCoord (φ : A →ₐ[R] T⸨X⸩) (a : A) (k : ℕ) :
    laurentLift φ (jetCoord R ⊤ a k) = LaurentSeries.hasseDeriv R k (φ a) := by
  simp [laurentLift]

/-- The value at `a⁽⁰⁾` is the Laurent series itself. -/
theorem laurentLift_jetCoord_zero (φ : A →ₐ[R] T⸨X⸩) (a : A) :
    laurentLift φ (jetCoord R ⊤ a 0) = φ a := by
  simp

end Lift

/-! ### The universal arc with a pole -/

section Pole

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

local notation "𝒜" => ArcAlgebra R (SymmetricAlgebra R M)

/-- **The universal arc with a pole of order `N`**, `t ↦ t⁻ᴺ A(t)` for the universal arc
`A(t) = ∑ₖ x⁽ᵏ⁾ tᵏ`: the homomorphism from `S(M)` to the Laurent series over its arc algebra with
`x ↦ t⁻ᴺ ∑ₖ x⁽ᵏ⁾ tᵏ` for `x : M`. -/
def poleArc (N : ℤ) : SymmetricAlgebra R M →ₐ[R] 𝒜⸨X⸩ :=
  SymmetricAlgebra.lift <| LinearMap.mulLeft R (HahnSeries.single (-N) (1 : 𝒜)) ∘ₗ
    ((HahnSeries.ofPowerSeriesAlg ℤ R).comp
      (homEquiv R (SymmetricAlgebra R M) 𝒜 (AlgHom.id R 𝒜))).toLinearMap ∘ₗ
        SymmetricAlgebra.ι R M

variable {R M}

/-- The value of a homogeneous element of degree `d` on the universal arc with a pole of order `N`
is `p(t⁻ᴺ A(t)) = t⁻ᵈᴺ ∑ₖ p⁽ᵏ⁾ tᵏ`. -/
theorem coeff_poleArc_of_mem_homogeneousSubmodule {d : ℕ} {p : SymmetricAlgebra R M}
    (hp : p ∈ SymmetricAlgebra.homogeneousSubmodule R M d) (N n : ℤ) :
    (poleArc R M N p).coeff n =
      if 0 ≤ n + d * N then jetCoord R ⊤ p (n + d * N).toNat else 0 := by
  rw [AlgHom.apply_eq_pow_mul_of_forall_ι_eq
    ((HahnSeries.ofPowerSeriesAlg ℤ R).comp
      (homEquiv R (SymmetricAlgebra R M) 𝒜 (AlgHom.id R 𝒜)))
    (poleArc R M N) (HahnSeries.single (-N) 1) (fun x ↦ by simp [poleArc]) hp,
    HahnSeries.single_pow, one_pow, HahnSeries.coeff_single_mul, one_mul, AlgHom.comp_apply,
    HahnSeries.coe_ofPowerSeriesAlg, PowerSeries.coeff_coe]
  have hn : n - d • -N = n + d * N := by simp
  rw [hn]
  split_ifs with h₁ h₂ h₂
  · omega
  · rfl
  · rw [coeff_homEquiv_apply, AlgHom.id_apply]
    congr 1
    omega
  · omega

/-- The value of a generator `x` on the universal arc with a pole of order `N` is
`t⁻ᴺ ∑ₖ x⁽ᵏ⁾ tᵏ`. -/
theorem coeff_poleArc_ι (N n : ℤ) (x : M) :
    (poleArc R M N (SymmetricAlgebra.ι R M x)).coeff n =
      if 0 ≤ n + N then jetCoord R ⊤ (SymmetricAlgebra.ι R M x) (n + N).toNat else 0 := by
  simpa using coeff_poleArc_of_mem_homogeneousSubmodule
    (SymmetricAlgebra.ι_mem_homogeneousSubmodule R M x) N n

end Pole

end TauCeti.ArcAlgebra
