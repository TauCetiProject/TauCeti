/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Pontryagin self-duality of a vector space through a pairing

Let `F` be a topological field, `ψ` a nontrivial continuous additive character of `F` with values
in the unit circle, `V` a topological `F`-vector space and `B : V × V → F` a continuous bilinear
pairing. Every `y : V` gives the continuous character `x ↦ ψ (B x y)` of `V`; this is the map
`AddChar.pairingDual ψ B : Multiplicative V →* PontryaginDual (Multiplicative V)`.

This file reduces the Pontryagin self-duality of `V` to the case `V = F` of the field itself:

* `pairingDual` is continuous for the compact-open topology on the dual
  (`AddChar.continuous_pairingDual`);
* it is injective when `B` is nondegenerate in its second variable
  (`AddChar.pairingDual_injective`);
* if every continuous character of `F` is `x ↦ ψ (a x)` for some `a : F`, `V` is finite
  dimensional and `y ↦ B (·, y)` is bijective onto the dual space, then every continuous character
  of `V` is `x ↦ ψ (B x y)` for exactly one `y` (`AddChar.pairingDual_surjective`). On a basis
  `e` of `V` the character restricts to characters `t ↦ χ (t • eᵢ)` of `F`, which are
  `t ↦ ψ (aᵢ t)`; so `χ = ψ ∘ ℓ` for the linear form `ℓ` with `ℓ (eᵢ) = aᵢ`, and `ℓ = B (·, y)`;
* when moreover `V` is locally compact and σ-compact, `pairingDual` is an isomorphism of
  topological groups (`AddChar.pairingContinuousMulEquiv`), by the open mapping theorem for
  locally compact groups (`MonoidHom.isOpenMap_of_sigmaCompact`).

## Main definitions

* `AddChar.pairingDual`: `y ↦ (x ↦ ψ (B x y))`.
* `AddChar.pairingContinuousMulEquiv`: the topological isomorphism of `V` onto its Pontryagin dual.

## Main results

* `AddChar.pairingDual_injective`, `AddChar.pairingDual_surjective`,
  `AddChar.pairingDual_bijective`: `pairingDual` is bijective.
* `AddChar.isOpenMap_pairingDual`: `pairingDual` is open.
* `AddChar.bijective_flip_mul`, `LinearMap.BilinForm.Nondegenerate.bijective_flip`: the
  bijectivity hypothesis holds for `B (x, y) = x y` on `F` and for nondegenerate bilinear forms.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §2.2, Lemma 2.2.1.
* A. Weil, *Basic Number Theory*, Chapter II, §5, Theorem 3.
-/

@[expose] public section

noncomputable section

open Function Topology

namespace AddChar

variable {F V : Type*} [Field F] [TopologicalSpace F] [AddCommGroup V] [Module F V]
  [TopologicalSpace V] (ψ : AddChar F Circle) (B : V →ₗ[F] V →ₗ[F] F)

/-- The continuous character `x ↦ ψ (B x y)` of `V`, as an element of the Pontryagin dual. -/
def pairingCharacter (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2) (y : V) :
    PontryaginDual (Multiplicative V) where
  toFun x := ψ (B x.toAdd y)
  map_one' := by simp
  map_mul' x x' := by simp [AddChar.map_add_eq_mul]
  continuous_toFun := hψ.comp (hB.comp (continuous_toAdd.prodMk continuous_const))

@[simp]
theorem pairingCharacter_apply (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2)
    (y x : V) : pairingCharacter ψ B hψ hB y (.ofAdd x) = ψ (B x y) :=
  rfl

/-- **The pairing map into the Pontryagin dual**: `y ↦ (x ↦ ψ (B x y))`, as a homomorphism from
`V` to its Pontryagin dual. -/
def pairingDual (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2) :
    Multiplicative V →* PontryaginDual (Multiplicative V) where
  toFun y := pairingCharacter ψ B hψ hB y.toAdd
  map_one' := PontryaginDual.ext fun x ↦ show ψ (B x.toAdd 0) = 1 by simp
  map_mul' y y' := PontryaginDual.ext fun x ↦
    show ψ (B x.toAdd (y.toAdd + y'.toAdd)) = ψ (B x.toAdd y.toAdd) * ψ (B x.toAdd y'.toAdd) by
      simp [AddChar.map_add_eq_mul]

@[simp]
theorem pairingDual_apply_apply (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2)
    (y x : V) : pairingDual ψ B hψ hB (.ofAdd y) (.ofAdd x) = ψ (B x y) :=
  rfl

variable {ψ B}

/-- `pairingDual` is continuous for the compact-open topology on the Pontryagin dual. -/
theorem continuous_pairingDual (hψ : Continuous ψ)
    (hB : Continuous fun p : V × V ↦ B p.1 p.2) : Continuous (pairingDual ψ B hψ hB) := by
  refine (ContinuousMonoidHom.isInducing_toContinuousMap _ _).continuous_iff.2 ?_
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact hψ.comp (hB.comp ((continuous_toAdd.comp continuous_snd).prodMk
    (continuous_toAdd.comp continuous_fst)))

/-- **Injectivity of the pairing map.** If `ψ` is nontrivial and `B x y = 0` for every `x` only
when `y = 0`, then distinct `y` give distinct characters `x ↦ ψ (B x y)`. -/
theorem pairingDual_injective (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2)
    (h1 : ψ ≠ 1) (hB' : Injective B.flip) : Injective (pairingDual ψ B hψ hB) := by
  refine (injective_iff_map_eq_one _).2 fun y hy ↦ ?_
  have hprim := IsPrimitive.of_ne_one h1
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, B x y.toAdd ≠ 0 := by
    by_contra! h
    exact hne (toAdd_eq_zero.1 (hB' (LinearMap.ext fun x ↦ by simpa using h x)))
  refine hprim hx (DFunLike.ext _ _ fun t ↦ ?_)
  have := DFunLike.congr_fun hy (.ofAdd (t • x))
  rw [← ofAdd_toAdd y, pairingDual_apply_apply] at this
  simpa [mul_comm, mulShift_apply] using this

/-- **Surjectivity of the pairing map.** Suppose that every continuous character of `F` is
`t ↦ ψ (a t)` for some `a`, that `V` is finite dimensional with continuous scalar multiplication,
and that `y ↦ B (·, y)` is surjective onto the dual space. Then every continuous character of `V`
is `x ↦ ψ (B x y)` for some `y`. -/
theorem pairingDual_surjective [ContinuousSMul F V] [FiniteDimensional F V]
    (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2)
    (hF : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hB' : Surjective B.flip) : Surjective (pairingDual ψ B hψ hB) := by
  intro χ
  let b := Module.finBasis F V
  -- Each coordinate line carries the continuous character `t ↦ χ (t • bᵢ)` of `F`.
  have hline (i : Fin (Module.finrank F V)) :
      ∃ a, ∀ t, χ (.ofAdd (t • b i)) = ψ (a * t) := by
    let χi : AddChar F Circle :=
      { toFun t := χ (.ofAdd (t • b i))
        map_zero_eq_one' := by simp
        map_add_eq_mul' s t := by rw [add_smul, ofAdd_add, map_mul] }
    obtain ⟨a, ha⟩ := hF χi (χ.continuous.comp (continuous_ofAdd.comp
      (continuous_id.smul continuous_const)))
    exact ⟨a, fun t ↦ by simpa [χi, mulShift_apply] using DFunLike.congr_fun ha t⟩
  choose a ha using hline
  -- The linear form with `ℓ (bᵢ) = aᵢ` is `B (·, y)` for some `y`.
  obtain ⟨y, hy⟩ := hB' (b.constr F a)
  refine ⟨.ofAdd y, PontryaginDual.ext fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, Multiplicative.ofAdd v = x := ⟨x.toAdd, rfl⟩
  have hsum (f : Fin (Module.finrank F V) → F) : ψ (∑ i, f i) = ∏ i, ψ (f i) := by
    have := map_prod ψ.toMonoidHom (fun i ↦ Multiplicative.ofAdd (f i)) Finset.univ
    rw [← ofAdd_sum] at this
    simp only [toMonoidHom_apply, toAdd_ofAdd] at this
    exact this
  rw [pairingDual_apply_apply, ← LinearMap.flip_apply, hy, Module.Basis.constr_apply_fintype,
    hsum]
  conv_rhs => rw [← b.sum_repr v, ofAdd_sum, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [ha, Module.Basis.equivFun_apply, smul_eq_mul, mul_comm]

/-- **The pairing map is bijective** under the hypotheses of `pairingDual_injective` and
`pairingDual_surjective`. -/
theorem pairingDual_bijective [ContinuousSMul F V] [FiniteDimensional F V]
    (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2) (h1 : ψ ≠ 1)
    (hF : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hB' : Bijective B.flip) : Bijective (pairingDual ψ B hψ hB) :=
  ⟨pairingDual_injective hψ hB h1 hB'.1, pairingDual_surjective hψ hB hF hB'.2⟩

/-! ### The field itself -/

omit [TopologicalSpace F] in
/-- For the field itself and the pairing `B (x, y) = x y`, `y ↦ B (·, y)` is bijective onto the
dual space. -/
theorem bijective_flip_mul : Bijective (LinearMap.mul F F).flip := by
  refine ⟨fun y y' h ↦ by simpa using LinearMap.congr_fun h 1, fun ℓ ↦ ⟨ℓ 1, ?_⟩⟩
  ext
  simp

omit [TopologicalSpace F] [TopologicalSpace V] in
/-- For a nondegenerate bilinear form `B` on a finite-dimensional space, `y ↦ B (·, y)` is a
bijection onto the dual space. -/
theorem _root_.LinearMap.BilinForm.Nondegenerate.bijective_flip [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate) : Bijective B.flip := by
  convert (B.flip.toDual hB.flip).bijective using 1
  ext y x
  simp [LinearMap.BilinForm.toDual_def]

variable [IsTopologicalAddGroup V] [LocallyCompactSpace V] [SigmaCompactSpace V]
  [ContinuousSMul F V] [FiniteDimensional F V]

/-- **The pairing map is open**, by the open mapping theorem for the σ-compact group `V` and the
locally compact Hausdorff group `PontryaginDual V`. -/
theorem isOpenMap_pairingDual (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2)
    (hF : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hB' : Surjective B.flip) : IsOpenMap (pairingDual ψ B hψ hB) := by
  have : SigmaCompactSpace (Multiplicative V) := ‹SigmaCompactSpace V›
  have : LocallyCompactSpace (Multiplicative V) := ‹LocallyCompactSpace V›
  exact (pairingDual ψ B hψ hB).isOpenMap_of_sigmaCompact (pairingDual_surjective hψ hB hF hB')
    (continuous_pairingDual hψ hB)

variable (ψ B) in
/-- **Pontryagin self-duality of `V`**: under the hypotheses of `pairingDual_bijective`, for `V`
locally compact and σ-compact, `y ↦ (x ↦ ψ (B x y))` is an isomorphism of topological groups from
`V` onto its Pontryagin dual. The inverse is continuous by the open mapping theorem. -/
def pairingContinuousMulEquiv (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2)
    (h1 : ψ ≠ 1) (hF : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hB' : Bijective B.flip) : Multiplicative V ≃ₜ* PontryaginDual (Multiplicative V) :=
  let e := MulEquiv.ofBijective (pairingDual ψ B hψ hB) (pairingDual_bijective hψ hB h1 hF hB')
  { e with
    continuous_toFun := continuous_pairingDual hψ hB
    continuous_invFun := (Equiv.toHomeomorphOfContinuousOpen e.toEquiv
      (continuous_pairingDual hψ hB) (isOpenMap_pairingDual hψ hB hF hB'.2)).symm.continuous }

@[simp]
theorem pairingContinuousMulEquiv_apply_apply (hψ : Continuous ψ)
    (hB : Continuous fun p : V × V ↦ B p.1 p.2) (h1 : ψ ≠ 1)
    (hF : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hB' : Bijective B.flip) (y x : V) :
    pairingContinuousMulEquiv ψ B hψ hB h1 hF hB' (.ofAdd y) (.ofAdd x) = ψ (B x y) :=
  rfl

end AddChar
