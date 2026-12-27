/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Algebra.Module.Rat

/-!
# Raw single and double polylogarithm symbols

Goncharov and Rudenko present the weight-three and weight-four parts of their polylogarithmic
Lie coalgebra of a field `F` by *single symbols* `{x}ₙ` and *double symbols* `{x, y}ₙ₋₁,₁` for
units `x, y ∈ Fˣ`, modulo one generic functional equation on configurations of points of `ℙ¹(F)`
and all of its specializations. Before any relation is imposed, the symbols span the free
rational vector space on the disjoint union `Fˣ ⊔ (Fˣ × Fˣ)`.

This file defines that free module, `TauCeti.RawPolylogSymbols F`, with its single generators
`TauCeti.RawPolylogSymbols.single x` and double generators
`TauCeti.RawPolylogSymbols.double x y`. The same module serves as the raw module in weight three
(symbols `S₃(x)`, `D₂₁(x, y)`) and in weight four (symbols `S₄(x)`, `D₃₁(x, y)`); the weight only
enters through the relations and through the specialization table
(`TauCeti.RawPolylogSymbols.specializeAlong`).

## Main definitions

* `TauCeti.RawPolylogSymbols F`: the free `ℚ`-module on single and double symbols of units of `F`.
* `TauCeti.RawPolylogSymbols.basis`: its basis of generators, indexed by `Fˣ ⊕ (Fˣ × Fˣ)`.
* `TauCeti.RawPolylogSymbols.lift`: the linear map determined by values on the generators.
* `TauCeti.RawPolylogSymbols.map`: the linear map induced by a monoid hom `F →* K`, for
  instance a field embedding, acting on both arguments of every generator.
* `TauCeti.RawPolylogSymbols.single₀` and `TauCeti.RawPolylogSymbols.double₀`: the symbols of
  elements of a group with zero, with the convention that a symbol with an argument `0` is the
  zero vector. Functional equations are written with them, since their arguments are values of
  rational functions such as cross-ratios.
* `TauCeti.RawPolylogSymbols.weightFourReversal`: inversion on singles and exchange on doubles.

## Main results

* `TauCeti.RawPolylogSymbols.hom_ext` and `TauCeti.RawPolylogSymbols.lift_unique`: a linear map
  out of the raw module is determined by its values on the generators.
* `TauCeti.RawPolylogSymbols.single_ne_double`: a single and a double generator are never equal,
  even on the diagonal `x = y`.
* `TauCeti.RawPolylogSymbols.map_id` and `TauCeti.RawPolylogSymbols.map_comp`: functoriality.

## References

* A. B. Goncharov and D. Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ_F(4)*, §1.2.
-/

public section

noncomputable section

namespace TauCeti

/-- The **raw polylogarithm symbol module** of `F`: the free `ℚ`-vector space on the disjoint
union of `Fˣ` (the single symbols `{x}`) and `Fˣ × Fˣ` (the double symbols `{x, y}`). It is the
module of raw symbols in both weights three and four, before the Goncharov–Rudenko relations are
imposed. -/
def RawPolylogSymbols (F : Type*) [Monoid F] : Type _ := (Fˣ ⊕ Fˣ × Fˣ) →₀ ℚ

namespace RawPolylogSymbols

variable {F K L : Type*} [Monoid F] [Monoid K] [Monoid L]

instance : AddCommGroup (RawPolylogSymbols F) :=
  inferInstanceAs (AddCommGroup ((Fˣ ⊕ Fˣ × Fˣ) →₀ ℚ))

instance : Module ℚ (RawPolylogSymbols F) :=
  inferInstanceAs (Module ℚ ((Fˣ ⊕ Fˣ × Fˣ) →₀ ℚ))

/-- The basis of `RawPolylogSymbols F` given by the single and double generators. -/
def basis : Module.Basis (Fˣ ⊕ Fˣ × Fˣ) ℚ (RawPolylogSymbols F) :=
  Finsupp.basisSingleOne

/-- The single symbol `{x}` of a unit `x`. -/
def single (x : Fˣ) : RawPolylogSymbols F :=
  basis (Sum.inl x)

/-- The double symbol `{x, y}` of a pair of units. -/
def double (x y : Fˣ) : RawPolylogSymbols F :=
  basis (Sum.inr (x, y))

@[simp]
theorem basis_inl (x : Fˣ) : (basis (Sum.inl x) : RawPolylogSymbols F) = single x :=
  (rfl)

@[simp]
theorem basis_inr (x y : Fˣ) :
    (basis (Sum.inr (x, y)) : RawPolylogSymbols F) = double x y :=
  (rfl)

theorem single_injective : Function.Injective (single : Fˣ → RawPolylogSymbols F) :=
  basis.injective.comp Sum.inl_injective

@[simp]
theorem single_inj {x y : Fˣ} : (single x : RawPolylogSymbols F) = single y ↔ x = y :=
  single_injective.eq_iff

@[simp]
theorem double_inj {x y x' y' : Fˣ} :
    (double x y : RawPolylogSymbols F) = double x' y' ↔ x = x' ∧ y = y' := by
  rw [double, double, basis.injective.eq_iff]
  simp

/-- A single and a double generator are distinct, even when the double symbol sits on the
diagonal. -/
@[simp]
theorem single_ne_double (x y z : Fˣ) : (single x : RawPolylogSymbols F) ≠ double y z := by
  rw [single, double, Ne, basis.injective.eq_iff]
  simp

@[simp]
theorem double_ne_single (x y z : Fˣ) : (double x y : RawPolylogSymbols F) ≠ single z :=
  (single_ne_double z x y).symm

@[simp]
theorem single_ne_zero (x : Fˣ) : (single x : RawPolylogSymbols F) ≠ 0 :=
  basis.ne_zero _

@[simp]
theorem double_ne_zero (x y : Fˣ) : (double x y : RawPolylogSymbols F) ≠ 0 :=
  basis.ne_zero _

/-- Two linear maps out of the raw module agree when they agree on all generators. -/
@[ext]
theorem hom_ext {M : Type*} [AddCommGroup M] [Module ℚ M]
    {φ ψ : RawPolylogSymbols F →ₗ[ℚ] M} (h₁ : ∀ x, φ (single x) = ψ (single x))
    (h₂ : ∀ x y, φ (double x y) = ψ (double x y)) : φ = ψ :=
  basis.ext fun
    | .inl x => h₁ x
    | .inr (x, y) => h₂ x y

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- The linear map out of the raw module with prescribed values `f x` on single symbols `{x}`
and `g x y` on double symbols `{x, y}`. -/
def lift (f : Fˣ → M) (g : Fˣ → Fˣ → M) : RawPolylogSymbols F →ₗ[ℚ] M :=
  basis.constr ℚ (Sum.elim f fun p ↦ g p.1 p.2)

@[simp]
theorem lift_single (f : Fˣ → M) (g : Fˣ → Fˣ → M) (x : Fˣ) : lift f g (single x) = f x := by
  rw [lift, single, Module.Basis.constr_basis, Sum.elim_inl]

@[simp]
theorem lift_double (f : Fˣ → M) (g : Fˣ → Fˣ → M) (x y : Fˣ) :
    lift f g (double x y) = g x y := by
  rw [lift, double, Module.Basis.constr_basis, Sum.elim_inr]

/-- The universal property: `lift f g` is the only linear map with the prescribed values on the
generators. -/
theorem lift_unique {f : Fˣ → M} {g : Fˣ → Fˣ → M} {φ : RawPolylogSymbols F →ₗ[ℚ] M}
    (h₁ : ∀ x, φ (single x) = f x) (h₂ : ∀ x y, φ (double x y) = g x y) : φ = lift f g := by
  ext <;> simp [h₁, h₂]

/-- Every linear map out of the raw module is the lift of its values on the generators. -/
@[simp]
theorem lift_self (φ : RawPolylogSymbols F →ₗ[ℚ] M) :
    lift (fun x ↦ φ (single x)) (fun x y ↦ φ (double x y)) = φ :=
  (lift_unique (fun _ ↦ rfl) fun _ _ ↦ rfl).symm

/-- The linear map of raw modules induced by a monoid hom `f : F →* K`, for instance a field
embedding: it sends `{x}` to `{f x}` and `{x, y}` to `{f x, f y}`. -/
def map (f : F →* K) : RawPolylogSymbols F →ₗ[ℚ] RawPolylogSymbols K :=
  lift (fun x ↦ single (Units.map f x)) fun x y ↦ double (Units.map f x) (Units.map f y)

@[simp]
theorem map_single (f : F →* K) (x : Fˣ) : map f (single x) = single (Units.map f x) :=
  lift_single _ _ _

@[simp]
theorem map_double (f : F →* K) (x y : Fˣ) :
    map f (double x y) = double (Units.map f x) (Units.map f y) :=
  lift_double _ _ _ _

@[simp]
theorem map_id : map (MonoidHom.id F) = LinearMap.id := by
  ext <;> simp

theorem map_comp (g : K →* L) (f : F →* K) : map (g.comp f) = (map g).comp (map f) := by
  ext <;> simp [Units.map_comp]

theorem map_map (g : K →* L) (f : F →* K) (s : RawPolylogSymbols F) :
    map g (map f s) = map (g.comp f) s := by
  rw [map_comp, LinearMap.comp_apply]

section GroupWithZero

variable {G H : Type*} [GroupWithZero G] [GroupWithZero H]

open Classical in
/-- The single symbol `{x}` of an element `x` of a group with zero, with the convention that the
symbol `{0}` is the zero vector. -/
def single₀ (x : G) : RawPolylogSymbols G :=
  if hx : x = 0 then 0 else single (Units.mk0 x hx)

open Classical in
/-- The double symbol `{x, y}` of two elements of a group with zero, with the convention that a
double symbol with an argument `0` is the zero vector. -/
def double₀ (x y : G) : RawPolylogSymbols G :=
  if hx : x = 0 then 0 else if hy : y = 0 then 0 else double (Units.mk0 x hx) (Units.mk0 y hy)

@[simp]
theorem single₀_zero : single₀ (0 : G) = 0 := by
  simp [single₀]

@[simp]
theorem single₀_coe (x : Gˣ) : single₀ (x : G) = single x := by
  simp [single₀]

theorem single₀_of_ne_zero {x : G} (hx : x ≠ 0) : single₀ x = single (Units.mk0 x hx) := by
  simp [single₀, hx]

@[simp]
theorem double₀_zero_left (y : G) : double₀ (0 : G) y = 0 := by
  simp [double₀]

@[simp]
theorem double₀_zero_right (x : G) : double₀ x (0 : G) = 0 := by
  simp [double₀]

@[simp]
theorem double₀_coe_coe (x y : Gˣ) : double₀ (x : G) (y : G) = double x y := by
  simp [double₀]

theorem double₀_of_ne_zero {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) :
    double₀ x y = double (Units.mk0 x hx) (Units.mk0 y hy) := by
  simp [double₀, hx, hy]

/-- A monoid hom between groups with zero that sends `0` to `0`, for instance a field embedding,
maps the single symbol of `x` to the single symbol of its image. -/
theorem map_single₀ {f : G →* H} (hf : f 0 = 0) (x : G) :
    map f (single₀ x) = single₀ (f x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hf]
  · lift x to Gˣ using IsUnit.mk0 x hx
    simp [← Units.coe_map]

/-- A monoid hom between groups with zero that sends `0` to `0`, for instance a field embedding,
maps the double symbol of `x` and `y` to the double symbol of their images. -/
theorem map_double₀ {f : G →* H} (hf : f 0 = 0) (x y : G) :
    map f (double₀ x y) = double₀ (f x) (f y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hf]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [hf]
  lift x to Gˣ using IsUnit.mk0 x hx
  lift y to Gˣ using IsUnit.mk0 y hy
  simp [← Units.coe_map]

end GroupWithZero

section Reversal

/-- Reversal on raw weight-four symbols: invert a single argument and swap double
arguments. The sum of a symbol and its reversal is a correction in the facet identity. -/
def weightFourReversal : RawPolylogSymbols F →ₗ[ℚ] RawPolylogSymbols F :=
  lift (fun x ↦ single x⁻¹) (fun x y ↦ double y x)

@[simp]
theorem weightFourReversal_single (x : Fˣ) : weightFourReversal (single x) = single x⁻¹ :=
  lift_single _ _ _

@[simp]
theorem weightFourReversal_double (x y : Fˣ) : weightFourReversal (double x y) = double y x :=
  lift_double _ _ _ _

@[simp]
theorem weightFourReversal_weightFourReversal (s : RawPolylogSymbols F) :
    weightFourReversal (weightFourReversal s) = s := by
  have h : weightFourReversal ∘ₗ weightFourReversal =
      (LinearMap.id : RawPolylogSymbols F →ₗ[ℚ] RawPolylogSymbols F) := by
    ext <;> simp
  exact LinearMap.congr_fun h s

/-- Mapping the arguments of raw symbols commutes with weight-four reversal. -/
@[simp]
theorem map_weightFourReversal (f : F →* K) (s : RawPolylogSymbols F) :
    map f (weightFourReversal s) = weightFourReversal (map f s) := by
  have h : map f ∘ₗ weightFourReversal = weightFourReversal ∘ₗ map f := by
    ext <;> simp
  exact LinearMap.congr_fun h s

variable {G : Type*} [GroupWithZero G]

@[simp]
theorem weightFourReversal_single₀ (x : G) : weightFourReversal (single₀ x) = single₀ x⁻¹ := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [single₀_of_ne_zero hx, weightFourReversal_single, single₀_of_ne_zero (inv_ne_zero hx)]
  congr 1
  ext
  simp

@[simp]
theorem weightFourReversal_double₀ (x y : G) :
    weightFourReversal (double₀ x y) = double₀ y x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  obtain rfl | hy := eq_or_ne y 0
  · simp
  rw [double₀_of_ne_zero hx hy, double₀_of_ne_zero hy hx, weightFourReversal_double]

end Reversal

end RawPolylogSymbols

end TauCeti
