/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import TauCeti.RingTheory.IntegralOrder.Basic
public import TauCeti.RingTheory.IntegralOrder.Quadratic
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Toral orders

Let `ι : E → B` be a map of `R`-algebras, usually an embedding of a commutative algebra `E`, let `O`
be an `R`-subalgebra of `B` and `g` a unit of `B`. The **toral order**
`ι⁻¹(g O g⁻¹) = {x ∈ E | g⁻¹ ι(x) g ∈ O}` is the `R`-subalgebra of `E` cut out by the translated
order `g O g⁻¹`. In the arithmetic of quaternion algebras `E` is a quadratic étale algebra over a
local or global field, `O` is a maximal order of a quaternion algebra `B` and `g` runs over `B^×`,
or over its adelic points for the global version. The toral orders are the orders of `E` attached
to CM points: a point of a quaternionic Shimura set or curve with a torus embedding `ι` determines
the order of `E` that it optimally embeds.

The toral order only depends on `g` modulo the units of `O` on the right, and it does not change
when `g` is multiplied on the left by the image of a unit of `E`, as `E` is commutative. Its main
arithmetic properties are the following, for `R` a domain with fraction field `K`, `E` and `B`
algebras over `K`, `ι` injective, and `O` an `R`-order in `B`.

* Its elements are integral over `R`, so it lies in the integral closure `𝒪_E` of `R` in `E`.
* For `R` noetherian it is an `R`-order in `E`: it is finitely generated and spans `E` over `K`.
* For `E` the quadratic algebra `QuadraticAlgebra K a b` and `R` integrally closed, it is stable
  under the quadratic conjugation of `E`.
* If `𝒪_E` has an `R`-basis `1, θ`, as it does for instance when `R` is a discrete valuation ring
  and `E` is a quadratic étale `K`-algebra, then the toral order is `R + 𝔣 𝒪_E` for exactly one
  ideal `𝔣` of `R`, its conductor `{r ∈ R | r 𝒪_E ⊆ ι⁻¹(g O g⁻¹)}`, and `𝔣 ≠ 0`.

## Main definitions

* `AlgHom.toralMap ι g`: the map `x ↦ g⁻¹ ι(x) g` defining the toral order.
* `Subalgebra.toralOrder O ι g`: the toral order `ι⁻¹(g O g⁻¹)`.
* `Subalgebra.toralConductor O ι g`: its conductor `{r ∈ R | r 𝒪_E ⊆ ι⁻¹(g O g⁻¹)}`.

## Main results

* `Subalgebra.mem_toralOrder`: `x ∈ ι⁻¹(g O g⁻¹)` exactly when `g⁻¹ ι(x) g ∈ O`.
* `Subalgebra.toralOrder_mul_of_mem` and `Subalgebra.toralOrder_units_map_mul`: invariance under
  units of `O` on the right and units of `E` on the left.
* `Subalgebra.toralOrder_le_integralClosure`: the toral order consists of integral elements.
* `TauCeti.IntegralOrder.IsOrder.toralOrder`: the toral order of an order is an order.
* `Subalgebra.star_mem_toralOrder`: in a quadratic algebra the toral order is stable under
  conjugation.
* `Subalgebra.toSubmodule_toralOrder_eq_one_sup_toralConductor_smul`,
  `Subalgebra.toralConductor_eq_of_toSubmodule_eq`,
  `Subalgebra.existsUnique_toSubmodule_toralOrder_eq` and `Subalgebra.toralConductor_ne_bot`: the
  toral order is `R + 𝔣 𝒪_E` for a unique ideal `𝔣`, its conductor, and `𝔣` is nonzero.

## References

* I. Khayutin, *Joint equidistribution of CM points*, Ann. of Math. 189 (2019), §2.4.4,
  Definition 2.1, Proposition 2.2 and Lemma 2.3.
* J. Voight, *Quaternion algebras*, Chapter 30.
-/

public section

open Submodule nonZeroDivisors

namespace AlgHom

variable {R E B : Type*} [CommRing R] [Ring E] [Ring B] [Algebra R E] [Algebra R B]

/-- The map `x ↦ g⁻¹ ι(x) g`: the conjugate of `ι : E → B` by a unit `g` of `B`. The toral order
`ι⁻¹(g O g⁻¹)` is the preimage of `O` under it. -/
def toralMap (ι : E →ₐ[R] B) (g : Bˣ) : E →ₐ[R] B :=
  (MulSemiringAction.toAlgEquiv R B (ConjAct.toConjAct g⁻¹)).toAlgHom.comp ι

/-- The map `ι.toralMap g` sends `x` to `g⁻¹ ι(x) g`. -/
@[simp]
theorem toralMap_apply (ι : E →ₐ[R] B) (g : Bˣ) (x : E) : ι.toralMap g x = ↑g⁻¹ * ι x * ↑g := by
  simp [toralMap, ConjAct.units_smul_def]

/-- Conjugating an injective `ι` by a unit gives an injective map. -/
theorem toralMap_injective {ι : E →ₐ[R] B} (hι : Function.Injective ι) (g : Bˣ) :
    Function.Injective (ι.toralMap g) :=
  (MulSemiringAction.toAlgEquiv R B (ConjAct.toConjAct g⁻¹)).injective.comp hι

end AlgHom

namespace Subalgebra

section Basic

variable {R E B : Type*} [CommRing R] [Ring E] [Ring B] [Algebra R E] [Algebra R B]

/-- The **toral order** `ι⁻¹(g O g⁻¹)` of an embedding `ι : E → B`, an `R`-subalgebra `O` of `B` and
a unit `g` of `B`: the preimage of `O` under `x ↦ g⁻¹ ι(x) g`. -/
def toralOrder (O : Subalgebra R B) (ι : E →ₐ[R] B) (g : Bˣ) : Subalgebra R E :=
  O.comap (ι.toralMap g)

variable {O : Subalgebra R B} {ι : E →ₐ[R] B} {g : Bˣ}

/-- An element `x` lies in the toral order `ι⁻¹(g O g⁻¹)` exactly when `g⁻¹ ι(x) g ∈ O`. -/
@[simp]
theorem mem_toralOrder {x : E} : x ∈ O.toralOrder ι g ↔ (↑g⁻¹ * ι x * ↑g : B) ∈ O := by
  rw [toralOrder, mem_comap, AlgHom.toralMap_apply]

/-- For `g = 1` the toral order is the preimage of `O` under `ι`. -/
@[simp]
theorem toralOrder_one : O.toralOrder ι 1 = O.comap ι := by
  ext
  simp

/-- The toral order only depends on `g` modulo the units of `O` on the right. -/
theorem toralOrder_mul_of_mem {u : Bˣ} (hu : (u : B) ∈ O) (hu' : (↑u⁻¹ : B) ∈ O) :
    O.toralOrder ι (g * u) = O.toralOrder ι g := by
  ext x
  simp only [mem_toralOrder, mul_inv_rev, Units.val_mul]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [mul_assoc] using O.mul_mem (O.mul_mem hu h) hu'
  · simpa [mul_assoc] using O.mul_mem (O.mul_mem hu' h) hu

/-- If `O` consists of integral elements and `ι` is injective, then the elements of the toral order
are integral over `R`. -/
theorem isIntegral_of_mem_toralOrder (hO : ∀ y ∈ O, IsIntegral R y) (hι : Function.Injective ι)
    {x : E} (hx : x ∈ O.toralOrder ι g) : IsIntegral R x := by
  rw [← isIntegral_algHom_iff _ (AlgHom.toralMap_injective hι g), AlgHom.toralMap_apply]
  exact hO _ (mem_toralOrder.1 hx)

end Basic

section Commutative

variable {R E B : Type*} [CommRing R] [CommRing E] [Ring B] [Algebra R E] [Algebra R B]
  {O : Subalgebra R B} {ι : E →ₐ[R] B} {g : Bˣ}

/-- Since `E` is commutative, multiplying `g` on the left by the image of a unit of `E` does not
change the toral order. -/
@[simp]
theorem toralOrder_units_map_mul (t : Eˣ) :
    O.toralOrder ι (Units.map (ι : E →* B) t * g) = O.toralOrder ι g := by
  ext x
  set u := Units.map (ι : E →* B) t
  have hc : Commute (ι x) (u : B) := (Commute.all x (t : E)).map ι
  have key : (↑u⁻¹ : B) * (ι x * (↑u * ↑g)) = ι x * ↑g := by
    rw [← mul_assoc (ι x), hc.eq, mul_assoc, Units.inv_mul_cancel_left]
  simp only [mem_toralOrder, mul_inv_rev, Units.val_mul, mul_assoc, key]

/-- If `O` consists of integral elements and `ι` is injective, then the toral order lies in the
integral closure of `R` in `E`. -/
theorem toralOrder_le_integralClosure (hO : ∀ y ∈ O, IsIntegral R y)
    (hι : Function.Injective ι) : O.toralOrder ι g ≤ integralClosure R E :=
  fun _ hx => isIntegral_of_mem_toralOrder hO hι hx

variable (O ι g) in
/-- The **conductor** `𝔣 = {r ∈ R | r 𝒪_E ⊆ ι⁻¹(g O g⁻¹)}` of the toral order: the colon ideal of
the toral order in the integral closure `𝒪_E` of `R` in `E`. -/
def toralConductor : Ideal R :=
  (toSubmodule (O.toralOrder ι g)).colon (integralClosure R E : Set E)

/-- An element `r` lies in the conductor of the toral order exactly when `r 𝒪_E` lies in the toral
order. -/
@[simp]
theorem mem_toralConductor {r : R} :
    r ∈ O.toralConductor ι g ↔ ∀ x ∈ integralClosure R E, r • x ∈ O.toralOrder ι g :=
  mem_colon

/-- **The toral order is `R + 𝔣 𝒪_E`.** If `O` consists of integral elements, `ι` is injective
and the integral closure `𝒪_E` of `R` in `E` has an `R`-basis `1, θ`, then the toral order is
`R + 𝔣 𝒪_E` for its conductor `𝔣 = {r ∈ R | r 𝒪_E ⊆ ι⁻¹(g O g⁻¹)}`. -/
theorem toSubmodule_toralOrder_eq_one_sup_toralConductor_smul (hO : ∀ y ∈ O, IsIntegral R y)
    (hι : Function.Injective ι)
    (b : Module.Basis (Fin 2) R (integralClosure R E)) (hb : (b 0 : E) = 1) :
    toSubmodule (O.toralOrder ι g) =
      1 ⊔ O.toralConductor ι g • toSubmodule (integralClosure R E) :=
  eq_one_sup_colon_smul (𝒪 := toSubmodule (integralClosure R E)) b hb (by simp)
    (toSubmodule.monotone (toralOrder_le_integralClosure hO hι))

/-- **The conductor of a toral order is determined by it.** If the integral closure `𝒪_E` of `R`
in `E` has an `R`-basis `1, θ` and the toral order is `R + 𝔣 𝒪_E`, then `𝔣` is its conductor. -/
theorem toralConductor_eq_of_toSubmodule_eq (b : Module.Basis (Fin 2) R (integralClosure R E))
    (hb : (b 0 : E) = 1) {𝔣 : Ideal R}
    (h : toSubmodule (O.toralOrder ι g) = 1 ⊔ 𝔣 • toSubmodule (integralClosure R E)) :
    O.toralConductor ι g = 𝔣 :=
  colon_eq_of_eq_one_sup_smul (𝒪 := toSubmodule (integralClosure R E)) b hb h

/-- **The conductor of a toral order is unique.** If `O` consists of integral elements, `ι` is
injective and the integral closure `𝒪_E` of `R` in `E` has an `R`-basis `1, θ`, then the toral order
is `R + 𝔣 𝒪_E` for exactly one ideal `𝔣` of `R`. -/
theorem existsUnique_toSubmodule_toralOrder_eq (hO : ∀ y ∈ O, IsIntegral R y)
    (hι : Function.Injective ι) (b : Module.Basis (Fin 2) R (integralClosure R E))
    (hb : (b 0 : E) = 1) :
    ∃! 𝔣 : Ideal R, toSubmodule (O.toralOrder ι g) = 1 ⊔ 𝔣 • toSubmodule (integralClosure R E) :=
  existsUnique_eq_one_sup_smul (𝒪 := toSubmodule (integralClosure R E)) b hb (by simp)
    (toSubmodule.monotone (toralOrder_le_integralClosure hO hι))

end Commutative

end Subalgebra

namespace TauCeti.IntegralOrder.IsOrder

variable {R K E B : Type*} [CommRing R] [IsNoetherianRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Ring E] [Algebra K E] [Algebra R E] [IsScalarTower R K E] [Ring B]
  [Algebra K B] [Algebra R B] [IsScalarTower R K B] {O : Subalgebra R B}

/-- **Toral orders are orders.** Over a noetherian domain `R` with fraction field `K`, the toral
order `ι⁻¹(g O g⁻¹)` of an injective `ι : E → B` and an `R`-order `O` in `B` is an `R`-order in
`E`. -/
theorem toralOrder (hO : IsOrder K O) {ι : E →ₐ[R] B} (hι : Function.Injective ι) (g : Bˣ) :
    IsOrder K (O.toralOrder ι g) := by
  refine isOrder_iff.2
    ⟨Module.Finite.iff_fg (N := Subalgebra.toSubmodule (O.toralOrder ι g)) |>.2 ?_,
      eq_top_iff.2 fun x _ => ?_⟩
  · -- `ι.toralMap g` embeds the toral order into the finitely generated `R`-module `O`
    refine fg_of_fg_map_injective (ι.toralMap g).toLinearMap (AlgHom.toralMap_injective hι g)
      ((Module.Finite.iff_fg (N := Subalgebra.toSubmodule O)).1 hO.finite |>.of_le ?_)
    rintro _ ⟨x, hx, rfl⟩
    simpa using Subalgebra.mem_toralOrder.1 hx
  · -- clear the denominators of `ι.toralMap g x` in `O`; then `x = r⁻¹ • (r • x)` with `r • x`
    -- in the order
    have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := K)).2 (Field.toIsField K)
    obtain ⟨r, hr, hrx⟩ := (fg_span_singleton (ι.toralMap g x)).exists_smul_mem_of_le_span R⁰
      (F := K) (M := Subalgebra.toSubmodule O) fun v _ => by simp [hO.span_eq_top]
    have hmem : r • x ∈ O.toralOrder ι g := by
      rw [Subalgebra.mem_toralOrder, ← AlgHom.toralMap_apply, map_smul]
      exact hrx _ (mem_span_singleton_self _)
    have hr' : algebraMap R K r ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr
    convert smul_mem _ (algebraMap R K r)⁻¹ (subset_span hmem :
      r • x ∈ span K (O.toralOrder ι g : Set E)) using 1
    rw [← algebraMap_smul K r x, smul_smul, inv_mul_cancel₀ hr', one_smul]

end TauCeti.IntegralOrder.IsOrder

namespace Subalgebra

section Quadratic

variable {R K B : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsIntegrallyClosedIn R K]
  [Ring B] [Algebra R B] {a b : K} {O : Subalgebra R B} {ι : QuadraticAlgebra K a b →ₐ[R] B}
  {g : Bˣ}

/-- **Toral orders are stable under conjugation.** Let `R` be integrally closed in `K`. If `O`
consists of integral elements and `ι` is injective, then the toral order of `ι` in the quadratic
algebra `QuadraticAlgebra K a b` contains the conjugate of each of its elements. -/
theorem star_mem_toralOrder (hO : ∀ y ∈ O, IsIntegral R y) (hι : Function.Injective ι)
    {x : QuadraticAlgebra K a b} (hx : x ∈ O.toralOrder ι g) : star x ∈ O.toralOrder ι g :=
  TauCeti.QuadraticAlgebra.star_mem_of_isIntegral (isIntegral_of_mem_toralOrder hO hι hx) hx

end Quadratic

section ConductorNeBot

variable {R K E B : Type*} [CommRing R] [IsNoetherianRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [CommRing E] [Algebra K E] [Algebra R E]
  [IsScalarTower R K E] [Ring B] [Algebra K B] [Algebra R B] [IsScalarTower R K B]
  {O : Subalgebra R B} {ι : E →ₐ[R] B}

/-- **The conductor of a toral order is nonzero.** Over a noetherian domain `R` with fraction
field `K`, if `O` is an `R`-order in `B`, `ι` is injective and the integral closure `𝒪_E` of `R` in
`E` is a finitely generated `R`-module, then some nonzero `r ∈ R` satisfies
`r 𝒪_E ⊆ ι⁻¹(g O g⁻¹)`. -/
theorem toralConductor_ne_bot (hO : TauCeti.IntegralOrder.IsOrder K O)
    (hι : Function.Injective ι) (g : Bˣ) [Module.Finite R (integralClosure R E)] :
    O.toralConductor ι g ≠ ⊥ :=
  (hO.toralOrder hι g).colon_integralClosure_ne_bot

end ConductorNeBot

end Subalgebra
