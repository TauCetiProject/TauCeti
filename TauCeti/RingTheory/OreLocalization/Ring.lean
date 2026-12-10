/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.Algebra.Algebra.Hom

/-!
# Algebra maps out of Ore localizations

For a commutative semiring `R₀`, an `R₀`-algebra `R` and a left Ore set `S ⊆ R`, Mathlib gives the
Ore localization `OreLocalization S R` an `R₀`-algebra structure and proves the universal property
of `OreLocalization.universalHom` for ring homomorphisms. This file records the `R₀`-linear
versions: the numerator map as an algebra map (`OreLocalization.numeratorAlgHom`), extensionality
of algebra maps out of `OreLocalization S R` (`OreLocalization.algHom_ext`), and the universal lift
(`OreLocalization.universalAlgHom`) with its uniqueness. The universal lifts of injective
monoid, ring and algebra maps are injective. An inclusion of Ore sets induces the canonical
algebra map `OreLocalization.mapOfLE` between their localizations.

When `R` is a nontrivial ring with no zero divisors and its nonzero elements form a left Ore set,
`OreLocalization R⁰ R` is Mathlib's division ring of fractions of `R`. More generally, for a
nontrivial semiring `R` whose non-zero-divisors form a left Ore set, an injective `R₀`-algebra map
from `R` into a division ring sends non-zero-divisors to units, so it extends uniquely to an
`R₀`-algebra map out of `OreLocalization R⁰ R` (`OreLocalization.liftAlgHom`), the noncommutative
analogue of `IsFractionRing.liftAlgHom`.
-/

public section

open nonZeroDivisors

namespace OreLocalization

/-- The unit associated to a denominator has the same value as its numerator image. -/
theorem coe_numeratorUnit {M : Type*} [Monoid M] {U : Submonoid M} [OreSet U] (s : U) :
    (numeratorUnit s : OreLocalization U M) = numeratorHom (s : M) :=
  (rfl)

section Semiring

variable (R₀ : Type*) {R : Type*} [CommSemiring R₀] [Semiring R] [Algebra R₀ R]
  {S : Submonoid R} [OreSet S]

/-- The canonical `R₀`-algebra map from `R` to its Ore localization `OreLocalization S R`, sending
`r` to the fraction `r /ₒ 1`. -/
def numeratorAlgHom : R →ₐ[R₀] OreLocalization S R where
  __ := numeratorRingHom
  commutes' _ := rfl

@[simp]
theorem numeratorAlgHom_apply (r : R) : numeratorAlgHom R₀ (S := S) r = numeratorHom r := (rfl)

@[simp]
theorem toRingHom_numeratorAlgHom :
    (numeratorAlgHom R₀ (S := S) : R →+* OreLocalization S R) = numeratorRingHom := (rfl)

variable {T : Type*} [Semiring T]

/-- Two ring maps out of an Ore localization agreeing on numerators are equal. -/
@[ext high] -- This should have higher precedence than `RingHom.ext`.
theorem ringHom_ext {φ ψ : OreLocalization S R →+* T}
    (h : φ.comp numeratorRingHom = ψ.comp numeratorRingHom) : φ = ψ := by
  let n : S →* (OreLocalization S R)ˣ :=
    Units.liftRight (numeratorHom.comp S.subtype) numeratorUnit (fun _ ↦ rfl)
  let ψS : S →* Tˣ := (Units.map ψ.toMonoidHom).comp n
  have hψS : ∀ s : S, (ψ.comp numeratorRingHom) s = ψS s := fun _ ↦ rfl
  calc
    φ = universalHom (ψ.comp numeratorRingHom) ψS hψS := by
      apply universalHom_unique
      intro r
      exact RingHom.congr_fun h r
    _ = ψ := by
      symm
      apply universalHom_unique
      intro r
      rfl

variable {R₀} [Algebra R₀ T]

/-- Two `R₀`-algebra maps out of an Ore localization agreeing on numerators are equal. -/
@[ext high] -- This should have higher precedence than `AlgHom.ext`.
theorem algHom_ext {φ ψ : OreLocalization S R →ₐ[R₀] T}
    (h : φ.comp (numeratorAlgHom R₀) = ψ.comp (numeratorAlgHom R₀)) : φ = ψ :=
  AlgHom.toRingHom_injective <| ringHom_ext (congrArg AlgHom.toRingHom h)

/-- The universal lift of an `R₀`-algebra map `f : R →ₐ[R₀] T` sending `S` to units of `T`
to an `R₀`-algebra map `OreLocalization S R →ₐ[R₀] T`: the `R₀`-linear form of
`OreLocalization.universalHom`. -/
def universalAlgHom (f : R →ₐ[R₀] T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s) :
    OreLocalization S R →ₐ[R₀] T where
  __ := universalHom f.toRingHom fS hf
  commutes' r :=
    (universalHom_commutes f.toRingHom fS hf (r := algebraMap R₀ R r)).trans (f.commutes r)

@[simp]
theorem universalAlgHom_apply (f : R →ₐ[R₀] T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s)
    (r : R) (s : S) : universalAlgHom f fS hf (r /ₒ s) = ((fS s)⁻¹ : Tˣ) * f r :=
  universalHom_apply f.toRingHom fS hf

theorem universalAlgHom_numeratorHom (f : R →ₐ[R₀] T) (fS : S →* Tˣ)
    (hf : ∀ s : S, f s = fS s) (r : R) : universalAlgHom f fS hf (numeratorHom r) = f r :=
  universalHom_commutes f.toRingHom fS hf

@[simp]
theorem universalAlgHom_comp_numeratorAlgHom (f : R →ₐ[R₀] T) (fS : S →* Tˣ)
    (hf : ∀ s : S, f s = fS s) : (universalAlgHom f fS hf).comp (numeratorAlgHom R₀) = f :=
  AlgHom.ext <| universalAlgHom_numeratorHom f fS hf

/-- The universal lift is the only `R₀`-algebra map extending `f`. -/
theorem universalAlgHom_unique (f : R →ₐ[R₀] T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s)
    (φ : OreLocalization S R →ₐ[R₀] T) (hφ : ∀ r : R, φ (numeratorHom r) = f r) :
    φ = universalAlgHom f fS hf :=
  algHom_ext <| AlgHom.ext fun r ↦ (hφ r).trans (universalAlgHom_numeratorHom f fS hf r).symm

end Semiring

section Injectivity

variable {R T : Type*}

private theorem injective_of_apply_oreDiv [Monoid R] [Monoid T] {S : Submonoid R} [OreSet S]
    (φ : OreLocalization S R → T) (f : R →* T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s)
    (hφ : ∀ (r : R) (s : S), φ (r /ₒ s) = ((fS s)⁻¹ : Tˣ) * f r)
    (hinj : Function.Injective f) : Function.Injective φ := by
  intro x y hxy
  induction x using OreLocalization.ind with | _ r₁ s₁
  induction y using OreLocalization.ind with | _ r₂ s₂
  rw [hφ, hφ] at hxy
  obtain ⟨v, u, h⟩ := oreCondition (s₂ : R) s₁
  have hnum : (u : R) * r₂ = v * r₁ := by
    apply hinj
    have hmul : (fS s₂ : T) * (((fS s₁)⁻¹ : Tˣ) * f r₁) = f r₂ := by
      rw [hxy, ← mul_assoc, Units.mul_inv, one_mul]
    calc
      f ((u : R) * r₂) = f u * f r₂ := map_mul f _ _
      _ = (fS u : T) * ((fS s₂ : T) * (((fS s₁)⁻¹ : Tˣ) * f r₁)) := by rw [hf u, hmul]
      _ = ((fS u : T) * fS s₂) * ((fS s₁)⁻¹ : Tˣ) * f r₁ := by simp only [mul_assoc]
      _ = f ((u : R) * s₂) * ((fS s₁)⁻¹ : Tˣ) * f r₁ := by rw [← hf u, ← hf s₂, ← map_mul]
      _ = f (v * s₁) * ((fS s₁)⁻¹ : Tˣ) * f r₁ := by rw [h]
      _ = f v * ((fS s₁ : T) * ((fS s₁)⁻¹ : Tˣ)) * f r₁ := by
        simp only [map_mul, hf s₁, mul_assoc]
      _ = f (v * r₁) := by simp only [Units.mul_inv, mul_one, map_mul]
  exact oreDiv_eq_iff.mpr ⟨u, v, hnum, h⟩

/-- The universal multiplicative lift of an injective monoid homomorphism is injective. -/
theorem universalMulHom_injective [Monoid R] [Monoid T] {S : Submonoid R} [OreSet S]
    (f : R →* T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s) (hinj : Function.Injective f) :
    Function.Injective (universalMulHom f fS hf) :=
  injective_of_apply_oreDiv _ f fS hf (fun _ _ ↦ universalMulHom_apply f fS hf) hinj

/-- The universal ring lift of an injective ring homomorphism is injective. -/
theorem universalHom_injective [Semiring R] [Semiring T] {S : Submonoid R} [OreSet S]
    (f : R →+* T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s) (hinj : Function.Injective f) :
    Function.Injective (universalHom f fS hf) :=
  injective_of_apply_oreDiv _ f.toMonoidHom fS hf (fun _ _ ↦ universalHom_apply f fS hf) hinj

/-- The universal algebra lift of an injective algebra homomorphism is injective. -/
theorem universalAlgHom_injective {R₀ : Type*} [CommSemiring R₀] [Semiring R] [Algebra R₀ R]
    [Semiring T] [Algebra R₀ T] {S : Submonoid R} [OreSet S]
    (f : R →ₐ[R₀] T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s) (hinj : Function.Injective f) :
    Function.Injective (universalAlgHom f fS hf) :=
  injective_of_apply_oreDiv _ f.toMonoidHom fS hf (fun r s ↦ universalAlgHom_apply f fS hf r s) hinj

end Injectivity

section MapOfLE

variable (R₀ : Type*) {R : Type*} [CommSemiring R₀] [Semiring R] [Algebra R₀ R]
  {S T : Submonoid R} [OreSet S] [OreSet T]

/-- The canonical `R₀`-algebra map `R[S⁻¹] →ₐ[R₀] R[T⁻¹]` induced by an inclusion `S ≤ T` of
Ore sets. -/
noncomputable def mapOfLE (hST : S ≤ T) : OreLocalization S R →ₐ[R₀] OreLocalization T R :=
  universalAlgHom (numeratorAlgHom R₀ (S := T))
    (Units.liftRight (numeratorHom.comp S.subtype)
      (fun s ↦ numeratorUnit (Submonoid.inclusion hST s))
      (fun s ↦ coe_numeratorUnit (Submonoid.inclusion hST s)))
    (fun s ↦ (numeratorAlgHom_apply R₀ (S := T) s.val).trans
      (coe_numeratorUnit (Submonoid.inclusion hST s)).symm)

@[simp]
theorem mapOfLE_apply (hST : S ≤ T) (r : R) (s : S) :
    mapOfLE R₀ hST (r /ₒ s) = r /ₒ Submonoid.inclusion hST s := by
  rw [mapOfLE, universalAlgHom_apply]
  simp [Units.liftRight, numeratorUnit]

theorem mapOfLE_numeratorHom (hST : S ≤ T) (r : R) :
    mapOfLE R₀ hST (numeratorHom r) = numeratorHom r := by
  rw [mapOfLE, universalAlgHom_numeratorHom, numeratorAlgHom_apply]

@[simp]
theorem mapOfLE_comp_numeratorAlgHom (hST : S ≤ T) :
    (mapOfLE R₀ hST).comp (numeratorAlgHom R₀) = numeratorAlgHom R₀ :=
  universalAlgHom_comp_numeratorAlgHom _ _ _

@[simp]
theorem mapOfLE_self (S : Submonoid R) [OreSet S] :
    mapOfLE R₀ (le_refl S) = AlgHom.id R₀ (OreLocalization S R) :=
  algHom_ext <| by simp

@[simp]
theorem mapOfLE_comp {U : Submonoid R} [OreSet U] (hST : S ≤ T) (hTU : T ≤ U) :
    (mapOfLE R₀ hTU).comp (mapOfLE R₀ hST) = mapOfLE R₀ (hST.trans hTU) :=
  algHom_ext <| by
    rw [AlgHom.comp_assoc, mapOfLE_comp_numeratorAlgHom, mapOfLE_comp_numeratorAlgHom,
      mapOfLE_comp_numeratorAlgHom]

/-- Composing a universal lift out of `R[T⁻¹]` with `mapOfLE` yields the corresponding universal
lift out of `R[S⁻¹]`. -/
theorem universalAlgHom_comp_mapOfLE {A : Type*} [Semiring A] [Algebra R₀ A]
    (hST : S ≤ T) (f : R →ₐ[R₀] A) (fT : T →* Aˣ) (hfT : ∀ t : T, f t = fT t) :
    (universalAlgHom f fT hfT).comp (mapOfLE R₀ hST) =
      universalAlgHom f (fT.comp (Submonoid.inclusion hST))
        (fun s ↦ hfT ⟨s.val, hST s.property⟩) := by
  apply algHom_ext
  apply AlgHom.ext
  intro r
  simp only [AlgHom.comp_apply, numeratorAlgHom_apply, mapOfLE_numeratorHom]
  rw [universalAlgHom_numeratorHom]
  exact (universalAlgHom_numeratorHom f (fT.comp (Submonoid.inclusion hST)) _ r).symm

end MapOfLE

section Ring

variable {R₀ R : Type*} [CommSemiring R₀] [Ring R] [Algebra R₀ R] {S : Submonoid R} [OreSet S]

/-- The numerator map is injective when `S` consists of left non-zero-divisors, for instance
when `S ≤ R⁰`. -/
theorem numeratorAlgHom_injective (hS : S ≤ nonZeroDivisorsLeft R) :
    Function.Injective (numeratorAlgHom R₀ (S := S)) :=
  numeratorHom_inj hS

end Ring

section DivisionRing

variable {R₀ R D : Type*} [CommSemiring R₀] [Semiring R] [Nontrivial R] [Algebra R₀ R]
  [OreSet R⁰] [DivisionRing D] [Algebra R₀ D]

/-- An injective `R₀`-algebra map `f` from a nontrivial semiring `R`, whose non-zero-divisors
form a left Ore set, into a division ring extends to `OreLocalization R⁰ R`, as
`r /ₒ s ↦ (f s)⁻¹ * f r`. -/
noncomputable def liftAlgHom (f : R →ₐ[R₀] D) (hf : Function.Injective f) :
    OreLocalization R⁰ R →ₐ[R₀] D :=
  universalAlgHom f
    { toFun s := Units.mk0 (f s) ((map_ne_zero_iff f hf).2 (nonZeroDivisors.ne_zero s.property))
      map_one' := Units.ext (map_one f)
      map_mul' _ _ := Units.ext (map_mul f _ _) } fun _ ↦ rfl

@[simp]
theorem liftAlgHom_apply (f : R →ₐ[R₀] D) (hf : Function.Injective f) (r : R) (s : R⁰) :
    liftAlgHom f hf (r /ₒ s) = (f s)⁻¹ * f r := by
  refine (universalAlgHom_apply _ _ _ r s).trans ?_
  simp

theorem liftAlgHom_numeratorHom (f : R →ₐ[R₀] D) (hf : Function.Injective f) (r : R) :
    liftAlgHom f hf (numeratorHom r) = f r :=
  universalAlgHom_numeratorHom ..

@[simp]
theorem liftAlgHom_comp_numeratorAlgHom (f : R →ₐ[R₀] D) (hf : Function.Injective f) :
    (liftAlgHom f hf).comp (numeratorAlgHom R₀) = f :=
  universalAlgHom_comp_numeratorAlgHom ..

/-- The lift is the only `R₀`-algebra map extending `f`. -/
theorem liftAlgHom_unique (f : R →ₐ[R₀] D) (hf : Function.Injective f)
    (φ : OreLocalization R⁰ R →ₐ[R₀] D) (hφ : ∀ r : R, φ (numeratorHom r) = f r) :
    φ = liftAlgHom f hf :=
  universalAlgHom_unique _ _ _ φ hφ

end DivisionRing

end OreLocalization
