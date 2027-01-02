/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.OreLocalization.Basic
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Group.Units.Opposite
public import TauCeti.Algebra.Ring.Opposite

/-!
# Algebra maps and anti-automorphisms of Ore localizations

For a commutative semiring `R₀`, an `R₀`-algebra `R` and a left Ore set `S ⊆ R`, Mathlib gives the
Ore localization `OreLocalization S R` an `R₀`-algebra structure and proves the universal property
of `OreLocalization.universalHom` for ring homomorphisms. This file records the `R₀`-linear
versions: the numerator map as an algebra map (`OreLocalization.numeratorAlgHom`), extensionality
of algebra maps out of `OreLocalization S R` (`OreLocalization.algHom_ext`), and the universal lift
(`OreLocalization.universalAlgHom`) with its uniqueness. The ring and algebra injectivity results
(`universalHom_injective`, `universalAlgHom_injective`) follow from
`OreLocalization.universalMulHom_injective`, and `universalHom_surjective_iff` characterizes the
surjective lifts. Hence an injective homomorphism that inverts `S`, and such that every element of
the target has a left multiple by an element of `S` in the image, has a bijective lift
(`universalHom_bijective`), which identifies the target with the localization
(`OreLocalization.universalHomRingEquiv`). An inclusion of Ore sets induces the canonical algebra
map `OreLocalization.mapOfLEAlgHom` between their localizations.

When `R` is a nontrivial ring with no zero divisors and its nonzero elements form a left Ore set,
`OreLocalization R⁰ R` is Mathlib's division ring of fractions of `R`. More generally, for a
nontrivial semiring `R` whose non-zero-divisors form a left Ore set, an injective `R₀`-algebra map
from `R` into a division ring sends non-zero-divisors to units, so it extends uniquely to an
`R₀`-algebra map out of `OreLocalization R⁰ R` (`OreLocalization.liftAlgHom`), the noncommutative
analogue of `IsFractionRing.liftAlgHom`. The universal property also extends
anti-automorphisms preserving the denominators to `RingEquiv.oreLocalizationOp`.
-/

public section

open nonZeroDivisors

namespace OreLocalization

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
  let ψS : S →* Tˣ := (Units.map ψ.toMonoidHom).comp (numeratorUnitHom S)
  have hψS : ∀ s : S, (ψ.comp numeratorRingHom) s = ψS s := fun s ↦ by
    simp [ψS]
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

/-- Forgetting the ring structure commutes with the universal lift. -/
theorem coe_universalHom [Semiring R] [Semiring T] {S : Submonoid R} [OreSet S]
    (f : R →+* T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s) :
    ⇑(universalHom f fS hf) = ⇑(universalMulHom f.toMonoidHom fS hf) := by
  funext x
  induction x using OreLocalization.ind with | _ r s
  rw [universalHom_apply, universalMulHom_apply]
  -- The coercions of the bundled lifts agree definitionally.
  rfl

/-- The universal ring lift of an injective ring homomorphism is injective. -/
theorem universalHom_injective [Semiring R] [Semiring T] {S : Submonoid R} [OreSet S]
    (f : R →+* T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s) (hinj : Function.Injective f) :
    Function.Injective (universalHom f fS hf) := by
  rw [coe_universalHom]
  exact universalMulHom_injective f.toMonoidHom fS hf hinj

/-- The universal ring lift of `f` is surjective if and only if every element of the target has a
left multiple by some `f s`, with `s` a denominator, in the range of `f`. -/
theorem universalHom_surjective_iff [Semiring R] [Semiring T] {S : Submonoid R} [OreSet S]
    (f : R →+* T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s) :
    Function.Surjective (universalHom f fS hf) ↔ ∀ t, ∃ s : S, f s * t ∈ Set.range f := by
  rw [coe_universalHom]
  exact universalMulHom_surjective_iff f.toMonoidHom fS hf

/-- The universal ring lift of an injective homomorphism `f` is bijective if every element of the
target has a left multiple by some `f s`, with `s` a denominator, in the range of `f`. -/
theorem universalHom_bijective [Semiring R] [Semiring T] {S : Submonoid R} [OreSet S]
    (f : R →+* T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s) (hinj : Function.Injective f)
    (hT : ∀ t, ∃ s : S, f s * t ∈ Set.range f) : Function.Bijective (universalHom f fS hf) :=
  ⟨universalHom_injective f fS hf hinj, (universalHom_surjective_iff f fS hf).2 hT⟩

/-- **Recognition of an Ore localization.** Let `f : R →+* T` be an injective ring homomorphism
whose restriction to `S` is a homomorphism `fS` to the units of `T`. If every element of `T` has a
left multiple by some `f s` with `s ∈ S` in the range of `f`, then `T` is the localization of `R` at
`S`. -/
noncomputable def universalHomRingEquiv [Semiring R] [Semiring T] {S : Submonoid R} [OreSet S]
    (f : R →+* T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s) (hinj : Function.Injective f)
    (hT : ∀ t, ∃ s : S, f s * t ∈ Set.range f) : OreLocalization S R ≃+* T :=
  RingEquiv.ofBijective (universalHom f fS hf) (universalHom_bijective f fS hf hinj hT)

section

variable [Semiring R] [Semiring T] {S : Submonoid R} [OreSet S] (f : R →+* T) (fS : S →* Tˣ)
  (hf : ∀ s : S, f s = fS s) (hinj : Function.Injective f)
  (hT : ∀ t, ∃ s : S, f s * t ∈ Set.range f)

/-- `universalHomRingEquiv` sends the fraction `r /ₒ s` to `(f s)⁻¹ * f r`. -/
-- Not a `simp` lemma, since it would rewrite `r /ₒ 1` to `(f 1)⁻¹ * f r`.
theorem universalHomRingEquiv_oreDiv (r : R) (s : S) :
    universalHomRingEquiv f fS hf hinj hT (r /ₒ s) = ↑(fS s)⁻¹ * f r := by
  rw [universalHomRingEquiv, RingEquiv.ofBijective_apply, universalHom_apply]

/-- The value of `universalHomRingEquiv` at a fraction, with the denominator cleared. -/
-- Not a `simp` lemma, since the hypothesis `hf` rewrites `f s` to `fS s`.
theorem mul_universalHomRingEquiv_oreDiv (r : R) (s : S) :
    f s * universalHomRingEquiv f fS hf hinj hT (r /ₒ s) = f r := by
  rw [universalHomRingEquiv_oreDiv, hf, Units.mul_inv_cancel_left]

/-- `universalHomRingEquiv` extends the given homomorphism. -/
@[simp]
theorem universalHomRingEquiv_oreDiv_one (r : R) :
    universalHomRingEquiv f fS hf hinj hT (r /ₒ 1) = f r := by
  rw [universalHomRingEquiv, RingEquiv.ofBijective_apply, ← numeratorHom_apply,
    universalHom_commutes]

/-- The inverse of `universalHomRingEquiv` sends `f r` to the fraction `r /ₒ 1`. -/
@[simp]
theorem universalHomRingEquiv_symm_apply_apply (r : R) :
    (universalHomRingEquiv f fS hf hinj hT).symm (f r) = r /ₒ 1 := by
  rw [RingEquiv.symm_apply_eq, universalHomRingEquiv_oreDiv_one]

variable {f} in
/-- If `f s * t = f r` with `s ∈ S`, the inverse of `universalHomRingEquiv` sends `t` to the
fraction `r /ₒ s`. -/
theorem universalHomRingEquiv_symm_eq_oreDiv {t : T} {r : R} {s : S} (h : f s * t = f r) :
    (universalHomRingEquiv f fS hf hinj hT).symm t = r /ₒ s := by
  rw [RingEquiv.symm_apply_eq, universalHomRingEquiv_oreDiv, ← h, hf, Units.inv_mul_cancel_left]

end

/-- Forgetting the algebra structure commutes with the universal lift. -/
theorem coe_universalAlgHom {R₀ : Type*} [CommSemiring R₀] [Semiring R] [Algebra R₀ R]
    [Semiring T] [Algebra R₀ T] {S : Submonoid R} [OreSet S]
    (f : R →ₐ[R₀] T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s) :
    ⇑(universalAlgHom f fS hf) = ⇑(universalHom f.toRingHom fS hf) := by
  funext x
  induction x using OreLocalization.ind with | _ r s
  rw [universalAlgHom_apply, universalHom_apply]
  -- The coercions of the bundled lifts agree definitionally.
  rfl

/-- The universal algebra lift of an injective algebra homomorphism is injective. -/
theorem universalAlgHom_injective {R₀ : Type*} [CommSemiring R₀] [Semiring R] [Algebra R₀ R]
    [Semiring T] [Algebra R₀ T] {S : Submonoid R} [OreSet S]
    (f : R →ₐ[R₀] T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s) (hinj : Function.Injective f) :
    Function.Injective (universalAlgHom f fS hf) := by
  rw [coe_universalAlgHom]
  exact universalHom_injective f.toRingHom fS hf hinj

end Injectivity

section MapOfLE

variable (R₀ : Type*) {R : Type*} [CommSemiring R₀] [Semiring R] [Algebra R₀ R]
  {S T : Submonoid R} [OreSet S] [OreSet T]

/-- The canonical `R₀`-algebra map `R[S⁻¹] →ₐ[R₀] R[T⁻¹]` induced by an inclusion `S ≤ T` of
Ore sets. It preserves the numerator embedding (`mapOfLEAlgHom_comp_numeratorAlgHom`), is the
identity for a reflexive inclusion (`mapOfLEAlgHom_self`), and respects composition of inclusions
(`mapOfLEAlgHom_comp_mapOfLEAlgHom`). -/
def mapOfLEAlgHom (hST : S ≤ T) : OreLocalization S R →ₐ[R₀] OreLocalization T R :=
  universalAlgHom (numeratorAlgHom R₀ (S := T))
    ((numeratorUnitHom T).comp (Submonoid.inclusion hST)) (fun s ↦ by simp)

/-- The inclusion map retains the numerator and maps the denominator by the inclusion. -/
@[simp]
theorem mapOfLEAlgHom_apply (hST : S ≤ T) (r : R) (s : S) :
    mapOfLEAlgHom R₀ hST (r /ₒ s) = r /ₒ Submonoid.inclusion hST s := by
  rw [mapOfLEAlgHom, universalAlgHom_apply]
  simp only [MonoidHom.comp_apply, numeratorUnitHom_apply, coe_inv_numeratorUnit,
    numeratorAlgHom_apply, numeratorHom_apply, mul_div_one, one_mul]

/-- The algebra inclusion map has the same underlying function as the monoid inclusion map. -/
theorem coe_mapOfLEAlgHom (hST : S ≤ T) :
    ⇑(mapOfLEAlgHom R₀ hST) = ⇑(mapOfLE hST) := by
  funext x
  induction x using OreLocalization.ind with | _ r s
  simp only [mapOfLEAlgHom_apply, mapOfLE_apply]

@[simp]
theorem mapOfLEAlgHom_comp_numeratorAlgHom (hST : S ≤ T) :
    (mapOfLEAlgHom R₀ hST).comp (numeratorAlgHom R₀) = numeratorAlgHom R₀ :=
  universalAlgHom_comp_numeratorAlgHom _ _ _

@[simp↓]
theorem mapOfLEAlgHom_numeratorHom (hST : S ≤ T) (r : R) :
    mapOfLEAlgHom R₀ hST (numeratorHom r) = numeratorHom r := by
  rw [coe_mapOfLEAlgHom, mapOfLE_numeratorHom]

@[simp]
theorem mapOfLEAlgHom_self (S : Submonoid R) [OreSet S] :
    mapOfLEAlgHom R₀ (le_refl S) = AlgHom.id R₀ (OreLocalization S R) := by
  apply AlgHom.ext
  intro x
  simp [coe_mapOfLEAlgHom]

@[simp]
theorem mapOfLEAlgHom_comp_mapOfLEAlgHom {U : Submonoid R} [OreSet U] (hST : S ≤ T) (hTU : T ≤ U) :
    (mapOfLEAlgHom R₀ hTU).comp (mapOfLEAlgHom R₀ hST) = mapOfLEAlgHom R₀ (hST.trans hTU) := by
  apply AlgHom.ext
  intro x
  simpa only [AlgHom.comp_apply, coe_mapOfLEAlgHom, MonoidHom.comp_apply] using
    DFunLike.congr_fun (mapOfLE_comp_mapOfLE hST hTU) x

@[simp]
theorem mapOfLEAlgHom_mapOfLEAlgHom {U : Submonoid R} [OreSet U] (hST : S ≤ T) (hTU : T ≤ U)
    (x : OreLocalization S R) :
    mapOfLEAlgHom R₀ hTU (mapOfLEAlgHom R₀ hST x) = mapOfLEAlgHom R₀ (hST.trans hTU) x :=
  DFunLike.congr_fun (mapOfLEAlgHom_comp_mapOfLEAlgHom R₀ hST hTU) x

/-- Composing a universal lift out of `R[T⁻¹]` with the inclusion of `R[S⁻¹]` yields the
corresponding universal lift out of `R[S⁻¹]`. -/
theorem universalAlgHom_comp_mapOfLEAlgHom {A : Type*} [Semiring A] [Algebra R₀ A]
    (hST : S ≤ T) (f : R →ₐ[R₀] A) (fT : T →* Aˣ) (hfT : ∀ t : T, f t = fT t) :
    (universalAlgHom f fT hfT).comp (mapOfLEAlgHom R₀ hST) =
      universalAlgHom f (fT.comp (Submonoid.inclusion hST))
        (fun s ↦ hfT ⟨s.val, hST s.property⟩) := by
  apply algHom_ext
  simp only [AlgHom.comp_assoc, mapOfLEAlgHom_comp_numeratorAlgHom,
    universalAlgHom_comp_numeratorAlgHom]
  exact (universalAlgHom_comp_numeratorAlgHom f (fT.comp (Submonoid.inclusion hST)) _).symm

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

namespace RingEquiv

open MulOpposite OreLocalization

variable {R : Type*} [Semiring R] {S : Submonoid R} [OreSet S]

private def liftRingHomOp (e : R ≃+* Rᵐᵒᵖ) (he : ∀ s : S, unop (e s) ∈ S) :
    OreLocalization S R →+* (OreLocalization S R)ᵐᵒᵖ :=
  let f := (numeratorRingHom (S := S)).op.comp e.toRingHom
  universalHom f
    (Units.liftRight (f.toMonoidHom.comp S.subtype)
      (fun s ↦ Units.opEquiv.symm (op (numeratorUnit ⟨unop (e s), he s⟩))) (fun _ ↦ rfl))
    (fun _ ↦ rfl)

private theorem liftRingHomOp_numeratorRingHom (e : R ≃+* Rᵐᵒᵖ)
    (he : ∀ s : S, unop (e s) ∈ S) (r : R) :
    liftRingHomOp e he (numeratorRingHom r) = op (numeratorRingHom (unop (e r))) :=
  universalHom_commutes ..

private theorem comp_liftRingHomOp (e₁ e₂ : R ≃+* Rᵐᵒᵖ)
    (he₁ : ∀ s : S, unop (e₁ s) ∈ S) (he₂ : ∀ s : S, unop (e₂ s) ∈ S)
    (h : ∀ r : R, unop (e₂ (unop (e₁ r))) = r) (x : OreLocalization S R) :
    unop (liftRingHomOp e₂ he₂ (unop (liftRingHomOp e₁ he₁ x))) = x := by
  let φ : OreLocalization S R →+* OreLocalization S R :=
    (RingEquiv.opOp _).symm.toRingHom.comp
      ((liftRingHomOp e₂ he₂).op.comp (liftRingHomOp e₁ he₁))
  have hφ : φ = RingHom.id _ := by
    apply ringHom_ext
    ext r
    simp only [φ, RingHom.comp_apply, RingHom.op_apply_apply, RingEquiv.toRingHom_eq_coe,
      liftRingHomOp_numeratorRingHom, unop_op, h, RingHom.id_apply]
    rfl
  exact RingHom.congr_fun hφ x

/-- An anti-automorphism preserving the denominators in both directions extends to the Ore
localization. -/
def oreLocalizationOp (e : R ≃+* Rᵐᵒᵖ) (he : ∀ r, unop (e r) ∈ S ↔ r ∈ S) :
    OreLocalization S R ≃+* (OreLocalization S R)ᵐᵒᵖ :=
  let forward := fun s : S ↦ (he s).2 s.property
  let backward := fun s : S ↦ (he (unop (e.opSymm s))).1 (by simp)
  { liftRingHomOp e forward with
    invFun := fun x ↦ unop (liftRingHomOp e.opSymm backward (unop x))
    left_inv := comp_liftRingHomOp e e.opSymm forward backward (by simp)
    right_inv := fun x ↦ by
      obtain ⟨y, rfl⟩ := op_surjective x
      exact congrArg op (comp_liftRingHomOp e.opSymm e backward forward (by simp) y) }

/-- The lifted anti-automorphism agrees with the original on the embedded numerators. -/
@[simp]
theorem oreLocalizationOp_oreDiv_one (e : R ≃+* Rᵐᵒᵖ) (he : ∀ r, unop (e r) ∈ S ↔ r ∈ S)
    (r : R) : e.oreLocalizationOp he (r /ₒ (1 : S)) = op (unop (e r) /ₒ (1 : S)) :=
  liftRingHomOp_numeratorRingHom e _ r

/-- The extension sends a left fraction to the right fraction formed from the images of its
numerator and denominator. -/
theorem oreLocalizationOp_oreDiv (e : R ≃+* Rᵐᵒᵖ) (he : ∀ r, unop (e r) ∈ S ↔ r ∈ S)
    (r : R) (s : S) :
    e.oreLocalizationOp he (r /ₒ s) =
      op ((unop (e r) /ₒ (1 : S)) * (1 /ₒ (⟨unop (e s), (he s).2 s.property⟩ : S))) :=
  universalHom_apply _ _ (fun _ ↦ rfl)

/-- The inverse of the lifted anti-automorphism is obtained by lifting the opposite-valued
inverse. -/
@[simp]
theorem oreLocalizationOp_symm_apply (e : R ≃+* Rᵐᵒᵖ) (he : ∀ r, unop (e r) ∈ S ↔ r ∈ S)
    (x : (OreLocalization S R)ᵐᵒᵖ) :
    (e.oreLocalizationOp he).symm x =
      unop (e.opSymm.oreLocalizationOp (fun r ↦ by simpa using (he (unop (e.opSymm r))).symm)
        (unop x)) :=
  (rfl)

/-- Two denominator-preserving anti-automorphisms that cancel extend to maps that cancel. -/
theorem unop_oreLocalizationOp_unop_oreLocalizationOp (e f : R ≃+* Rᵐᵒᵖ)
    (he : ∀ r, unop (e r) ∈ S ↔ r ∈ S) (hf : ∀ r, unop (f r) ∈ S ↔ r ∈ S)
    (h : ∀ r, unop (f (unop (e r))) = r)
    (x : OreLocalization S R) :
    unop (f.oreLocalizationOp hf (unop (e.oreLocalizationOp he x))) = x :=
  comp_liftRingHomOp e f _ _ h x

end RingEquiv
