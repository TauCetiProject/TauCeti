/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Field.Opposite
public import TauCeti.Algebra.Ring.Opposite

/-!
# Algebra maps and anti-automorphisms of Ore localizations

For a commutative semiring `R₀`, an `R₀`-algebra `R` and a left Ore set `S ⊆ R`, Mathlib gives the
Ore localization `OreLocalization S R` an `R₀`-algebra structure and proves the universal property
of `OreLocalization.universalHom` for ring homomorphisms. This file records the `R₀`-linear
versions: the numerator map as an algebra map (`OreLocalization.numeratorAlgHom`), extensionality
of algebra maps out of `OreLocalization S R` (`OreLocalization.algHom_ext`), and the universal lift
(`OreLocalization.universalAlgHom`) with its uniqueness.

When `R` is a nontrivial ring with no zero divisors and its nonzero elements form a left Ore set,
`OreLocalization R⁰ R` is Mathlib's division ring of fractions of `R`. More generally, for a
nontrivial semiring `R` whose non-zero-divisors form a left Ore set, an injective `R₀`-algebra map
from `R` into a division ring sends non-zero-divisors to units, so it extends uniquely to an
`R₀`-algebra map out of `OreLocalization R⁰ R` (`OreLocalization.liftAlgHom`), the noncommutative
analogue of `IsFractionRing.liftAlgHom`. The construction over `ℕ` also lifts injective
ring maps to division rings. In particular, `OreLocalization.ringEquivOp` extends
anti-automorphisms to the division ring of fractions, as used for quantum torus bars.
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

section OppositeEquiv

private noncomputable def liftRingHomOp {R : Type*} [Ring R] [Nontrivial R] [NoZeroDivisors R]
    [OreSet R⁰] (e : R ≃+* Rᵐᵒᵖ) :
    OreLocalization R⁰ R →+* (OreLocalization R⁰ R)ᵐᵒᵖ :=
  (liftAlgHom (numeratorRingHom.op.comp e.toRingHom).toNatAlgHom fun {_ _} hr ↦
    e.injective <| MulOpposite.unop_injective <|
      (numeratorHom_inj fun _ h ↦ (mem_nonZeroDivisors_iff'.1 h).left) <|
        MulOpposite.op_injective hr).toRingHom

private theorem liftRingHomOp_numeratorHom {R : Type*} [Ring R] [Nontrivial R] [NoZeroDivisors R]
    [OreSet R⁰] (e : R ≃+* Rᵐᵒᵖ) (r : R) :
    liftRingHomOp e (numeratorHom r) =
      MulOpposite.op (numeratorHom (MulOpposite.unop (e r))) :=
  liftAlgHom_numeratorHom _ _ r

private theorem comp_liftRingHomOp {R : Type*} [Ring R] [Nontrivial R] [NoZeroDivisors R]
    [OreSet R⁰] (e₁ e₂ : R ≃+* Rᵐᵒᵖ)
    (h : ∀ r : R, MulOpposite.unop (e₂ (MulOpposite.unop (e₁ r))) = r)
    (x : OreLocalization R⁰ R) :
    MulOpposite.unop (liftRingHomOp e₂ (MulOpposite.unop (liftRingHomOp e₁ x))) = x := by
  let φ : OreLocalization R⁰ R →+* OreLocalization R⁰ R :=
    (RingEquiv.opOp _).symm.toRingHom.comp ((liftRingHomOp e₂).op.comp (liftRingHomOp e₁))
  have hφ : φ = RingHom.id _ := by
    apply ringHom_ext
    ext r
    -- Evaluating the composite on a numerator unwraps the two opposite maps.
    change MulOpposite.unop (liftRingHomOp e₂
      (MulOpposite.unop (liftRingHomOp e₁ (numeratorHom r)))) = numeratorHom r
    rw [liftRingHomOp_numeratorHom, MulOpposite.unop_op, liftRingHomOp_numeratorHom,
      MulOpposite.unop_op, h r]
  exact RingHom.congr_fun hφ x

/-- Lift an anti-automorphism `R ≃+* Rᵐᵒᵖ` to an anti-automorphism of the skew field of fractions
`OreLocalization R⁰ R`. -/
noncomputable def ringEquivOp {R : Type*} [Ring R] [Nontrivial R] [NoZeroDivisors R] [OreSet R⁰]
    (e : R ≃+* Rᵐᵒᵖ) : OreLocalization R⁰ R ≃+* (OreLocalization R⁰ R)ᵐᵒᵖ where
  toFun := liftRingHomOp e
  invFun x := MulOpposite.unop (liftRingHomOp (e.opSymm) (MulOpposite.unop x))
  left_inv x := comp_liftRingHomOp e (e.opSymm) (fun r ↦ by simp) x
  right_inv x := by
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective x
    exact congrArg MulOpposite.op <|
      comp_liftRingHomOp (e.opSymm) e (fun r ↦ by simp) y
  map_mul' x y := map_mul (liftRingHomOp e) x y
  map_add' x y := map_add (liftRingHomOp e) x y

@[simp]
theorem ringEquivOp_oreDiv_one {R : Type*} [Ring R] [Nontrivial R] [NoZeroDivisors R]
    [OreSet R⁰] (e : R ≃+* Rᵐᵒᵖ) (r : R) :
    ringEquivOp e (r /ₒ (1 : R⁰)) = MulOpposite.op (MulOpposite.unop (e r) /ₒ (1 : R⁰)) :=
  liftRingHomOp_numeratorHom e r

/-- The inverse of the lifted anti-automorphism is obtained by lifting the opposite-valued
inverse. -/
@[simp]
theorem ringEquivOp_symm_apply {R : Type*} [Ring R] [Nontrivial R] [NoZeroDivisors R]
    [OreSet R⁰] (e : R ≃+* Rᵐᵒᵖ) (x : (OreLocalization R⁰ R)ᵐᵒᵖ) :
    (ringEquivOp e).symm x = MulOpposite.unop (ringEquivOp e.opSymm (MulOpposite.unop x)) :=
  (rfl)

/-- An involutive anti-automorphism of `R` lifts to an involutive anti-automorphism of
`OreLocalization R⁰ R`. -/
theorem unop_ringEquivOp_unop_ringEquivOp {R : Type*} [Ring R] [Nontrivial R] [NoZeroDivisors R]
    [OreSet R⁰] (e : R ≃+* Rᵐᵒᵖ)
    (he : ∀ r, MulOpposite.unop (e (MulOpposite.unop (e r))) = r)
    (x : OreLocalization R⁰ R) :
    MulOpposite.unop (ringEquivOp e (MulOpposite.unop (ringEquivOp e x))) = x :=
  comp_liftRingHomOp e e he x

end OppositeEquiv

end OreLocalization
