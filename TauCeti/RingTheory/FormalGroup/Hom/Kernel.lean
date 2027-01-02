/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.RingTheory.FormalGroup.Hom.Isogeny
public import TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Adic
import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.CanonicalSubmonoid.PowerSeries
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Quotient.Weierstrass
import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The kernel of an isogeny of formal group laws

Let `f : F → G` be a homomorphism of formal group laws over a ring `R`. The coordinate ring of its
kernel is the *kernel algebra* `f.KernelAlgebra = R⟦X⟧ ⧸ (f)`. Over a local ring `f` is an
*isogeny* if it is nonzero modulo the maximal ideal (`TauCeti.FormalGroupHom.IsIsogeny`). When `R`
is complete, Weierstrass preparation shows that this holds exactly when `R⟦X⟧ ⧸ (f)` is a finite
`R`-module, and that it is then free, of rank the order of vanishing of the reduction of `f`.

This file makes the kernel of an isogeny a finite free group scheme over the complete local ring
`R`, by giving `R⟦X⟧ ⧸ (f)` the Hopf algebra structure with

* comultiplication `X ↦ F(X ⊗ 1, 1 ⊗ X)`,
* counit `X ↦ 0`,
* antipode `X ↦ ι(X)`, where `ι` is the formal inverse of `F`.

The series `F(X ⊗ 1, 1 ⊗ X)` converges for the topology of `R⟦X⟧ ⧸ (f) ⊗ R⟦X⟧ ⧸ (f)` defined by the
maximal ideal `𝔪` of `R`, because a power of `X` lies in `𝔪 (R⟦X⟧ ⧸ (f))`
(`PowerSeries.IsWeierstrassDivisorAt.mk_X_pow_mem_map`). The construction uses the functor of points
`S ↦ F.AdicPoint 𝔪 S` of `F` on `𝔪`-adically complete algebras. The class of `X` is a point `P` of
`F` in `R⟦X⟧ ⧸ (f)` with `f(P) = 0`, and algebra homomorphisms out of `R⟦X⟧ ⧸ (f)` are determined by
the image of `P`. The comultiplication sends `P` to the sum of the points `X ⊗ 1` and `1 ⊗ X`, and
the antipode sends it to `-P`. So the Hopf algebra axioms are the axioms of the group of points of
`F`. Neither noetherianity of `R` nor commutativity of `F` is needed. Dropping the condition on `f`
is not possible: for `f = 0` the algebra `R⟦X⟧` is not finite, and `F(X ⊗ 1, 1 ⊗ X)` is not in
general an element of `R⟦X⟧ ⊗ R⟦X⟧`.

## Main definitions

* `TauCeti.FormalGroupHom.KernelAlgebra`: the coordinate ring `R⟦X⟧ ⧸ (f)` of the kernel of `f`. It
  is a type which remembers `f` and its source `F`, since the Hopf algebra structure depends on `F`.
  `TauCeti.FormalGroupHom.KernelAlgebra.equivQuotient` identifies it with the quotient ring,
  `TauCeti.FormalGroupHom.KernelAlgebra.mk` is the class of a power series, and
  `TauCeti.FormalGroupHom.KernelAlgebra.liftAlgHom` is the universal property of the quotient.
* `TauCeti.FormalGroupHom.KernelAlgebra.comulAlgHom`,
  `TauCeti.FormalGroupHom.KernelAlgebra.counit` and
  `TauCeti.FormalGroupHom.KernelAlgebra.antipodeAlgHom`: the structure maps of the Hopf algebra
  `f.KernelAlgebra`.
* `TauCeti.FormalGroupHom.KernelAlgebra.powerBasis`: for an isogeny over a complete local ring, the
  basis of `f.KernelAlgebra` given by the powers of the class of `X`.
* `TauCeti.FormalGroupHom.KernelAlgebra.pointMulEquiv`: the points of the kernel in a complete
  algebra `S` are the points of `F` in `S` killed by `f`.
* `TauCeti.FormalGroupHom.KernelAlgebra.bialgHom`: an algebra homomorphism between kernel algebras
  of isogenies which sends `X` to the class of a homomorphism of formal group laws is a homomorphism
  of Hopf algebras. The algebra homomorphism is part of the data, since a homomorphism of formal
  group laws need not map one given kernel into another.

## Main results

* `TauCeti.FormalGroupHom.isIsogeny_iff_finite_kernelAlgebra`: over a complete local ring, `f` is an
  isogeny exactly when `R⟦X⟧ ⧸ (f)` is a finite module.
* `TauCeti.FormalGroupHom.KernelAlgebra.hasSum_comulAlgHom_mk_X`: the comultiplication is given by
  the coefficients of `F`.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer (1967), 158–183, §2.2.
* E. Viehmann and K. Ziegler, *Formal moduli of formal `O_K`-modules*, Astérisque 312 (2007),
  57–66, Definition 2.2.
-/

public section

noncomputable section

open FormalGroup IsLocalRing PowerSeries
open scoped TensorProduct

namespace TauCeti.FormalGroupHom

variable {R : Type*} [CommRing R] {F G F' G' : FormalGroup R}

/-- The coordinate ring `R⟦X⟧ ⧸ (f)` of the kernel of a homomorphism `f : F → G` of formal group
laws. This is a type of its own, identified with the quotient by
`TauCeti.FormalGroupHom.KernelAlgebra.equivQuotient`, because its Hopf algebra structure depends on
`F` and not only on the series `f`. For instance, in characteristic `p` the series `X ^ p` is a
homomorphism out of every formal group law, whose kernel is `α_p` for the additive and `μ_p` for the
multiplicative one. -/
def KernelAlgebra (f : FormalGroupHom F G) : Type _ :=
  R⟦X⟧ ⧸ Ideal.span {f.toPowerSeries}
deriving CommRing, Algebra R

/-! ### Algebras generated by a point

The Hopf algebra axioms below are identities between algebra homomorphisms out of an algebra `A`
which is generated by one element, the coordinate of a point `P` of `F`. Homomorphisms into a
complete algebra agree as soon as they agree on `P`, so the axioms follow from those of the group
of points of `F`, provided that `A` and its tensor powers are complete. -/

section Generated

open Algebra.TensorProduct

variable {I : Ideal R} {A : Type*} [CommRing A] [Algebra R A] [IsAdicComplete I A]
  {P : F.AdicPoint I A}

private theorem algHom_eq_of_map_eq (hP : Algebra.adjoin R {P.val} = ⊤) {S : Type*} [CommRing S]
    [Algebra R S] [IsAdicComplete I S] {φ ψ : A →ₐ[R] S}
    (h : AdicPoint.map F I φ P = AdicPoint.map F I ψ P) : φ = ψ :=
  AlgHom.ext_of_adjoin_eq_top hP <| by
    rintro _ rfl
    simpa using congrArg AdicPoint.val h

variable [IsAdicComplete I R] [IsAdicComplete I (A ⊗[R] A)]
  {Δ : A →ₐ[R] A ⊗[R] A} {ε : A →ₐ[R] R} {σ : A →ₐ[R] A}
  (hP : Algebra.adjoin R {P.val} = ⊤)
  (hΔ : AdicPoint.map F I Δ P =
    AdicPoint.map F I includeLeft P + AdicPoint.map F I includeRight P)
  (hε : AdicPoint.map F I ε P = 0) (hσ : AdicPoint.map F I σ P = -P)

omit [IsAdicComplete I R] in
include hΔ in
private theorem map_comp_comul {S : Type*} [CommRing S] [Algebra R S] [IsAdicComplete I S]
    (φ : A ⊗[R] A →ₐ[R] S) :
    AdicPoint.map F I (φ.comp Δ) P =
      AdicPoint.map F I (φ.comp includeLeft) P + AdicPoint.map F I (φ.comp includeRight) P := by
  rw [AdicPoint.map_comp, AddMonoidHom.comp_apply, hΔ, map_add, AdicPoint.map_comp,
    AdicPoint.map_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]

omit [IsAdicComplete I R] in
include hΔ in
/-- The product of two algebra homomorphisms out of `A` for the convolution defined by `Δ` sends `P`
to the sum of its images. -/
private theorem map_lift_comp_comul {S : Type*} [CommRing S] [Algebra R S] [IsAdicComplete I S]
    (φ ψ : A →ₐ[R] S) :
    AdicPoint.map F I ((Algebra.TensorProduct.lift φ ψ fun _ _ ↦ .all _ _).comp Δ) P =
      AdicPoint.map F I φ P + AdicPoint.map F I ψ P := by
  rw [map_comp_comul hΔ, lift_comp_includeLeft, lift_comp_includeRight']

omit [IsAdicComplete I R] in
include hP hΔ in
private theorem comul_coassoc [IsAdicComplete I (A ⊗[R] (A ⊗[R] A))] :
    (Algebra.TensorProduct.assoc R R R A A A).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (AlgHom.id R A)).comp Δ) =
      (Algebra.TensorProduct.map (AlgHom.id R A) Δ).comp Δ := by
  -- The three points `X ⊗ 1 ⊗ 1`, `1 ⊗ X ⊗ 1` and `1 ⊗ 1 ⊗ X`.
  let x := AdicPoint.map F I (includeLeft : A →ₐ[R] A ⊗[R] (A ⊗[R] A)) P
  let y := AdicPoint.map F I
    ((includeRight : _ →ₐ[R] A ⊗[R] (A ⊗[R] A)).comp (includeLeft : A →ₐ[R] A ⊗[R] A)) P
  let z := AdicPoint.map F I
    ((includeRight : _ →ₐ[R] A ⊗[R] (A ⊗[R] A)).comp (includeRight : A →ₐ[R] A ⊗[R] A)) P
  let α := (Algebra.TensorProduct.assoc R R R A A A).toAlgHom
  have h₁ : (α.comp (Algebra.TensorProduct.map Δ (AlgHom.id R A))).comp includeLeft =
      (α.comp includeLeft).comp Δ := by
    simp only [AlgHom.comp_assoc, map_comp_includeLeft]
  have h₂ : (α.comp (Algebra.TensorProduct.map Δ (AlgHom.id R A))).comp includeRight =
      includeRight.comp includeRight := by
    rw [AlgHom.comp_assoc, map_comp_includeRight, AlgHom.comp_id, assoc_comp_includeRight]
  have h₃ : (α.comp includeLeft).comp includeLeft = includeLeft :=
    assoc_comp_includeLeft_comp_includeLeft
  have h₄ : (α.comp includeLeft).comp includeRight = includeRight.comp includeLeft :=
    assoc_comp_includeLeft_comp_includeRight
  have hl : AdicPoint.map F I
      ((α.comp (Algebra.TensorProduct.map Δ (AlgHom.id R A))).comp Δ) P = x + y + z := by
    simp only [map_comp_comul hΔ, h₁, h₂, h₃, h₄, x, y, z]
  have hr : AdicPoint.map F I ((Algebra.TensorProduct.map (AlgHom.id R A) Δ).comp Δ) P =
      x + (y + z) := by
    simp only [map_comp_comul hΔ, map_comp_includeLeft, map_comp_includeRight, AlgHom.comp_id,
      x, y, z]
  exact algHom_eq_of_map_eq hP <| hl.trans <| (add_assoc x y z).trans hr.symm

include hP hΔ hε in
private theorem counit_rTensor_comul :
    (Algebra.TensorProduct.map ε (AlgHom.id R A)).comp Δ =
      (Algebra.TensorProduct.lid R A).symm := by
  have : IsAdicComplete I (R ⊗[R] A) := .of_linearEquiv (TensorProduct.lid R A).symm
  refine algHom_eq_of_map_eq hP ?_
  rw [map_comp_comul hΔ, map_comp_includeLeft, map_comp_includeRight, AdicPoint.map_comp,
    AddMonoidHom.comp_apply, hε, map_zero, _root_.zero_add]
  -- Both sides are the image `1 ⊗ X` of `P`.
  congr 1

include hP hΔ hε in
private theorem counit_lTensor_comul :
    (Algebra.TensorProduct.map (AlgHom.id R A) ε).comp Δ =
      (Algebra.TensorProduct.rid R R A).symm := by
  have : IsAdicComplete I (A ⊗[R] R) := .of_linearEquiv (TensorProduct.rid R A).symm
  refine algHom_eq_of_map_eq hP ?_
  rw [map_comp_comul hΔ, map_comp_includeLeft, map_comp_includeRight, AdicPoint.map_comp _ ε,
    AddMonoidHom.comp_apply, hε, map_zero, _root_.add_zero]
  -- Both sides are the image `X ⊗ 1` of `P`.
  congr 1

omit [IsAdicComplete I (A ⊗[R] A)] in
include hε in
private theorem map_ofId_comp_counit :
    AdicPoint.map F I ((Algebra.ofId R A).comp ε) P = 0 := by
  rw [AdicPoint.map_comp, AddMonoidHom.comp_apply, hε, map_zero]

include hP hΔ hε hσ in
private theorem antipode_lift_left :
    (Algebra.TensorProduct.lift σ (AlgHom.id R A) fun _ ↦ Commute.all _).comp Δ =
      (Algebra.ofId R A).comp ε :=
  algHom_eq_of_map_eq hP <| by
    rw [map_lift_comp_comul hΔ, map_ofId_comp_counit hε, hσ, AdicPoint.map_id,
      AddMonoidHom.id_apply, neg_add_cancel]

include hP hΔ hε hσ in
private theorem antipode_lift_right :
    (Algebra.TensorProduct.lift (AlgHom.id R A) σ fun _ _ ↦ Commute.all _ _).comp Δ =
      (Algebra.ofId R A).comp ε :=
  algHom_eq_of_map_eq hP <| by
    rw [map_lift_comp_comul hΔ, map_ofId_comp_counit hε, hσ, AdicPoint.map_id,
      AddMonoidHom.id_apply, add_neg_cancel]

omit [IsAdicComplete I R] in
include hP hΔ in
private theorem comm_comp_comul [F.IsComm] :
    (Algebra.TensorProduct.comm R A A).toAlgHom.comp Δ = Δ := by
  refine algHom_eq_of_map_eq hP ?_
  rw [map_comp_comul hΔ, hΔ, add_comm]
  -- The swap exchanges the summands `X ⊗ 1` and `1 ⊗ X`.
  congr 1

omit [IsAdicComplete I R] in
include hΔ in
/-- An algebra homomorphism which maps a generating point to the image of a point under a
homomorphism `k` of formal group laws commutes with the comultiplications. -/
private theorem map_comp_comul_of_map_eq {A' : Type*} [CommRing A'] [Algebra R A']
    [IsAdicComplete I A'] [IsAdicComplete I (A' ⊗[R] A')] {P' : F'.AdicPoint I A'}
    {Δ' : A' →ₐ[R] A' ⊗[R] A'} (hP' : Algebra.adjoin R {P'.val} = ⊤)
    (hΔ' : AdicPoint.map F' I Δ' P' =
      AdicPoint.map F' I includeLeft P' + AdicPoint.map F' I includeRight P')
    {φ : A' →ₐ[R] A} {k : FormalGroupHom F F'}
    (hφ : AdicPoint.map F' I φ P' = k.toAdicPointHom A I P) :
    (Algebra.TensorProduct.map φ φ).comp Δ' = Δ.comp φ := by
  refine algHom_eq_of_map_eq hP' ?_
  rw [map_comp_comul hΔ', map_comp_includeLeft, map_comp_includeRight, AdicPoint.map_comp _ φ,
    AdicPoint.map_comp _ φ, AdicPoint.map_comp _ φ]
  simp only [AddMonoidHom.comp_apply, hφ, ← toAdicPointHom_map, hΔ, map_add]

/-- An algebra `A` generated by the coordinate of a point `P` of a formal group law `F` is a Hopf
algebra when there are algebra homomorphisms `Δ`, `ε` and `σ` out of `A` which send `P` to the sum
of its two images in `A ⊗ A`, to zero, and to `-P`. The axioms are those of the group of points
of `F`. The algebras `R`, `A`, `A ⊗ A` and `A ⊗ (A ⊗ A)` have to be complete, which is automatic
over a complete ring `R` if `A` is a finite projective module. -/
@[expose, instance_reducible]
def hopfAlgebraOfPoint [IsAdicComplete I (A ⊗[R] (A ⊗[R] A))] : HopfAlgebra R A :=
  letI : Bialgebra R A := .ofAlgHom Δ ε (by exact comul_coassoc hP hΔ)
    (by exact counit_rTensor_comul hP hΔ hε) (by exact counit_lTensor_comul hP hΔ hε)
  HopfAlgebra.ofAlgHom σ (by exact antipode_lift_left hP hΔ hε hσ)
    (by exact antipode_lift_right hP hΔ hε hσ)

end Generated

namespace KernelAlgebra

variable (f : FormalGroupHom F G)

/-- The coordinate ring of the kernel of `f` is the quotient of `R⟦X⟧` by the ideal generated by the
series `f`. -/
def equivQuotient : f.KernelAlgebra ≃ₐ[R] R⟦X⟧ ⧸ Ideal.span {f.toPowerSeries} :=
  -- The two types are equal by definition, with the same algebra structure.
  AlgEquiv.refl

/-- The class of a power series in the coordinate ring `R⟦X⟧ ⧸ (f)` of the kernel of `f`. -/
def mk : R⟦X⟧ →ₐ[R] f.KernelAlgebra :=
  (equivQuotient f).symm.toAlgHom.comp (Ideal.Quotient.mkₐ R _)

@[simp]
theorem equivQuotient_mk (g : R⟦X⟧) : equivQuotient f (mk f g) = Ideal.Quotient.mk _ g :=
  (equivQuotient f).apply_symm_apply _

@[simp]
theorem equivQuotient_symm_mk (g : R⟦X⟧) :
    (equivQuotient f).symm (Ideal.Quotient.mk _ g) = mk f g := (rfl)

theorem mk_surjective : Function.Surjective (mk f) :=
  (equivQuotient f).symm.surjective.comp Ideal.Quotient.mk_surjective

variable {f} in
/-- Two series have the same class exactly when `f` divides their difference. -/
theorem mk_eq_mk {g h : R⟦X⟧} : mk f g = mk f h ↔ f.toPowerSeries ∣ g - h := by
  rw [← (equivQuotient f).injective.eq_iff, equivQuotient_mk, equivQuotient_mk,
    Ideal.Quotient.mk_span_singleton_eq_iff_dvd]

variable {f} in
/-- The class of a series is zero exactly when `f` divides the series. -/
theorem mk_eq_zero {g : R⟦X⟧} : mk f g = 0 ↔ f.toPowerSeries ∣ g := by
  rw [← map_zero (mk f), mk_eq_mk, sub_zero]

/-- The series `f` vanishes on its kernel. -/
@[simp]
theorem mk_toPowerSeries : mk f f.toPowerSeries = 0 := mk_eq_zero.mpr dvd_rfl

variable {f} in
/-- Algebra homomorphisms out of the coordinate ring of the kernel of `f` agree if they agree on the
classes of all power series. For an isogeny the class of `X` suffices
(`TauCeti.FormalGroupHom.KernelAlgebra.algHom_ext`). -/
theorem algHom_ext' {S : Type*} [Semiring S] [Algebra R S] {φ ψ : f.KernelAlgebra →ₐ[R] S}
    (h : φ.comp (mk f) = ψ.comp (mk f)) : φ = ψ :=
  (AlgHom.cancel_right (mk_surjective f)).mp h

/-- An algebra homomorphism out of `R⟦X⟧` which kills the series `f` factors through the coordinate
ring `R⟦X⟧ ⧸ (f)` of the kernel of `f`. -/
def liftAlgHom {S : Type*} [Semiring S] [Algebra R S] (φ : R⟦X⟧ →ₐ[R] S)
    (h : φ f.toPowerSeries = 0) : f.KernelAlgebra →ₐ[R] S :=
  (Ideal.Quotient.liftₐ _ φ fun g hg ↦ by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hg
    rw [map_mul, h, mul_zero]).comp (equivQuotient f).toAlgHom

@[simp]
theorem liftAlgHom_mk {S : Type*} [Semiring S] [Algebra R S] (φ : R⟦X⟧ →ₐ[R] S)
    (h : φ f.toPowerSeries = 0) (g : R⟦X⟧) : liftAlgHom f φ h (mk f g) = φ g := by
  rw [liftAlgHom, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, equivQuotient_mk]
  exact Ideal.Quotient.liftₐ_apply ..

/-- The counit `R⟦X⟧ ⧸ (f) → R`, `X ↦ 0`: the algebra map of the zero section of the kernel of `f`.
It is well defined because `f` has zero constant coefficient. -/
def counit : f.KernelAlgebra →ₐ[R] R :=
  liftAlgHom f (constantCoeffAlgHom R) (by simp [f.zero_constantCoeff])

@[simp]
theorem counit_mk (g : R⟦X⟧) : counit f (mk f g) = constantCoeff g :=
  (liftAlgHom_mk ..).trans (constantCoeffAlgHom_apply g)

section Lift

variable {I : Ideal R} {S : Type*} [CommRing S] [Algebra R S] [IsAdicComplete I S]

/-- A point `x` in the kernel of `f`, with values in an `I`-adically complete algebra `S`, gives
the algebra homomorphism `R⟦X⟧ ⧸ (f) → S`, `X ↦ x`. -/
def lift (x : F.AdicPoint I S) (hx : f.toAdicPointHom S I x = 0) : f.KernelAlgebra →ₐ[R] S :=
  liftAlgHom f x.eval (by rw [← val_toAdicPointHom, hx, AdicPoint.val_zero])

@[simp]
theorem lift_mk (x : F.AdicPoint I S) (hx : f.toAdicPointHom S I x = 0) (g : R⟦X⟧) :
    lift f x hx (mk f g) = x.eval g :=
  liftAlgHom_mk ..

end Lift

section Point

variable [IsLocalRing R] [f.IsIsogeny]

private theorem mk_X_mem_radical :
    mk f X ∈ ((maximalIdeal R).map (algebraMap R f.KernelAlgebra)).radical := by
  let e : (R⟦X⟧ ⧸ Ideal.span {f.toPowerSeries}) →ₐ[R] f.KernelAlgebra := (equivQuotient f).symm
  have h := Ideal.mem_map_of_mem (e : _ →+* f.KernelAlgebra)
    (IsWeierstrassDivisor.of_map_ne_zero f.map_residue_ne_zero).mk_X_pow_mem_map
  rw [Ideal.map_map_algebraMap e _, map_pow] at h
  exact ⟨_, h⟩

/-- The tautological point of the kernel of `f`: the class of `X` in `R⟦X⟧ ⧸ (f)`. The local ring
`R` need not be complete. -/
def point : F.AdicPoint (maximalIdeal R) f.KernelAlgebra :=
  ⟨mk f X, mk_X_mem_radical f⟩

@[simp]
theorem val_point : (point f).val = mk f X := (rfl)

end Point

variable [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]

/-- Over a complete local ring, a homomorphism of formal group laws is an isogeny exactly when the
coordinate ring of its kernel is a finite module. -/
theorem _root_.TauCeti.FormalGroupHom.isIsogeny_iff_finite_kernelAlgebra :
    f.IsIsogeny ↔ Module.Finite R f.KernelAlgebra := by
  rw [isIsogeny_iff, ← PowerSeries.mem_canonicalSubmonoid_iff_map_residue_ne_zero,
    TauCeti.mem_canonicalSubmonoid]
  exact (Module.Finite.equiv_iff (equivQuotient f).toLinearEquiv).symm

variable [f.IsIsogeny]

instance : Module.Finite R f.KernelAlgebra :=
  f.isIsogeny_iff_finite_kernelAlgebra.mp inferInstance

/-- The classes of `1, X, …, X ^ (n - 1)` form a basis of the coordinate ring `R⟦X⟧ ⧸ (f)` of the
kernel of an isogeny `f` over a complete local ring `R`, where `n` is the order of vanishing of the
reduction of `f`: the power basis generated by the class of `X`, of dimension `n`
(`TauCeti.FormalGroupHom.KernelAlgebra.powerBasis_dim`). -/
def powerBasis : PowerBasis R f.KernelAlgebra :=
  (isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit
    f.map_residue_ne_zero).powerBasis.map (equivQuotient f).symm

@[simp]
theorem powerBasis_gen : (powerBasis f).gen = mk f X := by
  simp [powerBasis]

instance : Module.Free R f.KernelAlgebra := .of_basis (powerBasis f).basis

/-- The rank of the kernel of an isogeny is the order of vanishing of its reduction. -/
theorem finrank_eq_toNat_order_map :
    Module.finrank R f.KernelAlgebra = (f.toPowerSeries.map (residue R)).order.toNat :=
  (equivQuotient f).toLinearEquiv.finrank_eq.trans
    (finrank_quotient_eq_toNat_order_map f.map_residue_ne_zero)

/-- The power basis of the kernel of an isogeny has as many elements as the order of vanishing of
its reduction. -/
@[simp]
theorem powerBasis_dim :
    (powerBasis f).dim = (f.toPowerSeries.map (residue R)).order.toNat :=
  (powerBasis f).finrank.symm.trans (finrank_eq_toNat_order_map f)

/-- The kernel of an isogeny has a coordinate ring generated by the class of `X`. -/
theorem adjoin_mk_X_eq_top : Algebra.adjoin R {mk f X} = ⊤ := by
  simpa using (powerBasis f).adjoin_gen_eq_top

variable {f} in
/-- An algebra homomorphism out of the coordinate ring of the kernel of an isogeny is determined by
the image of `X`. The target is arbitrary, and need not be complete. -/
theorem algHom_ext {S : Type*} [Semiring S] [Algebra R S] {φ ψ : f.KernelAlgebra →ₐ[R] S}
    (h : φ (mk f X) = ψ (mk f X)) : φ = ψ :=
  AlgHom.ext_of_adjoin_eq_top (adjoin_mk_X_eq_top f) (by rintro _ rfl; exact h)

/-- The coordinate ring of the kernel of an isogeny is complete for the maximal ideal of `R`. -/
instance : IsAdicComplete (maximalIdeal R) f.KernelAlgebra := .of_finite_projective _ _

instance : IsAdicComplete (maximalIdeal R) (f.KernelAlgebra ⊗[R] f.KernelAlgebra) :=
  .of_finite_projective _ _

instance : IsAdicComplete (maximalIdeal R)
    (f.KernelAlgebra ⊗[R] (f.KernelAlgebra ⊗[R] f.KernelAlgebra)) :=
  .of_finite_projective _ _

@[simp]
theorem eval_point (g : R⟦X⟧) : (point f).eval g = mk f g :=
  (DFunLike.congr_fun
    (AdicPoint.eq_eval (φ := mk f) (x := point f) (val_point f).symm) g).symm

/-- The tautological point lies in the kernel of `f`. -/
@[simp]
theorem toAdicPointHom_point : f.toAdicPointHom _ _ (point f) = 0 :=
  AdicPoint.ext <| by simp

/-! ### The Hopf algebra structure -/

open Algebra.TensorProduct in
/-- The comultiplication `X ↦ F(X ⊗ 1, 1 ⊗ X)` of `R⟦X⟧ ⧸ (f)`, the algebra map of addition on the
kernel of `f`. The value `F(X ⊗ 1, 1 ⊗ X)` is the sum, in the group of points of `F`, of the points
`X ⊗ 1` and `1 ⊗ X`. -/
def comulAlgHom : f.KernelAlgebra →ₐ[R] f.KernelAlgebra ⊗[R] f.KernelAlgebra :=
  lift f (S := f.KernelAlgebra ⊗[R] f.KernelAlgebra) (I := maximalIdeal R)
    (AdicPoint.map F _ includeLeft (point f) + AdicPoint.map F _ includeRight (point f)) <| by
    rw [map_add, toAdicPointHom_map, toAdicPointHom_map, toAdicPointHom_point, map_zero, map_zero,
      _root_.add_zero]

/-- The antipode `X ↦ ι(X)` of `R⟦X⟧ ⧸ (f)`, where `ι` is the formal inverse of `F`: the algebra map
of negation on the kernel of `f`. -/
def antipodeAlgHom : f.KernelAlgebra →ₐ[R] f.KernelAlgebra :=
  lift f (-point f) (by rw [map_neg, toAdicPointHom_point, neg_zero])

open Algebra.TensorProduct in
/-- The comultiplication sends the tautological point `X` to the sum of the points `X ⊗ 1` and
`1 ⊗ X`. -/
theorem map_comulAlgHom_point :
    AdicPoint.map F _ (T := f.KernelAlgebra ⊗[R] f.KernelAlgebra) (comulAlgHom f) (point f) =
      AdicPoint.map F _ includeLeft (point f) + AdicPoint.map F _ includeRight (point f) :=
  AdicPoint.ext <| by rw [AdicPoint.val_map, val_point, comulAlgHom, lift_mk, AdicPoint.eval_X]

/-- The counit sends the tautological point to zero. -/
theorem map_counit_point : AdicPoint.map F _ (counit f) (point f) = 0 :=
  AdicPoint.ext <| by simp

/-- The antipode sends the tautological point to its negative. -/
theorem map_antipodeAlgHom_point :
    AdicPoint.map F _ (antipodeAlgHom f) (point f) = -point f :=
  AdicPoint.ext <| by rw [AdicPoint.val_map, val_point, antipodeAlgHom, lift_mk, AdicPoint.eval_X]

/-- **The kernel of an isogeny of formal group laws is a finite free group scheme**: over a complete
local ring `R` the finite free algebra `R⟦X⟧ ⧸ (f)` is a Hopf algebra with comultiplication
`X ↦ F(X ⊗ 1, 1 ⊗ X)`, counit `X ↦ 0` and antipode `X ↦ ι(X)`. The axioms are those of the group of
points of `F`. -/
instance : HopfAlgebra R f.KernelAlgebra :=
  hopfAlgebraOfPoint (P := point f) (by rw [val_point, adjoin_mk_X_eq_top])
    (map_comulAlgHom_point f) (map_counit_point f) (map_antipodeAlgHom_point f)

/-- The native comultiplication is `comulAlgHom`. This is not a `simp` lemma, so that the general
identities for the operations of a Hopf algebra apply to `f.KernelAlgebra`. -/
theorem comul_apply (x : f.KernelAlgebra) : Coalgebra.comul (R := R) x = comulAlgHom f x := (rfl)

/-- The native counit is `counit`. This is not a `simp` lemma, for the same reason as
`TauCeti.FormalGroupHom.KernelAlgebra.comul_apply`. -/
theorem counit_apply (x : f.KernelAlgebra) : Coalgebra.counit (R := R) x = counit f x := (rfl)

/-- The native antipode is `antipodeAlgHom`. This is not a `simp` lemma, for the same reason as
`TauCeti.FormalGroupHom.KernelAlgebra.comul_apply`. -/
theorem antipode_apply (x : f.KernelAlgebra) :
    HopfAlgebra.antipode R x = antipodeAlgHom f x := (rfl)

open Algebra.TensorProduct in
/-- The comultiplication sends the class of a series `g` to the value of `g` at the sum of the
points `X ⊗ 1` and `1 ⊗ X`. -/
@[simp]
theorem comul_mk (g : R⟦X⟧) :
    Coalgebra.comul (R := R) (mk f g) =
      (AdicPoint.map F (maximalIdeal R) (T := f.KernelAlgebra ⊗[R] f.KernelAlgebra)
          includeLeft (point f) +
        AdicPoint.map F (maximalIdeal R) includeRight (point f)).eval g := by
  rw [comul_apply, comulAlgHom, lift_mk]

/-- The counit sends the class of a series to its constant coefficient. -/
@[simp]
theorem coalgebraCounit_mk (g : R⟦X⟧) :
    Coalgebra.counit (R := R) (mk f g) = constantCoeff g := by
  rw [counit_apply, counit_mk]

/-- **The comultiplication is given by the formal group law**: `X ↦ ∑ aᵢⱼ Xⁱ ⊗ Xʲ`, where
`F(X, Y) = ∑ aᵢⱼ Xⁱ Yʲ` and the sum converges for the topology defined by the maximal ideal
of `R`. -/
theorem hasSum_comulAlgHom_mk_X :
    letI : TopologicalSpace (f.KernelAlgebra ⊗[R] f.KernelAlgebra) := Ideal.adicTopology
      ((maximalIdeal R).map (algebraMap R (f.KernelAlgebra ⊗[R] f.KernelAlgebra)))
    HasSum (fun d : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff d F.toPowerSeries •
        ((mk f X ^ d 0) ⊗ₜ[R] (mk f X ^ d 1)))
      (comulAlgHom f (mk f X)) := by
  have h := AdicPoint.hasSum_val_add
    (AdicPoint.map F (maximalIdeal R) (T := f.KernelAlgebra ⊗[R] f.KernelAlgebra)
      Algebra.TensorProduct.includeLeft (point f))
    (AdicPoint.map F (maximalIdeal R) (T := f.KernelAlgebra ⊗[R] f.KernelAlgebra)
      Algebra.TensorProduct.includeRight (point f))
  rw [← map_comulAlgHom_point] at h
  simpa [Algebra.TensorProduct.tmul_pow] using h

/-- The antipode sends the class of `X` to that of the formal inverse of `F`. -/
@[simp]
theorem antipodeAlgHom_mk_X :
    antipodeAlgHom f (mk f X) = mk f F.addInvX := by
  rw [antipodeAlgHom, lift_mk, AdicPoint.eval_X, AdicPoint.val_neg, eval_point]

/-- The native antipode sends the class of `X` to that of the formal inverse of `F`. -/
@[simp]
theorem antipode_mk_X :
    HopfAlgebra.antipode R (mk f X) = mk f F.addInvX := by
  rw [antipode_apply, antipodeAlgHom_mk_X]

/-- The kernel of an isogeny out of a commutative formal group law is commutative. -/
instance [F.IsComm] : Coalgebra.IsCocomm R f.KernelAlgebra where
  comm_comp_comul := congrArg AlgHom.toLinearMap <|
    comm_comp_comul (P := point f) (by rw [val_point, adjoin_mk_X_eq_top]) (map_comulAlgHom_point f)

/-! ### Points of the kernel -/

section Points

variable (S : Type*) [CommRing S] [Algebra R S] [IsAdicComplete (maximalIdeal R) S]

open WithConv in
/-- **Points of the kernel.** For an algebra `S` which is complete for the maximal ideal of `R`, the
group of `R`-algebra homomorphisms `φ : R⟦X⟧ ⧸ (f) → S`, under convolution, is the kernel of `f` on
the group of points of `F` in `S`, by `φ ↦ φ(X)`. -/
def pointMulEquiv : WithConv (f.KernelAlgebra →ₐ[R] S) ≃*
    Multiplicative (f.toAdicPointHom S (maximalIdeal R)).ker where
  toFun φ := .ofAdd ⟨AdicPoint.map F _ φ.ofConv (point f), by
    rw [AddMonoidHom.mem_ker, toAdicPointHom_map, toAdicPointHom_point, map_zero]⟩
  invFun x := toConv (lift f x.toAdd.val x.toAdd.property)
  left_inv φ := WithConv.ext <| algHom_ext <| by simp
  right_inv x := Subtype.ext <| AdicPoint.ext <|
    (AdicPoint.val_map _ _).trans <| (lift_mk f x.toAdd.val x.toAdd.property X).trans <|
      AdicPoint.eval_X _
  map_mul' φ ψ := Subtype.ext <| by
    have h : (φ * ψ).ofConv = (Algebra.TensorProduct.lift φ.ofConv ψ.ofConv
        fun _ _ ↦ .all _ _).comp (comulAlgHom f) := AlgHom.ext <| AlgHom.convMul_apply φ ψ
    exact (congrArg (AdicPoint.map F _ · (point f)) h).trans <|
      map_lift_comp_comul (map_comulAlgHom_point f) φ.ofConv ψ.ofConv

variable {S}

@[simp]
theorem val_pointMulEquiv (φ : WithConv (f.KernelAlgebra →ₐ[R] S)) :
    (pointMulEquiv f S φ).toAdd.val.val = φ.ofConv (mk f X) :=
  AdicPoint.val_map _ _

@[simp]
theorem pointMulEquiv_symm_mk (x : Multiplicative (f.toAdicPointHom S (maximalIdeal R)).ker)
    (g : R⟦X⟧) :
    ((pointMulEquiv f S).symm x).ofConv (mk f g) = x.toAdd.val.eval g :=
  lift_mk f x.toAdd.val x.toAdd.property g

end Points

/-! ### Homomorphisms between kernels -/

section Hom

variable {f} {f' : FormalGroupHom F' G'} [f'.IsIsogeny]

/-- An algebra homomorphism `R⟦X⟧ ⧸ (f') → R⟦X⟧ ⧸ (f)` which sends `X` to the class of a
homomorphism of formal group laws `k : F → F'` is a homomorphism of Hopf algebras: it is the algebra
map of the restriction of `k` to the kernels of `f` and `f'`. -/
def bialgHom (φ : f'.KernelAlgebra →ₐ[R] f.KernelAlgebra) (k : FormalGroupHom F F')
    (h : φ (mk f' X) = mk f k.toPowerSeries) :
    f'.KernelAlgebra →ₐc[R] f.KernelAlgebra :=
  .ofAlgHom φ (algHom_ext <| by simp [h, k.zero_constantCoeff]) <|
    map_comp_comul_of_map_eq (P' := point f') (hP' := by rw [val_point, adjoin_mk_X_eq_top])
      (hΔ := map_comulAlgHom_point f) (hΔ' := map_comulAlgHom_point f') (k := k) <|
        AdicPoint.ext <| by simp [h]

@[simp]
theorem coe_bialgHom (φ : f'.KernelAlgebra →ₐ[R] f.KernelAlgebra) (k : FormalGroupHom F F')
    (h : φ (mk f' X) = mk f k.toPowerSeries) :
    (bialgHom φ k h : f'.KernelAlgebra →ₐ[R] f.KernelAlgebra) = φ := (rfl)

@[simp]
theorem bialgHom_apply (φ : f'.KernelAlgebra →ₐ[R] f.KernelAlgebra) (k : FormalGroupHom F F')
    (h : φ (mk f' X) = mk f k.toPowerSeries) (x : f'.KernelAlgebra) :
    bialgHom φ k h x = φ x := (rfl)

end Hom

end KernelAlgebra

end TauCeti.FormalGroupHom
