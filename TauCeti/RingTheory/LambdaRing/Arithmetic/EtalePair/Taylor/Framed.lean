/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Taylor.Deformation
public import TauCeti.RingTheory.LambdaRing.Arithmetic.MvPolynomial
public import TauCeti.RingTheory.LambdaRing.Arithmetic.PerfectlyCovered
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Laurent
public import TauCeti.RingTheory.QCalculus.Framing.Modified.Koszul

import TauCeti.Algebra.Regular.NatCast
import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# The Habiro ring of an étale framing and its Koszul complex

Let `A` be a perfectly covered `Λ`-ring. The polynomial ring `A[x] = A[x_i : i ∈ σ]` with its toric
`Λ`-structure `ψ_n x_i = x_i ^ n` is again perfectly covered. An *étale framing* is an étale algebra
`S` over `A[x]`. The Taylor equalizer of the pair `(A[x], S)` is the ring
`TauCeti.FramedHabiroRing`, which we denote by `H`. It is an algebra over the completion `A[q]^ℕ` of
`A[q]` at all cyclotomic polynomials. Wagner (Lemma 2.12) identifies the Taylor equalizer with the
relative Habiro ring of `(A[x], S)` that is constructed from étale lifts of relative `q`-Witt rings.
This file works with the equalizer and does not use that comparison.

For `a ∈ ℤ^σ` the scaling `x_i ↦ q ^ (a i) x_i` is a `q`-deformation of the identity of `A[x]`,
since it sends `ψ_n x_i` to `(q ^ n) ^ (a i) ψ_n x_i`. So it induces an endomorphism of `H`, and
this defines an action of the group `ℤ^σ` on `H`. Let `γ_i` be the action of the `i`-th standard
generator. Then `x_i` is a nonzerodivisor on `H` which divides `γ_i f - f` for every `f ∈ H`, and
the operators `D_i = (γ_i - 1) / x_i` commute. Their Koszul complex is the *uncompleted framed
Habiro Koszul complex*. Neither `H` nor the complex is completed at `q - 1`, and the operators are
not divided by `q - 1`.

If the coordinates are units in `S`, that is, for an étale framing over the torus, they are units in
`H`, and the complex is isomorphic to the Koszul complex of the operators `γ_i - 1`.

## Main definitions and results

* `TauCeti.FramedHabiroRing`: the ring `H`, with the isomorphism
  `TauCeti.FramedHabiroRing.taylorEquiv` to the Taylor equalizer.
* `TauCeti.FramedHabiroRing.scaling`: the action of `ℤ^σ` on `H`.
* `TauCeti.FramedHabiroRing.modifiedQFraming`: the coordinates `x_i` and automorphisms `γ_i` of `H`,
  as a modified `q`-framing.
* `TauCeti.FramedHabiroRing.koszulComplex`: the Koszul complex of the operators `D_i`.
* `TauCeti.FramedHabiroRing.koszulComplexIsoOfIsUnit`: the comparison for unit coordinates.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Example 3.12 and
  Corollary 3.13, pp. 25–27, and Lemma 2.12, pp. 17–18.
-/

public section

noncomputable section

open Polynomial (X)

universe u

namespace TauCeti

namespace EtaleLambdaPair

variable {A : Type u} [CommRing A] {Λ : ArithmeticLambdaStructure A} {σ : Type u}

/-- The pair `(A[x], S)` of an étale framing: the polynomial ring `A[x]` over a perfectly covered
`Λ`-ring, with the toric `Λ`-structure, and an étale algebra `S` over it. -/
abbrev ofFraming (hΛ : Λ.IsPerfectlyCovered) (σ : Type u) (S : Type u) [CommRing S]
    [Algebra (MvPolynomial σ A) S] [Algebra.Etale (MvPolynomial σ A) S] : EtaleLambdaPair.{u, u} :=
  .of ((ArithmeticLambdaStructure.isPerfectlyCovered_mvPolynomial_iff σ).2 hΛ) S

variable (A) in
/-- The **scaling of the coordinates** `x_i ↦ q ^ (a i) x_i` by `a ∈ ℤ^σ`, as a ring homomorphism
from `A[x]` to `A[x][q]^ℕ` which fixes `A`. -/
def torusDeformation (a : σ → ℤ) :
    MvPolynomial σ A →+* CycloCompletion (MvPolynomial σ A) {n | 0 < n} :=
  MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial σ A) _).comp MvPolynomial.C) fun i ↦
    ↑(CycloCompletion.unitX (MvPolynomial σ A) {n | 0 < n} ^ a i) *
      algebraMap (MvPolynomial σ A) _ (MvPolynomial.X i)

/-- The scaling fixes the constants. -/
@[simp]
theorem torusDeformation_C (a : σ → ℤ) (c : A) :
    torusDeformation A a (MvPolynomial.C c) = algebraMap (MvPolynomial σ A) _ (MvPolynomial.C c) :=
  MvPolynomial.eval₂Hom_C ..

/-- The scaling by `a` sends `x_i` to `q ^ (a i) x_i`. -/
@[simp]
theorem torusDeformation_X (a : σ → ℤ) (i : σ) :
    torusDeformation A a (MvPolynomial.X i) =
      ↑(CycloCompletion.unitX (MvPolynomial σ A) {n | 0 < n} ^ a i) *
        algebraMap (MvPolynomial σ A) _ (MvPolynomial.X i) :=
  MvPolynomial.eval₂Hom_X' ..

/-- The scaling by `0` is the inclusion of the constants. -/
@[simp]
theorem torusDeformation_zero : torusDeformation A (0 : σ → ℤ) = algebraMap (MvPolynomial σ A) _ :=
  MvPolynomial.ringHom_ext (by simp) (by simp)

/-- The scaling of `x_i` by `a + b` is the scaling by `a`, multiplied by `q ^ (b i)`. -/
theorem torusDeformation_add_X (a b : σ → ℤ) (i : σ) :
    torusDeformation A (a + b) (MvPolynomial.X i) =
      ↑(CycloCompletion.unitX (MvPolynomial σ A) {n | 0 < n} ^ b i) *
        torusDeformation A a (MvPolynomial.X i) := by
  simp only [torusDeformation_X, Pi.add_apply, zpow_add, Units.val_mul]
  ring

/-- Scaling only the coordinate `x_i` is the identity modulo `x_i`. -/
theorem algebraMap_X_dvd_torusDeformation_sub [DecidableEq σ] (i : σ) (k : ℤ)
    (f : MvPolynomial σ A) :
    algebraMap (MvPolynomial σ A) _ (MvPolynomial.X i) ∣
      torusDeformation A (Pi.single i k) f - algebraMap (MvPolynomial σ A) _ f := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  refine RingHom.congr_fun (f := (Ideal.Quotient.mk _).comp (torusDeformation A (Pi.single i k)))
    (g := (Ideal.Quotient.mk _).comp (algebraMap (MvPolynomial σ A) _))
    (MvPolynomial.ringHom_ext (fun c ↦ by simp) fun j ↦ ?_) f
  obtain rfl | hj := eq_or_ne j i
  · rw [RingHom.comp_apply, RingHom.comp_apply, torusDeformation_X, map_mul,
      Ideal.Quotient.mk_singleton_self, mul_zero]
  · simp [hj]

/-- The scaling by `a` sends `ψ_n x_i = x_i ^ n` to `(q ^ n) ^ (a i) x_i ^ n`, which is `x_i ^ n`
modulo `q ^ n - 1`. -/
private theorem fromPoly_dvd_torusDeformation_adams_sub (Λ : ArithmeticLambdaStructure A)
    (a : σ → ℤ) (n : ℕ+) (f : MvPolynomial σ A) :
    CycloCompletion.fromPoly (MvPolynomial σ A) {n | 0 < n} (X ^ (n : ℕ) - 1) ∣
      torusDeformation A a ((Λ.mvPolynomial σ).adams n f) -
        algebraMap (MvPolynomial σ A) _ ((Λ.mvPolynomial σ).adams n f) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  set I := Ideal.span {CycloCompletion.fromPoly (MvPolynomial σ A) {n | 0 < n} (X ^ (n : ℕ) - 1)}
  let u := Units.map (Ideal.Quotient.mk I).toMonoidHom
    (CycloCompletion.unitX (MvPolynomial σ A) {n | 0 < n})
  have hu : u ^ (n : ℕ) = 1 := Units.ext <| by
    have h : Ideal.Quotient.mk I
        (CycloCompletion.fromPoly (MvPolynomial σ A) {n | 0 < n} X ^ (n : ℕ)) =
          Ideal.Quotient.mk I 1 :=
      Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by rw [map_sub, map_pow, map_one]))
    simpa [u] using h
  refine RingHom.congr_fun (f := ((Ideal.Quotient.mk I).comp (torusDeformation A a)).comp
      ((Λ.mvPolynomial σ).adams n))
    (g := ((Ideal.Quotient.mk I).comp (algebraMap (MvPolynomial σ A) _)).comp
      ((Λ.mvPolynomial σ).adams n)) (MvPolynomial.ringHom_ext (fun c ↦ by simp) fun i ↦ ?_) f
  have hq : Ideal.Quotient.mk I ↑(CycloCompletion.unitX (MvPolynomial σ A) {n | 0 < n} ^ a i) ^
      (n : ℕ) = 1 := by
    have h : u ^ a i = Units.map (Ideal.Quotient.mk I).toMonoidHom
        (CycloCompletion.unitX (MvPolynomial σ A) {n | 0 < n} ^ a i) := (map_zpow _ _ _).symm
    have h' : (u ^ a i) ^ (n : ℕ) = 1 := by
      rw [← zpow_natCast, zpow_comm, zpow_natCast, hu, one_zpow]
    rw [h] at h'
    exact congrArg Units.val h'
  simp only [RingHom.comp_apply, ArithmeticLambdaStructure.mvPolynomial_adams_X, map_pow,
    torusDeformation_X, map_mul]
  rw [← map_mul, ← map_pow, ← map_pow, mul_pow, map_mul, map_pow, hq, one_mul]

/-- The scalings of the coordinates are `q`-deformations of the identity of `A[x]`. -/
theorem isQDeformation_torusDeformation (Λ : ArithmeticLambdaStructure A) (a : σ → ℤ) :
    (ArithmeticLambdaRingCat.of (Λ.mvPolynomial σ)).IsQDeformation (torusDeformation A a) :=
  ArithmeticLambdaRingCat.isQDeformation_iff.2 fun n f ↦ by
    rw [ArithmeticLambdaRingCat.hom_adams, ArithmeticLambdaStructure.coe_adamsHom]
    exact fromPoly_dvd_torusDeformation_adams_sub Λ a n f

end EtaleLambdaPair

open CategoryTheory EtaleLambdaPair

section Def

variable {A : Type u} [CommRing A] {Λ : ArithmeticLambdaStructure A} (hΛ : Λ.IsPerfectlyCovered)
  (σ : Type u) (S : Type u) [CommRing S] [Algebra (MvPolynomial σ A) S]
  [Algebra.Etale (MvPolynomial σ A) S]

/-- The **Habiro ring of an étale framing** `A[x] → S`: the Taylor equalizer of the pair
`(A[x], S)`, where `A[x]` carries the toric `Λ`-structure. It is used through
`TauCeti.FramedHabiroRing.taylorEquiv`. -/
def FramedHabiroRing : Type u :=
  (ofFraming hΛ σ S).taylorEqualizer

end Def

namespace FramedHabiroRing

variable {A : Type u} [CommRing A] {Λ : ArithmeticLambdaStructure A} {hΛ : Λ.IsPerfectlyCovered}
  {σ : Type u} {S : Type u} [CommRing S] [Algebra (MvPolynomial σ A) S]
  [Algebra.Etale (MvPolynomial σ A) S]

instance : CommRing (FramedHabiroRing hΛ σ S) :=
  inferInstanceAs (CommRing (ofFraming hΛ σ S).taylorEqualizer)

/-- The algebra structure over `A[x]` of the Taylor equalizer. -/
instance : Algebra (MvPolynomial σ A) (FramedHabiroRing hΛ σ S) :=
  inferInstanceAs (Algebra (ofFraming hΛ σ S).base (ofFraming hΛ σ S).taylorEqualizer)

variable (hΛ σ S) in
/-- The framed Habiro ring is, by definition, a Taylor equalizer. -/
def taylorEquiv : FramedHabiroRing hΛ σ S ≃ₐ[MvPolynomial σ A] (ofFraming hΛ σ S).taylorEqualizer :=
  AlgEquiv.refl

/-- The framed Habiro ring is an algebra over the completion `A[q]^ℕ` of `A[q]` at all cyclotomic
polynomials, through `A[q]^ℕ → A[x][q]^ℕ` and the Taylor expansions. -/
instance : Algebra (CycloCompletion A {n | 0 < n}) (FramedHabiroRing hΛ σ S) :=
  (((taylorEquiv hΛ σ S).symm : _ →+* _).comp
    ((RingHomClass.toRingHom (taylorEqualizer.ofCycloCompletion (ofFraming hΛ σ S))).comp
      (CycloCompletion.map MvPolynomial.C _))).toAlgebra

/-- The structure map from `A[q]^ℕ`, in terms of Taylor expansions. -/
@[simp]
theorem taylorEquiv_algebraMap (x : CycloCompletion A {n | 0 < n}) :
    taylorEquiv hΛ σ S (algebraMap _ _ x) = taylorEqualizer.ofCycloCompletion (ofFraming hΛ σ S)
      (CycloCompletion.map MvPolynomial.C _ x) :=
  (rfl)

/-- The algebra structures over `A[q]^ℕ` and over `A[x]` agree on `A`. -/
@[simp]
theorem algebraMap_cycloCompletion_algebraMap (a : A) :
    algebraMap (CycloCompletion A {n | 0 < n}) (FramedHabiroRing hΛ σ S) (algebraMap A _ a) =
      algebraMap (MvPolynomial σ A) _ (MvPolynomial.C a) := by
  refine (taylorEquiv hΛ σ S).injective ?_
  rw [taylorEquiv_algebraMap, CycloCompletion.map_algebraMap, AlgEquiv.commutes]
  exact (taylorEqualizer.ofCycloCompletion (ofFraming hΛ σ S)).commutes _

/-! ### Coordinate scalings -/

/-- The scaling by `a` on the Taylor equalizer. -/
private abbrev taylorScale (hΛ : Λ.IsPerfectlyCovered) (S : Type u) [CommRing S]
    [Algebra (MvPolynomial σ A) S] [Algebra.Etale (MvPolynomial σ A) S] (a : σ → ℤ) :
    (ofFraming hΛ σ S).taylorEqualizer →+* (ofFraming hΛ σ S).taylorEqualizer :=
  (isQDeformation_torusDeformation Λ a).deform (ofFraming hΛ σ S)

private theorem taylorScale_algebraMap (a : σ → ℤ) (p : MvPolynomial σ A) :
    taylorScale hΛ S a (algebraMap (MvPolynomial σ A) _ p) =
      taylorEqualizer.ofCycloCompletion (ofFraming hΛ σ S) (torusDeformation A a p) :=
  (isQDeformation_torusDeformation Λ a).deform_algebraMap (P := ofFraming hΛ σ S) p

private theorem ofCycloCompletion_algebraMap (p : MvPolynomial σ A) :
    taylorEqualizer.ofCycloCompletion (ofFraming hΛ σ S) (algebraMap (MvPolynomial σ A) _ p) =
      algebraMap (MvPolynomial σ A) _ p :=
  (taylorEqualizer.ofCycloCompletion (ofFraming hΛ σ S)).commutes p

private theorem taylorScale_ofCycloCompletion_map (a : σ → ℤ) (x : CycloCompletion A {n | 0 < n}) :
    taylorScale hΛ S a (taylorEqualizer.ofCycloCompletion (ofFraming hΛ σ S)
      (CycloCompletion.map MvPolynomial.C _ x)) =
        taylorEqualizer.ofCycloCompletion (ofFraming hΛ σ S)
          (CycloCompletion.map MvPolynomial.C _ x) :=
  (isQDeformation_torusDeformation Λ a).deform_ofCycloCompletion_map (P := ofFraming hΛ σ S)
    MvPolynomial.C (torusDeformation_C a) x

/-- The scaling by `a` as a ring endomorphism. -/
private def scaleRingHom (a : σ → ℤ) : FramedHabiroRing hΛ σ S →+* FramedHabiroRing hΛ σ S :=
  ((taylorEquiv hΛ σ S).symm : _ →+* _).comp
    ((taylorScale hΛ S a).comp (taylorEquiv hΛ σ S : _ →+* _))

private theorem taylorEquiv_scaleRingHom (a : σ → ℤ) (f : FramedHabiroRing hΛ σ S) :
    taylorEquiv hΛ σ S (scaleRingHom a f) = taylorScale hΛ S a (taylorEquiv hΛ σ S f) := by
  simp [scaleRingHom]

private theorem scaleRingHom_algebraMap (a : σ → ℤ) (x : CycloCompletion A {n | 0 < n}) :
    scaleRingHom a (algebraMap _ (FramedHabiroRing hΛ σ S) x) = algebraMap _ _ x := by
  refine (taylorEquiv hΛ σ S).injective ?_
  rw [taylorEquiv_scaleRingHom, taylorEquiv_algebraMap, taylorScale_ofCycloCompletion_map]

/-- The scaling by `a` as an endomorphism. -/
private def scaleHom (a : σ → ℤ) :
    FramedHabiroRing hΛ σ S →ₐ[CycloCompletion A {n | 0 < n}] FramedHabiroRing hΛ σ S where
  __ := scaleRingHom a
  commutes' := scaleRingHom_algebraMap a

private theorem taylorEquiv_scaleHom (a : σ → ℤ) (f : FramedHabiroRing hΛ σ S) :
    taylorEquiv hΛ σ S (scaleHom a f) = taylorScale hΛ S a (taylorEquiv hΛ σ S f) :=
  taylorEquiv_scaleRingHom a f

private theorem scaleHom_algebraMap_X (a : σ → ℤ) (i : σ) :
    scaleHom a (algebraMap (MvPolynomial σ A) (FramedHabiroRing hΛ σ S) (MvPolynomial.X i)) =
      (↑(CycloCompletion.unitX A {n | 0 < n} ^ a i) : CycloCompletion A {n | 0 < n}) •
        algebraMap (MvPolynomial σ A) _ (MvPolynomial.X i) := by
  refine (taylorEquiv hΛ σ S).injective ?_
  rw [taylorEquiv_scaleHom, AlgEquiv.commutes, taylorScale_algebraMap, torusDeformation_X, map_mul,
    ofCycloCompletion_algebraMap, Algebra.smul_def, map_mul, taylorEquiv_algebraMap,
    CycloCompletion.map_val_unitX_zpow, AlgEquiv.commutes]

private theorem scaleHom_zero : scaleHom (hΛ := hΛ) (S := S) (0 : σ → ℤ) = AlgHom.id _ _ := by
  have h : taylorScale hΛ S (0 : σ → ℤ) = RingHom.id _ := by
    simp only [taylorScale, torusDeformation_zero]
    exact ArithmeticLambdaRingCat.IsQDeformation.deform_isQDeformation_algebraMap
  refine AlgHom.ext fun f ↦ (taylorEquiv hΛ σ S).injective ?_
  rw [taylorEquiv_scaleHom, h, RingHom.id_apply, AlgHom.id_apply]

/-- The scalings by `a` and by `a + b` are compatible on the image of `A[x]`. -/
private theorem taylorScale_ofCycloCompletion_torusDeformation (a b : σ → ℤ)
    (p : MvPolynomial σ A) :
    taylorScale hΛ S a (taylorEqualizer.ofCycloCompletion (ofFraming hΛ σ S)
      (torusDeformation A b p)) =
        taylorEqualizer.ofCycloCompletion (ofFraming hΛ σ S) (torusDeformation A (a + b) p) := by
  refine RingHom.congr_fun (f := (taylorScale hΛ S a).comp
    ((RingHomClass.toRingHom (taylorEqualizer.ofCycloCompletion (ofFraming hΛ σ S))).comp
      (torusDeformation A b)))
    (g := (RingHomClass.toRingHom (taylorEqualizer.ofCycloCompletion (ofFraming hΛ σ S))).comp
      (torusDeformation A (a + b))) (MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_) p
  · simp only [RingHom.comp_apply, RingHom.coe_coe, torusDeformation_C]
    rw [ofCycloCompletion_algebraMap, taylorScale_algebraMap, torusDeformation_C,
      ofCycloCompletion_algebraMap]
  · simp only [RingHom.comp_apply, RingHom.coe_coe, torusDeformation_add_X, torusDeformation_X b,
      map_mul]
    rw [ofCycloCompletion_algebraMap, taylorScale_algebraMap,
      ← CycloCompletion.map_val_unitX_zpow MvPolynomial.C, taylorScale_ofCycloCompletion_map]

private theorem scaleHom_add (a b : σ → ℤ) :
    scaleHom (hΛ := hΛ) (S := S) (a + b) = (scaleHom a).comp (scaleHom b) := by
  refine AlgHom.ext fun f ↦ (taylorEquiv hΛ σ S).injective ?_
  rw [AlgHom.comp_apply, taylorEquiv_scaleHom, taylorEquiv_scaleHom, taylorEquiv_scaleHom]
  exact (RingHom.congr_fun ((isQDeformation_torusDeformation Λ a).deform_comp_deform
    (P := ofFraming hΛ σ S) (isQDeformation_torusDeformation Λ b)
      (isQDeformation_torusDeformation Λ (a + b))
        (taylorScale_ofCycloCompletion_torusDeformation a b)) _).symm

/-- The **action of `ℤ^σ` on the framed Habiro ring** by automorphisms over `A[q]^ℕ`. The vector `a`
sends `x_i` to `q ^ (a i) x_i` (`TauCeti.FramedHabiroRing.scaling_algebraMap_X`), and on `T_n` it is
the identity on `1 ⊗ S` modulo `q - ζ_n`. -/
def scaling : Multiplicative (σ → ℤ) →*
    (FramedHabiroRing hΛ σ S ≃ₐ[CycloCompletion A {n | 0 < n}] FramedHabiroRing hΛ σ S) :=
  (AlgEquiv.algHomUnitsEquiv _ _).toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun a := scaleHom a.toAdd
      map_one' := scaleHom_zero
      map_mul' a b := scaleHom_add a.toAdd b.toAdd }

/-- The scaling by `a` is the deformation of the Taylor equalizer along the scaling of `A[x]`. -/
theorem taylorEquiv_scaling (a : σ → ℤ) (f : FramedHabiroRing hΛ σ S) :
    taylorEquiv hΛ σ S (scaling (.ofAdd a) f) =
      (isQDeformation_torusDeformation Λ a).deform (ofFraming hΛ σ S) (taylorEquiv hΛ σ S f) :=
  taylorEquiv_scaleHom a f

/-- The scaling by `a` sends `x_i` to `q ^ (a i) x_i`. -/
@[simp]
theorem scaling_algebraMap_X (a : σ → ℤ) (i : σ) :
    scaling (.ofAdd a) (algebraMap (MvPolynomial σ A) (FramedHabiroRing hΛ σ S)
      (MvPolynomial.X i)) = (↑(CycloCompletion.unitX A {n | 0 < n} ^ a i) :
        CycloCompletion A {n | 0 < n}) • algebraMap (MvPolynomial σ A) _ (MvPolynomial.X i) :=
  scaleHom_algebraMap_X a i

/-- The scalings commute. -/
theorem scaling_comm (a b : Multiplicative (σ → ℤ)) (f : FramedHabiroRing hΛ σ S) :
    scaling a (scaling b f) = scaling b (scaling a f) := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_comm, map_mul, AlgEquiv.mul_apply]

/-- The scalings fix the constants. -/
@[simp]
theorem scaling_algebraMap_C (a : σ → ℤ) (c : A) :
    scaling (.ofAdd a) (algebraMap (MvPolynomial σ A) (FramedHabiroRing hΛ σ S)
      (MvPolynomial.C c)) = algebraMap (MvPolynomial σ A) _ (MvPolynomial.C c) := by
  rw [← algebraMap_cycloCompletion_algebraMap, AlgEquiv.commutes]

/-- A coordinate which is a unit in `S` is a unit in the framed Habiro ring. -/
theorem isUnit_algebraMap_X {i : σ} (h : IsUnit (algebraMap (MvPolynomial σ A) S (.X i))) :
    IsUnit (algebraMap (MvPolynomial σ A) (FramedHabiroRing hΛ σ S) (.X i)) := by
  let P := ofFraming hΛ σ S
  have key (n : ℕ+) : IsUnit (algebraMap P.base (P.Twist n) (.X i : MvPolynomial σ A)) := by
    -- `X_i ^ n = ψ_n X_i`, so `X_i ^ n ⊗ 1 = 1 ⊗ X_i` in the twist.
    have h1 := TensorAlong.includeRightRingHom_algebraMap
      (f := ((P.base.adams n).hom : P.base →+* P.base)) (S := P.alg) (.X i : MvPolynomial σ A)
    have h2 : ((P.base.adams n).hom : P.base →+* P.base) (.X i : MvPolynomial σ A) =
        (.X i ^ (n : ℕ) : MvPolynomial σ A) := by
      rw [ArithmeticLambdaRingCat.hom_adams, RingHom.coe_coe,
        ArithmeticLambdaStructure.coe_adamsHom]
      exact Λ.mvPolynomial_adams_X n i
    rw [h2] at h1
    refine (isUnit_pow_iff n.ne_zero).1 ?_
    rw [← map_pow]
    exact h1 ▸ h.map _
  have hu : IsUnit (algebraMap P.base P.taylorEqualizer (.X i : MvPolynomial σ A)) :=
    taylorEqualizer.isUnit_iff.2 fun n ↦ by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply P.base (P.Twist n)]
      exact (key n).map _
  rw [← AlgEquiv.commutes (taylorEquiv hΛ σ S).symm]
  exact hu.map (taylorEquiv hΛ σ S).symm

section Framing

/-- A coordinate `x_i` and a prime number form a weakly regular pair in `A[x]`. -/
private theorem isWeaklyRegular_X_natCast (hΛ : Λ.IsPerfectlyCovered) (i : σ) {p : ℕ}
    (hp : p.Prime) : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ A)
      [MvPolynomial.X i, (p : MvPolynomial σ A)] := by
  have := hΛ.hasUniqueDiv
  have h : IsSMulRegular A (p : A) :=
    isSMulRegular_natCast_iff.2 (HasUniqueDiv.nsmul_right_injective hp.ne_zero)
  simpa using MvPolynomial.isWeaklyRegular_X_C i h

/-- The coordinates are regular on the framed Habiro ring. -/
private theorem isSMulRegular_X (i : σ) :
    IsSMulRegular (FramedHabiroRing hΛ σ S) (.X i : MvPolynomial σ A) :=
  ((taylorEquiv hΛ σ S).toLinearEquiv.isSMulRegular_congr _).2 <|
    taylorEqualizer.isSMulRegular (P := ofFraming hΛ σ S) MvPolynomial.isRegular_X.left

variable [DecidableEq σ]

/-- The coordinate `x_i` divides `γ_i f - f`. -/
private theorem algebraMap_X_dvd_scaling_sub (i : σ) (f : FramedHabiroRing hΛ σ S) :
    algebraMap (MvPolynomial σ A) _ (.X i) ∣ scaling (.ofAdd (Pi.single i 1)) f - f := by
  have h := (isQDeformation_torusDeformation Λ (Pi.single i 1)).algebraMap_dvd_deform_sub
    (P := ofFraming hΛ σ S) (c := (MvPolynomial.X i : MvPolynomial σ A))
    (fun p hp ↦ isWeaklyRegular_X_natCast hΛ i hp) (algebraMap_X_dvd_torusDeformation_sub i 1)
    (taylorEquiv hΛ σ S f)
  rw [← taylorEquiv_scaling, ← map_sub] at h
  simpa only [AlgEquiv.commutes, AlgEquiv.symm_apply_apply] using
    map_dvd (taylorEquiv hΛ σ S).symm h

variable (hΛ σ S) in
/-- **The modified `q`-framing of the framed Habiro ring**: the coordinates `x_i`, and the
automorphisms `γ_i` which scale `x_i` by `q` and fix the other coordinates. The operators
`D_i = (γ_i - 1) / x_i` are its modified `q`-derivatives. -/
def modifiedQFraming : ModifiedQFraming σ (FramedHabiroRing hΛ σ S)
    (CycloCompletion.fromPoly A {n | 0 < n} X) where
  coord i := algebraMap (MvPolynomial σ A) _ (.X i)
  gamma i := scaling (.ofAdd (Pi.single i 1))
  gamma_comm i j := scaling_comm _ _
  gamma_coord_self i := by simp
  gamma_coord_of_ne h := by simp [h]
  coord_mem_nonZeroDivisors i := by
    rw [← isSMulRegular_iff_mem_nonZeroDivisors, isSMulRegular_algebraMap_iff]
    exact isSMulRegular_X i
  coord_dvd := algebraMap_X_dvd_scaling_sub

end Framing

/-! ### The Koszul complex -/

section Koszul

variable [DecidableEq σ]

variable (hΛ S) in
/-- The coordinates of the modified `q`-framing are the `x_i`. -/
@[simp]
theorem modifiedQFraming_coord (i : σ) :
    (modifiedQFraming hΛ σ S).coord i = algebraMap (MvPolynomial σ A) _ (.X i) :=
  (rfl)

variable (hΛ S) in
/-- The automorphisms of the modified `q`-framing are the scalings by the standard generators. -/
@[simp]
theorem modifiedQFraming_gamma (i : σ) :
    (modifiedQFraming hΛ σ S).gamma i = scaling (.ofAdd (Pi.single i 1)) :=
  (rfl)

variable (hΛ) in
/-- A coordinate which is a unit in `S` is a unit coordinate of the modified `q`-framing. -/
theorem isUnit_modifiedQFraming_coord {i : σ}
    (h : IsUnit (algebraMap (MvPolynomial σ A) S (.X i))) :
    IsUnit ((modifiedQFraming hΛ σ S).coord i) :=
  modifiedQFraming_coord hΛ S i ▸ isUnit_algebraMap_X h

/-- `D_i (x_i ^ n) = (q ^ n - 1) x_i ^ (n - 1)`. -/
@[simp]
theorem modifiedQFraming_qDeriv_algebraMap_X_pow (i : σ) (n : ℕ) :
    (modifiedQFraming hΛ σ S).qDeriv i (algebraMap (MvPolynomial σ A) _ (.X i) ^ n) =
      (CycloCompletion.fromPoly A {n | 0 < n} X ^ n - 1) •
        algebraMap (MvPolynomial σ A) _ (.X i) ^ (n - 1) := by
  simpa only [modifiedQFraming_coord] using (modifiedQFraming hΛ σ S).qDeriv_coord_pow i n

/-- `D_i x_i = q - 1`. -/
@[simp]
theorem modifiedQFraming_qDeriv_algebraMap_X (i : σ) :
    (modifiedQFraming hΛ σ S).qDeriv i (algebraMap (MvPolynomial σ A) _ (.X i)) =
      algebraMap _ _ (CycloCompletion.fromPoly A {n | 0 < n} X - 1) := by
  simpa only [modifiedQFraming_coord] using (modifiedQFraming hΛ σ S).qDeriv_coord_self i

/-- `D_i x_j = 0` for `j ≠ i`. -/
@[simp]
theorem modifiedQFraming_qDeriv_algebraMap_X_of_ne {i j : σ} (h : j ≠ i) :
    (modifiedQFraming hΛ σ S).qDeriv i (algebraMap (MvPolynomial σ A) _ (.X j)) = 0 := by
  simpa only [modifiedQFraming_coord] using (modifiedQFraming hΛ σ S).qDeriv_coord_of_ne h

/-- The operators `D_i` vanish on the constants. -/
@[simp]
theorem modifiedQFraming_qDeriv_algebraMap_C (i : σ) (c : A) :
    (modifiedQFraming hΛ σ S).qDeriv i (algebraMap (MvPolynomial σ A) _ (.C c)) = 0 := by
  rw [← algebraMap_cycloCompletion_algebraMap, ModifiedQFraming.qDeriv_algebraMap]

end Koszul

section LinearOrder

variable [LinearOrder σ]

variable (hΛ σ S) in
/-- The **uncompleted framed Habiro Koszul complex**: the Koszul complex of the commuting operators
`D_i = (γ_i - 1) / x_i` on the framed Habiro ring, over `A[q]^ℕ`. -/
abbrev koszulComplex : CochainComplex (ModuleCat (CycloCompletion A {n | 0 < n})) ℤ :=
  (modifiedQFraming hΛ σ S).koszulComplex

/-- **Framings over a torus.** If the coordinates are units in `S`, the Koszul complex of the
operators `D_i` is isomorphic to that of the operators `γ_i - 1`. The isomorphism multiplies the
coefficient of `J` by `∏_{i ∈ J} x_i`
(`TauCeti.ModifiedQFraming.koszulComplexIsoOfIsUnit_hom_f_val`). -/
abbrev koszulComplexIsoOfIsUnit (h : ∀ i, IsUnit (algebraMap (MvPolynomial σ A) S (.X i))) :
    koszulComplex hΛ σ S ≅ koszulCochainComplex
      (fun i ↦ (((modifiedQFraming hΛ σ S).gamma i).toLinearMap - 1 :
        Module.End (CycloCompletion A {n | 0 < n}) (FramedHabiroRing hΛ σ S)))
      (modifiedQFraming hΛ σ S).pairwise_commute_gamma_sub_one :=
  (modifiedQFraming hΛ σ S).koszulComplexIsoOfIsUnit fun i ↦ isUnit_modifiedQFraming_coord hΛ (h i)

end LinearOrder

end FramedHabiroRing

end TauCeti
