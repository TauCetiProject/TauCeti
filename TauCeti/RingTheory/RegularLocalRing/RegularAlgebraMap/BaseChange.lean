/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuasiFinite.Basic
public import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic

import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.AdicCompletion.Quotient
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Basic

/-!
# Base change and composition of regular ring maps

Regular ring maps (`TauCeti.Excellence.RegularAlgebraMap`: flat, with geometrically regular
fibres) are stable under base change along quasi-finite maps and under composition with
Noetherian target. These are the permanence properties through which the regularity of formal
fibres is moved between rings in the theory of G-rings and excellent rings.

For base change along `B → B'`, the fibre of `B' → B' ⊗[B] C` over a prime `Q` of `B'` is
`κ(Q) ⊗[B] C = κ(Q) ⊗[κ(q)] (κ(q) ⊗[B] C)`, where `q` is the prime of `B` below `Q`. Since `B'` is
quasi-finite over `B`, the field `κ(Q)` is finite over `κ(q)`, and a geometrically regular
`κ(q)`-algebra stays regular after any finite field extension
(`TauCeti.Excellence.GeometricallyRegular.isRegularRing_tensorProduct_of_finite`). Geometric
regularity is defined here through finite purely inseparable extensions only, so the base change
along a map of finite type, whose residue field extensions are finitely generated, is not covered.

For a composite `A → B → C` and a finite purely inseparable extension `L` of `κ(p)`, the base
change `L ⊗[A] C = (B ⊗[A] L) ⊗[B] C` is the base change of `B → C` along the quasi-finite map
`B → B ⊗[A] L`, over the regular ring `B ⊗[A] L`; it is therefore regular.

## Main results

* `TauCeti.Excellence.RegularAlgebraMap.baseChange`: if `B → C` is regular and `B'` is a
  quasi-finite `B`-algebra, then `B' → B' ⊗[B] C` is regular. This covers quotients,
  localizations and finite algebras.
* `TauCeti.Excellence.RegularAlgebraMap.comp`: if `A → B` and `B → C` are regular and `C` is
  Noetherian, then `A → C` is regular.
* `Ideal.regularAlgebraMap_adicCompletion_quotient`: if the completion `A → Â` along `I` of a
  Noetherian ring is regular, so is the completion of `A ⧸ J` along the image of `I`.

## References

* The Stacks Project, Section 15.42 (Regular ring maps), where the stability of regular ring maps
  under composition and base change is proved.
* The Stacks Project, Lemma 10.166.1, on base change of geometrically regular algebras along
  finite field extensions.
-/

public section

universe u v w

open TensorProduct

namespace TauCeti.Excellence.RegularAlgebraMap

section BaseChange

variable {B : Type u} {C : Type v} [CommRing B] [CommRing C] [Algebra B C]

/-- **Regular ring maps are stable under quasi-finite base change.** If `B → C` is regular and
`B'` is a quasi-finite `B`-algebra, for instance a quotient, a localization or a finite algebra,
then `B' → B' ⊗[B] C` is regular. Quasi-finiteness cannot simply be dropped: `ℚ → K` is regular for
`K = ℚ(y₁, y₂, …)`, but `K ⊗[ℚ] K` is not Noetherian (Vámos). -/
instance baseChange (B' : Type w) [CommRing B'] [Algebra B B'] [Algebra.QuasiFinite B B']
    [RegularAlgebraMap B C] : RegularAlgebraMap B' (B' ⊗[B] C) where
  flat := inferInstance
  geometricallyRegular_fiber Q _ := by
    let q := Q.under B
    let := Localization.AtPrime.algebraOfLiesOver q Q
    have : IsScalarTower B q.ResidueField Q.ResidueField := by
      refine .of_algebraMap_eq fun x ↦ ?_
      rw [IsScalarTower.algebraMap_apply B (Localization.AtPrime q) q.ResidueField,
        ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    -- Over a finite extension `L` of `κ(Q)`, the fibre becomes `L ⊗[κ(q)] (κ(q) ⊗[B] C)`, and
    -- `L` is finite over `κ(q)` because `B'` is quasi-finite over `B`.
    have key (L : Type w) [Field L] [Algebra Q.ResidueField L] [Module.Finite Q.ResidueField L] :
        IsRegularRing (L ⊗[Q.ResidueField] Q.Fiber (B' ⊗[B] C)) := by
      let : Algebra q.ResidueField L :=
        ((algebraMap Q.ResidueField L).comp (algebraMap _ _)).toAlgebra
      have : IsScalarTower q.ResidueField Q.ResidueField L := .of_algebraMap_eq' rfl
      have : Module.Finite q.ResidueField L := .trans Q.ResidueField L
      let : Algebra B L := ((algebraMap q.ResidueField L).comp (algebraMap B _)).toAlgebra
      have : IsScalarTower B q.ResidueField L := .of_algebraMap_eq' rfl
      let : Algebra B' L := ((algebraMap Q.ResidueField L).comp (algebraMap B' _)).toAlgebra
      have : IsScalarTower B' Q.ResidueField L := .of_algebraMap_eq' rfl
      have : IsScalarTower B B' L := by
        refine .of_algebraMap_eq fun x ↦ ?_
        -- Unfold the algebra structures on `L` just defined as composites through `κ(Q)`.
        change algebraMap Q.ResidueField L (algebraMap q.ResidueField Q.ResidueField
          (algebraMap B q.ResidueField x)) =
          algebraMap Q.ResidueField L (algebraMap B' Q.ResidueField (algebraMap B B' x))
        rw [← IsScalarTower.algebraMap_apply B q.ResidueField Q.ResidueField,
          ← IsScalarTower.algebraMap_apply B B' Q.ResidueField]
      have : IsRegularRing (L ⊗[q.ResidueField] q.Fiber C) :=
        GeometricallyRegular.isRegularRing_tensorProduct_of_finite L
      exact .of_ringEquiv (((Algebra.TensorProduct.cancelBaseChange B' Q.ResidueField L L
        (B' ⊗[B] C)).trans (Algebra.TensorProduct.cancelBaseChange B B' L L C)).trans
        (Algebra.TensorProduct.cancelBaseChange B q.ResidueField L L C).symm).toRingEquiv.symm
    -- Taking `L = κ(Q)` shows that the fibre itself is regular, in particular Noetherian.
    have := (key Q.ResidueField).toIsNoetherian
    exact ⟨isNoetherianRing_of_ringEquiv _
      (Algebra.TensorProduct.lid Q.ResidueField (Q.Fiber (B' ⊗[B] C))).toRingEquiv,
      fun L _ _ _ _ ↦ key L⟩

end BaseChange

section Comp

variable (A : Type u) (B : Type v) (C : Type w) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

/-- **Regular ring maps compose.** If `A → B` and `B → C` are regular and `C` is Noetherian, then
`A → C` is regular. The Noetherian hypothesis keeps the fibres of `A → C` Noetherian and cannot be
dropped: over a field `k`, the local ring `B = k[t]_(t)` is regular over `k`, and the rank two
valuation ring `C = {f ∈ k(t)[x]_(x) | f(0) ∈ B}` is regular over `B`, with fibres `k(t)[x]_(x)`
and `k`, but `C` is not Noetherian, so it is not regular over `k`. -/
theorem comp [IsNoetherianRing C] [RegularAlgebraMap A B] [RegularAlgebraMap B C] :
    RegularAlgebraMap A C where
  flat := .trans A B C
  geometricallyRegular_fiber p _ := by
    refine ⟨inferInstance, fun L _ _ _ _ ↦ ?_⟩
    let : Algebra A L := ((algebraMap p.ResidueField L).comp (algebraMap A _)).toAlgebra
    have : IsScalarTower A p.ResidueField L := .of_algebraMap_eq' rfl
    -- `B ⊗[A] L = L ⊗[κ(p)] (κ(p) ⊗[A] B)` is regular and quasi-finite over `B`.
    have : IsRegularRing (B ⊗[A] L) := by
      have : IsRegularRing (L ⊗[p.ResidueField] p.Fiber B) :=
        GeometricallyRegular.isRegularRing_tensorProduct' L
      exact .of_ringEquiv ((Algebra.TensorProduct.cancelBaseChange A p.ResidueField L L
        B).toRingEquiv.trans (Algebra.TensorProduct.comm A L B).toRingEquiv)
    have : Algebra.QuasiFinite A L := .trans A p.ResidueField L
    -- `L ⊗[κ(p)] (κ(p) ⊗[A] C) = (B ⊗[A] L) ⊗[B] C` is a Noetherian regular algebra over it.
    let e : (B ⊗[A] L) ⊗[B] C ≃ₐ[A] L ⊗[p.ResidueField] p.Fiber C :=
      ((((Algebra.TensorProduct.comm B (B ⊗[A] L) C).restrictScalars A).trans
        ((Algebra.TensorProduct.cancelBaseChange A B C C L).restrictScalars A)).trans
        (Algebra.TensorProduct.comm A C L)).trans
        ((Algebra.TensorProduct.cancelBaseChange A p.ResidueField L L C).symm.restrictScalars A)
    have : IsNoetherianRing (p.Fiber C ⊗[p.ResidueField] L) :=
      IsNoetherianRing.of_finite (p.Fiber C) _
    have : IsNoetherianRing (L ⊗[p.ResidueField] p.Fiber C) := isNoetherianRing_of_ringEquiv _
      (Algebra.TensorProduct.comm p.ResidueField (p.Fiber C) L).toRingEquiv
    have : IsNoetherianRing ((B ⊗[A] L) ⊗[B] C) :=
      isNoetherianRing_of_ringEquiv _ e.symm.toRingEquiv
    have : IsRegularRing ((B ⊗[A] L) ⊗[B] C) := isRegularRing (R := B ⊗[A] L)
    exact .of_ringEquiv e.toRingEquiv

end Comp

end TauCeti.Excellence.RegularAlgebraMap

open TauCeti.Excellence

/-- If the completion `A → Â` of a Noetherian ring along an ideal `I` is a regular ring map, then
so is the completion of a quotient `A ⧸ J` along the image of `I`: it is the base change
`A ⧸ J → (A ⧸ J) ⊗[A] Â = Â ⧸ J Â`. -/
theorem Ideal.regularAlgebraMap_adicCompletion_quotient {A : Type u} [CommRing A]
    [IsNoetherianRing A] (I J : Ideal A) [RegularAlgebraMap A (AdicCompletion I A)] :
    RegularAlgebraMap (A ⧸ J) (AdicCompletion (I.map (Ideal.Quotient.mk J)) (A ⧸ J)) :=
  ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor (AdicCompletion I A) J).symm.trans
    (AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      (AdicCompletion.quotientEquiv I J))).regularAlgebraMap

/-! ### Checks -/

/-- The composite `ℤ → ℚ → ℚ[X, Y]` of a localization and a smooth algebra is regular. -/
example : RegularAlgebraMap ℤ (MvPolynomial (Fin 2) ℚ) :=
  have : RegularAlgebraMap ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
  .comp ℤ ℚ _

/-- Reducing the regular map `ℤ → ℚ` modulo `5` gives the regular map from `ℤ ⧸ 5` to the zero
ring `(ℤ ⧸ 5) ⊗[ℤ] ℚ`. -/
example : RegularAlgebraMap (ℤ ⧸ Ideal.span {(5 : ℤ)}) ((ℤ ⧸ Ideal.span {(5 : ℤ)}) ⊗[ℤ] ℚ) :=
  have : RegularAlgebraMap ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
  inferInstance
