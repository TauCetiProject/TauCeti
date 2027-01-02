/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
public import TauCeti.AlgebraicTopology.CosimplicialObject.BaseChangeIso
public import TauCeti.RingTheory.MvPolynomial.Cech

/-!
# Frobenius base change of a polynomial Čech nerve

Coordinates on each polynomial tensor product form a cosimplicial isomorphism.
For the twist by the base Frobenius this gives a relative Frobenius comparison
with arbitrary modules over the twisted cosimplicial algebra.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology
open scoped TensorProduct

universe u v

namespace MvPolynomial

variable (k : Type u) [CommRing k] (σ : Type v)

/-- Polynomial Čech nerves commute with extension of scalars. -/
@[expose] def cechBaseChangeIso (S : Type u) [CommRing S] [Algebra k S] :
    cech k σ ⋙ CommAlgCat.extendScalars k S ≅ cech S σ :=
  NatIso.ofComponents (fun i ↦
    CommAlgCat.isoMk (algebraTensorAlgEquiv (σ := Fin (i.len + 1) × σ) k S))
    (fun {i j} f ↦ by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro x
      change S ⊗[k] MvPolynomial (Fin (i.len + 1) × σ) k at x
      induction x using TensorProduct.inductionOn with
      | add _ _ ha hb => erw [map_add, map_add, ha, hb]
      | tmul a x =>
        let g := Prod.map f.toOrderHom (id : σ → σ)
        change algebraTensorAlgEquiv k S
          (Algebra.TensorProduct.map (AlgHom.id S S) (rename g) (a ⊗ₜ[k] x)) =
            rename g (algebraTensorAlgEquiv k S (a ⊗ₜ[k] x))
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, algebraTensorAlgEquiv_tmul,
          algebraTensorAlgEquiv_tmul, map_smul, map_rename])

variable (p : ℕ) [ExpChar k p]

/-- The polynomial Čech nerve after scalar extension along the base Frobenius. -/
abbrev cechTwist : CosimplicialObject (CommAlgCat.{max u v} k) :=
  cech k σ ⋙ @CommAlgCat.extendScalars k k _ _ (frobenius k p).toAlgebra

/-- The relative Frobenius of the polynomial Čech nerve. -/
@[expose] def cechRelativeFrobenius : cechTwist k σ p ⟶ cech k σ :=
  (@cechBaseChangeIso k _ σ k _ (frobenius k p).toAlgebra).hom ≫ cechExpand k σ p

theorem cechRelativeFrobenius_tmul (i : SimplexCategory) (a : k)
    (x : MvPolynomial (Fin (i.len + 1) × σ) k) :
    ((cechRelativeFrobenius k σ p).app i).hom
      (@TensorProduct.tmul k _ k _ _ _ (frobenius k p).toAlgebra.toModule _ a x) =
      a • x ^ p :=
  expand_frobenius_tmul p a x

/-- **Bhatt–Scholze, Lemma 5.4.** For arbitrary cosimplicial modules over the
Frobenius twist, scalar extension along relative Frobenius preserves the cohomology
of the unnormalized complex. -/
theorem quasiIso_cechRelativeFrobenius [NeZero p]
    {N : CosimplicialObject (ModuleCat.{max u v} k)}
    [∀ i, Module ((cechTwist k σ p).obj i) (N.obj i)]
    [∀ i, IsScalarTower k ((cechTwist k σ p).obj i) (N.obj i)]
    (hN : (cechTwist k σ p).IsSemilinearOver N) :
    QuasiIso ((alternatingCofaceMapComplex _).map
      (hN.toBaseChange (cechRelativeFrobenius k σ p))) :=
  hN.quasiIso_toBaseChange_of_iso
    (@cechBaseChangeIso k _ σ k _ (frobenius k p).toAlgebra) (cechExpand k σ p)
    (cechBasis k σ p) (cech_δ_basis k σ p) (cechBasis_zero k σ p)

end MvPolynomial
