/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.RingTheory.CotangentComplex.Basic

/-!
# Morphisms from the cotangent complex to a module in degree zero

For an algebra `B` over a commutative ring `A` and a `B`-module `M`, morphisms in the derived
category of `B`-modules from the cotangent complex `L_(B/A)` to `M` placed in degree zero are the
`A`-derivations `B → M`:
`Hom_(D(B))(L_(B/A), M[0]) ≃ Der_A(B, M)`. This is the degree-zero half of the universal property
of the cotangent complex; in the other half, morphisms `L_(B/A) ⟶ M[1]`, that is to `M` placed in
degree `-1`, classify square-zero extensions of `B` by `M` over `A`.

Since `L_(B/A)` is connective (`Algebra.CotangentComplex.isLE_zero`), morphisms from it to an object
placed in degree zero are the morphisms out of its `H⁰`, which is `Ω_(B/A)`. Concretely, every
morphism `L_(B/A) ⟶ M[0]` factors uniquely through `Algebra.CotangentComplex.toKaehler`, as the
morphism induced by a `B`-linear map `Ω_(B/A) → M`, and these are the derivations by the universal
property of Kähler differentials. The bijection is natural in `M`. Morphisms from `L_(B/A)` to `M`
placed in a positive degree vanish.

## Main definitions

* `Algebra.CotangentComplex.homAddEquivDerivation`: the bijection
  `Hom_(D(B))(L_(B/A), M[0]) ≃+ Der_A(B, M)`. Its inverse sends a derivation `D` to the composite of
  `toKaehler` with the map induced by `D.liftKaehlerDifferential`
  (`Algebra.CotangentComplex.homAddEquivDerivation_symm_apply`).

## Main results

* `Algebra.CotangentComplex.homAddEquivDerivation_comp`: the bijection is natural in `M`.
* `Algebra.CotangentComplex.hom_singleFunctor_eq_zero_of_pos`: morphisms from `L_(B/A)` to a
  module placed in a positive degree vanish.
* `Algebra.CotangentComplex.hom_singleFunctor_zero_eq_zero`: if `B` is formally unramified over
  `A`, for instance `ℤ → ℤ/p`, morphisms from `L_(B/A)` to a module placed in degree zero vanish.

## References

* The Stacks Project, Lemma 92.4.5 (Tag 08QF).
* B. Bhatt, *p-adic derived de Rham cohomology*, arXiv:1204.6560, Remark 6.6 (with trivial
  monoids).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe w u

namespace Algebra.CotangentComplex

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [HasDerivedCategory.{w} (ModuleCat.{u} B)]

/-- Morphisms from the cotangent complex to a module placed in a positive degree `n` vanish, since
`L_(B/A)` is `≤ 0` and the module placed in degree `n` is `≥ n`. -/
lemma hom_singleFunctor_eq_zero_of_pos {n : ℤ} (hn : 0 < n) {M : ModuleCat.{u} B}
    (f : CotangentComplex A B ⟶ (singleFunctor (ModuleCat.{u} B) n).obj M) : f = 0 :=
  TStructure.t.zero f 0 n hn

/-- If `B` is formally unramified over `A`, for instance a quotient such as `ℤ → ℤ/p` or a
localization of `A`, then every morphism `L_(B/A) ⟶ M[0]` vanishes, since it is determined by the
morphism it induces on `H⁰(L_(B/A)) = Ω_(B/A) = 0`. -/
lemma hom_singleFunctor_zero_eq_zero [FormallyUnramified A B] {M : ModuleCat.{u} B}
    (f : CotangentComplex A B ⟶ (singleFunctor (ModuleCat.{u} B) 0).obj M) : f = 0 :=
  (homAddEquivOfIsLE M).injective
    (((ModuleCat.isZero_of_subsingleton (ModuleCat.of B Ω[B⁄A])).of_iso
      (homologyZeroIso A B)).eq_of_src _ _)

variable (M : Type u) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

/-- **The cotangent complex corepresents derivations.** For a `B`-module `M`, morphisms in the
derived category of `B`-modules from `L_(B/A)` to `M` placed in degree zero are the
`A`-derivations `B → M`. A morphism factors uniquely through `toKaehler` as the morphism induced by
a `B`-linear map `Ω_(B/A) → M`, whose composite with the universal derivation is the derivation. -/
def homAddEquivDerivation :
    (CotangentComplex A B ⟶ (singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B M)) ≃+
      Derivation A B M :=
  (homAddEquivOfIsIsoHomologyMap (toKaehler A B) (ModuleCat.of B M)).symm.trans
    (ModuleCat.homAddEquiv.trans (KaehlerDifferential.linearMapEquivDerivation A B).toAddEquiv)

variable {A B M}

/-- The derivation given by `toKaehler` followed by the map induced by a `B`-linear map
`φ : Ω_(B/A) → M` is the composite of `φ` with the universal derivation. -/
@[simp]
lemma homAddEquivDerivation_toKaehler_comp (φ : ModuleCat.of B Ω[B⁄A] ⟶ ModuleCat.of B M) :
    homAddEquivDerivation A B M (toKaehler A B ≫ (singleFunctor _ 0).map φ) =
      φ.hom.compDer (KaehlerDifferential.D A B) := by
  rw [homAddEquivDerivation, AddEquiv.trans_apply, ← homAddEquivOfIsIsoHomologyMap_apply,
    AddEquiv.symm_apply_apply, AddEquiv.trans_apply, ModuleCat.homAddEquiv_apply]
  ext
  simp

/-- The morphism `L_(B/A) ⟶ M[0]` given by a derivation `D` is `toKaehler` followed by the map
induced by `D.liftKaehlerDifferential : Ω_(B/A) → M`. -/
@[simp]
lemma homAddEquivDerivation_symm_apply (D : Derivation A B M) :
    (homAddEquivDerivation A B M).symm D =
      toKaehler A B ≫ (singleFunctor _ 0).map (ModuleCat.ofHom D.liftKaehlerDifferential) := by
  rw [AddEquiv.symm_apply_eq, homAddEquivDerivation_toKaehler_comp, ModuleCat.hom_ofHom,
    Derivation.liftKaehlerDifferential_comp]

/-- **Naturality in the module.** Composing a morphism `L_(B/A) ⟶ M[0]` with the morphism induced by
a `B`-linear map `g : M → N` composes the corresponding derivation with `g`. -/
lemma homAddEquivDerivation_comp {N : Type u} [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N]
    (f : CotangentComplex A B ⟶ (singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B M))
    (g : M →ₗ[B] N) :
    homAddEquivDerivation A B N (f ≫ (singleFunctor _ 0).map (ModuleCat.ofHom g)) =
      g.compDer (homAddEquivDerivation A B M f) := by
  obtain ⟨φ, rfl⟩ := (homAddEquivOfIsIsoHomologyMap (toKaehler A B) (ModuleCat.of B M)).surjective f
  rw [homAddEquivOfIsIsoHomologyMap_apply, Category.assoc, ← Functor.map_comp,
    homAddEquivDerivation_toKaehler_comp, homAddEquivDerivation_toKaehler_comp]
  ext
  simp

end Algebra.CotangentComplex
