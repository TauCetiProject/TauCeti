/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Rep.CoinvariantsTensor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Tensor-coinvariant complexes in the coefficient variable

For a fixed complex of representations, tensor coinvariants form an additive functor of the
coefficient representation. If the complex is degreewise projective, this functor preserves
short exact coefficient sequences, for any complex shape and without flatness assumptions
on the coefficients. This supplies the short exact sequences used to compute coefficient
connecting maps with projective resolutions.

With the trivial representation `k` as coefficients, sending `x` to the class of `1 ⊗ x` is a
chain map from the complex, with the action forgotten, onto the tensor coinvariants `(k ⊗ P)_G`
(`HomologicalComplex.coinvariantsTensorMkChainMap`). It is natural in the complex and onto.

The tensor-coinvariant construction is due to Amelia Livingston in Mathlib.

## References

* K. S. Brown, *Cohomology of Groups*, Springer, 1982, Chapters I.7 and III.1.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace HomologicalComplex

variable {k G : Type u} [CommRing k] [Group G]
  {ι : Type*} {c : ComplexShape ι}

/-- Tensor coinvariants of a fixed complex, as a functor of the coefficient representation.
This is an abbreviation so its objects compute to the existing tensor-coinvariant complexes. -/
abbrev coinvariantsTensorFunctor (P : HomologicalComplex (Rep.{u} k G) c) :
    Rep.{u} k G ⥤ HomologicalComplex (ModuleCat.{u} k) c where
  obj A := (((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex c).obj P
  map f := (NatTrans.mapHomologicalComplex ((Rep.coinvariantsTensor k G).map f) c).app P
  map_id A := by ext n; simp
  map_comp f g := by ext n; simp

/-- On objects, the coefficient functor is the usual tensor-coinvariant complex. -/
@[simp]
theorem coinvariantsTensorFunctor_obj (P : HomologicalComplex (Rep.{u} k G) c)
    (A : Rep.{u} k G) :
    (P.coinvariantsTensorFunctor).obj A =
      (((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex c).obj P :=
  (rfl)

instance (P : HomologicalComplex (Rep.{u} k G) c) :
    (P.coinvariantsTensorFunctor).Additive where
  map_add := by intros; ext n : 1; simp [HomologicalComplex.add_f_apply]

/-- For a complex of projective representations, tensor coinvariants preserve short exact
coefficient sequences, without flatness assumptions on the coefficients. -/
theorem shortExact_map_coinvariantsTensorFunctor
    (P : HomologicalComplex (Rep.{u} k G) c) [∀ n, Projective (P.X n)]
    {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact) :
    (S.map P.coinvariantsTensorFunctor).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact hS.map_coinvariantsTensor_projective (P.X n)

/-! ### The class of `1 ⊗ x` -/

section CoinvariantsTensorMk

variable (P : HomologicalComplex (Rep.{u} k G) c)

/-- **The class `[1 ⊗ x]` as a chain map.** For a complex `P` of representations, sending `x` to
the class of `1 ⊗ x` in the tensor coinvariants `(k ⊗ P)_G` with the trivial representation is a
chain map from `P`, with the action forgotten. It is the quotient map onto the coinvariants
(`Rep.coinvariantsMk`) after the left unitor `x ↦ 1 ⊗ x`, applied degreewise. -/
def coinvariantsTensorMkChainMap :
    ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex c).obj P ⟶
      (((Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)).mapHomologicalComplex c).obj P :=
  (NatTrans.mapHomologicalComplex (Rep.coinvariantsMk k G ≫
    Functor.whiskerRight (MonoidalCategory.leftUnitorNatIso (Rep.{u} k G)).inv
      (Rep.coinvariantsFunctor k G) :
      forget₂ (Rep.{u} k G) (ModuleCat.{u} k) ⟶
        (Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)) c).app P

/-- The chain map `coinvariantsTensorMkChainMap` sends `x` to the class of `1 ⊗ x`. -/
-- Not a simp lemma: `simp` first rewrites the type of the coercion on the left-hand side, through
-- `Functor.mapHomologicalComplex_obj_X`, so the `simpNF` linter rejects it.
theorem coinvariantsTensorMkChainMap_f_hom_apply (n : ι) (x : P.X n) :
    (P.coinvariantsTensorMkChainMap.f n).hom x =
      Rep.coinvariantsTensorMk (Rep.trivial k G k) (P.X n) (1 : k) x :=
  (rfl)

variable {P} in
/-- The class `[1 ⊗ x]` is natural in the complex of representations. -/
@[reassoc]
theorem coinvariantsTensorMkChainMap_naturality {Q : HomologicalComplex (Rep.{u} k G) c}
    (f : P ⟶ Q) :
    P.coinvariantsTensorMkChainMap ≫
        (((Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)).mapHomologicalComplex c).map f =
      ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex c).map f ≫
        Q.coinvariantsTensorMkChainMap :=
  (NatTrans.mapHomologicalComplex_naturality _ f).symm

/-- The class `[1 ⊗ x]` is onto the tensor coinvariants with the trivial representation. -/
instance epi_coinvariantsTensorMkChainMap : Epi P.coinvariantsTensorMkChainMap :=
  epi_of_epi_f _ fun n ↦ by
    simp only [coinvariantsTensorMkChainMap, NatTrans.mapHomologicalComplex_app_f,
      NatTrans.comp_app, Functor.whiskerRight_app]
    infer_instance

end CoinvariantsTensorMk

end HomologicalComplex
