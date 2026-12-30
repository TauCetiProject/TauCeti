/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.RepresentationTheory.Symmetric.SchurFunctor.Corner
public import TauCeti.RingTheory.Morita.Corner.Exact
import TauCeti.RingTheory.Morita.Corner.RestrictScalars

/-!
# The Schur functor

Let `S = S_R(ι, n)` be the Schur algebra over a commutative ring `R`, let `w : Fin n ↪ ι` be a word
with distinct letters, and let `e` be its multilinear idempotent. The corner `eSe` is the group
algebra `R[𝔖ₙ]` (`TauCeti.SchurAlgebra.multilinearCornerEquiv`), so the multilinear part `eM` of an
`S`-module `M` is a representation of the symmetric group. This is the **Schur functor**

`F : ModuleCat S ⥤ ModuleCat R[𝔖ₙ]`,  `M ↦ eM`.

On a polynomial representation of degree `n` of the `d × d` matrices, `eM` is the weight space of
weight `(1ⁿ, 0^{d - n})`, and `𝔖ₙ` acts on it through the elements `ξ_π` of the Schur algebra
(`TauCeti.SchurAlgebra.letterPerm`).

The functor is exact and `R`-linear. It takes finitely generated modules to finitely generated
modules, and so induces a homomorphism of their Grothendieck groups. On simple modules it is a
partial bijection: `F V` is zero or simple for a simple `V`, and every simple `R[𝔖ₙ]`-module is
`F V` for a simple `V`, unique up to isomorphism. Thus the simple representations of the symmetric
group are obtained from those of the Schur algebra by discarding the ones without multilinear
vectors. All of this holds over an arbitrary commutative ring.

## Main definitions

* `TauCeti.SchurAlgebra.schurFunctor`: the Schur functor.
* `TauCeti.SchurAlgebra.finiteSchurFunctor`: the Schur functor on finitely generated modules.
* `TauCeti.SchurAlgebra.schurFunctorK0`: the induced homomorphism of Grothendieck groups.

## Main results

* `TauCeti.SchurAlgebra.isSimpleModule_schurFunctor_obj_iff`: for simple `V`, the module `F V` is
  simple exactly when it is nonzero.
* `TauCeti.SchurAlgebra.nonempty_iso_of_schurFunctor_obj_iso`: a simple `V` with `F V ≠ 0` is
  determined by `F V`.
* `TauCeti.SchurAlgebra.exists_isSimpleModule_schurFunctor_obj_iso`: every simple `R[𝔖ₙ]`-module is
  `F V` for a simple `V`.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, Lecture Notes in Math. 830, §§6.1–6.2.
-/

public section

open CategoryTheory

universe v u u'

namespace TauCeti.SchurAlgebra

variable (R : Type u) [CommRing R] {ι : Type u'} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (w : Fin n ↪ ι)

/-! ### The functor -/

/-- The **Schur functor** `M ↦ eM` from modules over the Schur algebra to modules over the group
algebra of the symmetric group: the corner functor of the multilinear idempotent `e`, with the
corner `eSe` identified with the group algebra. It is given `@[expose]` so that the elements of
its values can be read as elements of `eM`. -/
@[expose] noncomputable def schurFunctor :
    ModuleCat.{v} (SchurAlgebra R ι n) ⥤ ModuleCat.{v} (MonoidAlgebra R (Equiv.Perm (Fin n))) :=
  (isIdempotentElem_multilinearIdempotent R w).cornerFunctor ⋙
    ModuleCat.restrictScalars (multilinearCornerEquiv R w).toRingEquiv.toRingHom

/-- The group algebra acts on `eM` through its identification with the corner of the Schur
algebra. -/
@[simp]
theorem coe_smul_schurFunctor_obj (M : ModuleCat.{v} (SchurAlgebra R ι n))
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) (x : (schurFunctor R w).obj M) :
    (a • x).val = (multilinearCornerEquiv R w a).val • x.val :=
  (rfl)

/-- A permutation `π` acts on `eM` as the element `ξ_π` of the Schur algebra. -/
theorem coe_single_smul_schurFunctor_obj (M : ModuleCat.{v} (SchurAlgebra R ι n))
    (π : Equiv.Perm (Fin n)) (r : R) (x : (schurFunctor R w).obj M) :
    (MonoidAlgebra.single π r • x).val = (r • letterPerm R w π) • x.val := by
  rw [coe_smul_schurFunctor_obj, val_multilinearCornerEquiv_single]

/-- The Schur functor restricts homomorphisms to the multilinear parts. -/
@[simp]
theorem coe_schurFunctor_map_hom_apply {M N : ModuleCat.{v} (SchurAlgebra R ι n)} (f : M ⟶ N)
    (x : (schurFunctor R w).obj M) : (((schurFunctor R w).map f).hom x).val = f.hom x.val :=
  (isIdempotentElem_multilinearIdempotent R w).coe_cornerFunctor_map_hom_apply f x

instance : (schurFunctor.{v} R w).Additive := by
  unfold schurFunctor
  infer_instance

open scoped ModuleCat.Algebra in
/-- The Schur functor is `R`-linear. -/
instance : (schurFunctor.{v} R w).Linear R :=
  (isIdempotentElem_multilinearIdempotent R w).linear_restrictScalars_corner
    (multilinearCornerEquiv R w)

/-- The Schur functor is left exact. -/
instance : Limits.PreservesFiniteLimits (schurFunctor.{v} R w) :=
  inferInstanceAs (Limits.PreservesFiniteLimits (_ ⋙ _))

/-- The Schur functor is right exact. -/
instance : Limits.PreservesFiniteColimits (schurFunctor.{v} R w) :=
  inferInstanceAs (Limits.PreservesFiniteColimits (_ ⋙ _))

/-! ### Simple modules -/

/-- **The Schur functor takes a simple module to zero or to a simple module.** -/
theorem isSimpleModule_schurFunctor_obj_iff (V : ModuleCat.{v} (SchurAlgebra R ι n))
    [IsSimpleModule (SchurAlgebra R ι n) V] :
    IsSimpleModule (MonoidAlgebra R (Equiv.Perm (Fin n))) ((schurFunctor R w).obj V) ↔
      Nontrivial ((schurFunctor R w).obj V) :=
  (isIdempotentElem_multilinearIdempotent R w).isSimpleModule_restrictScalars_corner_iff _ V

variable {R w} in
/-- **A simple module over the Schur algebra with nonzero multilinear part is determined by the
representation of the symmetric group on it.** -/
theorem nonempty_iso_of_schurFunctor_obj_iso {V V' : ModuleCat.{v} (SchurAlgebra R ι n)}
    [IsSimpleModule (SchurAlgebra R ι n) V] [IsSimpleModule (SchurAlgebra R ι n) V']
    [Nontrivial ((schurFunctor R w).obj V)]
    (f : (schurFunctor R w).obj V ≅ (schurFunctor R w).obj V') : Nonempty (V ≅ V') :=
  have : Nontrivial (((isIdempotentElem_multilinearIdempotent R w).cornerFunctor ⋙
      ModuleCat.restrictScalars (multilinearCornerEquiv R w).toRingEquiv.toRingHom).obj V) :=
    inferInstanceAs (Nontrivial ((schurFunctor R w).obj V))
  (isIdempotentElem_multilinearIdempotent R w).nonempty_iso_of_restrictScalars_corner_iso _ f

/-- **Every simple module over the group algebra of the symmetric group is the image of a simple
module under the Schur functor.** By `TauCeti.SchurAlgebra.nonempty_iso_of_schurFunctor_obj_iso`
this simple module is unique up to isomorphism. -/
theorem exists_isSimpleModule_schurFunctor_obj_iso
    (U : ModuleCat.{max u u' v} (MonoidAlgebra R (Equiv.Perm (Fin n))))
    [IsSimpleModule (MonoidAlgebra R (Equiv.Perm (Fin n))) U] :
    ∃ V : ModuleCat.{max u u' v} (SchurAlgebra R ι n), IsSimpleModule (SchurAlgebra R ι n) V ∧
      Nonempty ((schurFunctor R w).obj V ≅ U) :=
  (isIdempotentElem_multilinearIdempotent R w).exists_isSimpleModule_restrictScalars_corner_iso.{v}
    _ U

/-! ### Finitely generated modules -/

/-- The Schur functor takes finitely generated modules to finitely generated modules. -/
theorem finite_schurFunctor_obj (M : ModuleCat.{v} (SchurAlgebra R ι n))
    [Module.Finite (SchurAlgebra R ι n) M] :
    Module.Finite (MonoidAlgebra R (Equiv.Perm (Fin n))) ((schurFunctor R w).obj M) :=
  (isIdempotentElem_multilinearIdempotent R w).finite_restrictScalars_corner _ R M

/-- The Schur functor on finitely generated modules. -/
noncomputable def finiteSchurFunctor :
    FGModuleCat.{v} (SchurAlgebra R ι n) ⥤
      FGModuleCat.{v} (MonoidAlgebra R (Equiv.Perm (Fin n))) :=
  (ModuleCat.isFG _).lift ((ModuleCat.isFG _).ι ⋙ schurFunctor R w) fun M ↦
    have : Module.Finite (SchurAlgebra R ι n) M.obj := (ModuleCat.isFG_iff _).1 M.property
    (ModuleCat.isFG_iff _).2 (finite_schurFunctor_obj R w M.obj)

/-- The underlying module of a value of `TauCeti.SchurAlgebra.finiteSchurFunctor` is the value of
the Schur functor, naturally in the module. -/
noncomputable def finiteSchurFunctorCompιIso :
    finiteSchurFunctor.{v} R w ⋙ (ModuleCat.isFG _).ι ≅ (ModuleCat.isFG _).ι ⋙ schurFunctor R w :=
  ObjectProperty.liftCompιIso _ _ _

@[simp]
theorem finiteSchurFunctor_obj_obj (M : FGModuleCat.{v} (SchurAlgebra R ι n)) :
    ((finiteSchurFunctor R w).obj M).obj = (schurFunctor R w).obj M.obj :=
  (rfl)

instance : (finiteSchurFunctor.{v} R w).Additive := by
  unfold finiteSchurFunctor
  infer_instance

/-! ### Grothendieck groups

The Grothendieck groups of finitely generated modules are formed in the universe of the ring, so
the letters are taken in `Type`. This includes `ι = Fin d`. -/

section GrothendieckGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι] (w : Fin n ↪ ι)

/-- The Schur functor sends short exact sequences of finitely generated modules to short exact
sequences of finitely generated modules. -/
theorem isConflationExact_finiteSchurFunctor :
    (finiteModulesExactStructure (SchurAlgebra R ι n)).IsConflationExact
      (finiteModulesExactStructure (MonoidAlgebra R (Equiv.Perm (Fin n))))
      (finiteSchurFunctor R w) where
  map_conflation {X} hX := by
    rw [finiteModulesExactStructure_conflation_iff] at hX ⊢
    have h := hX.map_of_exact (schurFunctor.{u} R w)
    rw [← ShortComplex.map_comp] at h ⊢
    exact ShortComplex.shortExact_of_iso (X.mapNatIso (finiteSchurFunctorCompιIso R w).symm) h

/-- **The Schur functor on Grothendieck groups** of finitely generated modules, sending the class of
`M` to the class of its multilinear part. -/
noncomputable def schurFunctorK0 :
    ExactK0.{u} (finiteModulesExactStructure (SchurAlgebra R ι n)) →+
      ExactK0.{u} (finiteModulesExactStructure (MonoidAlgebra R (Equiv.Perm (Fin n)))) :=
  ExactK0.map _ (isConflationExact_finiteSchurFunctor R w)

@[simp]
theorem schurFunctorK0_of (M : FGModuleCat.{u} (SchurAlgebra R ι n)) :
    schurFunctorK0 R w (ExactK0.of M) = ExactK0.of ((finiteSchurFunctor R w).obj M) :=
  ExactK0.map_of.{u, u} _ _ M

end GrothendieckGroup

end TauCeti.SchurAlgebra
