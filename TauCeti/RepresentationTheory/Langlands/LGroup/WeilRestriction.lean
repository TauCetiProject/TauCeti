/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.DualAction
public import TauCeti.Algebra.AlgebraicGroup.Torus.WeilRestriction
public import TauCeti.RepresentationTheory.Langlands.LGroup.InducedAction

/-!
# The L-group of a Weil restriction of a torus

Let `L/K` be a finite separable extension and let `T` be a torus over `L`. This file identifies the
L-group of the Weil restriction `Res_{L/K} T` with the L-group of the induced action of the
absolute Galois group `Γ_K` of `K`:

```text
ᴸ(Res_{L/K} T) ≃ (T^) ^ (Γ_K ⧸ U) ⋊ Γ_K.
```

Here an embedding `σ` of `L` in a separable closure of `K` identifies the absolute Galois group of
`L` with an open subgroup `U` of `Γ_K`, and `U` acts on the dual group `T^` of `T` through this
identification. The cosets of `U` are the `K`-embeddings of `L` in the separable closure, so the
dual group of `Res_{L/K} T` is the product of copies of `T^` indexed by these embeddings. The proof
compares the two actions on the cocharacters of `Res_{L/K} T`, which are the module induced from the
cocharacters of `T`.

The dual group of the left side comes from the torus `Res_{L/K} T` itself, that is from the
cocharacters of the Weil restriction as an algebraic group over `K`. For the multiplicative group
see also `TauCeti.Langlands.LGroup.weilRestrictionMulEquiv`, which describes the L-group by the
permutation action on the embeddings.

## Main definitions

* `TauCeti.Langlands.LGroup.torusWeilRestrictionMulEquiv`: the isomorphism of the L-group of
  `Res_{L/K} T` with the L-group of the induced action. It is compatible with the projections to
  `Γ_K`.

## Main results

* `TauCeti.Langlands.LGroup.pointsMulEquiv_torusWeilRestrictionMulEquiv_left`,
  `TauCeti.Langlands.LGroup.pointsMulEquiv_torusWeilRestrictionMulEquiv_symm_left`: the isomorphism
  and its inverse on the dual groups.
* `TauCeti.Langlands.LGroup.continuous_torusWeilRestrictionMulEquiv`,
  `TauCeti.Langlands.LGroup.continuous_torusWeilRestrictionMulEquiv_symm`: the isomorphism is
  continuous in both directions.

## References

* A. Borel, *Automorphic L-functions*, §§4–5.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §2.3.
-/

public section

noncomputable section

open CommHopfAlgCat SemidirectProduct TauCeti.MultiplicativeTypeCommHopfAlgCat
  TauCeti.TorusCommHopfAlgCat TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] (σ : L →ₐ[K] SeparableClosure K)
  {U : Subgroup (Field.absoluteGaloisGroup K)} [U.FiniteIndex]
  (hU : (absoluteGaloisGroupExtend K L σ).range = U)
  (T : TorusCommHopfAlgCat L) (s : U.LeftTransversal)
  {R : Type u} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]

/-- The cocharacters of `Res_{L/K} T` as the families of cocharacters of `T`, in multiplicative
notation. -/
private def cocharacterMulEquiv :
    Multiplicative
        (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat (T.weilRestriction K))) ≃*
      (Field.absoluteGaloisGroup K ⧸ U →
        Multiplicative (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T))) :=
  (AddEquiv.toMultiplicative (weilRestrictionCocharacterEquiv σ hU
    (toMultiplicativeTypeCommHopfAlgCat T) s).symm.toAddEquiv).trans (.piMultiplicative _)

omit [U.FiniteIndex] in
private theorem cocharacterMulEquiv_apply
    (y : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat (T.weilRestriction K)))
    (t : Field.absoluteGaloisGroup K ⧸ U) :
    cocharacterMulEquiv σ hU T s (Multiplicative.ofAdd y) t =
      Multiplicative.ofAdd ((weilRestrictionCocharacterEquiv σ hU
        (toMultiplicativeTypeCommHopfAlgCat T) s).symm y t) := rfl

omit [U.FiniteIndex] in
private theorem cocharacterMulEquiv_symm_mulSingle [DecidableEq (Field.absoluteGaloisGroup K ⧸ U)]
    (t : Field.absoluteGaloisGroup K ⧸ U)
    (y : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)) :
    (cocharacterMulEquiv σ hU T s).symm (Pi.mulSingle t (Multiplicative.ofAdd y)) =
      Multiplicative.ofAdd (weilRestrictionCocharacterEquiv σ hU
        (toMultiplicativeTypeCommHopfAlgCat T) s (Pi.single t y)) := by
  refine (cocharacterMulEquiv σ hU T s).injective (funext fun t' ↦ ?_)
  refine Eq.trans ?_ (cocharacterMulEquiv_apply σ hU T s _ t').symm
  rw [MulEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  exact Pi.mulSingle_multiplicativeOfAdd_eq (M := fun _ ↦
    cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)) t y t'

omit [U.FiniteIndex] in
private theorem cocharacterMulEquiv_toMulAut (γ : Field.absoluteGaloisGroup K)
    (y : Multiplicative
      (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat (T.weilRestriction K))))
    (t : Field.absoluteGaloisGroup K ⧸ U) :
    cocharacterMulEquiv σ hU T s ((cocharacterGaloisRepresentation _).toMulAut γ y) t =
      (cocharacterGaloisRepresentation (toMultiplicativeTypeCommHopfAlgCat T)).toMulAut
        (((absoluteGaloisGroupExtendEquiv K L σ hU).symm : U →* Field.absoluteGaloisGroup L)
          ((U.monomialHom s γ).left t)) (cocharacterMulEquiv σ hU T s y (γ⁻¹ • t)) := by
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective y
  rw [Representation.toMulAut_apply, Representation.toMulAut_apply, cocharacterMulEquiv_apply,
    cocharacterMulEquiv_apply]
  -- `T.weilRestriction K` as a group of multiplicative type is the Weil restriction of `T` as such
  -- a group by definition, see `toMultiplicativeTypeCommHopfAlgCat_weilRestriction`.
  exact congrArg Multiplicative.ofAdd
    (weilRestrictionCocharacterEquiv_symm_cocharacterGaloisRepresentation σ hU
      (toMultiplicativeTypeCommHopfAlgCat T) s γ y t)

/-- **The L-group of the Weil restriction of a torus is the L-group of the induced action.** Let
`T` be a torus over `L`, let `σ` be an embedding of `L` in a separable closure of `K`, and let `U`
be the image of the absolute Galois group of `L` in that of `K`. The L-group of `Res_{L/K} T` is the
semidirect product of the absolute Galois group of `K` with the product of copies of the dual group
of `T` indexed by the cosets of `U`, for the action induced from `U`. -/
def torusWeilRestrictionMulEquiv : LGroup ((T.weilRestriction K).dualAction R) A ≃*
    LGroup (inducedAction.{u, u} ((T.dualAction R).comp
      ((absoluteGaloisGroupExtendEquiv K L σ hU).symm : U →* Field.absoluteGaloisGroup L)) s) A :=
  diagonalizableMulEquivInducedAction (cocharacterMulEquiv σ hU T s) A s
    (cocharacterMulEquiv_toMulAut σ hU T s)

@[simp]
theorem torusWeilRestrictionMulEquiv_right (x : LGroup ((T.weilRestriction K).dualAction R) A) :
    (torusWeilRestrictionMulEquiv σ hU T s A x).right = x.right :=
  diagonalizableMulEquivInducedAction_right ..

/-- The isomorphism on dual groups. The component at the coset `t` of the image of a point `p` sends
the cocharacter `y` of `T` to the value of `p` at the cocharacter of `Res_{L/K} T` whose family is
`y` at `t` and zero elsewhere. -/
@[simp↓]
theorem pointsMulEquiv_torusWeilRestrictionMulEquiv_left
    [DecidableEq (Field.absoluteGaloisGroup K ⧸ U)]
    (x : LGroup ((T.weilRestriction K).dualAction R) A) (t : Field.absoluteGaloisGroup K ⧸ U)
    (y : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)) :
    DiagonalizableGroup.pointsMulEquiv (R := R) (iteratedTensorProductPointsMulEquiv R
        (CommAlgCat.of R A) (fun _ : Field.absoluteGaloisGroup K ⧸ U ↦ .of R (MonoidAlgebra R
          (Multiplicative (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)))))
        (torusWeilRestrictionMulEquiv σ hU T s A x).left t) (Multiplicative.ofAdd y) =
      DiagonalizableGroup.pointsMulEquiv x.left
        (Multiplicative.ofAdd (weilRestrictionCocharacterEquiv σ hU
          (toMultiplicativeTypeCommHopfAlgCat T) s (Pi.single t y))) :=
  (pointsMulEquiv_diagonalizableMulEquivInducedAction_left _ A s _ x t
    (Multiplicative.ofAdd y)).trans
      (congrArg (DiagonalizableGroup.pointsMulEquiv x.left)
        (cocharacterMulEquiv_symm_mulSingle σ hU T s t y))

@[simp]
theorem torusWeilRestrictionMulEquiv_symm_right
    (y : LGroup (inducedAction.{u, u} ((T.dualAction R).comp ((absoluteGaloisGroupExtendEquiv K L σ
      hU).symm : U →* Field.absoluteGaloisGroup L)) s) A) :
    ((torusWeilRestrictionMulEquiv σ hU T s A).symm y).right = y.right :=
  diagonalizableMulEquivInducedAction_symm_right ..

/-- The inverse isomorphism on dual groups. The value at a cocharacter `y` of `Res_{L/K} T` is the
product of the values of the components at the members of the family of `y`. -/
@[simp↓]
theorem pointsMulEquiv_torusWeilRestrictionMulEquiv_symm_left
    [Fintype (Field.absoluteGaloisGroup K ⧸ U)]
    (x : LGroup (inducedAction.{u, u} ((T.dualAction R).comp ((absoluteGaloisGroupExtendEquiv K L σ
      hU).symm : U →* Field.absoluteGaloisGroup L)) s) A)
    (y : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat (T.weilRestriction K))) :
    DiagonalizableGroup.pointsMulEquiv ((torusWeilRestrictionMulEquiv σ hU T s A).symm x).left
        (Multiplicative.ofAdd y) =
      ∏ t, DiagonalizableGroup.pointsMulEquiv (R := R) (iteratedTensorProductPointsMulEquiv R
        (CommAlgCat.of R A) (fun _ : Field.absoluteGaloisGroup K ⧸ U ↦ .of R (MonoidAlgebra R
          (Multiplicative (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T))))) x.left t)
        (Multiplicative.ofAdd ((weilRestrictionCocharacterEquiv σ hU
          (toMultiplicativeTypeCommHopfAlgCat T) s).symm y t)) := by
  simp only [← cocharacterMulEquiv_apply]
  exact pointsMulEquiv_diagonalizableMulEquivInducedAction_symm_left _ A s _ x
    (Multiplicative.ofAdd y)

/-- The isomorphism `torusWeilRestrictionMulEquiv` is continuous. -/
@[fun_prop]
theorem continuous_torusWeilRestrictionMulEquiv [TopologicalSpace A] :
    Continuous (torusWeilRestrictionMulEquiv (R := R) σ hU T s A) :=
  continuous_diagonalizableMulEquivInducedAction ..

/-- The inverse of `torusWeilRestrictionMulEquiv` is continuous. -/
@[fun_prop]
theorem continuous_torusWeilRestrictionMulEquiv_symm [TopologicalSpace A] :
    Continuous (torusWeilRestrictionMulEquiv (R := R) σ hU T s A).symm :=
  continuous_diagonalizableMulEquivInducedAction_symm ..

end TauCeti.Langlands.LGroup
