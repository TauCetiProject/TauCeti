/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MultiplicativeMatrix
public import TauCeti.RepresentationTheory.Langlands.LGroup.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.LHom.Basic

/-!
# L-homomorphisms between general linear groups

The L-group of `GL_n` is the direct product `GL_n(E) × W`
(`TauCeti.Langlands.LGroup.generalLinearContinuousMulEquiv`), so the point homomorphism of an
L-homomorphism `φ` from the L-group of `GL_n` to the L-group of `GL_m` has the form
`(t, w) ↦ (φ(t, w), w)` for a continuous homomorphism `GL_n(E) × W → GL_m(E)`. This is the matrix
part of `φ`. It is the identity on `GL_n(E)` for the identity L-homomorphism, it turns composition
of L-homomorphisms into composition over `W`, and conjugating `φ` by a point of `GL_m` conjugates
it.

Two families of examples are given. A continuous homomorphism `r : W → GL_m(E)` defines an
L-homomorphism with trivial homomorphism of affine groups and matrix part `(t, w) ↦ r(w)`; for
`n = 0`, where the source is the L-group of the trivial group, this is the L-homomorphism of
the L-parameter `r`, for example of an Artin representation if `W` is a Galois group and `E = ℂ`.
The integral powers `det ^ k` of the determinant define L-homomorphisms to `GL₁`. For `n = 1` these
are the power maps `x ↦ x ^ k`.

## Main definitions

* `TauCeti.Langlands.LHom.generalLinearHom`: the matrix part `GL_n(E) × W → GL_m(E)`.
* `TauCeti.Langlands.LHom.ofContinuousMonoidHom`: the L-homomorphism of `r : W → GL_m(E)`.
* `TauCeti.Langlands.LHom.determinantZPow`: the L-homomorphism `det ^ k` from `GL_n` to `GL₁`.

## Main results

* `TauCeti.Langlands.LHom.generalLinearContinuousMulEquiv_pointHom`: the point homomorphism is
  `(t, w) ↦ (φ(t, w), w)`.
* `TauCeti.Langlands.LHom.generalLinearHom_comp`: the matrix part of a composite.
* `TauCeti.Langlands.LHom.generalLinearHom_smul`: the matrix part of a conjugate.
* `TauCeti.Langlands.LHom.det_generalLinearHom_determinantZPow`: `det ^ k` on points.

## References

* A. Borel, *Automorphic L-functions*, §§2 and 15.1.
-/

public section

noncomputable section

open CategoryTheory Matrix SemidirectProduct TauCeti.CommHopfAlgCat WithConv
open TauCeti.GeneralLinear (pointsMulEquiv)

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
  {W : Type*} [Group W] [TopologicalSpace W] {l m n : ℕ}

/-- **The matrix part of an L-homomorphism between general linear groups**: the continuous
homomorphism `(t, w) ↦ φ(t, w)` from `GL_n(E) × W` to `GL_m(E)` for which the point homomorphism of
`φ` is `(t, w) ↦ (φ(t, w), w)`. -/
def generalLinearHom
    (φ : LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))
      (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m))) :
    GL (Fin n) E × W →ₜ* GL (Fin m) E :=
  (ContinuousMonoidHom.fst _ W).comp <|
    (LGroup.generalLinearContinuousMulEquiv rfl E).toContinuousMonoidHom.comp <|
      φ.pointHom.comp (LGroup.generalLinearContinuousMulEquiv rfl E).symm.toContinuousMonoidHom

variable (φ : LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))
    (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m)))

/-- The matrix part in terms of the homomorphism of affine groups and the cocycle. -/
theorem generalLinearHom_apply (x : GL (Fin n) E × W) :
    φ.generalLinearHom x =
      pointsMulEquiv m (BialgHom.mapDomain φ.hom.hom ((pointsMulEquiv (R := E) n).symm x.1)) *
        pointsMulEquiv m (φ.cocycle x.2) := by
  simp [generalLinearHom]

/-- **The point homomorphism of an L-homomorphism between general linear groups** is
`(t, w) ↦ (φ(t, w), w)`. -/
theorem generalLinearContinuousMulEquiv_pointHom
    (x : LGroup (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n)) E) :
    LGroup.generalLinearContinuousMulEquiv rfl E (φ.pointHom x) =
      (φ.generalLinearHom (LGroup.generalLinearContinuousMulEquiv rfl E x), x.right) := by
  simp [generalLinearHom]

/-- The matrix part of the identity is the projection to `GL_n(E)`. -/
@[simp]
theorem generalLinearHom_id (x : GL (Fin n) E × W) :
    (LHom.id (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))).generalLinearHom x =
      x.1 := by
  simp [generalLinearHom]

/-- **The matrix part of a composite** is the composite over `W`:
`(ψ ∘ φ)(t, w) = ψ(φ(t, w), w)`. -/
@[simp]
theorem generalLinearHom_comp
    (ψ : LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m))
      (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E l))) (x : GL (Fin n) E × W) :
    (ψ.comp φ).generalLinearHom x = ψ.generalLinearHom (φ.generalLinearHom x, x.2) := by
  simp [generalLinearHom, mul_assoc]

/-- **Conjugating an L-homomorphism by a point of `GL_m`** conjugates its matrix part. -/
@[simp]
theorem generalLinearHom_smul
    [SeparatelyContinuousMul (LGroup (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m)) E)]
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra E m →ₐ[E] E)) (x : GL (Fin n) E × W) :
    (g • φ).generalLinearHom x =
      pointsMulEquiv m g * φ.generalLinearHom x * (pointsMulEquiv m g)⁻¹ := by
  simp [generalLinearHom]

/-- The matrix part of the pull-back of `φ` along `ι : W' → W` is `(t, w) ↦ φ(t, ι(w))`. -/
@[simp]
theorem generalLinearHom_comap {W' : Type*} [Group W'] [TopologicalSpace W'] (ι : W' →ₜ* W)
    (x : GL (Fin n) E × W') :
    -- The trivial action of `W` pulls back to the trivial action of `W'` by definition.
    generalLinearHom (φ.comap ι) x = φ.generalLinearHom (x.1, ι x.2) := by
  rw [generalLinearHom_apply, generalLinearHom_apply]
  exact congrArg₂ (· * ·) (by rw [comap_hom]) (congrArg _ (φ.comap_cocycle_apply ι x.2))

/-! ### Homomorphisms from `W` -/

/-- **The L-homomorphism of a continuous homomorphism `r : W → GL_m(E)`**, with trivial
homomorphism of affine groups `GL_n → GL_m`. -/
def ofContinuousMonoidHom (n : ℕ) (r : W →ₜ* GL (Fin m) E) :
    LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))
      (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m)) :=
  ofCocycle 1
    (.ofMonoidHom ((pointsMulEquiv (R := E) m).symm.toMonoidHom.comp r.toMonoidHom)
      (by simp [pointsAction_one]))
    (((GeneralLinear.pointsContinuousMulEquiv (k := E) (R := E) m).symm.continuous.comp
      (map_continuous r)).congr fun w ↦ by simp)

@[simp]
theorem ofContinuousMonoidHom_hom (r : W →ₜ* GL (Fin m) E) :
    (ofContinuousMonoidHom n r).hom = CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom E (GeneralLinear.coordinateHopfAlgebra E n)).comp
        (Bialgebra.counitBialgHom E (GeneralLinear.coordinateHopfAlgebra E m))) :=
  ofCocycle_hom ..

@[simp]
theorem ofContinuousMonoidHom_cocycle_apply (r : W →ₜ* GL (Fin m) E) (w : W) :
    (ofContinuousMonoidHom n r).cocycle w = (pointsMulEquiv m).symm (r w) := by
  simp [ofContinuousMonoidHom]

@[simp]
theorem generalLinearHom_ofContinuousMonoidHom (r : W →ₜ* GL (Fin m) E) (x : GL (Fin n) E × W) :
    (ofContinuousMonoidHom n r).generalLinearHom x = r x.2 := by
  simp [generalLinearHom, ofContinuousMonoidHom]

/-! ### Powers of the determinant -/

variable (E W) in
/-- **The L-homomorphism `det ^ k`** from the L-group of `GL_n` to the L-group of `GL₁`. For `n = 1`
it is the power map `x ↦ x ^ k`. -/
def determinantZPow (n : ℕ) (k : ℤ) :
    LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))
      (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E 1)) :=
  ofEquivariant (CommHopfAlgCat.ofHom
    (GeneralLinear.coordinateBialgHomOfGroupLike E (GeneralLinear.determinantGroupLike E n ^ k)))
    (by simp)

omit [IsTopologicalRing E] in
@[simp]
theorem determinantZPow_hom (k : ℤ) :
    (determinantZPow E W n k).hom = CommHopfAlgCat.ofHom
      (GeneralLinear.coordinateBialgHomOfGroupLike E
        (GeneralLinear.determinantGroupLike E n ^ k)) :=
  ofEquivariant_hom ..

omit [IsTopologicalRing E] in
@[simp]
theorem determinantZPow_cocycle (k : ℤ) : (determinantZPow E W n k).cocycle = 1 :=
  ofEquivariant_cocycle ..

/-- **The L-homomorphism `det ^ k` on points**: as an element of `E^×`, the image of `(t, w)` is
`det(t) ^ k`. -/
@[simp]
theorem det_generalLinearHom_determinantZPow (k : ℤ) (x : GL (Fin n) E × W) :
    GeneralLinearGroup.det ((determinantZPow E W n k).generalLinearHom x) =
      GeneralLinearGroup.det x.1 ^ k := by
  have h : (GeneralLinear.determinantGroupLike E n).characterValue E
      ((pointsMulEquiv n).symm x.1) = GeneralLinearGroup.det x.1 := by
    ext
    rw [GroupLike.val_characterValue, GeneralLinear.point_apply_determinantGroupLike,
      ← GeneralLinear.pointsMulEquiv_apply, MulEquiv.apply_symm_apply,
      GeneralLinearGroup.val_det_apply]
  rw [generalLinearHom_apply, determinantZPow_hom, determinantZPow_cocycle,
    CommHopfAlgCat.hom_ofHom, map_mul,
    GeneralLinear.det_pointsMulEquiv_mapDomain_coordinateBialgHomOfGroupLike,
    GroupLike.characterValue_zpow, h]
  simp

end TauCeti.Langlands.LHom
