/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MatrixHom
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MultiplicativeMatrix
public import TauCeti.RepresentationTheory.Langlands.LGroup.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.LHom.Admissible
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Character
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Commutative
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Semisimple
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ContinuousDet

/-!
# L-homomorphisms between general linear groups

The L-group of `GL_n` is the direct product `GL_n(E) × W`
(`TauCeti.Langlands.LGroup.generalLinearContinuousMulEquiv`), so the point homomorphism of an
L-homomorphism `φ` from the L-group of `GL_n` to the L-group of `GL_m` has the form
`(t, w) ↦ (φ(t, w), w)` for a continuous homomorphism `GL_n(E) × W → GL_m(E)`. This is the matrix
part of `φ`. It is the identity on `GL_n(E)` for the identity L-homomorphism, it turns composition
of L-homomorphisms into composition over `W`, and conjugating `φ` by a point of `GL_m` conjugates
it.

Three families of examples are given. A continuous homomorphism `r : W → GL_m(E)` defines an
L-homomorphism with trivial homomorphism of affine groups and matrix part `(t, w) ↦ r(w)`; for
`n = 0`, where the source is the L-group of the trivial group, this is the L-homomorphism of
the L-parameter `r`, for example of an Artin representation if `W` is a Galois group and `E = ℂ`.
The integral powers `det ^ k` of the determinant define L-homomorphisms to `GL₁`. For `n = 1` these
are the power maps `x ↦ x ^ k`. In the other direction, integers `k₀, …, kₙ₋₁` define the
L-homomorphism `x ↦ diag(x ^ k₀, …, x ^ kₙ₋₁)` from `GL₁` to `GL_n`.

## Main definitions

* `TauCeti.Langlands.LHom.generalLinearHom`: the matrix part `GL_n(E) × W → GL_m(E)`.
* `TauCeti.Langlands.LHom.detCharacter`: the character `w ↦ det φ(1, w)` of `W`.
* `TauCeti.Langlands.LHom.ofContinuousMonoidHom`: the L-homomorphism of `r : W → GL_m(E)`.
* `TauCeti.Langlands.LHom.determinantZPow`: the L-homomorphism `det ^ k` from `GL_n` to `GL₁`.
* `TauCeti.Langlands.LHom.diagonalZPow`: the L-homomorphism `x ↦ diag(x ^ k₀, …, x ^ kₙ₋₁)` from
  `GL₁` to `GL_n`.

## Main results

* `TauCeti.Langlands.LHom.generalLinearContinuousMulEquiv_pointHom_apply`: the point homomorphism is
  `(t, w) ↦ (φ(t, w), w)`.
* `TauCeti.Langlands.LHom.generalLinearHom_apply_of_cocycle_eq_one`: the matrix part if the cocycle
  is trivial.
* `TauCeti.Langlands.LHom.generalLinearHom_comp_apply`: the matrix part of a composite.
* `TauCeti.Langlands.LHom.generalLinearHom_smul_apply`: the matrix part of a conjugate.
* `TauCeti.Langlands.LHom.IsAdmissible.isSemisimple_generalLinearHom`: the matrix part of an
  admissible L-homomorphism preserves semisimple matrices.
* `TauCeti.Langlands.LHom.generalLinearHom_congr_of_mul_inv_mem_ker`: the matrix part depends on
  the element of `W` only modulo the kernel of the cocycle.
* `TauCeti.Langlands.LHom.det_generalLinearHom_determinantZPow_apply`: `det ^ k` on points.
* `TauCeti.Langlands.LHom.ofContinuousMonoidHom_comp`,
  `TauCeti.Langlands.LHom.comp_ofContinuousMonoidHom`,
  `TauCeti.Langlands.LHom.ofContinuousMonoidHom_comap`,
  `TauCeti.Langlands.LHom.smul_ofContinuousMonoidHom`: composition, pull-back and conjugation of the
  L-homomorphism of `r`.
* `TauCeti.Langlands.LHom.isAdmissible_ofContinuousMonoidHom_iff`: the L-homomorphism of `r` is
  admissible exactly when all matrices `r(w)` are semisimple.
* `TauCeti.Langlands.LHom.determinantZPow_one_one`,
  `TauCeti.Langlands.LHom.determinantZPow_comp_determinantZPow`,
  `TauCeti.Langlands.LHom.determinantZPow_comap`, `TauCeti.Langlands.LHom.smul_determinantZPow`:
  the identity, composition, pull-back and conjugation for `det ^ k`.
* `TauCeti.Langlands.LHom.exists_hom_eq_hom_determinantZPow`: over a domain, every L-homomorphism
  from the L-group of `GL_n` to that of `GL₁` is a power of the determinant on `GL_n`.
* `TauCeti.Langlands.LHom.exists_det_generalLinearHom_eq`: over a domain, the determinant of every
  L-homomorphism `φ` from the L-group of `GL_n` to that of `GL_m` is `(t, w) ↦ det(t) ^ k χ(w)`, for
  an integer `k` and `χ = detCharacter φ`.
* `TauCeti.Langlands.LHom.generalLinearHom_diagonalZPow_apply`: the map
  `x ↦ diag(x ^ k₀, …, x ^ kₙ₋₁)` on points.
* `TauCeti.Langlands.LHom.determinantZPow_comp_diagonalZPow`,
  `TauCeti.Langlands.LHom.diagonalZPow_comp_determinantZPow`: its composites with powers of the
  determinant.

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

/-- The matrix part on `GL_n(E)` is given by the homomorphism of affine groups. -/
theorem generalLinearHom_mk_one (t : GL (Fin n) E) :
    φ.generalLinearHom (t, 1) = GeneralLinear.matrixHom φ.hom.hom E t := by
  rw [generalLinearHom_apply, φ.cocycle.apply_one, map_one, mul_one, GeneralLinear.matrixHom_apply]

/-- **An L-homomorphism with trivial cocycle** has the matrix part `(t, w) ↦ f(t)`, where `f` is its
homomorphism of affine groups on invertible matrices. -/
theorem generalLinearHom_apply_of_cocycle_eq_one (h : φ.cocycle = 1) (x : GL (Fin n) E × W) :
    φ.generalLinearHom x = GeneralLinear.matrixHom φ.hom.hom E x.1 := by
  rw [generalLinearHom_apply, h, CrossedCocycle.one_apply, map_one, mul_one,
    GeneralLinear.matrixHom_apply]

variable {φ} in
/-- L-homomorphisms between general linear groups are equal if their homomorphisms of affine groups
and the values `φ(1, w)` of their matrix parts are equal. -/
theorem ext_generalLinearHom
    {ψ : LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))
      (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m))}
    (hom : φ.hom = ψ.hom) (h : ∀ w, φ.generalLinearHom (1, w) = ψ.generalLinearHom (1, w)) :
    φ = ψ :=
  LHom.ext hom <| CrossedCocycle.ext fun w ↦ (pointsMulEquiv m).injective <| by
    simpa [generalLinearHom_apply, -BialgHom.mapDomain_apply] using h w

/-- **The point homomorphism of an L-homomorphism between general linear groups** is
`(t, w) ↦ (φ(t, w), w)`. -/
theorem generalLinearContinuousMulEquiv_pointHom_apply
    (x : LGroup (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n)) E) :
    LGroup.generalLinearContinuousMulEquiv rfl E (φ.pointHom x) =
      (φ.generalLinearHom (LGroup.generalLinearContinuousMulEquiv rfl E x), x.right) := by
  simp [generalLinearHom]

/-- The point homomorphism of an L-homomorphism between general linear groups at the element of the
L-group given by a matrix `t` and `w ∈ W`. -/
theorem pointHom_mk_pointsMulEquiv_symm (t : GL (Fin n) E) (w : W) :
    φ.pointHom ⟨(pointsMulEquiv n).symm t, w⟩ =
      ⟨(pointsMulEquiv m).symm (φ.generalLinearHom (t, w)), w⟩ :=
  SemidirectProduct.ext (by simp [generalLinearHom_apply, -BialgHom.mapDomain_apply])
    (φ.pointHom_right _)

/-- The matrix part of the identity is the projection to `GL_n(E)`. -/
@[simp]
theorem generalLinearHom_id_apply (x : GL (Fin n) E × W) :
    (LHom.id (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))).generalLinearHom x =
      x.1 := by
  simp [generalLinearHom]

/-- **The matrix part of a composite** is the composite over `W`:
`(ψ ∘ φ)(t, w) = ψ(φ(t, w), w)`. -/
@[simp]
theorem generalLinearHom_comp_apply
    (ψ : LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m))
      (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E l))) (x : GL (Fin n) E × W) :
    (ψ.comp φ).generalLinearHom x = ψ.generalLinearHom (φ.generalLinearHom x, x.2) := by
  simp [generalLinearHom, mul_assoc]

/-- **Conjugating an L-homomorphism by a point of `GL_m`** conjugates its matrix part. -/
@[simp]
theorem generalLinearHom_smul_apply
    [SeparatelyContinuousMul (LGroup (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m)) E)]
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra E m →ₐ[E] E)) (x : GL (Fin n) E × W) :
    (g • φ).generalLinearHom x =
      pointsMulEquiv m g * φ.generalLinearHom x * (pointsMulEquiv m g)⁻¹ := by
  simp [generalLinearHom]

/-- The matrix part of the pull-back of `φ` along `ι : W' → W` is `(t, w) ↦ φ(t, ι(w))`. -/
@[simp]
theorem generalLinearHom_comap_apply {W' : Type*} [Group W'] [TopologicalSpace W'] (ι : W' →ₜ* W)
    (x : GL (Fin n) E × W') :
    -- The trivial action of `W` pulls back to the trivial action of `W'` by definition.
    generalLinearHom (φ.comap ι) x = φ.generalLinearHom (x.1, ι x.2) := by
  rw [generalLinearHom_apply, generalLinearHom_apply]
  exact congrArg₂ (· * ·) (by rw [comap_hom]) (congrArg _ (φ.comap_cocycle_apply ι x.2))

/-- **The determinant of `φ(1, w)`**, as a continuous character of `W`. -/
def detCharacter : W →ₜ* Eˣ :=
  (GeneralLinearGroup.continuousDet (Fin m) E).comp <|
    φ.generalLinearHom.comp (ContinuousMonoidHom.inr (GL (Fin n) E) W)

@[simp]
theorem detCharacter_apply (w : W) :
    φ.detCharacter w = GeneralLinearGroup.det (φ.generalLinearHom (1, w)) := by
  simp [detCharacter]

/-- **Admissible L-homomorphisms between general linear groups preserve semisimple matrices**: if
`t` is semisimple, then so is `φ(t, w)` for every `w`. -/
theorem IsAdmissible.isSemisimple_generalLinearHom {E : Type u} [Field E] [CharZero E]
    [TopologicalSpace E] [IsTopologicalRing E]
    {φ : LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))
      (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m))} (hφ : φ.IsAdmissible)
    {x : GL (Fin n) E × W} (hx : Module.End.IsSemisimple x.1.val.mulVecLin) :
    Module.End.IsSemisimple (φ.generalLinearHom x).val.mulVecLin := by
  have key {k : ℕ} (y : LGroup (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E k)) E) :
      LGroup.IsSemisimple y ↔ Module.End.IsSemisimple
        (LGroup.generalLinearContinuousMulEquiv rfl E y).1.val.mulVecLin := by
    rw [LGroup.isSemisimple_iff_of_map_right_eq_one (one_apply _),
      GeneralLinear.isSemisimplePoint_iff_isSemisimple_toLin']
    simp [GeneralLinear.pointsMulEquiv_apply, toLin'_apply']
  have h := (key _).1 <| hφ.isSemisimple_pointHom
    (x := (LGroup.generalLinearContinuousMulEquiv rfl E).symm x) ((key _).2 (by simpa using hx))
  rwa [generalLinearContinuousMulEquiv_pointHom_apply, ContinuousMulEquiv.apply_symm_apply] at h

/-- **The matrix part and the kernel of the cocycle**: `φ(t, w)` depends on `w` only modulo the
kernel of the cocycle of `φ`. For an L-homomorphism that is unramified at a place, this applies to
two Frobenius elements that differ by inertia. -/
theorem generalLinearHom_congr_of_mul_inv_mem_ker {w w' : W} (h : w * w'⁻¹ ∈ φ.cocycle.ker)
    (t : GL (Fin n) E) : φ.generalLinearHom (t, w) = φ.generalLinearHom (t, w') := by
  -- The quotient of the two sides is `φ(1, w * w'⁻¹) = 1`.
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  simp only [Prod.inv_mk, Prod.mk_mul_mk, mul_inv_cancel, generalLinearHom_apply,
    CrossedCocycle.mem_ker.1 h, map_one, one_mul]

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

/-- The kernel of the cocycle of the L-homomorphism of `r` is the kernel of `r`. -/
@[simp]
theorem ofContinuousMonoidHom_cocycle_ker (r : W →ₜ* GL (Fin m) E) :
    (ofContinuousMonoidHom n r).cocycle.ker = r.ker := by
  ext w
  rw [CrossedCocycle.mem_ker, ofContinuousMonoidHom_cocycle_apply, EmbeddingLike.map_eq_one_iff]
  exact MonoidHom.mem_ker.symm

@[simp]
theorem generalLinearHom_ofContinuousMonoidHom_apply (r : W →ₜ* GL (Fin m) E)
    (x : GL (Fin n) E × W) :
    (ofContinuousMonoidHom n r).generalLinearHom x = r x.2 := by
  simp [generalLinearHom, ofContinuousMonoidHom]

/-- An L-homomorphism `φ`, followed by the L-homomorphism of `r`, is the L-homomorphism of `r`. -/
@[simp]
theorem ofContinuousMonoidHom_comp (r : W →ₜ* GL (Fin l) E) :
    (ofContinuousMonoidHom m r).comp φ = ofContinuousMonoidHom n r :=
  ofCocycle_comp ..

/-- The L-homomorphism of `r`, followed by an L-homomorphism `ψ`, is the L-homomorphism of
`w ↦ ψ(r(w), w)`. -/
-- Not a simp lemma: for `ψ = ofContinuousMonoidHom m s` it competes with
-- `ofContinuousMonoidHom_comp`.
theorem comp_ofContinuousMonoidHom
    (ψ : LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m))
      (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E l))) (r : W →ₜ* GL (Fin m) E) :
    ψ.comp (ofContinuousMonoidHom n r) =
      ofContinuousMonoidHom n (ψ.generalLinearHom.comp (r.prod (.id W))) :=
  (comp_ofCocycle ..).trans <| LHom.ext (by rw [ofCocycle_hom, ofContinuousMonoidHom_hom]) <|
    CrossedCocycle.ext fun w ↦ (pointsMulEquiv l).injective <| by
      simp [generalLinearHom_apply, -BialgHom.mapDomain_apply]

/-- The pull-back of the L-homomorphism of `r` along `ι : W' → W` is that of `r ∘ ι`. -/
@[simp]
theorem ofContinuousMonoidHom_comap {W' : Type*} [Group W'] [TopologicalSpace W']
    (r : W →ₜ* GL (Fin m) E) (ι : W' →ₜ* W) :
    -- The trivial action of `W` pulls back to the trivial action of `W'` by definition.
    (ofContinuousMonoidHom n r).comap ι = ofContinuousMonoidHom n (r.comp ι) :=
  (ofCocycle_comap ..).trans <| LHom.ext (by rw [ofCocycle_hom, ofContinuousMonoidHom_hom]) <|
    CrossedCocycle.ext fun w ↦ by simp

/-- **Conjugating the L-homomorphism of `r`** by a point `g` of `GL_m` conjugates `r` by the matrix
of `g`. -/
@[simp]
theorem smul_ofContinuousMonoidHom
    [SeparatelyContinuousMul (LGroup (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m)) E)]
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra E m →ₐ[E] E)) (r : W →ₜ* GL (Fin m) E) :
    g • ofContinuousMonoidHom n r = ofContinuousMonoidHom n
      ((ContinuousMonoidHom.ofClass (ContinuousAut.conj (pointsMulEquiv m g))).comp r) :=
  (smul_ofCocycle ..).trans <| LHom.ext (by rw [ofCocycle_hom, ofContinuousMonoidHom_hom]) <|
    CrossedCocycle.ext fun w ↦ (pointsMulEquiv m).injective <| by simp

/-- **The L-homomorphism of `r` is admissible** exactly when every matrix `r(w)` is semisimple. -/
@[simp]
theorem isAdmissible_ofContinuousMonoidHom_iff {E : Type u} [Field E] [CharZero E]
    [TopologicalSpace E] [IsTopologicalRing E] {r : W →ₜ* GL (Fin m) E} :
    (ofContinuousMonoidHom n r).IsAdmissible ↔
      ∀ w, Module.End.IsSemisimple (r w).val.mulVecLin := by
  refine isAdmissible_iff.trans <| forall_congr' fun w ↦ ?_
  rw [LGroup.isSemisimple_iff_of_map_right_eq_one (one_apply _), pointHom_inr,
    GeneralLinear.isSemisimplePoint_iff_isSemisimple_toLin', ofContinuousMonoidHom_cocycle_apply]
  simp [GeneralLinear.pointsMulEquiv_symm_apply]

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
theorem det_generalLinearHom_determinantZPow_apply (k : ℤ) (x : GL (Fin n) E × W) :
    GeneralLinearGroup.det ((determinantZPow E W n k).generalLinearHom x) =
      GeneralLinearGroup.det x.1 ^ k := by
  rw [generalLinearHom_apply, determinantZPow_hom, determinantZPow_cocycle,
    CommHopfAlgCat.hom_ofHom, map_mul,
    GeneralLinear.det_pointsMulEquiv_mapDomain_coordinateBialgHomOfGroupLike,
    GroupLike.characterValue_zpow, GeneralLinear.characterValue_determinantGroupLike,
    MulEquiv.apply_symm_apply]
  simp

omit [IsTopologicalRing E] in
/-- The first power of the determinant of `GL₁` is the identity. -/
@[simp]
theorem determinantZPow_one_one :
    determinantZPow E W 1 1 = LHom.id (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E 1)) :=
  LHom.ext (_root_.CommHopfAlgCat.hom_ext (by
      rw [determinantZPow_hom, zpow_one, id_hom, _root_.CommHopfAlgCat.hom_ofHom,
        GeneralLinear.coordinateBialgHomOfGroupLike_determinantGroupLike]
      ext x
      simp)) <| by
    rw [determinantZPow_cocycle, id_cocycle]

/-- **Powers of powers of the determinant**: `det ^ k`, followed by the power map `x ↦ x ^ j` of
`GL₁`, is `det ^ (k * j)`. -/
@[simp]
theorem determinantZPow_comp_determinantZPow (j k : ℤ) :
    (determinantZPow E W 1 j).comp (determinantZPow E W n k) = determinantZPow E W n (k * j) := by
  simp only [determinantZPow, ofEquivariant_comp_ofEquivariant, ← CommHopfAlgCat.ofHom_comp,
    GeneralLinear.comp_coordinateBialgHomOfGroupLike, map_zpow,
    GeneralLinear.mapGroupLike_coordinateBialgHomOfGroupLike, _root_.zpow_mul]

omit [IsTopologicalRing E] in
/-- The pull-back of `det ^ k` along `ι : W' → W` is `det ^ k`. -/
@[simp]
theorem determinantZPow_comap {W' : Type*} [Group W'] [TopologicalSpace W'] (k : ℤ)
    (ι : W' →ₜ* W) :
    -- The trivial action of `W` pulls back to the trivial action of `W'` by definition.
    (determinantZPow E W n k).comap ι = determinantZPow E W' n k :=
  ofEquivariant_comap ..

/-- Conjugation by a point of `GL₁` fixes `det ^ k`. -/
@[simp]
theorem smul_determinantZPow
    [SeparatelyContinuousMul (LGroup (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E 1)) E)]
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra E 1 →ₐ[E] E)) (k : ℤ) :
    g • determinantZPow E W n k = determinantZPow E W n k :=
  LHom.ext (by rw [smul_hom, CommHopfAlgCat.smul_hom_of_isCocomm]) <|
    CrossedCocycle.ext fun w ↦ by simp [smul_cocycle]

omit [IsTopologicalRing E] in
/-- **Every L-homomorphism from `GL_n` to `GL₁` is a power of the determinant on `GL_n`**: over a
domain its homomorphism of affine groups is that of `det ^ k`, for an integer `k`. -/
theorem exists_hom_eq_hom_determinantZPow [IsDomain E]
    (φ : LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))
      (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E 1))) :
    ∃ k : ℤ, φ.hom = (determinantZPow E W n k).hom := by
  obtain ⟨k, hk⟩ := GeneralLinear.exists_eq_determinantGroupLike_zpow
    (φ.hom.hom.mapGroupLike (GeneralLinear.determinantGroupLike E 1))
  refine ⟨k, _root_.CommHopfAlgCat.hom_ext ?_⟩
  rw [determinantZPow_hom, ← hk, GeneralLinear.coordinateBialgHomOfGroupLike_mapGroupLike,
    _root_.CommHopfAlgCat.hom_ofHom]

/-- **The determinant of an L-homomorphism from the L-group of `GL_n` to that of `GL_m`**: over a
domain it is `(t, w) ↦ det(t) ^ k χ(w)`, for an integer `k` and the character `χ(w) = det φ(1, w)`
of `W`, which is `detCharacter φ`. For `m = 1` this describes all L-homomorphisms to the L-group of
`GL₁` on points. -/
theorem exists_det_generalLinearHom_eq [IsDomain E]
    (φ : LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))
      (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m))) :
    ∃ k : ℤ, ∀ t w, GeneralLinearGroup.det (φ.generalLinearHom (t, w)) =
      GeneralLinearGroup.det t ^ k * φ.detCharacter w := by
  obtain ⟨k, hk⟩ := GeneralLinear.exists_eq_determinantGroupLike_zpow
    (φ.hom.hom.mapGroupLike (GeneralLinear.determinantGroupLike E m))
  refine ⟨k, fun t w ↦ ?_⟩
  have h : GeneralLinearGroup.det (φ.generalLinearHom (t, 1)) = GeneralLinearGroup.det t ^ k := by
    rw [generalLinearHom_mk_one, GeneralLinear.matrixHom_apply,
      ← GeneralLinear.characterValue_determinantGroupLike, GroupLike.characterValue_mapDomain, hk,
      GroupLike.characterValue_zpow, GeneralLinear.characterValue_determinantGroupLike,
      MulEquiv.apply_symm_apply]
  rw [detCharacter_apply, ← h, ← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-! ### Powers of the determinant on the diagonal -/

variable (E W) in
/-- **The L-homomorphism `x ↦ diag(x ^ k₀, …, x ^ kₙ₋₁)`** from the L-group of `GL₁` to the L-group
of `GL_n`. If all `k i` are `1`, it is the inclusion of the scalar matrices. -/
def diagonalZPow (k : Fin n → ℤ) :
    LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E 1))
      (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n)) :=
  ofEquivariant (CommHopfAlgCat.ofHom
    (GeneralLinear.coordinateBialgHomOfDiagonal E fun i ↦
      GeneralLinear.determinantGroupLike E 1 ^ k i))
    (by simp)

omit [IsTopologicalRing E] in
@[simp]
theorem diagonalZPow_hom (k : Fin n → ℤ) :
    (diagonalZPow E W k).hom = CommHopfAlgCat.ofHom
      (GeneralLinear.coordinateBialgHomOfDiagonal E fun i ↦
        GeneralLinear.determinantGroupLike E 1 ^ k i) :=
  ofEquivariant_hom ..

omit [IsTopologicalRing E] in
@[simp]
theorem diagonalZPow_cocycle (k : Fin n → ℤ) : (diagonalZPow E W k).cocycle = 1 :=
  ofEquivariant_cocycle ..

/-- **The L-homomorphism `x ↦ diag(x ^ k₀, …, x ^ kₙ₋₁)` on points**, where the point `x` of `GL₁`
is written as a determinant. -/
@[simp]
theorem generalLinearHom_diagonalZPow_apply (k : Fin n → ℤ) (x : GL (Fin 1) E × W) :
    (diagonalZPow E W k).generalLinearHom x =
      GeneralLinearGroup.diagonal fun i ↦ GeneralLinearGroup.det x.1 ^ k i := by
  rw [generalLinearHom_apply, diagonalZPow_hom, diagonalZPow_cocycle, CommHopfAlgCat.hom_ofHom,
    GeneralLinear.pointsMulEquiv_mapDomain_coordinateBialgHomOfDiagonal]
  simp

/-- For `k = 1` the L-homomorphism `diagonalZPow` is the inclusion of the scalar matrices on
points. -/
theorem generalLinearHom_diagonalZPow_one_apply (x : GL (Fin 1) E × W) :
    (diagonalZPow E W (1 : Fin n → ℤ)).generalLinearHom x =
      GeneralLinearGroup.scalar (Fin n) (GeneralLinearGroup.det x.1) := by
  ext i j
  simp [diagonal_apply]

omit [IsTopologicalRing E] in
/-- For `n = 1` the L-homomorphism `diagonalZPow` is a power map of `GL₁`. -/
-- Not a simp lemma: it would keep `generalLinearHom_diagonalZPow_apply` from applying for `n = 1`.
theorem diagonalZPow_fin_one (k : Fin 1 → ℤ) :
    diagonalZPow E W k = determinantZPow E W 1 (k 0) :=
  LHom.ext (by
    rw [diagonalZPow_hom, determinantZPow_hom,
      GeneralLinear.coordinateBialgHomOfDiagonal_fin_one]) (by simp)

omit [IsTopologicalRing E] in
/-- The pull-back of `x ↦ diag(x ^ k₀, …, x ^ kₙ₋₁)` along `ι : W' → W` is the same map. -/
@[simp]
theorem diagonalZPow_comap {W' : Type*} [Group W'] [TopologicalSpace W'] (k : Fin n → ℤ)
    (ι : W' →ₜ* W) :
    -- The trivial action of `W` pulls back to the trivial action of `W'` by definition.
    (diagonalZPow E W k).comap ι = diagonalZPow E W' k :=
  ofEquivariant_comap ..

/-- The map `x ↦ diag(x ^ k₀, …, x ^ kₙ₋₁)`, followed by `det ^ j`, is the power map with exponent
`(∑ i, k i) * j`. -/
@[simp]
theorem determinantZPow_comp_diagonalZPow (j : ℤ) (k : Fin n → ℤ) :
    (determinantZPow E W n j).comp (diagonalZPow E W k) =
      determinantZPow E W 1 ((∑ i, k i) * j) := by
  simp only [determinantZPow, diagonalZPow, ofEquivariant_comp_ofEquivariant,
    ← CommHopfAlgCat.ofHom_comp, GeneralLinear.comp_coordinateBialgHomOfGroupLike, map_zpow,
    GeneralLinear.mapGroupLike_coordinateBialgHomOfDiagonal, _root_.zpow_mul,
    Finset.prod_zpow_eq_zpow_sum]

/-- The power map with exponent `j`, followed by `x ↦ diag(x ^ k₀, …, x ^ kₙ₋₁)`, has the
exponents `j * k i`. -/
@[simp]
theorem diagonalZPow_comp_determinantZPow (j : ℤ) (k : Fin n → ℤ) :
    (diagonalZPow E W k).comp (determinantZPow E W 1 j) =
      diagonalZPow E W fun i ↦ j * k i := by
  simp only [determinantZPow, diagonalZPow, ofEquivariant_comp_ofEquivariant,
    ← CommHopfAlgCat.ofHom_comp, GeneralLinear.comp_coordinateBialgHomOfDiagonal, map_zpow,
    GeneralLinear.mapGroupLike_coordinateBialgHomOfGroupLike, _root_.zpow_mul]

end TauCeti.Langlands.LHom
