/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Product.StandardRepresentation
public import TauCeti.RepresentationTheory.Langlands.LHom.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.LHom.Product.Basic

/-!
# Direct sums and tensor products of L-homomorphisms to general linear groups

The L-group of a finite product `∏ i, GL_{n i}` is `(∏ i, GL_{n i}(E)) × W`
(`TauCeti.Langlands.LGroup.piGeneralLinearContinuousMulEquiv`), so the point homomorphism of an
L-homomorphism `β` from it to the L-group of `GL_m` has the form `(t, w) ↦ (β(t, w), w)` for a
continuous homomorphism `(∏ i, GL_{n i}(E)) × W → GL_m(E)`, the matrix part of `β`.

The basic examples are the direct sum and the tensor product of the standard representations of the
factors, with matrix parts `(t, w) ↦ ⨁ i, t i` and `(t, w) ↦ ⨂ i, t i`. Composed with the product
`(φ i)ᵢ` of L-homomorphisms `φ i` from one L-group to the L-groups of the `GL_{n i}`
(`TauCeti.Langlands.LHom.pi`) they give the direct sum and the tensor product of the `φ i`. For two
factors of sizes `2, 2` and `2, 3` the tensor product is the L-homomorphism of the functorial
products `GL₂ × GL₂ → GL₄` and `GL₂ × GL₃ → GL₆`.

## Main definitions

* `TauCeti.Langlands.LHom.piGeneralLinearHom`: the matrix part of an L-homomorphism from the L-group
  of `∏ i, GL_{n i}` to the L-group of `GL_m`.
* `TauCeti.Langlands.LHom.blockDiagonal`, `TauCeti.Langlands.LHom.kroneckerPi`: the direct sum and
  the tensor product.

## Main results

* `TauCeti.Langlands.LHom.generalLinearHom_comp_pi_apply`: the matrix part of `β ∘ (φ i)ᵢ` is
  `(t, w) ↦ β((φ i (t, w))ᵢ, w)`.
* `TauCeti.Langlands.LHom.piGeneralLinearHom_apply_of_cocycle_eq`: the matrix part of the
  restriction of `β` along `W' → W`.
* `TauCeti.Langlands.LHom.IsAdmissible.isSemisimple_piGeneralLinearHom`: the matrix part of an
  admissible L-homomorphism takes tuples of semisimple matrices to semisimple matrices.
* `TauCeti.Langlands.LHom.piGeneralLinearHom_blockDiagonal_apply`,
  `TauCeti.Langlands.LHom.piGeneralLinearHom_kroneckerPi_apply`: the matrix parts of the direct sum
  and the tensor product are the block diagonal matrix and the Kronecker product.
* `TauCeti.Langlands.LHom.isAdmissible_blockDiagonal`,
  `TauCeti.Langlands.LHom.isAdmissible_kroneckerPi`: both are admissible.
* `TauCeti.Langlands.LHom.blockDiagonal_comp_pi_comap`,
  `TauCeti.Langlands.LHom.kroneckerPi_comp_pi_comap`: direct sums and tensor products of
  L-homomorphisms are compatible with pull-back along `W' → W`.

## References

* A. Borel, *Automorphic L-functions*, §§2 and 15.1.
* D. Ramakrishnan, *Modularity of the Rankin–Selberg L-series, and multiplicity one for SL(2)*, for
  `GL₂ × GL₂ → GL₄`.
* H. H. Kim, F. Shahidi, *Functorial products for GL₂ × GL₃ and the symmetric cube for GL₂*.
-/

public section

noncomputable section

open CategoryTheory Matrix SemidirectProduct TauCeti.CommHopfAlgCat WithConv _root_.CommHopfAlgCat
open TauCeti.GeneralLinear (coordinateHopfAlgebra matrixTuplePoint pointsMulEquiv)

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E]
  {W : Type*} [Group W] [TopologicalSpace W] {ι : Type*} {n : ι → ℕ} {l m k : ℕ}

section MatrixPart

variable [IsTopologicalRing E] [Finite ι]

/-- **The matrix part of an L-homomorphism from the L-group of `∏ i, GL_{n i}` to the L-group of
`GL_m`**: the continuous homomorphism `(t, w) ↦ β(t, w)` from `(∏ i, GL_{n i}(E)) × W` to `GL_m(E)`
for which the point homomorphism of `β` is `(t, w) ↦ (β(t, w), w)`. -/
def piGeneralLinearHom
    (β : LHom (piAction.{u, u} fun i ↦ (1 : W →* Aut (coordinateHopfAlgebra E (n i))))
      (1 : W →* Aut (coordinateHopfAlgebra E m))) :
    (∀ i, GL (Fin (n i)) E) × W →ₜ* GL (Fin m) E :=
  (ContinuousMonoidHom.fst _ W).comp <|
    (LGroup.generalLinearContinuousMulEquiv rfl E).toContinuousMonoidHom.comp <|
      β.pointHom.comp
        (LGroup.piGeneralLinearContinuousMulEquiv (fun _ ↦ rfl) E).symm.toContinuousMonoidHom

variable (β : LHom (piAction.{u, u} fun i ↦ (1 : W →* Aut (coordinateHopfAlgebra E (n i))))
  (1 : W →* Aut (coordinateHopfAlgebra E m)))

/-- **The point homomorphism of an L-homomorphism from the L-group of `∏ i, GL_{n i}`** is
`(t, w) ↦ (β(t, w), w)`. -/
theorem generalLinearContinuousMulEquiv_pointHom_eq_piGeneralLinearHom
    (x : LGroup (piAction.{u, u} fun i ↦ (1 : W →* Aut (coordinateHopfAlgebra E (n i)))) E) :
    LGroup.generalLinearContinuousMulEquiv rfl E (β.pointHom x) =
      (β.piGeneralLinearHom (LGroup.piGeneralLinearContinuousMulEquiv (fun _ ↦ rfl) E x),
        x.right) := by
  simp [piGeneralLinearHom, -LGroup.piGeneralLinearContinuousMulEquiv_apply]

/-- The matrix part in terms of the homomorphism of affine groups and the cocycle. -/
theorem piGeneralLinearHom_apply (x : (∀ i, GL (Fin (n i)) E) × W) :
    β.piGeneralLinearHom x =
      pointsMulEquiv m (BialgHom.mapDomain β.hom.hom (matrixTuplePoint x.1)) *
        pointsMulEquiv m (β.cocycle x.2) := by
  have h : ((LGroup.piGeneralLinearContinuousMulEquiv (W := W) (R := E) (n := n)
      (fun _ ↦ rfl) E).symm x).left = matrixTuplePoint x.1 :=
    GeneralLinear.eq_matrixTuplePoint fun i ↦ by
      rw [← LGroup.piProj_left, LGroup.piProj_piGeneralLinearContinuousMulEquiv_symm]
      simp
  simp [piGeneralLinearHom, h, -BialgHom.mapDomain_apply]

/-- The matrix part of the projection to the L-group of `GL_{n i}` is `(t, w) ↦ t i`. -/
@[simp]
theorem piGeneralLinearHom_piProj_apply (i : ι) (x : (∀ i, GL (Fin (n i)) E) × W) :
    (piProj (fun i ↦ (1 : W →* Aut (coordinateHopfAlgebra E (n i)))) i).piGeneralLinearHom x =
      x.1 i := by
  simp [piGeneralLinearHom]

/-- The matrix part of the composite with an L-homomorphism `ψ` between general linear groups. -/
@[simp]
theorem piGeneralLinearHom_comp_apply
    (ψ : LHom (1 : W →* Aut (coordinateHopfAlgebra E m)) (1 : W →* Aut (coordinateHopfAlgebra E l)))
    (x : (∀ i, GL (Fin (n i)) E) × W) :
    (ψ.comp β).piGeneralLinearHom x = ψ.generalLinearHom (β.piGeneralLinearHom x, x.2) := by
  simp [piGeneralLinearHom_apply, generalLinearHom_apply, BialgHom.mapDomain_comp, mul_assoc,
    -BialgHom.mapDomain_apply]

/-- Conjugating an L-homomorphism by a point of `GL_m` conjugates its matrix part. -/
@[simp]
theorem piGeneralLinearHom_smul_apply
    [SeparatelyContinuousMul (LGroup (1 : W →* Aut (coordinateHopfAlgebra E m)) E)]
    (g : WithConv (coordinateHopfAlgebra E m →ₐ[E] E)) (x : (∀ i, GL (Fin (n i)) E) × W) :
    (g • β).piGeneralLinearHom x =
      pointsMulEquiv m g * β.piGeneralLinearHom x * (pointsMulEquiv m g)⁻¹ := by
  simp [piGeneralLinearHom]

/-- **Matrix parts and pull-back.** Let `β'` be the restriction of `β` along `κ : W' → W`, that is,
the L-homomorphism given by the same homomorphism of affine groups and the restricted cocycle. Its
matrix part is `(t, w) ↦ β(t, κ(w))`. As in `comp_pi_comap`, the L-homomorphism `β'` cannot be
replaced by `β.comap κ`. -/
theorem piGeneralLinearHom_apply_of_cocycle_eq {W' : Type*} [Group W'] [TopologicalSpace W']
    (κ : W' → W)
    {β' : LHom (piAction.{u, u} fun i ↦ (1 : W' →* Aut (coordinateHopfAlgebra E (n i))))
      (1 : W' →* Aut (coordinateHopfAlgebra E m))}
    (hhom : β'.hom = β.hom) (hcocycle : ∀ w, β'.cocycle w = β.cocycle (κ w))
    (x : (∀ i, GL (Fin (n i)) E) × W') :
    β'.piGeneralLinearHom x = β.piGeneralLinearHom (x.1, κ x.2) := by
  rw [piGeneralLinearHom_apply, piGeneralLinearHom_apply, hhom, hcocycle]

/-- **The matrix part of `β ∘ (φ i)ᵢ`** is `(t, w) ↦ β((φ i (t, w))ᵢ, w)`. -/
@[simp]
theorem generalLinearHom_comp_pi_apply
    (φ : ∀ i, LHom (1 : W →* Aut (coordinateHopfAlgebra E k))
      (1 : W →* Aut (coordinateHopfAlgebra E (n i)))) (x : GL (Fin k) E × W) :
    (β.comp (pi φ)).generalLinearHom x =
      β.piGeneralLinearHom (fun i ↦ (φ i).generalLinearHom x, x.2) := by
  have h : BialgHom.mapDomain (pi φ).hom.hom ((pointsMulEquiv k).symm x.1) * (pi φ).cocycle x.2 =
      matrixTuplePoint fun i ↦ (φ i).generalLinearHom x :=
    GeneralLinear.eq_matrixTuplePoint fun i ↦ by
      simpa [generalLinearHom_apply, -BialgHom.mapDomain_apply, -pi_hom] using
        congr($(piProj_pointHom_pi φ ⟨(pointsMulEquiv k).symm x.1, x.2⟩ i).left)
  rw [generalLinearHom_apply, piGeneralLinearHom_apply, ← h]
  simp [BialgHom.mapDomain_comp, mul_assoc, -BialgHom.mapDomain_apply, -pi_hom]

/-- **Admissible L-homomorphisms from products of general linear groups preserve semisimple
matrices**: if all `t i` are semisimple, then so is `β(t, w)` for every `w`. -/
theorem IsAdmissible.isSemisimple_piGeneralLinearHom {E : Type u} [Field E] [CharZero E]
    [TopologicalSpace E] [IsTopologicalRing E]
    {β : LHom (piAction.{u, u} fun i ↦ (1 : W →* Aut (coordinateHopfAlgebra E (n i))))
      (1 : W →* Aut (coordinateHopfAlgebra E m))} (hβ : β.IsAdmissible)
    {x : (∀ i, GL (Fin (n i)) E) × W}
    (hx : ∀ i, Module.End.IsSemisimple (x.1 i).val.mulVecLin) :
    Module.End.IsSemisimple (β.piGeneralLinearHom x).val.mulVecLin := by
  have h := hβ.isSemisimple_pointHom
    (x := (LGroup.piGeneralLinearContinuousMulEquiv (fun _ ↦ rfl) E).symm x) <|
    LGroup.isSemisimple_iff_forall_piProj.2 fun i ↦ by
      rw [LGroup.piProj_piGeneralLinearContinuousMulEquiv_symm,
        LGroup.isSemisimple_iff_toGeneralLinear rfl]
      simpa [LGroup.toGeneralLinear_apply] using hx i
  rwa [LGroup.isSemisimple_iff_toGeneralLinear rfl, ← LGroup.fst_generalLinearContinuousMulEquiv,
    generalLinearContinuousMulEquiv_pointHom_eq_piGeneralLinearHom,
    ContinuousMulEquiv.apply_symm_apply] at h

end MatrixPart

/-! ### Direct sums and tensor products -/

section Forms

variable [Fintype ι] [DecidableEq ι]

variable (E W) in
/-- **The direct sum of the standard representations of the factors of `∏ i, GL_{n i}`**, as an
L-homomorphism to the L-group of `GL_m` for `m = ∑ i, n i`. The bijection `e` lists the basis. -/
def blockDiagonal (e : (Σ i, Fin (n i)) ≃ Fin m) :
    LHom (piAction.{u, u} fun i ↦ (1 : W →* Aut (coordinateHopfAlgebra E (n i))))
      (1 : W →* Aut (coordinateHopfAlgebra E m)) :=
  ofEquivariant (CommHopfAlgCat.ofHom (GeneralLinear.blockDiagonalBialgHom e)) fun w ↦ by simp

variable (E W) in
/-- **The tensor product of the standard representations of the factors of `∏ i, GL_{n i}`**, as an
L-homomorphism to the L-group of `GL_m` for `m = ∏ i, n i`. The bijection `e` lists the basis. -/
def kroneckerPi (e : (∀ i, Fin (n i)) ≃ Fin m) :
    LHom (piAction.{u, u} fun i ↦ (1 : W →* Aut (coordinateHopfAlgebra E (n i))))
      (1 : W →* Aut (coordinateHopfAlgebra E m)) :=
  ofEquivariant (CommHopfAlgCat.ofHom (GeneralLinear.kroneckerPiBialgHom e)) fun w ↦ by simp

@[simp]
theorem blockDiagonal_hom (e : (Σ i, Fin (n i)) ≃ Fin m) :
    (blockDiagonal E W e).hom = CommHopfAlgCat.ofHom (GeneralLinear.blockDiagonalBialgHom e) :=
  ofEquivariant_hom ..

@[simp]
theorem blockDiagonal_cocycle (e : (Σ i, Fin (n i)) ≃ Fin m) :
    (blockDiagonal E W e).cocycle = 1 :=
  ofEquivariant_cocycle ..

@[simp]
theorem kroneckerPi_hom (e : (∀ i, Fin (n i)) ≃ Fin m) :
    (kroneckerPi E W e).hom = CommHopfAlgCat.ofHom (GeneralLinear.kroneckerPiBialgHom e) :=
  ofEquivariant_hom ..

@[simp]
theorem kroneckerPi_cocycle (e : (∀ i, Fin (n i)) ≃ Fin m) : (kroneckerPi E W e).cocycle = 1 :=
  ofEquivariant_cocycle ..

variable [IsTopologicalRing E]

/-- **The matrix part of the direct sum** is the block diagonal matrix. -/
@[simp]
theorem piGeneralLinearHom_blockDiagonal_apply (e : (Σ i, Fin (n i)) ≃ Fin m)
    (x : (∀ i, GL (Fin (n i)) E) × W) :
    (blockDiagonal E W e).piGeneralLinearHom x =
      e.reindexGL E (blockDiagonal'GL E (fun i ↦ Fin (n i)) x.1) := by
  rw [piGeneralLinearHom_apply, blockDiagonal_hom, blockDiagonal_cocycle,
    _root_.CommHopfAlgCat.hom_ofHom, GeneralLinear.pointsMulEquiv_mapDomain_blockDiagonalBialgHom]
  simp [-BialgHom.mapDomain_apply]

/-- **The matrix part of the tensor product** is the Kronecker product. -/
@[simp]
theorem piGeneralLinearHom_kroneckerPi_apply (e : (∀ i, Fin (n i)) ≃ Fin m)
    (x : (∀ i, GL (Fin (n i)) E) × W) :
    (kroneckerPi E W e).piGeneralLinearHom x =
      e.reindexGL E (GeneralLinearGroup.kroneckerPiHom E (fun i ↦ Fin (n i)) x.1) := by
  rw [piGeneralLinearHom_apply, kroneckerPi_hom, kroneckerPi_cocycle,
    _root_.CommHopfAlgCat.hom_ofHom, GeneralLinear.pointsMulEquiv_mapDomain_kroneckerPiBialgHom]
  simp [-BialgHom.mapDomain_apply]

/-- The pull-back of the direct sum of the L-homomorphisms `φ i` along `κ : W' → W` is the direct
sum of their pull-backs. -/
theorem blockDiagonal_comp_pi_comap {A : _root_.CommHopfAlgCat.{u} E} {σ : W →* Aut A}
    {W' : Type*} [Group W'] [TopologicalSpace W'] (e : (Σ i, Fin (n i)) ≃ Fin m)
    (φ : ∀ i, LHom σ (1 : W →* Aut (coordinateHopfAlgebra E (n i)))) (κ : W' →ₜ* W) :
    -- The trivial action of `W` pulls back to the trivial action of `W'` by definition.
    ((blockDiagonal E W e).comp (pi φ)).comap κ =
      (blockDiagonal E W' e).comp (pi fun i ↦ (φ i).comap κ) :=
  comp_pi_comap φ κ (by simp) fun w ↦ by simp

/-- The pull-back of the tensor product of the L-homomorphisms `φ i` along `κ : W' → W` is the
tensor product of their pull-backs. -/
theorem kroneckerPi_comp_pi_comap {A : _root_.CommHopfAlgCat.{u} E} {σ : W →* Aut A}
    {W' : Type*} [Group W'] [TopologicalSpace W'] (e : (∀ i, Fin (n i)) ≃ Fin m)
    (φ : ∀ i, LHom σ (1 : W →* Aut (coordinateHopfAlgebra E (n i)))) (κ : W' →ₜ* W) :
    -- The trivial action of `W` pulls back to the trivial action of `W'` by definition.
    ((kroneckerPi E W e).comp (pi φ)).comap κ =
      (kroneckerPi E W' e).comp (pi fun i ↦ (φ i).comap κ) :=
  comp_pi_comap φ κ (by simp) fun w ↦ by simp

end Forms

section Admissible

variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalSemiring E] [CharZero E]
  [Fintype ι] [DecidableEq ι]

/-- The direct sum is an admissible L-homomorphism. -/
@[simp]
theorem isAdmissible_blockDiagonal (e : (Σ i, Fin (n i)) ≃ Fin m) :
    (blockDiagonal E W e).IsAdmissible :=
  isAdmissible_ofEquivariant ..

/-- The tensor product is an admissible L-homomorphism. -/
@[simp]
theorem isAdmissible_kroneckerPi (e : (∀ i, Fin (n i)) ≃ Fin m) :
    (kroneckerPi E W e).IsAdmissible :=
  isAdmissible_ofEquivariant ..

end Admissible

end TauCeti.Langlands.LHom
