/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Grading
public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Centralizer
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Adjoint.Points
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Root.Differential
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Sl2
import TauCeti.LinearAlgebra.SymmetricAlgebra.Translation

/-!
# The nilpotent element of an Arthur homomorphism

Let `ψ` be an Arthur homomorphism with values in an affine group `G` over `k`. The differential of
its restriction to `SL₂` is a homomorphism `sl₂ → Lie(G)`
(`TauCeti.Langlands.ArthurHom.differential`). The image of the raising matrix is the *nilpotent
element* `N_ψ` of `ψ` (`TauCeti.Langlands.ArthurHom.nilpotent`), and the image of `diag(1, -1)` is
its *neutral element* (`TauCeti.Langlands.ArthurHom.neutral`).

Conjugating `ψ` by a point `g` replaces `N_ψ` by `Ad(g) N_ψ`, so the adjoint orbit of `N_ψ` is an
invariant of the conjugacy class of `ψ`, and `N_ψ` is fixed by the image of `W`. It acts
nilpotently on finitely generated representations. Over a field of characteristic zero it vanishes
exactly when `ψ` is trivial on `SL₂`, and `ψ` is determined by its restriction to `W` together with
its differential, or with its neutral element and `N_ψ`. If moreover `G` is of finite type, then
every `sl₂`-triple in `Lie(G)` whose first two elements are fixed by the image of `φ : W → G(k)`
comes from an Arthur homomorphism that restricts to `φ`.

## Main definitions

* `TauCeti.Langlands.ArthurHom.differential`, `TauCeti.Langlands.ArthurHom.nilpotent`,
  `TauCeti.Langlands.ArthurHom.neutral`.
* `TauCeti.Langlands.ArthurHom.ofSl2Triple`: the Arthur homomorphism of an `sl₂`-triple centralized
  by the image of `W`.

## Main results

* `TauCeti.Langlands.ArthurHom.nilpotent_smul`,
  `TauCeti.Langlands.ArthurHom.adDerivationLieEquiv_weil_nilpotent`: equivariance, and
  invariance under the image of `W`.
* `TauCeti.Langlands.ArthurHom.adDerivationLieEquiv_pointsHom_cocharacter_nilpotent`: the value at
  `u` of the cocharacter of `ψ` scales `N_ψ` by `u ^ 2`.
* `TauCeti.Langlands.ArthurHom.isNilpotent_comoduleDifferential_nilpotent`: `N_ψ` acts
  nilpotently on finitely generated representations.
* `TauCeti.Langlands.ArthurHom.exists_iterate_leftInvariantDerivation_nilpotent_eq_zero`: the
  left-invariant derivation of `N_ψ` is locally nilpotent, over any commutative ring.
* `TauCeti.Langlands.ArthurHom.cocharacter_eq_of_neutral_eq`: over a field of characteristic zero,
  the neutral element determines the cocharacter.
* `TauCeti.Langlands.ArthurHom.nilpotent_eq_zero_iff`: `N_ψ = 0` exactly when `ψ` is trivial on
  `SL₂`.
* `TauCeti.Langlands.ArthurHom.ext_differential`: `ψ` is determined by its restriction to `W` and
  its differential.
* `TauCeti.Langlands.ArthurHom.ext_neutral_nilpotent`: `ψ` is determined by its restriction to `W`,
  its neutral element and `N_ψ`.
* `TauCeti.Langlands.ArthurHom.eq_ofSl2Triple_iff`: if `G` is of finite type, `ψ` is the Arthur
  homomorphism of `φ` and `(h, e, f)` exactly when it restricts to `φ` and has neutral element `h`
  and nilpotent element `e`.
* `TauCeti.Langlands.ArthurHom.cocharacterWeightSpace_cocharacter_eq_eigenspace`: the weight spaces
  of the cocharacter of `ψ` are the eigenspaces of the neutral element.
* `TauCeti.Langlands.ArthurHom.isMonodromyGrading_comoduleDifferential_nilpotent`: the weight spaces
  of the cocharacter of `ψ` are a monodromy grading of its nilpotent element.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §1.2.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Chapter 3.
-/

public section

open CategoryTheory LieAlgebra TauCeti.Cocharacter WithConv
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Langlands.ArthurHom

universe u

section CommRing

variable {W : Type*} [Monoid W] {k : Type u} [CommRing k] {H H' : CommHopfAlgCat.{u} k}

/-- The differential `sl₂ → Lie(G)` of the restriction of an Arthur homomorphism to `SL₂`. -/
noncomputable def differential (ψ : ArthurHom W H) :
    SpecialLinear.sl (Fin 2) k →ₗ⁅k⁆ Derivation k H (Bialgebra.CounitAlgebra k H k) :=
  (derivationCompLieHom (B := k) ψ.sl2.hom).comp
    (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm.toLieHom

/-- The differential is precomposition of tangent vectors with the map on coordinates. -/
theorem differential_apply (ψ : ArthurHom W H) (A : SpecialLinear.sl (Fin 2) k) :
    ψ.differential A = derivationComp (B := k) ψ.sl2.hom
      ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm A) := by
  rw [differential, LieHom.comp_apply, LieEquiv.coe_toLieHom, derivationCompLieHom_apply]

/-- Conjugation by `g` changes the differential by `Ad(g)`. -/
@[simp]
theorem differential_smul_apply (g : WithConv (H →ₐ[k] k)) (ψ : ArthurHom W H)
    (A : SpecialLinear.sl (Fin 2) k) :
    (g • ψ).differential A =
      Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k g)
        (ψ.differential A) := by
  rw [differential_apply, differential_apply, sl2_smul, CommHopfAlgCat.Hom.derivationComp_smul,
    Derivation.mapValue_ofId_eq_pointInCounitAlgebra]

/-- The image of `W` fixes the image of the differential. -/
-- Match the adjoint action before `Derivation.adDerivationLieEquiv_apply` unfolds it.
@[simp↓]
theorem adDerivationLieEquiv_weil_differential_apply (ψ : ArthurHom W H) (w : W)
    (A : SpecialLinear.sl (Fin 2) k) :
    Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k (ψ.weil w))
      (ψ.differential A) = ψ.differential A := by
  rw [differential_apply, ← Derivation.mapValue_ofId_eq_pointInCounitAlgebra,
    ← CommHopfAlgCat.Hom.derivationComp_smul, ψ.weil_smul_sl2]

/-- The differential of the composite with a homomorphism of affine groups. -/
@[simp]
theorem differential_map_apply (f : H' ⟶ H) (ψ : ArthurHom W H) (A : SpecialLinear.sl (Fin 2) k) :
    (ψ.map f).differential A = derivationComp (B := k) f.hom (ψ.differential A) := by
  rw [differential_apply, differential_apply, sl2_map, CommHopfAlgCat.hom_comp,
    derivationComp_comp, LinearMap.comp_apply]

/-- Restriction along `W' → W` does not change the differential. -/
@[simp]
theorem differential_comp {W' : Type*} [Monoid W'] (ψ : ArthurHom W H) (f : W' →* W) :
    (ψ.comp f).differential = ψ.differential := by
  rw [differential, differential, sl2_comp]

/-- A central twist does not change the differential. -/
@[simp]
theorem differential_centralTwist (ψ : ArthurHom W H) (z : W →* HopfAlgebra.center k H k) :
    (ψ.centralTwist z).differential = ψ.differential := by
  rw [differential, differential, sl2_centralTwist]

/-- An Arthur homomorphism trivial on `SL₂` has zero differential. -/
@[simp]
theorem differential_ofWeil (φ : W →* WithConv (H →ₐ[k] k)) :
    (ofWeil φ).differential = 0 := by
  refine LieHom.ext fun A ↦ ?_
  rw [differential_apply, sl2_ofWeil, CommHopfAlgCat.hom_ofHom,
    derivationComp_unitBialgHom_comp_counitBialgHom, LinearMap.zero_apply, zero_apply]

/-- The differential of the Arthur homomorphism of `s : SL₂ → G` is the differential of `s`. -/
@[simp]
theorem differential_ofSl2_apply (s : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2)
    (A : SpecialLinear.sl (Fin 2) k) :
    (ofSl2 W s).differential A = derivationComp (B := k) s.hom
      ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm A) := by
  rw [differential_apply, sl2_ofSl2]

/-- The *nilpotent element* `N_ψ` of an Arthur homomorphism: the image in `Lie(G)` of the raising
matrix of `sl₂`. -/
noncomputable def nilpotent (ψ : ArthurHom W H) :
    Derivation k H (Bialgebra.CounitAlgebra k H k) :=
  ψ.differential (SpecialLinear.single 0 1 zero_ne_one 1)

/-- The nilpotent element is the image of the raising matrix. -/
theorem nilpotent_def (ψ : ArthurHom W H) :
    ψ.nilpotent = ψ.differential (SpecialLinear.single 0 1 zero_ne_one 1) :=
  (rfl)

/-- The *neutral element* of an Arthur homomorphism: the image in `Lie(G)` of `diag(1, -1)`. -/
noncomputable def neutral (ψ : ArthurHom W H) :
    Derivation k H (Bialgebra.CounitAlgebra k H k) :=
  ψ.differential (SpecialLinear.singleSubSingle 0 1 1)

/-- The neutral element is the image of `diag(1, -1)`. -/
theorem neutral_def (ψ : ArthurHom W H) :
    ψ.neutral = ψ.differential (SpecialLinear.singleSubSingle 0 1 1) :=
  (rfl)

/-- The neutral element, the nilpotent element and the image of the lowering matrix satisfy the
relations of an `sl₂`-triple. All three may vanish. -/
theorem isSl2TripleOrZero (ψ : ArthurHom W H) :
    IsSl2TripleOrZero ψ.neutral ψ.nilpotent
      (ψ.differential (SpecialLinear.single 1 0 one_ne_zero 1)) :=
  ψ.neutral_def ▸ ψ.nilpotent_def ▸ (isSl2TripleOrZero_single zero_ne_one).map ψ.differential

/-- Conjugation by `g` replaces `N_ψ` by `Ad(g) N_ψ`. -/
@[simp]
theorem nilpotent_smul (g : WithConv (H →ₐ[k] k)) (ψ : ArthurHom W H) :
    (g • ψ).nilpotent = Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k g)
      ψ.nilpotent := by
  rw [nilpotent_def, differential_smul_apply, nilpotent_def]

/-- Conjugation by `g` changes the neutral element by `Ad(g)`. -/
@[simp]
theorem neutral_smul (g : WithConv (H →ₐ[k] k)) (ψ : ArthurHom W H) :
    (g • ψ).neutral = Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k g)
      ψ.neutral := by
  rw [neutral_def, differential_smul_apply, neutral_def]

/-- The image of `W` fixes `N_ψ`. -/
-- Match the adjoint action before `Derivation.adDerivationLieEquiv_apply` unfolds it.
@[simp↓]
theorem adDerivationLieEquiv_weil_nilpotent (ψ : ArthurHom W H) (w : W) :
    Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k (ψ.weil w)) ψ.nilpotent =
      ψ.nilpotent := by
  rw [nilpotent_def, adDerivationLieEquiv_weil_differential_apply]

/-- The image of `W` fixes the neutral element. -/
-- Match the adjoint action before `Derivation.adDerivationLieEquiv_apply` unfolds it.
@[simp↓]
theorem adDerivationLieEquiv_weil_neutral (ψ : ArthurHom W H) (w : W) :
    Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k (ψ.weil w)) ψ.neutral =
      ψ.neutral := by
  rw [neutral_def, adDerivationLieEquiv_weil_differential_apply]

/-- If conjugation by `s ∈ SL₂(k)` scales the matrix `A` by `c`, then `Ad(ψ(s))` scales the image of
`A` under the differential by `c`. -/
theorem adDerivationLieEquiv_sl2Points_differential_eq_smul (ψ : ArthurHom W H)
    {s : Matrix.SpecialLinearGroup (Fin 2) k} {A : SpecialLinear.sl (Fin 2) k} {c : k}
    (h : s.val * A.val * (s⁻¹).val = c • A.val) :
    Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k (ψ.sl2Points s))
      (ψ.differential A) = c • ψ.differential A := by
  rw [Derivation.adDerivationLieEquiv_pointInCounitAlgebra, sl2Points_apply, differential_apply,
    ← Derivation.derivationComp_adjointRepresentation, Derivation.adjointRepresentation_apply,
    (SpecialLinear.adDerivation_eq_smul_iff 2 _ _ c).2 ?_, _root_.map_smul]
  rwa [SpecialLinear.counitPointsMulEquiv_pointInCounitAlgebra, MulEquiv.apply_symm_apply,
    ← SpecialLinear.tangentLieEquivSl_apply, LieEquiv.apply_symm_apply]

/-- The value of the cocharacter of `ψ` at `u` scales `N_ψ` by `u ^ 2`. -/
-- Match the adjoint action before `Derivation.adDerivationLieEquiv_apply` unfolds it.
@[simp↓]
theorem adDerivationLieEquiv_pointsHom_cocharacter_nilpotent (ψ : ArthurHom W H) (u : kˣ) :
    Derivation.adDerivationLieEquiv k
      (Derivation.pointInCounitAlgebra k (pointsHom k ψ.cocharacter u)) ψ.nilpotent =
      (u : k) ^ 2 • ψ.nilpotent := by
  rw [pointsHom_cocharacter, nilpotent_def]
  refine ψ.adDerivationLieEquiv_sl2Points_differential_eq_smul ?_
  rw [Matrix.SpecialLinearGroup.diag2nUnit_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two]

/-- The values of the cocharacter of `ψ` fix the neutral element. -/
-- Match the adjoint action before `Derivation.adDerivationLieEquiv_apply` unfolds it.
@[simp↓]
theorem adDerivationLieEquiv_pointsHom_cocharacter_neutral (ψ : ArthurHom W H) (u : kˣ) :
    Derivation.adDerivationLieEquiv k
      (Derivation.pointInCounitAlgebra k (pointsHom k ψ.cocharacter u)) ψ.neutral =
      ψ.neutral := by
  rw [pointsHom_cocharacter, neutral_def]
  refine (ψ.adDerivationLieEquiv_sl2Points_differential_eq_smul (c := 1) ?_).trans (one_smul _ _)
  rw [Matrix.SpecialLinearGroup.diag2nUnit_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The nilpotent element of the composite with a homomorphism of affine groups. -/
@[simp]
theorem nilpotent_map (f : H' ⟶ H) (ψ : ArthurHom W H) :
    (ψ.map f).nilpotent = derivationComp (B := k) f.hom ψ.nilpotent := by
  rw [nilpotent_def, differential_map_apply, nilpotent_def]

/-- The neutral element of the composite with a homomorphism of affine groups. -/
@[simp]
theorem neutral_map (f : H' ⟶ H) (ψ : ArthurHom W H) :
    (ψ.map f).neutral = derivationComp (B := k) f.hom ψ.neutral := by
  rw [neutral_def, differential_map_apply, neutral_def]

/-- Restriction along `W' → W` does not change the nilpotent element. -/
@[simp]
theorem nilpotent_comp {W' : Type*} [Monoid W'] (ψ : ArthurHom W H) (f : W' →* W) :
    (ψ.comp f).nilpotent = ψ.nilpotent := by
  rw [nilpotent_def, differential_comp, nilpotent_def]

/-- Restriction along `W' → W` does not change the neutral element. -/
@[simp]
theorem neutral_comp {W' : Type*} [Monoid W'] (ψ : ArthurHom W H) (f : W' →* W) :
    (ψ.comp f).neutral = ψ.neutral := by
  rw [neutral_def, differential_comp, neutral_def]

/-- A central twist does not change the nilpotent element. -/
@[simp]
theorem nilpotent_centralTwist (ψ : ArthurHom W H) (z : W →* HopfAlgebra.center k H k) :
    (ψ.centralTwist z).nilpotent = ψ.nilpotent := by
  rw [nilpotent_def, differential_centralTwist, nilpotent_def]

/-- A central twist does not change the neutral element. -/
@[simp]
theorem neutral_centralTwist (ψ : ArthurHom W H) (z : W →* HopfAlgebra.center k H k) :
    (ψ.centralTwist z).neutral = ψ.neutral := by
  rw [neutral_def, differential_centralTwist, neutral_def]

/-- An Arthur homomorphism trivial on `SL₂` has zero nilpotent element. -/
@[simp]
theorem nilpotent_ofWeil (φ : W →* WithConv (H →ₐ[k] k)) : (ofWeil φ).nilpotent = 0 := by
  rw [nilpotent_def, differential_ofWeil, zero_apply]

/-- An Arthur homomorphism trivial on `SL₂` has zero neutral element. -/
@[simp]
theorem neutral_ofWeil (φ : W →* WithConv (H →ₐ[k] k)) : (ofWeil φ).neutral = 0 := by
  rw [neutral_def, differential_ofWeil, zero_apply]

/-- The nilpotent element of the Arthur homomorphism of `s : SL₂ → G` is the image of the raising
matrix under the differential of `s`. -/
@[simp]
theorem nilpotent_ofSl2 (s : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) :
    (ofSl2 W s).nilpotent = derivationComp (B := k) s.hom
      ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm
        (SpecialLinear.single 0 1 zero_ne_one 1)) := by
  rw [nilpotent_def, differential_ofSl2_apply]

/-- The neutral element of the Arthur homomorphism of `s : SL₂ → G` is the image of `diag(1, -1)`
under the differential of `s`. -/
@[simp]
theorem neutral_ofSl2 (s : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) :
    (ofSl2 W s).neutral = derivationComp (B := k) s.hom
      ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm
        (SpecialLinear.singleSubSingle 0 1 1)) := by
  rw [neutral_def, differential_ofSl2_apply]

/-- The differential of the cocharacter sends a tangent vector of `𝔾ₘ` with parameter `c` to `c`
times the neutral element. -/
@[simp]
theorem derivationComp_cocharacter (ψ : ArthurHom W H)
    (d : Derivation k (LaurentPolynomial k) (Bialgebra.CounitAlgebra k (LaurentPolynomial k) k)) :
    derivationComp (B := k) ψ.cocharacter d =
      MultiplicativeGroup.tangentLinearEquiv d • ψ.neutral := by
  rw [cocharacter_def, derivationComp_comp, LinearMap.comp_apply,
    SpecialLinear.derivationComp_simpleCorootCocharacter, _root_.map_smul, ← differential_apply,
    Fin.castSucc_zero, Fin.succ_zero_eq_one, ← neutral_def]

/-- The nilpotent element is the image of the unit tangent vector of `𝔾ₐ` under `𝔾ₐ → SL₂ → G`, where
the first map is the subgroup of upper unitriangular matrices. -/
private theorem derivationComp_rootSubgroup_eq_nilpotent (ψ : ArthurHom W H) :
    derivationComp (B := k) ((SpecialLinear.rootSubgroupCoordinateMap (R := k) (N := 2)
      zero_ne_one).hom.comp ψ.sl2.hom)
        ((AdditiveGroup.gaTangentLinearEquiv (R := k) (B := k)).symm 1) = ψ.nilpotent := by
  rw [derivationComp_comp, LinearMap.comp_apply, SpecialLinear.derivationComp_rootSubgroup,
    LinearEquiv.apply_symm_apply, nilpotent_def, differential_apply]

/-- The nilpotent element acts nilpotently on every representation on a finitely generated module,
over any commutative ring. -/
theorem isNilpotent_comoduleDifferential_nilpotent (ψ : ArthurHom W H) (V : Type*) [AddCommGroup V]
    [Module k V] [Comodule k H V] [Module.Finite k V] :
    IsNilpotent (Comodule.differential (R := k) (H := H) (M := V) ψ.nilpotent) := by
  rw [← ψ.derivationComp_rootSubgroup_eq_nilpotent]
  exact AdditiveGroup.isNilpotent_comoduleDifferential_derivationComp _ _ V

/-- The left-invariant derivation of the nilpotent element is locally nilpotent, over any commutative
ring. -/
theorem exists_iterate_leftInvariantDerivation_nilpotent_eq_zero (ψ : ArthurHom W H) (x : H) :
    ∃ n, (Bialgebra.leftInvariantDerivation ψ.nilpotent)^[n] x = 0 := by
  rw [← ψ.derivationComp_rootSubgroup_eq_nilpotent]
  refine BialgHom.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero _ _ (fun p ↦ ?_) x
  -- On `𝔾ₐ` the left-invariant derivation is a derivative of polynomials.
  rw [AdditiveGroup.leftInvariantDerivation_eq_pderiv]
  exact SymmetricAlgebra.exists_iterate_pderiv_eq_zero _ p

/-- Over a domain of characteristic zero, the weight-`i` space of the cocharacter of `ψ` on a
torsion-free representation is the `i`-eigenspace of the neutral element. -/
theorem cocharacterWeightSpace_cocharacter_eq_eigenspace [IsDomain k] [CharZero k]
    (ψ : ArthurHom W H) (V : Type*) [AddCommGroup V] [Module k V] [Module.IsTorsionFree k V]
    [Comodule k H V] (i : ℤ) :
    ψ.cocharacter.cocharacterWeightSpace V i =
      Module.End.eigenspace (Comodule.differential (R := k) (H := H) (M := V) ψ.neutral) i := by
  rw [ψ.cocharacter.cocharacterWeightSpace_eq_eigenspace V i, ψ.derivationComp_cocharacter,
    LinearEquiv.apply_symm_apply, one_smul]

end CommRing

section Field

variable {W : Type*} [Monoid W] {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k}

/-- In characteristic zero the neutral element determines the cocharacter. -/
theorem cocharacter_eq_of_neutral_eq {W' : Type*} [Monoid W'] {ψ : ArthurHom W H}
    {ψ' : ArthurHom W' H} (h : ψ.neutral = ψ'.neutral) : ψ.cocharacter = ψ'.cocharacter :=
  BialgHom.eq_of_derivationComp_eq <| by
    rw [derivationComp_cocharacter, derivationComp_cocharacter, h]

/-- In characteristic zero, an Arthur homomorphism is determined by its restriction to `W` and its
differential. -/
theorem ext_differential {ψ ψ' : ArthurHom W H} (hw : ψ.weil = ψ'.weil)
    (hd : ψ.differential = ψ'.differential) : ψ = ψ' := by
  refine ArthurHom.ext hw <|
    CommHopfAlgCat.Hom.eq_of_derivationCompLieHom_eq_of_geometricallyConnected
      (TauCeti.SpecialLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k 2)
      _ _ ?_
  refine LieHom.ext fun d ↦ ?_
  have h := LieHom.congr_fun hd (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2 d)
  simpa only [differential_apply, LieEquiv.symm_apply_apply, derivationCompLieHom_apply] using h

/-- In characteristic zero, `N_ψ = 0` exactly when `ψ` is trivial on `SL₂`. In characteristic `p`
the composite of `SL₂ → G` with the Frobenius of `SL₂` has zero differential. -/
theorem nilpotent_eq_zero_iff (ψ : ArthurHom W H) : ψ.nilpotent = 0 ↔ ψ = ofWeil ψ.weil := by
  refine ⟨fun h ↦ ext_differential (weil_ofWeil _).symm ?_, fun h ↦ h ▸ nilpotent_ofWeil _⟩
  have : HasUniqueDiv (Derivation k H (Bialgebra.CounitAlgebra k H k)) :=
    HasUniqueDiv.of_isTorsionFree k _
  have t := ψ.isSl2TripleOrZero
  have hh := t.h_eq_zero_of_e_eq_zero h
  rw [differential_ofWeil]
  ext1
  · rw [← nilpotent_def, h, zero_apply]
  · rw [t.f_eq_zero_iff.mpr hh, zero_apply]

/-- In characteristic zero, the neutral element of `ψ` vanishes exactly when `N_ψ` does. -/
theorem neutral_eq_zero_iff (ψ : ArthurHom W H) : ψ.neutral = 0 ↔ ψ.nilpotent = 0 := by
  have : HasUniqueDiv (Derivation k H (Bialgebra.CounitAlgebra k H k)) :=
    HasUniqueDiv.of_isTorsionFree k _
  exact ψ.isSl2TripleOrZero.e_eq_zero_iff.symm

/-- In characteristic zero, an Arthur homomorphism is determined by its restriction to `W`, its
neutral element and its nilpotent element. -/
theorem ext_neutral_nilpotent {ψ ψ' : ArthurHom W H} (hw : ψ.weil = ψ'.weil)
    (hh : ψ.neutral = ψ'.neutral) (he : ψ.nilpotent = ψ'.nilpotent) : ψ = ψ' := by
  refine ArthurHom.ext hw <| CommHopfAlgCat.hom_ext <| BialgHom.ext fun x ↦ ?_
  -- It suffices to compare the composites with a quotient `G → G'` of finite type such that `x` is
  -- a function on `G'`. The Lie algebra of `G'` is finite-dimensional.
  obtain ⟨L, _, i, -, hi⟩ :=
    CommHopfAlgCat.exists_finiteType_injective_range_contains H {x} (Set.finite_singleton x)
  obtain ⟨y, rfl⟩ := hi (Set.mem_singleton x)
  have h : ψ.map i = ψ'.map i := by
    refine ext_differential (by rw [weil_map, weil_map, hw]) ?_
    have hn : (ψ'.map i).nilpotent = (ψ.map i).nilpotent := by simp only [nilpotent_map, he]
    have hh' : (ψ'.map i).neutral = (ψ.map i).neutral := by simp only [neutral_map, hh]
    ext1
    · rw [← nilpotent_def, ← nilpotent_def, hn]
    · exact IsSl2TripleOrZero.f_eq_of_isSl2TripleOrZero k (ψ.map i).isSl2TripleOrZero
        (hh' ▸ hn ▸ (ψ'.map i).isSl2TripleOrZero)
  simpa using congr(($h).sl2.hom y)

/-- The weight spaces of the cocharacter of `ψ`, in the opposite order, are a monodromy grading,
centred at `0`, of the nilpotent element of `ψ`. -/
theorem isMonodromyGrading_comoduleDifferential_nilpotent (ψ : ArthurHom W H) (M : Type*)
    [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    (Comodule.differential (R := k) (H := H) (M := M) ψ.nilpotent).IsMonodromyGrading 0
      fun j ↦ ψ.cocharacter.cocharacterWeightSpace M (-j) := by
  convert (ψ.isSl2TripleOrZero.symm.map
    (Comodule.differential (R := k) (H := H) (M := M))).isMonodromyGrading_eigenspace using 2 with j
  ext x
  rw [ψ.cocharacterWeightSpace_cocharacter_eq_eigenspace,
    Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, map_neg, LinearMap.neg_apply,
    Int.cast_neg, neg_smul, neg_eq_iff_eq_neg]

variable [Algebra.FiniteType k H] {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- The Arthur homomorphism that restricts to `φ : W → G(k)` and whose differential is given by an
`sl₂`-triple `(h, e, f)` in `Lie(G)` with `h` and `e` fixed by the image of `φ`. Then `f` is fixed
as well, because `h` and `e` determine it. -/
noncomputable def ofSl2Triple (φ : W →* WithConv (H →ₐ[k] k)) (t : IsSl2Triple h e f)
    (hh : ∀ w, Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k (φ w)) h = h)
    (he : ∀ w, Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k (φ w)) e = e) :
    ArthurHom W H where
  weil := φ
  sl2 := t.sl2CoordinateMap
  weil_smul_sl2 w := by
    have hf : Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k (φ w)) f = f :=
      IsSl2TripleOrZero.f_eq_of_isSl2TripleOrZero k
        (hh w ▸ he w ▸ (t.mapLieEquiv _).isSl2TripleOrZero) t.isSl2TripleOrZero
    rw [t.smul_sl2CoordinateMap]
    simp only [hh, he, hf]

variable (φ : W →* WithConv (H →ₐ[k] k)) (t : IsSl2Triple h e f)
    (hh : ∀ w, Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k (φ w)) h = h)
    (he : ∀ w, Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k (φ w)) e = e)

/-- The restriction to `W` of the Arthur homomorphism of a triple. -/
@[simp]
theorem weil_ofSl2Triple : (ofSl2Triple φ t hh he).weil = φ :=
  (rfl)

/-- The restriction to `SL₂` of the Arthur homomorphism of a triple integrates the triple. -/
@[simp]
theorem sl2_ofSl2Triple : (ofSl2Triple φ t hh he).sl2 = t.sl2CoordinateMap :=
  (rfl)

/-- The cocharacter of the Arthur homomorphism of a triple is the cocharacter of the triple. -/
@[simp]
theorem cocharacter_ofSl2Triple : (ofSl2Triple φ t hh he).cocharacter = t.cocharacter := by
  rw [cocharacter_def, sl2_ofSl2Triple, t.cocharacter_def]

/-- The differential of the Arthur homomorphism of a triple is the homomorphism of the triple. -/
@[simp]
theorem differential_ofSl2Triple :
    (ofSl2Triple φ t hh he).differential = t.isSl2TripleOrZero.toLieHom k :=
  LieHom.ext fun A ↦ by
    rw [differential_apply, sl2_ofSl2Triple, t.derivationComp_sl2CoordinateMap_symm]

/-- The nilpotent element of the Arthur homomorphism of `(h, e, f)` is `e`. -/
@[simp]
theorem nilpotent_ofSl2Triple : (ofSl2Triple φ t hh he).nilpotent = e := by
  rw [nilpotent_def, differential_ofSl2Triple, IsSl2TripleOrZero.toLieHom_single_zero_one]

/-- The neutral element of the Arthur homomorphism of `(h, e, f)` is `h`. -/
@[simp]
theorem neutral_ofSl2Triple : (ofSl2Triple φ t hh he).neutral = h := by
  rw [neutral_def, differential_ofSl2Triple, IsSl2TripleOrZero.toLieHom_singleSubSingle]

/-- An Arthur homomorphism is that of `φ` and `(h, e, f)` exactly when it restricts to `φ` and has
neutral element `h` and nilpotent element `e`. Every `ψ` with nonzero neutral element is of this
form, by `isSl2TripleOrZero`. -/
theorem eq_ofSl2Triple_iff {ψ : ArthurHom W H} :
    ψ = ofSl2Triple φ t hh he ↔ ψ.weil = φ ∧ ψ.neutral = h ∧ ψ.nilpotent = e :=
  ⟨by rintro rfl; simp, fun ⟨hw, h₁, h₂⟩ ↦ ext_neutral_nilpotent (by simpa) (by simpa) (by simpa)⟩

/-- Restriction along `f : W' → W` of the Arthur homomorphism of a triple. -/
@[simp]
theorem ofSl2Triple_comp {W' : Type*} [Monoid W'] (f : W' →* W) :
    (ofSl2Triple φ t hh he).comp f =
      ofSl2Triple (φ.comp f) t (fun w ↦ hh (f w)) fun w ↦ he (f w) :=
  ArthurHom.ext (by simp) (by simp)

/-- Conjugating the Arthur homomorphism of a triple by `g` conjugates `φ` and applies `Ad(g)` to the
triple. -/
@[simp]
theorem smul_ofSl2Triple (g : WithConv (H →ₐ[k] k)) :
    g • ofSl2Triple φ t hh he = ofSl2Triple ((MulAut.conj g).toMonoidHom.comp φ)
      (t.mapLieEquiv (Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k g)))
      (fun w ↦ by
        simpa only [neutral_smul, neutral_ofSl2Triple, weil_smul_apply, weil_ofSl2Triple,
          MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
          (g • ofSl2Triple φ t hh he).adDerivationLieEquiv_weil_neutral w)
      (fun w ↦ by
        simpa only [nilpotent_smul, nilpotent_ofSl2Triple, weil_smul_apply, weil_ofSl2Triple,
          MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
          (g • ofSl2Triple φ t hh he).adDerivationLieEquiv_weil_nilpotent w) := by
  refine ArthurHom.ext (MonoidHom.ext fun w ↦ by simp) ?_
  rw [sl2_smul, sl2_ofSl2Triple, sl2_ofSl2Triple, t.smul_sl2CoordinateMap]

/-- Composition with a homomorphism of affine groups on the Arthur homomorphism of a triple, if the
image of `h` is nonzero. -/
theorem map_ofSl2Triple {H' : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H'] (p : H' ⟶ H)
    (h0 : derivationCompLieHom (B := k) p.hom h ≠ 0) :
    (ofSl2Triple φ t hh he).map p = ofSl2Triple ((BialgHom.mapDomain p.hom).comp φ)
      (t.map (derivationCompLieHom (B := k) p.hom) h0)
      (fun w ↦ by
        simpa only [neutral_map, neutral_ofSl2Triple, weil_map, weil_ofSl2Triple,
          derivationCompLieHom_apply] using
            ((ofSl2Triple φ t hh he).map p).adDerivationLieEquiv_weil_neutral w)
      (fun w ↦ by
        simpa only [nilpotent_map, nilpotent_ofSl2Triple, weil_map, weil_ofSl2Triple,
          derivationCompLieHom_apply] using
            ((ofSl2Triple φ t hh he).map p).adDerivationLieEquiv_weil_nilpotent w) := by
  refine ArthurHom.ext (by simp) ?_
  rw [sl2_map, sl2_ofSl2Triple, sl2_ofSl2Triple, t.sl2CoordinateMap_map p h0]

end Field

end TauCeti.Langlands.ArthurHom
