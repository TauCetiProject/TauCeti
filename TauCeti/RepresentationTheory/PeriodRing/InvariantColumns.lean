/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Admissible

import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Matrices with invariant columns for representations over period rings

For a representation `ρ` of a monoid `G` on a module `T` with finite basis `e : Basis ι R T` over a
commutative semiring `R`, a matrix `M : Matrix ι κ B` over an `R`-algebra `B` with a `G`-action has
**invariant columns** (`Representation.HasInvariantColumns`) when
`(LinearMap.toMatrix e e (ρ g)).map (algebraMap R B) * M.map (g • ·) = M` for every `g : G`.

Geometrically, when `B` is a commutative semiring with a `MulSemiringAction G B` commuting with
`R` (`SMulCommClass G R B`), this matrix equation means that the columns
`∑ i, M i j • (1 ⊗ₜ e i)` in `B ⊗[R] T` are fixed by the diagonal `G`-action `g ⊗ ρ g`,
implemented as `TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g)`
(`Representation.hasInvariantColumns_iff_tensorProduct_map`), which agrees directly with
`Representation.periodAction` in `TauCeti.RepresentationTheory.PeriodRing.Admissible`
(`Representation.periodAction_apply`,
`Representation.hasInvariantColumns_iff_mem_periodInvariants`).
Thus an invertible matrix `M : GL ι B` with invariant columns is a period matrix expressing a
`B`-basis of `G`-invariant vectors of `B ⊗[R] T` in the base-changed basis `e.baseChange B`; its
existence is equivalent to having such a `B`-basis of invariants and, when `B` is a commutative
ring and the `E`-module of period invariants is free, holds in particular whenever `ρ` is
`B`-admissible (`Function.Bijective (ρ.periodComparison B E)`). Given an invertible period
matrix `M`, the equivariance of an `R`-linear functional `f : T →ₗ[R] B` reduces to `G`-invariance
of its frame-coordinate row `(f ∘ e) ᵥ* M`, and the rows of `M⁻¹` yield a dual frame of
`G`-equivariant functionals.

## Main definitions and results

* `Representation.HasInvariantColumns`, `Representation.hasInvariantColumns_iff`: the
  invariant-columns predicate `(ρ g) * (g • M) = M` and its characterization.
* `MulSemiringAction.coe_toRingHom`: the underlying function of `MulSemiringAction.toRingHom G B g`
  is `(g • ·)`.
* `Representation.HasInvariantColumns.map`, `Representation.HasInvariantColumns.mul_right`:
  stability under `G`-equivariant `R`-algebra homomorphisms and right multiplication by `G`-fixed
  matrices.
* `Representation.baseChange_equivFun_tensorProduct_map_sum_smul` and
  `Representation.hasInvariantColumns_iff_tensorProduct_map`: coordinate action of `g ⊗ ρ g` on
  columns `∑ i, M i j • (1 ⊗ₜ e i)` and the resulting equivalence with `HasInvariantColumns`.
* `Representation.exists_gl_hasInvariantColumns_of_basis`,
  `Representation.HasInvariantColumns.exists_invariant_basis`: equivalence between invertible
  invariant-column matrices `M : GL ι B` and `B`-bases `u` of `G`-invariant vectors of `B ⊗[R] T`
  satisfying `u j = ∑ i, M.val i j • (1 ⊗ₜ e i)`.
* `Representation.forall_apply_eq_smul_iff_vecMul_eq`,
  `Representation.HasInvariantColumns.forall_apply_eq_smul_iff`,
  `Representation.HasInvariantColumns.constr_inv_apply_smul`: equivariance of functionals
  `T →ₗ[R] B` via frame coordinates `(f ∘ e) ᵥ* M`, and `G`-equivariance of the dual-frame
  functionals defined by rows of `M⁻¹`.
* `Representation.hasInvariantColumns_iff_mem_periodInvariants`,
  `Representation.exists_gl_hasInvariantColumns_of_periodComparison_bijective`: link to
  `Representation.periodAction` and `Representation.periodInvariants`, and, over a commutative ring
  `B`, existence of an invertible period matrix with its invariant `B`-basis whenever `ρ` is
  `B`-admissible and its `E`-module of period invariants is free.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Section 5.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` (`New.Period.HasInvariantColumns`,
`New.Period.IsCrystalline.exists_hasInvariantColumns`, `New.Period.HasInvariantColumns.frobTwist`)
and `src/Lib/PadicHodge/Kisin/FrameTheorem.lean`
(`New.Lift.KummerChart.JumpLattice.equivariant_iff_basisValues`, `mem_forms_iff`, and the
inverse-row functional construction in `phiInvToBdR_frobE_pow_mul_mem_of_forall_crysForms`).
-/

public section

open Module TensorProduct
open scoped TensorProduct Matrix

namespace Representation

section Basic

variable {R G T ι : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid T] [Module R T]
  [Fintype ι] [DecidableEq ι]

/-- A matrix `M : Matrix ι κ B` has **invariant columns** for `ρ` in a finite basis
`e : Basis ι R T` if `(LinearMap.toMatrix e e (ρ g)).map (algebraMap R B) * M.map (g • ·) = M`
for every `g : G`.

Equivalently, when `B` is a commutative semiring with a `MulSemiringAction G B` satisfying
`SMulCommClass G R B`, the columns `∑ i, M i j • (1 ⊗ₜ e i)` are fixed by
`TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g)` on `B ⊗[R] T`
(`hasInvariantColumns_iff_tensorProduct_map`), which agrees with `Representation.periodAction`
(`periodAction_apply`,
`hasInvariantColumns_iff_mem_periodInvariants`). Thus an invertible `M : GL ι B` is a period
matrix for a `B`-basis of `G`-invariant vectors (existing in particular over a commutative ring `B`
for any `B`-admissible representation whose `E`-module of period invariants is free, via
`Representation.periodComparison`) and yields a dual frame of `G`-equivariant
functionals. -/
def HasInvariantColumns (ρ : Representation R G T) (e : Basis ι R T)
    {κ B : Type*} [Semiring B] [Algebra R B] [SMul G B] (M : Matrix ι κ B) : Prop :=
  ∀ g : G, (LinearMap.toMatrix e e (ρ g)).map (algebraMap R B) * M.map (g • ·) = M

/-- `M` has invariant columns for `(ρ, e)` iff
`(LinearMap.toMatrix e e (ρ g)).map (algebraMap R B) * M.map (g • ·) = M` for every `g : G`. -/
theorem hasInvariantColumns_iff {ρ : Representation R G T} {e : Basis ι R T}
    {κ B : Type*} [Semiring B] [Algebra R B] [SMul G B] {M : Matrix ι κ B} :
    ρ.HasInvariantColumns e M ↔
      ∀ g : G, (LinearMap.toMatrix e e (ρ g)).map (algebraMap R B) * M.map (g • ·) = M :=
  Iff.rfl

/-- The underlying function of `MulSemiringAction.toRingHom G B g` is `(g • ·)`. -/
@[simp]
theorem _root_.MulSemiringAction.coe_toRingHom {G B : Type*} [Monoid G] [Semiring B]
    [MulSemiringAction G B] (g : G) :
    ⇑(MulSemiringAction.toRingHom G B g) = (g • ·) :=
  funext (MulSemiringAction.toRingHom_apply G B g)

/-- An `R`-algebra homomorphism commuting with the `G`-action preserves `HasInvariantColumns`. -/
theorem HasInvariantColumns.map {ρ : Representation R G T} {e : Basis ι R T}
    {κ B B' : Type*} [Semiring B] [Algebra R B] [SMul G B]
    [Semiring B'] [Algebra R B'] [SMul G B'] {M : Matrix ι κ B}
    (hM : ρ.HasInvariantColumns e M) (φ : B →ₐ[R] B')
    (hφ : ∀ (g : G) (b : B), φ (g • b) = g • φ b) :
    ρ.HasInvariantColumns e (M.map φ) := fun g ↦ by
  have h := congrArg (Matrix.map · φ) (hM g)
  rw [Matrix.map_mul (f := φ)] at h
  simpa only [Matrix.map_map, Function.comp_def, AlgHom.commutes, hφ] using h

/-- Right multiplication by a `G`-fixed matrix preserves `HasInvariantColumns`. -/
theorem HasInvariantColumns.mul_right {ρ : Representation R G T} {e : Basis ι R T}
    {κ μ B : Type*} [Fintype κ] [Semiring B] [Algebra R B] [MulSemiringAction G B]
    {M : Matrix ι κ B} {Y : Matrix κ μ B}
    (hM : ρ.HasInvariantColumns e M) (hY : ∀ g : G, Y.map (g • ·) = Y) :
    ρ.HasInvariantColumns e (M * Y) := fun g ↦ by
  have hmul : (M * Y).map (g • ·) = M.map (g • ·) * Y.map (g • ·) := by
    rw [← MulSemiringAction.coe_toRingHom (G := G) (B := B) g,
      Matrix.map_mul (f := MulSemiringAction.toRingHom G B g)]
  rw [hmul, hY g, ← Matrix.mul_assoc, hM g]

end Basic

section Action

variable {R G T ι B : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid T] [Module R T]
  [Fintype ι] [DecidableEq ι] [CommSemiring B] [Algebra R B] [MulSemiringAction G B]
  [SMulCommClass G R B]

/-- Applying `g ⊗ ρ g` to the `j`-th column `∑ i, M i j • (1 ⊗ₜ e i)` produces the `j`-th column
of `(LinearMap.toMatrix e e (ρ g)).map (algebraMap R B) * M.map (g • ·)` in `e.baseChange B`. -/
theorem baseChange_equivFun_tensorProduct_map_sum_smul {κ : Type*} (ρ : Representation R G T)
    (e : Basis ι R T) (M : Matrix ι κ B) (g : G) (j : κ) :
    (e.baseChange B).equivFun
        (TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g)
          (∑ i, M i j • ((1 : B) ⊗ₜ[R] e i))) =
      fun k ↦ ((LinearMap.toMatrix e e (ρ g)).map (algebraMap R B) * M.map (g • ·)) k j := by
  rw [e.baseChange_equivFun_map, e.baseChange_equivFun_sum_smul]
  ext k
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, MulSemiringAction.toAlgHom_apply]

/-- `M` has invariant columns for `(ρ, e)` iff each column vector `∑ i, M i j • (1 ⊗ₜ e i)` in
`B ⊗[R] T` is fixed by `g ⊗ ρ g`. -/
theorem hasInvariantColumns_iff_tensorProduct_map {κ : Type*} (ρ : Representation R G T)
    (e : Basis ι R T) (M : Matrix ι κ B) :
    ρ.HasInvariantColumns e M ↔
      ∀ (g : G) (j : κ),
        TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g)
          (∑ i, M i j • ((1 : B) ⊗ₜ[R] e i)) = ∑ i, M i j • ((1 : B) ⊗ₜ[R] e i) := by
  simp_rw [hasInvariantColumns_iff, ← (e.baseChange B).equivFun.injective.eq_iff,
    baseChange_equivFun_tensorProduct_map_sum_smul, e.baseChange_equivFun_sum_smul, funext_iff]
  exact ⟨fun h g j k ↦ congrFun₂ (h g) k j, fun h g ↦ Matrix.ext fun k j ↦ h g j k⟩

/-- A `B`-basis `u` of `G`-invariant vectors of `B ⊗[R] T` indexed by `ι` yields `M : GL ι B` with
invariant columns representing `u` in `e.baseChange B`. -/
theorem exists_gl_hasInvariantColumns_of_basis (ρ : Representation R G T) (e : Basis ι R T)
    (u : Basis ι B (B ⊗[R] T))
    (hu : ∀ (g : G) (j : ι),
      TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g) (u j) = u j) :
    ∃ M : Matrix.GeneralLinearGroup ι B,
      ρ.HasInvariantColumns e M.val ∧ ∀ j : ι, ∑ i, M.val i j • ((1 : B) ⊗ₜ[R] e i) = u j := by
  -- `Basis.invertibleToMatrix` requires `CommRing`; here `B` is only a `CommSemiring`.
  let M : Matrix.GeneralLinearGroup ι B :=
    ⟨(e.baseChange B).toMatrix u, u.toMatrix (e.baseChange B),
      (e.baseChange B).toMatrix_mul_toMatrix_flip u,
      u.toMatrix_mul_toMatrix_flip (e.baseChange B)⟩
  have hvec (j : ι) : ∑ i, M.val i j • ((1 : B) ⊗ₜ[R] e i) = u j := by
    simpa only [M, Basis.baseChange_apply] using (e.baseChange B).sum_toMatrix_smul_self u j
  refine ⟨M, (hasInvariantColumns_iff_tensorProduct_map ρ e _).mpr fun g j ↦ ?_, hvec⟩
  rw [hvec]
  exact hu g j

/-- Conversely, `M : GL ι B` with invariant columns yields a `B`-basis `u` of `G`-invariant vectors
whose elements are the columns `∑ i, M.val i j • (1 ⊗ₜ e i)`. -/
theorem HasInvariantColumns.exists_invariant_basis {ρ : Representation R G T} {e : Basis ι R T}
    {M : Matrix.GeneralLinearGroup ι B} (hM : ρ.HasInvariantColumns e M.val) :
    ∃ u : Basis ι B (B ⊗[R] T),
      (∀ j : ι, u j = ∑ i, M.val i j • ((1 : B) ⊗ₜ[R] e i)) ∧
      ∀ (g : G) (j : ι),
        TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g) (u j) = u j := by
  let eB : Basis ι B (B ⊗[R] T) := e.baseChange B
  let L : (B ⊗[R] T) ≃ₗ[B] (B ⊗[R] T) :=
    Matrix.toLinOfInv eB eB (Units.mul_inv M) (Units.inv_mul M)
  have hcol (j : ι) : eB.map L j = ∑ i, M.val i j • ((1 : B) ⊗ₜ[R] e i) := by
    rw [Basis.map_apply]
    simpa only [L, Matrix.toLinOfInv_apply, eB, Basis.baseChange_apply] using
      Matrix.toLin_self eB eB M.val j
  refine ⟨eB.map L, hcol, fun g j ↦ ?_⟩
  rw [hcol]
  exact (hasInvariantColumns_iff_tensorProduct_map ρ e M.val).mp hM g j

/-- For a unit matrix `A` with `(ρ g) * (g • A) = A`, two functionals `f, f' : T →ₗ[R] B` satisfy
`f' (ρ g t) = g • f t` for all `t` iff `(f' ∘ e) ᵥ* A = g • ((f ∘ e) ᵥ* A)`. -/
theorem forall_apply_eq_smul_iff_vecMul_eq (ρ : Representation R G T) (e : Basis ι R T)
    (g : G) {A : Matrix ι ι B} (hA : IsUnit A)
    (hcol : (LinearMap.toMatrix e e (ρ g)).map (algebraMap R B) * A.map (g • ·) = A)
    (f f' : T →ₗ[R] B) :
    (∀ t : T, f' (ρ g t) = g • f t) ↔ (f' ∘ e) ᵥ* A = g • ((f ∘ e) ᵥ* A) := by
  set P := (LinearMap.toMatrix e e (ρ g)).map (algebraMap R B)
  set gA := A.map (g • ·)
  have hleft : (f' ∘ e) ᵥ* A = ((f' ∘ e) ᵥ* P) ᵥ* gA := by rw [Matrix.vecMul_vecMul, hcol]
  have hvec : (g • ·) ∘ (f ∘ e) = g • (f ∘ e) :=
    funext fun i ↦ by rw [Function.comp_apply, Pi.smul_apply]
  have hright : g • ((f ∘ e) ᵥ* A) = (g • (f ∘ e)) ᵥ* gA := by
    ext l
    simpa only [Pi.smul_apply, MulSemiringAction.coe_toRingHom, hvec, gA] using
      (MulSemiringAction.toRingHom G B g).map_vecMul A (f ∘ e) l
  have hunit : IsUnit gA := by
    simpa only [RingHom.mapMatrix_apply, MulSemiringAction.coe_toRingHom, gA] using
      hA.map (MulSemiringAction.toRingHom G B g).mapMatrix
  have hentry (l : ι) : ((f' ∘ e) ᵥ* P) l = f' (ρ g (e l)) := by
    have hsum : ρ g (e l) = ∑ i, LinearMap.toMatrix e e (ρ g) i l • e i := by
      simpa only [LinearMap.toMatrix_apply] using (e.sum_repr (ρ g (e l))).symm
    rw [hsum, map_sum]
    simp only [Matrix.vecMul, dotProduct, Function.comp_apply, P, Matrix.map_apply,
      LinearMap.map_smul, Algebra.smul_def, mul_comm]
  rw [hleft, hright, (Matrix.vecMul_injective_of_isUnit hunit).eq_iff, funext_iff]
  simp only [hentry, Pi.smul_apply, Function.comp_apply]
  refine ⟨fun h l ↦ h (e l), fun h t ↦ ?_⟩
  have heq : f' ∘ₗ ρ g = (MulSemiringAction.toAlgHom R B g).toLinearMap ∘ₗ f :=
    e.ext fun l ↦ by
      simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        MulSemiringAction.toAlgHom_apply] using h l
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    MulSemiringAction.toAlgHom_apply] using LinearMap.congr_fun heq t

/-- For a unit matrix `M` with invariant columns, `f : T →ₗ[R] B` is `G`-equivariant iff its
frame-coordinate row `(f ∘ e) ᵥ* M` is fixed by every `g : G`. -/
theorem HasInvariantColumns.forall_apply_eq_smul_iff {ρ : Representation R G T} {e : Basis ι R T}
    {M : Matrix ι ι B} (hM : ρ.HasInvariantColumns e M) (hM_unit : IsUnit M) (f : T →ₗ[R] B) :
    (∀ (g : G) (t : T), f (ρ g t) = g • f t) ↔ ∀ g : G, g • ((f ∘ e) ᵥ* M) = (f ∘ e) ᵥ* M :=
  forall_congr' fun g ↦ (forall_apply_eq_smul_iff_vecMul_eq ρ e g hM_unit (hM g) f f).trans eq_comm

/-- For `M : GL ι B` with invariant columns and `ν : ι`, the dual-frame functional
`e.constr R (M⁻¹.val ν)` is `G`-equivariant. -/
theorem HasInvariantColumns.constr_inv_apply_smul {ρ : Representation R G T} {e : Basis ι R T}
    {M : Matrix.GeneralLinearGroup ι B} (hM : ρ.HasInvariantColumns e M.val) (ν : ι) (g : G)
    (t : T) :
    e.constr R (M⁻¹.val ν) (ρ g t) = g • e.constr R (M⁻¹.val ν) t := by
  refine (hM.forall_apply_eq_smul_iff M.isUnit _).mpr (fun g' ↦ ?_) g t
  have hsingle : (e.constr R (M⁻¹.val ν) ∘ e) ᵥ* M.val = Pi.single ν 1 := by
    have hcomp : (e.constr R (M⁻¹.val ν) ∘ e) = M⁻¹.val ν :=
      funext (e.constr_basis R (M⁻¹.val ν))
    rw [hcomp, ← Matrix.mul_apply_eq_vecMul, Units.inv_mul]
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hsingle]
  ext l
  by_cases hl : l = ν <;> simp [hl]

end Action

/-- `M : Matrix ι κ B` has invariant columns for `(ρ, e)` iff each column
`∑ i, M i j • (1 ⊗ₜ e i)` lies in `ρ.periodInvariants B E`. -/
theorem hasInvariantColumns_iff_mem_periodInvariants {F E G V ι κ B : Type*} [CommSemiring F]
    [CommSemiring E] [Monoid G] [AddCommMonoid V] [Module F V] [Fintype ι] [DecidableEq ι]
    [CommSemiring B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B] [Algebra E B]
    [SMulCommClass G E B] (ρ : Representation F G V) (e : Basis ι F V) (M : Matrix ι κ B) :
    ρ.HasInvariantColumns e M ↔
      ∀ j : κ, ∑ i, M i j • ((1 : B) ⊗ₜ[F] e i) ∈ ρ.periodInvariants B E := by
  rw [hasInvariantColumns_iff_tensorProduct_map]
  simp only [mem_periodInvariants_iff, periodAction_apply]
  exact forall_comm

/-- A `B`-admissible representation (`Function.Bijective (ρ.periodComparison B E)`) with finite
basis `e : Basis ι F V` and free `E`-module of invariants `ρ.periodInvariants B E` admits an
invertible matrix `M : GL ι B` with invariant columns together with the `B`-basis `u` of
`ρ.periodInvariants B E`-elements that its columns represent. -/
theorem exists_gl_hasInvariantColumns_of_periodComparison_bijective
    {F E G V ι B : Type*} [CommSemiring F] [CommSemiring E] [Monoid G] [AddCommMonoid V]
    [Module F V] [Fintype ι] [DecidableEq ι] [CommRing B] [Algebra F B]
    [MulSemiringAction G B] [SMulCommClass G F B] [Algebra E B] [SMulCommClass G E B]
    {ρ : Representation F G V} [Module.Free E (ρ.periodInvariants B E)] (e : Basis ι F V)
    (hbij : Function.Bijective (ρ.periodComparison B E)) :
    ∃ (M : Matrix.GeneralLinearGroup ι B) (u : Basis ι B (B ⊗[F] V)),
      ρ.HasInvariantColumns e M.val ∧
      (∀ j : ι, u j = ∑ i, M.val i j • ((1 : B) ⊗ₜ[F] e i)) ∧
      ∀ j : ι, u j ∈ ρ.periodInvariants B E := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · refine ⟨1, e.baseChange B, fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _, fun _ ↦ (mem_periodInvariants_iff ρ).mpr fun _ ↦
        Subsingleton.elim _ _⟩
  let bD := Module.Free.chooseBasis E (ρ.periodInvariants B E)
  let u₀ := (bD.baseChange B).map (LinearEquiv.ofBijective (ρ.periodComparison B E) hbij)
  let u : Basis ι B (B ⊗[F] V) := u₀.reindex (u₀.indexEquiv (e.baseChange B))
  have hu_mem (j : ι) : u j ∈ ρ.periodInvariants B E := by
    have huj : u j = (bD ((u₀.indexEquiv (e.baseChange B)).symm j) : B ⊗[F] V) := by
      simp [u, u₀, Basis.reindex_apply, Basis.map_apply, Basis.baseChange_apply,
        LinearEquiv.ofBijective_apply]
    rw [huj]
    exact (bD ((u₀.indexEquiv (e.baseChange B)).symm j)).property
  obtain ⟨M, hM, hvec⟩ := exists_gl_hasInvariantColumns_of_basis ρ e u fun g j ↦ by
    rw [← periodAction_apply]
    exact (mem_periodInvariants_iff ρ).mp (hu_mem j) g
  exact ⟨M, u, hM, fun j ↦ (hvec j).symm, hu_mem⟩

end Representation
