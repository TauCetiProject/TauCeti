/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.Algebra.Ring.Center
public import TauCeti.LinearAlgebra.End.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Basic
public import TauCeti.RingTheory.Artinian.FiniteLength
public import TauCeti.RingTheory.CompositionSeries.Multiplicity.Basic
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
public import TauCeti.RingTheory.SimpleModule.CentralAction

/-!
# The central-element block of the Cartan matrix

Let `R` be an Artinian ring and `a` a central element of `R`. A simple `R`-module `T` lies in
`Irr_z` (for `z = a`) when `a` does not act on `T` as the identity. On a simple module the
endomorphism `a - 1` is either zero or bijective, so `T ∈ Irr_z` exactly when `a - 1` is
bijective on `T`.

Now fix exhaustive families `(P i)` and `(S i)` of pairwise nonisomorphic indecomposable
projective and simple modules over `R`, with surjective covering maps
`π j : P j → S j` (for instance projective covers), as in `TauCeti.cartanMatrix`.
The central element `a - 1` acts on each `P j` by an endomorphism of the
indecomposable module `P j`, so by Fitting's lemma it is nilpotent or
bijective there. The covering map detects which: it is bijective when `S j ∈ Irr_z`, and
nilpotent otherwise. A bijective (respectively nilpotent) scalar action stays nonzero
(respectively zero) on every composition factor, so every composition factor of `P j` lies in
`Irr_z` when `S j` does, and none does otherwise.

Consequently the Cartan matrix is block diagonal for the partition of the index set into
`Irr_z` and its complement: with `C_z` the diagonal block at `Irr_z` and `C₁` the other block,

`det C = det C_z * det C₁`.

## Main definitions

* `TauCeti.IsIrrZ`: a module lies in `Irr_z` for an element `a` when `a` does not act
  on it as the identity.
* `TauCeti.cartanZBlock`: the diagonal block of the Cartan matrix at `Irr_z`.
* `TauCeti.cartanOneBlock`: the complementary diagonal block.

## Main results

* `TauCeti.isIrrZ_iff_bijective_smulLeft_sub_one`: on a simple module, membership in `Irr_z`
  is bijectivity of `a - 1`.
* `TauCeti.eq_zero_of_smul_eq_self_of_injective_smulLeft_sub_one`: if `a - 1` acts injectively on
  a module, then `a` fixes no nonzero vector.
* `TauCeti.bijective_smulLeft_sub_one_of_isIrrZ` and `TauCeti.eq_zero_of_smul_eq_self_of_isIrrZ`:
  the action of `a - 1` on a cover of a simple module in `Irr_z` is bijective, so `a` fixes no
  nonzero vector there.
* `TauCeti.isNilpotent_smulLeft_sub_one_of_not_isIrrZ`: the action of `a - 1` on a cover
  of a simple module outside `Irr_z` is nilpotent.
* `TauCeti.jordanHolderMultiplicity_eq_zero_of_isIrrZ_of_not_isIrrZ` and
  `TauCeti.jordanHolderMultiplicity_eq_zero_of_not_isIrrZ_of_isIrrZ`: composition factors of
  `P j` lie entirely in `Irr_z` or entirely outside it, according to `S j`.
* `TauCeti.cartanMatrix_det_eq`: the determinant of the Cartan matrix is the product of the
  determinants of its two diagonal blocks.

## References

* Ibrahim Assem, Daniel Simson and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras I*, Chapter III, Section 3.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.ObjectProperty

universe u v w

variable {R : Type u} [Ring R]

/-! ### The `Irr_z` predicate -/

/-- A module `T` lies in **`Irr_z`** for an element `a` of `R` when `a` does not act on
`T` as the identity: some vector is moved by `a`. For a central element `a` and a simple module
`T`, this is the condition that `a - 1` is bijective on `T`
(`TauCeti.isIrrZ_iff_bijective_smulLeft_sub_one`). -/
def IsIrrZ (a : R) (T : Type v) [AddCommGroup T] [Module R T] : Prop :=
  ∃ x : T, a • x ≠ x

variable {T : Type v} [AddCommGroup T] [Module R T] {a : R}
variable {T' : Type w} [AddCommGroup T'] [Module R T']

/-- `Irr_z` membership is the existence of a vector on which `a` does not act as the
identity. -/
theorem isIrrZ_iff_exists : IsIrrZ a T ↔ ∃ x : T, a • x ≠ x := Iff.rfl

/-- A module lies outside `Irr_z` exactly when `a` acts on it as the identity. -/
@[simp]
theorem not_isIrrZ_iff : ¬ IsIrrZ a T ↔ ∀ x : T, a • x = x := by
  simp [IsIrrZ]

/-- Membership in `Irr_z` depends only on the isomorphism class of the module. -/
theorem _root_.LinearEquiv.isIrrZ_iff (e : T ≃ₗ[R] T') : IsIrrZ a T ↔ IsIrrZ a T' :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨e x, fun h ↦ hx (e.injective (by rw [map_smul, h]))⟩,
    fun ⟨x, hx⟩ ↦ ⟨e.symm x, fun h ↦ hx (by
      have h2 := congrArg e h
      rwa [map_smul, LinearEquiv.apply_symm_apply] at h2)⟩⟩

/-- **Membership in `Irr_z` is bijectivity of `a - 1` on a simple module.** -/
theorem isIrrZ_iff_bijective_smulLeft_sub_one (ha : a ∈ Set.center R) [IsSimpleModule R T] :
    IsIrrZ a T ↔
      Function.Bijective
        (Module.End.smulLeft (M := T) (a - 1) (Set.sub_mem_center ha Set.one_mem_center)) := by
  have : Nontrivial T := IsSimpleModule.nontrivial R _
  rcases (LinearMap.bijective_or_eq_zero (Module.End.smulLeft (M := T) (a - 1)
    (Set.sub_mem_center ha Set.one_mem_center))).symm with h | h
  · constructor
    · rintro ⟨x, hx⟩
      have h0 : (a - 1) • x ≠ 0 := by
        rw [sub_smul, one_smul]
        exact sub_ne_zero.mpr hx
      exact (h0 (by
        have h1 := LinearMap.congr_fun h x
        simpa [Module.End.smulLeft_apply] using h1)).elim
    · intro hb
      exfalso
      obtain ⟨x, hx⟩ : ∃ x : T, x ≠ 0 := exists_ne (0 : T)
      exact hx (hb.1 (by rw [h]; simp))
  · constructor
    · intro _
      exact h
    · intro _
      obtain ⟨x, hx⟩ : ∃ x : T, x ≠ 0 := exists_ne (0 : T)
      refine ⟨x, fun hax ↦ hx ?_⟩
      apply h.injective
      rw [Module.End.smulLeft_apply, map_zero, sub_smul, one_smul, hax, sub_self]

/-- If left multiplication by `a - 1` is injective on an `R`-module `T`, then `a` fixes no nonzero
vector in `T`. -/
theorem eq_zero_of_smul_eq_self_of_injective_smulLeft_sub_one {ha1 : a - 1 ∈ Set.center R}
    (hinj : Function.Injective (Module.End.smulLeft (a - 1) ha1 : Module.End R T))
    (x : T) (hx : a • x = x) : x = 0 :=
  hinj <| by rw [map_zero, Module.End.smulLeft_apply, sub_smul, one_smul, hx, sub_self]

/-- Outside `Irr_z`, `a` acts as the identity, so the scalar endomorphism `a - 1` is
zero. -/
theorem smulLeft_sub_one_eq_zero_of_not_isIrrZ (ha : a ∈ Set.center R)
    (hT : ¬ IsIrrZ a T) :
    Module.End.smulLeft (M := T) (a - 1) (Set.sub_mem_center ha Set.one_mem_center) = 0 := by
  ext x
  simp only [Module.End.smulLeft_apply, LinearMap.zero_apply, sub_smul, one_smul,
    not_isIrrZ_iff.mp hT x, sub_self]

/-! ### Scalar actions on subquotients -/

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A nilpotent scalar action of `a - 1` on `M` forces `a` to act as the identity on
every simple subquotient of `M`. -/
theorem not_isIrrZ_subquotient_of_isNilpotent_smulLeft_sub_one (ha : a ∈ Set.center R)
    (hnil : IsNilpotent (Module.End.smulLeft (a - 1) (Set.sub_mem_center ha Set.one_mem_center) :
      Module.End R M))
    (N : Submodule R M) (P : Submodule R N) [IsSimpleModule R (N ⧸ P)] :
    ¬ IsIrrZ a (N ⧸ P) := by
  have : Nontrivial (N ⧸ P) := IsSimpleModule.nontrivial R _
  intro hF
  have hc := Set.sub_mem_center ha Set.one_mem_center
  have hN : Set.MapsTo (Module.End.smulLeft (a - 1) hc : Module.End R M) N N :=
    fun _ hx ↦ N.smul_mem _ hx
  have hP : P ≤ P.comap ((Module.End.smulLeft (a - 1) hc : Module.End R M).restrict hN) :=
    fun _ hx ↦ P.smul_mem (a - 1) hx
  have hQ : P.mapQ P ((Module.End.smulLeft (a - 1) hc : Module.End R M).restrict hN) hP =
      (Module.End.smulLeft (a - 1) hc : Module.End R (N ⧸ P)) := by
    ext; rfl
  have hnilQ := Module.End.IsNilpotent.mapQ hP (Module.End.isNilpotent.restrict hN hnil)
  rw [hQ] at hnilQ
  exact hnilQ.not_isUnit (Module.End.isUnit_iff _ |>.mpr
    ((isIrrZ_iff_bijective_smulLeft_sub_one ha).mp hF))

/-- A regular scalar action of `a - 1` on an Artinian module stays nonzero on every
simple subquotient: some vector of the subquotient is moved by `a`. -/
theorem isIrrZ_subquotient_of_isSMulRegular_sub_one (ha : a ∈ Set.center R) [IsArtinian R M]
    (hreg : IsSMulRegular M (a - 1))
    (N : Submodule R M) (P : Submodule R N) [IsSimpleModule R (N ⧸ P)] :
    IsIrrZ a (N ⧸ P) := by
  obtain ⟨x, hx⟩ := ((TauCeti.isSMulRegular_iff_forall_simple_subquotient
    (Set.sub_mem_center ha Set.one_mem_center)).mp hreg) N P inferInstance
  exact ⟨x, fun hax ↦ hx (by rw [sub_smul, one_smul, hax, sub_self])⟩


/-- **The action of `a - 1` on a finite-length indecomposable module covering a simple
module in `Irr_z` is bijective.** -/
theorem bijective_smulLeft_sub_one_of_isIrrZ_of_surjective (a : R) (ha : a ∈ Set.center R)
    [IsNoetherian R M] [IsArtinian R M] [IsSimpleModule R T]
    (hM : IsIndecomposableModule R M) (f : M →ₗ[R] T) (hf : Function.Surjective f)
    (hT : IsIrrZ a T) :
    Function.Bijective (Module.End.smulLeft (a - 1) (Set.sub_mem_center ha Set.one_mem_center) :
      Module.End R M) := by
  rcases hM.isNilpotent_or_bijective
      (Module.End.smulLeft (a - 1) (Set.sub_mem_center ha Set.one_mem_center)) with hnil | hbij
  · exfalso
    obtain ⟨n, hn⟩ := hnil
    have hTbij : Function.Bijective
        ((Module.End.smulLeft (a - 1) (Set.sub_mem_center ha Set.one_mem_center) :
        Module.End R T) ^ n) :=
      Module.End.iterate_bijective
        ((isIrrZ_iff_bijective_smulLeft_sub_one ha).mp hT) n
    have : Nontrivial T := IsSimpleModule.nontrivial R _
    obtain ⟨y, hy⟩ : ∃ y : T, y ≠ 0 := exists_ne (0 : T)
    obtain ⟨x, hx⟩ := hf y
    have h0 : ((Module.End.smulLeft (a - 1) (Set.sub_mem_center ha Set.one_mem_center) :
        Module.End R T) ^ n) y = 0 := by
      rw [← hx, Module.End.pow_apply_of_comp_eq
        (f.comp_smulLeft (Set.sub_mem_center ha Set.one_mem_center)) n x, hn]
      simp
    exact hy (hTbij.1 (by rw [h0]; simp))
  · exact hbij

/-- **The action of `a - 1` on a finite-length indecomposable module surjecting onto a
nontrivial module outside `Irr_z` is nilpotent.** -/
theorem isNilpotent_smulLeft_sub_one_of_not_isIrrZ_of_surjective (a : R)
    (ha : a ∈ Set.center R) [IsNoetherian R M] [IsArtinian R M] [Nontrivial T]
    (hM : IsIndecomposableModule R M) (f : M →ₗ[R] T) (hf : Function.Surjective f)
    (hT : ¬ IsIrrZ a T) :
    IsNilpotent (Module.End.smulLeft (a - 1) (Set.sub_mem_center ha Set.one_mem_center) :
      Module.End R M) := by
  rcases hM.isNilpotent_or_bijective
      (Module.End.smulLeft (a - 1) (Set.sub_mem_center ha Set.one_mem_center)) with hnil | hbij
  · exact hnil
  · exfalso
    have hT0 : (Module.End.smulLeft (a - 1) (Set.sub_mem_center ha Set.one_mem_center) :
        Module.End R T) = 0 :=
      smulLeft_sub_one_eq_zero_of_not_isIrrZ ha hT
    have hcomp0 : ∀ x : M, f
        ((Module.End.smulLeft (a - 1) (Set.sub_mem_center ha Set.one_mem_center) :
          Module.End R M) x) = 0 := by
      intro x
      have h := LinearMap.congr_fun (f.comp_smulLeft (Set.sub_mem_center ha Set.one_mem_center)) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hT0] at h
      simpa using h
    obtain ⟨y, hy⟩ : ∃ y : T, y ≠ 0 := exists_ne (0 : T)
    obtain ⟨x, hx⟩ := hf y
    obtain ⟨x', hx'⟩ := hbij.2 x
    exact hy (by rw [← hx, ← hx']; exact hcomp0 x')

/-- **Composition factors of a finite-length indecomposable module lie in `Irr_z` when the
simple module it covers does.** -/
theorem jordanHolderMultiplicity_eq_zero_of_not_isIrrZ_of_isIrrZ_of_surjective
    (ha : a ∈ Set.center R) [IsNoetherian R M] [IsArtinian R M]
    [IsSimpleModule R T]
    (hM : IsIndecomposableModule R M) (f : M →ₗ[R] T) (hf : Function.Surjective f)
    (hi : ¬ IsIrrZ a T') (hj : IsIrrZ a T) :
    jordanHolderMultiplicity R M T' = 0 := by
  by_contra hne
  obtain ⟨N, Q, _, ⟨e⟩⟩ :=
    exists_linearEquiv_subquotient_of_jordanHolderMultiplicity_ne_zero hne
  have hbij := bijective_smulLeft_sub_one_of_isIrrZ_of_surjective a ha hM f hf hj
  have hF : IsIrrZ a (N ⧸ Q) :=
    isIrrZ_subquotient_of_isSMulRegular_sub_one ha
      (fun _ _ h ↦ hbij.1 (by simpa [Module.End.smulLeft_apply] using h)) N Q
  exact hi ((LinearEquiv.isIrrZ_iff e).mp hF)

/-- **No composition factor of a finite-length indecomposable module lies in `Irr_z` when
it surjects onto a nontrivial module outside `Irr_z`.** -/
theorem jordanHolderMultiplicity_eq_zero_of_isIrrZ_of_not_isIrrZ_of_surjective
    (ha : a ∈ Set.center R) [IsNoetherian R M] [IsArtinian R M] [Nontrivial T]
    (hM : IsIndecomposableModule R M) (f : M →ₗ[R] T) (hf : Function.Surjective f)
    (hi : IsIrrZ a T') (hj : ¬ IsIrrZ a T) :
    jordanHolderMultiplicity R M T' = 0 := by
  by_contra hne
  obtain ⟨N, Q, _, ⟨e⟩⟩ :=
    exists_linearEquiv_subquotient_of_jordanHolderMultiplicity_ne_zero hne
  have hF : ¬ IsIrrZ a (N ⧸ Q) :=
    not_isIrrZ_subquotient_of_isNilpotent_smulLeft_sub_one ha
      (isNilpotent_smulLeft_sub_one_of_not_isIrrZ_of_surjective a ha hM f hf hj) N Q
  exact hF ((LinearEquiv.isIrrZ_iff e).mpr hi)

/-! ### The action on covers -/

variable [IsArtinianRing R]
variable {I : Type v}
variable (P : I → (finiteProjectiveModules R).FullSubcategory)
variable (S : I → FGModuleCat.{u} R) [hS : ∀ i, IsSimpleModule R (S i)]
variable (hind : ∀ i, IsIndecomposableModule R (P i).obj)
variable (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[R] ↥(P j).obj))
variable (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
variable (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[R] S j))
variable (hSexhaustive : IsExhaustiveSimpleFamily S)
variable (π : ∀ j, (P j).obj →ₗ[R] (S j).obj)
variable (hπ : ∀ j, Function.Surjective (π j))
variable (a) (ha : a ∈ Set.center R)

include hind hπ in
/-- **The action of `a - 1` on a cover of a simple module in `Irr_z` is bijective.** -/
theorem bijective_smulLeft_sub_one_of_isIrrZ (j : I) (hj : IsIrrZ a (S j).obj) :
    Function.Bijective (Module.End.smulLeft (a - 1) (Set.sub_mem_center ha Set.one_mem_center) :
      Module.End R (P j).obj) :=
  bijective_smulLeft_sub_one_of_isIrrZ_of_surjective a ha (hind j) (π j) (hπ j) hj

include hind hπ ha in
/-- On a projective cover `P j ↠ S j` with `S j ∈ Irr_z`, the central element `a` fixes no
nonzero vector. -/
theorem eq_zero_of_smul_eq_self_of_isIrrZ (j : I) (hj : IsIrrZ a (S j).obj) (m : (P j).obj)
    (hm : a • m = m) : m = 0 :=
  eq_zero_of_smul_eq_self_of_injective_smulLeft_sub_one
    (bijective_smulLeft_sub_one_of_isIrrZ_of_surjective a ha (hind j) (π j) (hπ j) hj).1 m hm

include hind hπ in
/-- **The action of `a - 1` on a cover of a simple module outside `Irr_z` is nilpotent.** -/
theorem isNilpotent_smulLeft_sub_one_of_not_isIrrZ (j : I) (hj : ¬ IsIrrZ a (S j).obj) :
    IsNilpotent (Module.End.smulLeft (a - 1) (Set.sub_mem_center ha Set.one_mem_center) :
      Module.End R (P j).obj) :=
  have := IsSimpleModule.nontrivial R (S j)
  isNilpotent_smulLeft_sub_one_of_not_isIrrZ_of_surjective a ha (hind j) (π j) (hπ j) hj

/-! ### Composition factors of projective covers -/

include hind π hπ ha in
/-- **Composition factors of `P j` lie in `Irr_z` when `S j` does.** -/
theorem jordanHolderMultiplicity_eq_zero_of_not_isIrrZ_of_isIrrZ (i j : I)
    (hi : ¬ IsIrrZ a (S i).obj) (hj : IsIrrZ a (S j).obj) :
    jordanHolderMultiplicity R
      (⟨(P j).obj, (ModuleCat.isFG_iff (P j).obj).mpr
        (finiteProjectiveModules_iff.mp (P j).property).1⟩ : FGModuleCat.{u} R)
      (S i) = 0 :=
  -- The bundled `FGModuleCat` multiplicity is definitionally the multiplicity of the
  -- underlying module, which is the single-module statement applied at index `j`.
  jordanHolderMultiplicity_eq_zero_of_not_isIrrZ_of_isIrrZ_of_surjective
    ha (hind j) (π j) (hπ j) hi hj

include hind π hπ ha in
/-- **No composition factor of `P j` lies in `Irr_z` when `S j` does not.** -/
theorem jordanHolderMultiplicity_eq_zero_of_isIrrZ_of_not_isIrrZ (i j : I)
    (hi : IsIrrZ a (S i).obj) (hj : ¬ IsIrrZ a (S j).obj) :
    jordanHolderMultiplicity R
      (⟨(P j).obj, (ModuleCat.isFG_iff (P j).obj).mpr
        (finiteProjectiveModules_iff.mp (P j).property).1⟩ : FGModuleCat.{u} R)
      (S i) = 0 :=
  -- The bundled `FGModuleCat` multiplicity is definitionally the multiplicity of the
  -- underlying module, which is the single-module statement applied at index `j`.
  have := IsSimpleModule.nontrivial R (S j)
  jordanHolderMultiplicity_eq_zero_of_isIrrZ_of_not_isIrrZ_of_surjective
    ha (hind j) (π j) (hπ j) hi hj

/-! ### The block factorisation of the Cartan determinant -/

variable [Fintype I] [DecidableEq I]

/-- **The `z`-block of the Cartan matrix**: the diagonal block of `TauCeti.cartanMatrix` at the
indices in `Irr_z`. -/
noncomputable def cartanZBlock :
    Matrix {j // IsIrrZ a (S j).obj} {j // IsIrrZ a (S j).obj} ℤ :=
  (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).toBlock
    (fun j ↦ IsIrrZ a (S j).obj) (fun j ↦ IsIrrZ a (S j).obj)

omit [DecidableEq I] in
@[simp]
theorem cartanZBlock_apply (i j : {j // IsIrrZ a (S j).obj}) :
    cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j =
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i.val j.val :=
  Matrix.toBlock_apply _ _ _ _ _

/-- **The complementary block of the Cartan matrix**: the diagonal block of
`TauCeti.cartanMatrix` at the indices outside `Irr_z`. -/
noncomputable def cartanOneBlock :
    Matrix {j // ¬ IsIrrZ a (S j).obj} {j // ¬ IsIrrZ a (S j).obj} ℤ :=
  (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).toBlock
    (fun j ↦ ¬ IsIrrZ a (S j).obj) (fun j ↦ ¬ IsIrrZ a (S j).obj)

omit [DecidableEq I] in
@[simp]
theorem cartanOneBlock_apply (i j : {j // ¬ IsIrrZ a (S j).obj}) :
    cartanOneBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j =
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i.val j.val :=
  Matrix.toBlock_apply _ _ _ _ _

include π hπ ha in
open Classical in
/-- **The Cartan determinant factors over the `Irr_z` partition**: the determinant of the
Cartan matrix is the product of the determinants of its `Irr_z` block and its complementary
block. -/
theorem cartanMatrix_det_eq :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det =
      (cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det *
        (cartanOneBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det :=
  Matrix.twoBlockTriangular_det'
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive)
    (fun j ↦ IsIrrZ a (S j).obj) (fun i hi j hj ↦ by
      rw [cartanMatrix_apply]
      exact_mod_cast jordanHolderMultiplicity_eq_zero_of_isIrrZ_of_not_isIrrZ
        a P S hind π hπ ha i j hi hj)

end TauCeti
