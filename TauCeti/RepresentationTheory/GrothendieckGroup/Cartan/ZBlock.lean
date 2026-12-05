/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Basic
public import TauCeti.RingTheory.Artinian.FiniteLength
public import TauCeti.RingTheory.CompositionSeries.Multiplicity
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
* `TauCeti.bijective_smulLeft_sub_one_of_isIrrZ`: the action of `a - 1` on a cover
  of a simple module in `Irr_z` is bijective.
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
`T` as the identity: some vector is moved by `a`. For a simple module `T` this is the condition
that `a - 1` is bijective on `T` (`TauCeti.isIrrZ_iff_bijective_smulLeft_sub_one`). -/
def IsIrrZ (a : R) (T : Type v) [AddCommGroup T] [Module R T] : Prop :=
  ∃ x : T, a • x ≠ x

variable {T : Type v} [AddCommGroup T] [Module R T] {a : R}
variable {T' : Type w} [AddCommGroup T'] [Module R T']

/-- A difference of central elements is central: `a - 1` is central when `a` is. -/
theorem sub_one_mem_center (ha : a ∈ Set.center R) : a - 1 ∈ Set.center R :=
  (Subring.center R).sub_mem ha (Subring.center R).one_mem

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
      Function.Bijective (Module.End.smulLeft (M := T) (a - 1) (sub_one_mem_center ha)) := by
  have : Nontrivial T := IsSimpleModule.nontrivial R _
  rcases (LinearMap.bijective_or_eq_zero (Module.End.smulLeft (M := T) (a - 1)
    (sub_one_mem_center ha))).symm with h | h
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

/-- Outside `Irr_z`, `a` acts as the identity, so the scalar endomorphism `a - 1` is
zero. -/
theorem smulLeft_sub_one_eq_zero_of_not_isIrrZ (ha : a ∈ Set.center R)
    (hT : ¬ IsIrrZ a T) :
    Module.End.smulLeft (M := T) (a - 1) (sub_one_mem_center ha) = 0 := by
  ext x
  simp only [Module.End.smulLeft_apply, LinearMap.zero_apply, sub_smul, one_smul,
    not_isIrrZ_iff.mp hT x, sub_self]

/-! ### Scalar actions on subquotients -/

variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type v} [AddCommGroup N] [Module R N]

/-- A linear map intertwines the scalar endomorphisms of a central element: both composites
are multiplication by the central scalar `a - 1`. -/
theorem _root_.LinearMap.comp_smulLeft_sub_one (f : M →ₗ[R] N) (a : R)
    (ha : a ∈ Set.center R) :
    f ∘ₗ (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) : Module.End R M) =
      (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) : Module.End R N) ∘ₗ f := by
  ext x
  simp [Module.End.smulLeft_apply, map_smul]

/-- A nilpotent scalar action of `a - 1` on `M` forces `a` to act as the identity on
every simple subquotient of `M`. -/
theorem not_isIrrZ_subquotient_of_isNilpotent_smulLeft_sub_one (ha : a ∈ Set.center R)
    (hnil : IsNilpotent (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
      Module.End R M))
    (N : Submodule R M) (P : Submodule R N) [IsSimpleModule R (N ⧸ P)] :
    ¬ IsIrrZ a (N ⧸ P) := by
  have : Nontrivial (N ⧸ P) := IsSimpleModule.nontrivial R _
  obtain ⟨n, hn⟩ := hnil
  intro hF
  have hbij : Function.Bijective (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
      Module.End R (N ⧸ P)) :=
    (isIrrZ_iff_bijective_smulLeft_sub_one ha).mp hF
  have hpow : ∀ x : N ⧸ P, ((a - 1) ^ n) • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective P x
    rw [← Submodule.Quotient.mk_smul]
    have h0 : ((a - 1) ^ n) • (y : M) = 0 := by
      have h1 : ((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
          Module.End R M) ^ n) (y : M) = 0 := by
        rw [hn]
        rfl
      rwa [Module.End.pow_apply_eq_pow_smul _ (Module.End.smulLeft_apply _ _)] at h1
    have hz : ((a - 1) ^ n) • y = 0 :=
      Subtype.ext (by simpa using h0)
    rw [hz]
    exact Submodule.Quotient.mk_zero P
  obtain ⟨x, hx⟩ : ∃ x : N ⧸ P, x ≠ 0 := exists_ne (0 : N ⧸ P)
  have hψn : ((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
      Module.End R (N ⧸ P)) ^ n) x = 0 := by
    rw [Module.End.pow_apply_eq_pow_smul _ (Module.End.smulLeft_apply _ _)]
    exact hpow x
  exact hx ((Module.End.iterate_bijective hbij n).1 (by rw [hψn]; simp))

/-- A regular scalar action of `a - 1` on an Artinian module stays nonzero on every
simple subquotient: some vector of the subquotient is moved by `a`. -/
theorem isIrrZ_subquotient_of_isSMulRegular_sub_one (ha : a ∈ Set.center R) [IsArtinian R M]
    (hreg : IsSMulRegular M (a - 1))
    (N : Submodule R M) (P : Submodule R N) [IsSimpleModule R (N ⧸ P)] :
    IsIrrZ a (N ⧸ P) := by
  obtain ⟨x, hx⟩ := ((TauCeti.isSMulRegular_iff_forall_simple_subquotient
    (sub_one_mem_center ha)).mp hreg) N P inferInstance
  exact ⟨x, fun hax ↦ hx (by rw [sub_smul, one_smul, hax, sub_self])⟩


/-- **The action of `a - 1` on a finite-length indecomposable module covering a simple
module in `Irr_z` is bijective.** -/
theorem bijective_smulLeft_sub_one_of_isIrrZ_of_surjective (a : R) (ha : a ∈ Set.center R)
    [IsNoetherian R M] [IsArtinian R M] [IsSimpleModule R T]
    (hM : IsIndecomposableModule R M) (f : M →ₗ[R] T) (hf : Function.Surjective f)
    (hT : IsIrrZ a T) :
    Function.Bijective (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
      Module.End R M) := by
  rcases hM.isNilpotent_or_bijective
      (Module.End.smulLeft (a - 1) (sub_one_mem_center ha)) with hnil | hbij
  · exfalso
    obtain ⟨n, hn⟩ := hnil
    have hTbij : Function.Bijective ((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
        Module.End R T) ^ n) :=
      Module.End.iterate_bijective
        ((isIrrZ_iff_bijective_smulLeft_sub_one ha).mp hT) n
    have : Nontrivial T := IsSimpleModule.nontrivial R _
    obtain ⟨y, hy⟩ : ∃ y : T, y ≠ 0 := exists_ne (0 : T)
    obtain ⟨x, hx⟩ := hf y
    have h0 : ((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
        Module.End R T) ^ n) y = 0 := by
      rw [← hx, Module.End.pow_apply_of_comp_eq
        (LinearMap.comp_smulLeft_sub_one f a ha) n x, hn]
      simp
    exact hy (hTbij.1 (by rw [h0]; simp))
  · exact hbij

/-- **The action of `a - 1` on a finite-length indecomposable module covering a simple
module outside `Irr_z` is nilpotent.** -/
theorem isNilpotent_smulLeft_sub_one_of_not_isIrrZ_of_surjective (a : R)
    (ha : a ∈ Set.center R) [IsNoetherian R M] [IsArtinian R M] [IsSimpleModule R T]
    (hM : IsIndecomposableModule R M) (f : M →ₗ[R] T) (hf : Function.Surjective f)
    (hT : ¬ IsIrrZ a T) :
    IsNilpotent (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
      Module.End R M) := by
  rcases hM.isNilpotent_or_bijective
      (Module.End.smulLeft (a - 1) (sub_one_mem_center ha)) with hnil | hbij
  · exact hnil
  · exfalso
    have hT0 : (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
        Module.End R T) = 0 :=
      smulLeft_sub_one_eq_zero_of_not_isIrrZ ha hT
    have hcomp0 : ∀ x : M, f
        ((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
          Module.End R M) x) = 0 := by
      intro x
      have h := LinearMap.congr_fun (LinearMap.comp_smulLeft_sub_one f a ha) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hT0] at h
      simpa using h
    have : Nontrivial T := IsSimpleModule.nontrivial R _
    obtain ⟨y, hy⟩ : ∃ y : T, y ≠ 0 := exists_ne (0 : T)
    obtain ⟨x, hx⟩ := hf y
    obtain ⟨x', hx'⟩ := hbij.2 x
    exact hy (by rw [← hx, ← hx']; exact hcomp0 x')

/-- **Composition factors of a finite-length indecomposable module lie in `Irr_z` when the
simple module it covers does.** -/
theorem jordanHolderMultiplicity_eq_zero_of_not_isIrrZ_of_isIrrZ_of_surjective
    (a : R) (ha : a ∈ Set.center R) [IsNoetherian R M] [IsArtinian R M]
    [IsSimpleModule R T] [IsSimpleModule R T']
    (hM : IsIndecomposableModule R M) (f : M →ₗ[R] T) (hf : Function.Surjective f)
    (hi : ¬ IsIrrZ a T') (hj : IsIrrZ a T) :
    jordanHolderMultiplicity R M T' = 0 := by
  by_contra hne
  have hne' : jordanHolderMultiplicity R M T' ≠ 0 := hne
  obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R M
  rw [jordanHolderMultiplicity_ne_zero_iff s hbot htop] at hne'
  obtain ⟨idx, hidx⟩ := hne'
  have := hidx.isSimpleModule
  have hbij := bijective_smulLeft_sub_one_of_isIrrZ_of_surjective a ha hM f hf hj
  have hF : IsIrrZ a (↥(s idx.succ) ⧸
      Submodule.comap (s idx.succ).subtype (s idx.castSucc)) :=
    isIrrZ_subquotient_of_isSMulRegular_sub_one ha
      (fun _ _ h ↦ hbij.1 (by simpa [Module.End.smulLeft_apply] using h)) _ _
  obtain ⟨e⟩ := isCompositionFactorAt_iff.mp hidx
  exact hi ((LinearEquiv.isIrrZ_iff e).mp hF)

/-- **No composition factor of a finite-length indecomposable module lies in `Irr_z` when
the simple module it covers does not.** -/
theorem jordanHolderMultiplicity_eq_zero_of_isIrrZ_of_not_isIrrZ_of_surjective
    (a : R) (ha : a ∈ Set.center R) [IsNoetherian R M] [IsArtinian R M]
    [IsSimpleModule R T] [IsSimpleModule R T']
    (hM : IsIndecomposableModule R M) (f : M →ₗ[R] T) (hf : Function.Surjective f)
    (hi : IsIrrZ a T') (hj : ¬ IsIrrZ a T) :
    jordanHolderMultiplicity R M T' = 0 := by
  by_contra hne
  have hne' : jordanHolderMultiplicity R M T' ≠ 0 := hne
  obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R M
  rw [jordanHolderMultiplicity_ne_zero_iff s hbot htop] at hne'
  obtain ⟨idx, hidx⟩ := hne'
  have := hidx.isSimpleModule
  have hF : ¬ IsIrrZ a (↥(s idx.succ) ⧸
      Submodule.comap (s idx.succ).subtype (s idx.castSucc)) :=
    not_isIrrZ_subquotient_of_isNilpotent_smulLeft_sub_one ha
      (isNilpotent_smulLeft_sub_one_of_not_isIrrZ_of_surjective a ha hM f hf hj) _ _
  obtain ⟨e⟩ := isCompositionFactorAt_iff.mp hidx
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
    Function.Bijective (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
      Module.End R (P j).obj) :=
  bijective_smulLeft_sub_one_of_isIrrZ_of_surjective a ha (hind j) (π j) (hπ j) hj

include hind hπ in
/-- **The action of `a - 1` on a cover of a simple module outside `Irr_z` is nilpotent.** -/
theorem isNilpotent_smulLeft_sub_one_of_not_isIrrZ (j : I) (hj : ¬ IsIrrZ a (S j).obj) :
    IsNilpotent (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
      Module.End R (P j).obj) :=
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
    a ha (hind j) (π j) (hπ j) hi hj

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
  jordanHolderMultiplicity_eq_zero_of_isIrrZ_of_not_isIrrZ_of_surjective
    a ha (hind j) (π j) (hπ j) hi hj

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
        (cartanOneBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det := by
  classical
  have h := Matrix.twoBlockTriangular_det'
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive)
    (fun j ↦ IsIrrZ a (S j).obj) (fun i hi j hj ↦ by
      rw [cartanMatrix_apply]
      exact_mod_cast jordanHolderMultiplicity_eq_zero_of_isIrrZ_of_not_isIrrZ
        a P S hind π hπ ha i j hi hj)
  exact h

end TauCeti
