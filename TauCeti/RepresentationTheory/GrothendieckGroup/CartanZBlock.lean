/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.RepresentationTheory.GrothendieckGroup.CartanMatrix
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
projective and simple modules over `R`, with covering maps `π j : P j → S j` that are projective
covers, as in `TauCeti.cartanMatrix`. The central element `a - 1` acts on each `P j` by an
endomorphism of the indecomposable module `P j`, so by Fitting's lemma it is nilpotent or
bijective there. The covering map detects which: it is bijective when `S j ∈ Irr_z`, and
nilpotent otherwise. A bijective (respectively nilpotent) scalar action stays nonzero
(respectively zero) on every composition factor, so every composition factor of `P j` lies in
`Irr_z` when `S j` does, and none does otherwise.

Consequently the Cartan matrix is block diagonal for the partition of the index set into
`Irr_z` and its complement: with `C_z` the diagonal block at `Irr_z` and `C₁` the other block,

`det C = det C_z * det C₁`.

## Main definitions

* `TauCeti.IsIrrZ`: a simple module lies in `Irr_z` for a central element `a`.
* `TauCeti.cartanZBlock`: the diagonal block of the Cartan matrix at `Irr_z`.
* `TauCeti.cartanOneBlock`: the complementary diagonal block.

## Main results

* `TauCeti.isIrrZ_iff_bijective_smulLeft_sub_one`: on a simple module, membership in `Irr_z`
  is bijectivity of `a - 1`.
* `TauCeti.bijective_smulLeft_sub_one_of_isIrrZ`: the action of `a - 1` on a projective cover
  of a simple module in `Irr_z` is bijective.
* `TauCeti.isNilpotent_smulLeft_sub_one_of_not_isIrrZ`: the action of `a - 1` on a projective
  cover of a simple module outside `Irr_z` is nilpotent.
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

universe u v

variable {R : Type u} [Ring R]

/-! ### The `Irr_z` predicate -/

/-- A module `T` lies in **`Irr_z`** for a central element `a` of `R` when `a` does not act on
`T` as the identity: some vector is moved by `a`. For a simple module `T` this is the condition
that `a - 1` is bijective on `T` (`TauCeti.isIrrZ_iff_bijective_smulLeft_sub_one`). -/
def IsIrrZ (a : R) (T : Type v) [AddCommGroup T] [Module R T] : Prop :=
  ∃ x : T, a • x ≠ x

variable {T T' : Type v} [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T'] {a : R}

/-- A difference of central elements is central: `a - 1` is central when `a` is. -/
theorem sub_one_mem_center (ha : a ∈ Set.center R) : a - 1 ∈ Set.center R := by
  rw [Set.mem_center_iff] at ha ⊢
  exact ⟨fun g ↦ (ha.comm g).sub_left (Commute.one_left g), fun b c ↦ (mul_assoc _ _ _).symm,
    fun b c ↦ mul_assoc _ _ _⟩

/-- Membership in `Irr_z` depends only on the isomorphism class of the module. -/
theorem IsIrrZ.congr (e : T ≃ₗ[R] T') : IsIrrZ a T ↔ IsIrrZ a T' :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨e x, fun h ↦ hx (e.injective (by rw [map_smul, h]))⟩,
    fun ⟨x, hx⟩ ↦ ⟨e.symm x, fun h ↦ hx (by
      have h2 := congrArg e h
      rwa [map_smul, LinearEquiv.apply_symm_apply] at h2)⟩⟩

/-- On a simple module, the endomorphism given by a central scalar is zero or bijective:
its kernel is a submodule, hence `⊥` or `⊤`, and its range is a submodule of a simple module. -/
theorem smulLeft_sub_one_eq_zero_or_bijective (ha : a ∈ Set.center R) [IsSimpleModule R T] :
    Module.End.smulLeft (M := T) (a - 1) (sub_one_mem_center ha) = 0 ∨
      Function.Bijective (Module.End.smulLeft (M := T) (a - 1) (sub_one_mem_center ha)) := by
  classical
  set f := Module.End.smulLeft (M := T) (a - 1) (sub_one_mem_center ha) with hf
  by_cases hker : LinearMap.ker f = ⊤
  · left
    ext x
    have hx : x ∈ LinearMap.ker f := hker.symm ▸ Submodule.mem_top
    simpa [hf] using LinearMap.mem_ker.mp hx
  · right
    have hkerbot : LinearMap.ker f = ⊥ := by
      rcases eq_bot_or_eq_top (LinearMap.ker f) with h | h
      · exact h
      · exact absurd h hker
    refine ⟨LinearMap.ker_eq_bot.mp hkerbot, ?_⟩
    rw [← LinearMap.range_eq_top]
    rcases eq_bot_or_eq_top (LinearMap.range f) with h | h
    · exfalso
      have hf0 : f = 0 := LinearMap.range_eq_bot.mp h
      exact hker (by simp [hf0])
    · exact h

/-- **Membership in `Irr_z` is bijectivity of `a - 1` on a simple module.** -/
theorem isIrrZ_iff_bijective_smulLeft_sub_one (ha : a ∈ Set.center R) [IsSimpleModule R T] :
    IsIrrZ a T ↔
      Function.Bijective (Module.End.smulLeft (M := T) (a - 1) (sub_one_mem_center ha)) := by
  have : Nontrivial T := IsSimpleModule.nontrivial R _
  rcases smulLeft_sub_one_eq_zero_or_bijective (T := T) ha with h | h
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

/-- Outside `Irr_z`, a central element acts on a simple module as the identity, so `a - 1`
acts as zero. -/
theorem smulLeft_sub_one_eq_zero_of_not_isIrrZ (ha : a ∈ Set.center R) [IsSimpleModule R T]
    (hT : ¬ IsIrrZ a T) :
    Module.End.smulLeft (M := T) (a - 1) (sub_one_mem_center ha) = 0 := by
  rcases smulLeft_sub_one_eq_zero_or_bijective (T := T) ha with h | h
  · exact h
  · exact absurd ((isIrrZ_iff_bijective_smulLeft_sub_one ha).mpr h) hT

/-! ### Scalar actions on subquotients -/

variable {M : Type v} [AddCommGroup M] [Module R M]

/-- Powers of a scalar endomorphism are scalar multiplications by the powers. -/
theorem smulLeft_pow_apply (c : R) (hc : c ∈ Set.center R) (n : ℕ) (x : M) :
    ((Module.End.smulLeft c hc) ^ n) x = (c ^ n) • x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have e1 : ((Module.End.smulLeft c hc) ^ (n + 1)) x = (c ^ n * c) • x := by
      rw [pow_succ, mul_apply_eq_comp, ih, Module.End.smulLeft_apply]
      exact smul_smul (c ^ n) c x
    rw [e1, pow_succ]

/-- A nilpotent scalar action kills every simple subquotient: the induced scalar on the
subquotient is nilpotent there, and a nilpotent endomorphism of a simple module is zero. -/
theorem not_isIrrZ_of_isNilpotent_smulLeft_subquotient (ha : a ∈ Set.center R)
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
      rwa [smulLeft_pow_apply] at h1
    have hz : ((a - 1) ^ n) • y = 0 :=
      Subtype.ext (by simpa using h0)
    rw [hz]
    exact Submodule.Quotient.mk_zero P
  obtain ⟨x, hx⟩ : ∃ x : N ⧸ P, x ≠ 0 := exists_ne (0 : N ⧸ P)
  have hψn : ((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
      Module.End R (N ⧸ P)) ^ n) x = 0 := by
    rw [smulLeft_pow_apply]
    exact hpow x
  rcases Nat.eq_zero_or_pos n with hn0 | _hn0
  · subst hn0
    exact hx (by simpa using hψn)
  · have hbijpow : Function.Bijective ((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
        Module.End R (N ⧸ P)) ^ n) := by
      have hfun : ⇑((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
          Module.End R (N ⧸ P)) ^ n) =
            (⇑(Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
              Module.End R (N ⧸ P)))^[n] :=
        funext fun y ↦ pow_apply_eq_iterate _ n y
      rw [hfun]
      exact hbij.iterate n
    exact hx (hbijpow.1 (by rw [hψn]; simp))

/-- A bijective scalar action stays nonzero on every simple subquotient of an Artinian module:
this is the simple-subquotient criterion for regularity of a central element. -/
theorem isIrrZ_of_bijective_smulLeft_subquotient (ha : a ∈ Set.center R) [IsArtinian R M]
    (hbij : Function.Bijective (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
      Module.End R M))
    (N : Submodule R M) (P : Submodule R N) [IsSimpleModule R (N ⧸ P)] :
    IsIrrZ a (N ⧸ P) := by
  have hreg : IsSMulRegular M (a - 1) := hbij.1
  obtain ⟨x, hx⟩ := ((TauCeti.isSMulRegular_iff_forall_simple_subquotient
    (sub_one_mem_center ha)).mp hreg) N P inferInstance
  exact ⟨x, fun hax ↦ hx (by rw [sub_smul, one_smul, hax, sub_self])⟩

/-! ### The action on projective covers -/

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
variable (hπ : ∀ j, IsProjectiveCover (π j))
variable (a) (ha : a ∈ Set.center R)

omit hS [IsArtinianRing R] in
/-- The scalar endomorphism `a - 1` of a projective commutes with its covering map: both sides
are multiplication by the central scalar `a - 1`. -/
theorem projectiveCover_comp_smulLeft_sub_one (j : I) :
    (π j) ∘ₗ (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
        Module.End R (P j).obj) =
      (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
        Module.End R (S j).obj) ∘ₗ (π j) := by
  ext x
  simp [Module.End.smulLeft_apply, map_smul]

omit hS [IsArtinianRing R] in
/-- Iterating the commutation of a covering map with the scalar endomorphism `a - 1`. -/
theorem projectiveCover_comp_smulLeft_sub_one_pow (j : I) (n : ℕ) (x : (P j).obj) :
    ((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
        Module.End R (S j).obj) ^ n) ((π j) x) =
      (π j) (((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
        Module.End R (P j).obj) ^ n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hcomp : ∀ y : (P j).obj, (π j)
        ((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
          Module.End R (P j).obj) y) =
        (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
          Module.End R (S j).obj) ((π j) y) := by
      intro y
      have h := LinearMap.congr_fun (projectiveCover_comp_smulLeft_sub_one a P S π ha j) y
      simpa only [LinearMap.comp_apply] using h
    rw [pow_succ, mul_apply_eq_comp, ← hcomp, ih, pow_succ, mul_apply_eq_comp]

include hind hπ in
/-- **The action of `a - 1` on a projective cover of a simple module in `Irr_z` is bijective.**
Fitting's lemma leaves nilpotent or bijective; nilpotence would descend along the covering map
to the simple top, where `a - 1` is bijective. -/
theorem bijective_smulLeft_sub_one_of_isIrrZ (j : I) (hj : IsIrrZ a (S j).obj) :
    Function.Bijective (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
      Module.End R (P j).obj) := by
  have : Module.Finite R (P j).obj := (finiteProjectiveModules_iff.mp (P j).property).1
  have hfl : IsFiniteLength R (P j).obj := isFiniteLength_of_finite R _
  have : IsNoetherian R (P j).obj := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have : IsArtinian R (P j).obj := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).2
  rcases (hind j).isNilpotent_or_bijective
      (Module.End.smulLeft (a - 1) (sub_one_mem_center ha)) with hnil | hbij
  · exfalso
    obtain ⟨n, hn⟩ := hnil
    have hT : Function.Bijective (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
        Module.End R (S j).obj) :=
      (isIrrZ_iff_bijective_smulLeft_sub_one ha).mp hj
    have hTbij : Function.Bijective ((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
        Module.End R (S j).obj) ^ n) := by
      have hfun : ⇑((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
          Module.End R (S j).obj) ^ n) =
            (⇑(Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
              Module.End R (S j).obj))^[n] :=
        funext fun y ↦ pow_apply_eq_iterate _ n y
      rw [hfun]
      exact hT.iterate n
    have : Nontrivial (S j).obj := IsSimpleModule.nontrivial R _
    obtain ⟨y, hy⟩ : ∃ y : (S j).obj, y ≠ 0 := exists_ne (0 : (S j).obj)
    obtain ⟨x, hx⟩ := (hπ j).surjective y
    have h0 : ((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
        Module.End R (S j).obj) ^ n) y = 0 := by
      rw [← hx, projectiveCover_comp_smulLeft_sub_one_pow a P S π ha j n x, hn]
      simp
    exact hy (hTbij.1 (by rw [h0]; simp))
  · exact hbij

include hind hπ in
/-- **The action of `a - 1` on a projective cover of a simple module outside `Irr_z` is
nilpotent.** Fitting's lemma leaves nilpotent or bijective; bijectivity would force the
covering map, which kills `a - 1` on the top, to vanish. -/
theorem isNilpotent_smulLeft_sub_one_of_not_isIrrZ (j : I) (hj : ¬ IsIrrZ a (S j).obj) :
    IsNilpotent (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
      Module.End R (P j).obj) := by
  have : Module.Finite R (P j).obj := (finiteProjectiveModules_iff.mp (P j).property).1
  have hfl : IsFiniteLength R (P j).obj := isFiniteLength_of_finite R _
  have : IsNoetherian R (P j).obj := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have : IsArtinian R (P j).obj := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).2
  rcases (hind j).isNilpotent_or_bijective
      (Module.End.smulLeft (a - 1) (sub_one_mem_center ha)) with hnil | hbij
  · exact hnil
  · exfalso
    have hT : (Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
        Module.End R (S j).obj) = 0 :=
      smulLeft_sub_one_eq_zero_of_not_isIrrZ ha hj
    have hcomp0 : ∀ x : (P j).obj, (π j)
        ((Module.End.smulLeft (a - 1) (sub_one_mem_center ha) :
          Module.End R (P j).obj) x) = 0 := by
      intro x
      have h := LinearMap.congr_fun (projectiveCover_comp_smulLeft_sub_one a P S π ha j) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hT] at h
      simpa using h
    have : Nontrivial (S j).obj := IsSimpleModule.nontrivial R _
    obtain ⟨y, hy⟩ : ∃ y : (S j).obj, y ≠ 0 := exists_ne (0 : (S j).obj)
    obtain ⟨x, hx⟩ := (hπ j).surjective y
    obtain ⟨x', hx'⟩ := hbij.2 x
    exact hy (by rw [← hx, ← hx']; exact hcomp0 x')

/-! ### Composition factors of projective covers -/

include hind π hπ ha in
/-- **Composition factors of `P j` lie in `Irr_z` when `S j` does**: if a simple module outside
`Irr_z` occurred in `P j`, the bijective action of `a - 1` on `P j` would be nonzero on that
factor, contradicting its simplicity dichotomy. -/
theorem jordanHolderMultiplicity_eq_zero_of_not_isIrrZ_of_isIrrZ (i j : I)
    (hi : ¬ IsIrrZ a (S i).obj) (hj : IsIrrZ a (S j).obj) :
    jordanHolderMultiplicity R
      (⟨(P j).obj, (ModuleCat.isFG_iff (P j).obj).mpr
        (finiteProjectiveModules_iff.mp (P j).property).1⟩ : FGModuleCat.{u} R)
      (S i) = 0 := by
  by_contra hne
  have : Module.Finite R (P j).obj := (finiteProjectiveModules_iff.mp (P j).property).1
  have hfl : IsFiniteLength R (P j).obj := isFiniteLength_of_finite R _
  have : IsNoetherian R (P j).obj := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have : IsArtinian R (P j).obj := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).2
  have hne' : jordanHolderMultiplicity R (P j).obj (S i).obj ≠ 0 := hne
  obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R (P j).obj
  rw [jordanHolderMultiplicity_ne_zero_iff s hbot htop] at hne'
  obtain ⟨idx, hidx⟩ := hne'
  have := hidx.isSimpleModule
  have hF : IsIrrZ a (↥(s idx.succ) ⧸
      Submodule.comap (s idx.succ).subtype (s idx.castSucc)) :=
    isIrrZ_of_bijective_smulLeft_subquotient ha
      (bijective_smulLeft_sub_one_of_isIrrZ a P S hind π hπ ha j hj) _ _
  obtain ⟨e⟩ := isCompositionFactorAt_iff.mp hidx
  exact hi ((IsIrrZ.congr e).mp hF)

include hind π hπ ha in
/-- **No composition factor of `P j` lies in `Irr_z` when `S j` does not**: if a simple module
in `Irr_z` occurred in `P j`, the nilpotent action of `a - 1` on `P j` would kill that factor,
contradicting its simplicity dichotomy. -/
theorem jordanHolderMultiplicity_eq_zero_of_isIrrZ_of_not_isIrrZ (i j : I)
    (hi : IsIrrZ a (S i).obj) (hj : ¬ IsIrrZ a (S j).obj) :
    jordanHolderMultiplicity R
      (⟨(P j).obj, (ModuleCat.isFG_iff (P j).obj).mpr
        (finiteProjectiveModules_iff.mp (P j).property).1⟩ : FGModuleCat.{u} R)
      (S i) = 0 := by
  by_contra hne
  have : Module.Finite R (P j).obj := (finiteProjectiveModules_iff.mp (P j).property).1
  have hfl : IsFiniteLength R (P j).obj := isFiniteLength_of_finite R _
  have : IsNoetherian R (P j).obj := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have : IsArtinian R (P j).obj := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).2
  have hne' : jordanHolderMultiplicity R (P j).obj (S i).obj ≠ 0 := hne
  obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R (P j).obj
  rw [jordanHolderMultiplicity_ne_zero_iff s hbot htop] at hne'
  obtain ⟨idx, hidx⟩ := hne'
  have := hidx.isSimpleModule
  have hF : ¬ IsIrrZ a (↥(s idx.succ) ⧸
      Submodule.comap (s idx.succ).subtype (s idx.castSucc)) :=
    not_isIrrZ_of_isNilpotent_smulLeft_subquotient ha
      (isNilpotent_smulLeft_sub_one_of_not_isIrrZ a P S hind π hπ ha j hj) _ _
  obtain ⟨e⟩ := isCompositionFactorAt_iff.mp hidx
  exact hF ((IsIrrZ.congr e).mpr hi)

/-! ### The block factorisation of the Cartan determinant -/

variable [Fintype I] [DecidableEq I]

/-- **The `z`-block of the Cartan matrix**: the diagonal block of `TauCeti.cartanMatrix` at the
indices in `Irr_z`. -/
noncomputable def cartanZBlock :
    Matrix {j // IsIrrZ a (S j).obj} {j // IsIrrZ a (S j).obj} ℤ :=
  (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).toBlock
    (fun j ↦ IsIrrZ a (S j).obj) (fun j ↦ IsIrrZ a (S j).obj)

/-- **The complementary block of the Cartan matrix**: the diagonal block of
`TauCeti.cartanMatrix` at the indices outside `Irr_z`. -/
noncomputable def cartanOneBlock :
    Matrix {j // ¬ IsIrrZ a (S j).obj} {j // ¬ IsIrrZ a (S j).obj} ℤ :=
  (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).toBlock
    (fun j ↦ ¬ IsIrrZ a (S j).obj) (fun j ↦ ¬ IsIrrZ a (S j).obj)

include π hπ ha in
open Classical in
/-- **The Cartan determinant factors over the `Irr_z` partition**: ordering the simple modules
with `Irr_z` first makes the Cartan matrix block diagonal, so its determinant is the product of
the determinants of the two blocks. -/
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
