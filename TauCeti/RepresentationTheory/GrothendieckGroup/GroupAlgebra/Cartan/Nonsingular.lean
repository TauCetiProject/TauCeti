/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RepresentationTheory.Maschke
public import TauCeti.Algebra.MonoidAlgebra.TotalQuotient
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.ZBlock
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Cartan.Induction
public import TauCeti.RepresentationTheory.Induction.Artin.Spanning
public import TauCeti.RingTheory.CompositionSeries.MultiplicativeFunctions

/-!
# Nonsingularity of the Cartan matrix of a finite group algebra

Let `k` be a field and `G` a finite group. This file proves Serre's theorem on the finiteness of
the cokernel of the Cartan map `K₀(proj k[G]) → G₀(mod k[G])` (Serre, *Linear Representations of
Finite Groups*, Theorem 35): multiplication by `|G|` carries `G₀(mod k[G])` into the image of the
Cartan map (`TauCeti.natCard_nsmul_mem_range_cartanMap`). Consequently, for any finite exhaustive
families of pairwise nonisomorphic indecomposable projectives `(P i)` and simple modules `(S i)`
over `k[G]`, the determinant of the Cartan matrix `C` divides `|G| ^ |I|`
(`TauCeti.det_cartanMatrix_dvd_natCard_pow`) and is therefore nonzero
(`TauCeti.det_cartanMatrix_ne_zero`).

Combined with the block factorisation of the Cartan determinant for a central element `a` of
`k[G]` (`TauCeti.cartanMatrix_det_eq` in `Cartan/ZBlock.lean`), this yields the nonsingularity of
both diagonal blocks: `det C_z ≠ 0` (`TauCeti.det_cartanZBlock_ne_zero`) and `det C₁ ≠ 0`
(`TauCeti.det_cartanOneBlock_ne_zero`).

Finally, for a finite field `k` of characteristic `ℓ` and any central element `a ∈ Set.center k[Δ]`,
nonsingularity of the `Irr_z`-block `C_z` is shown to be equivalent to the vanishing principle for
`ℚ≥0`-valued functions multiplicative in short exact sequences on the class `𝒞` of finite
`k[Δ]`-modules on which `a` fixes no nonzero vector
(`TauCeti.det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one`): every such function equal
to `1` on projective modules is identically `1` on `𝒞`. Combining this with
`TauCeti.det_cartanZBlock_ne_zero` yields the unconditional multiplicative-function theorem over
a finite field (`TauCeti.forall_multiplicative_eq_one`).

## Proof

1. **Modular Artin induction into the Cartan image**: over a semisimple ring `R`,
   `TauCeti.cartanMap R` is bijective (`TauCeti.cartanMap_bijective_of_isSemisimpleRing`). In
   prime characteristic `p`, every subgroup `D ≤ G` with `¬ p ∣ |D|` has `k[D]` semisimple by
   Maschke's theorem, so `cartanMap k[D]` is surjective. Since `cartanMap` commutes with induction
   (`Subgroup.cartanMap_comp_projIndK0`),
   `TauCeti.indCyclicCoprimeK0 k G p ≤ (cartanMap k[G]).range`, and
   `TauCeti.modularArtin_natCard_nsmul_mem_indCyclicCoprimeK0` places `|G| • x` in the range of
   `cartanMap k[G]`. In characteristic zero, `k[G]` is already semisimple.
2. **Nonsingularity of `C` and `C_z`**: lifting `|G| • [S j]` along `cartanMap k[G]` gives an
   integer matrix `W` with `C * W = |G| • 1`, so `det C * det W = |G| ^ |I| ≠ 0`. Factoring
   `det C = det C_z * det C₁` gives `det C_z ≠ 0` and `det C₁ ≠ 0`.
3. **Equivalence with multiplicative functions on `𝒞`**: if `det C_z ≠ 0`, expanding `φ(P j) = 1`
   along composition factors gives `φ(S j) ≠ 0` (since `[P j : S j] ≥ 1`) and
   `(C_z)ᵀ (log φ(S i)) = 0`, forcing `φ(S i) = 1` for all `i ∈ Irr_z` and hence `φ(M) = 1` on `𝒞`.
   Conversely, if `det C_z = 0`, `Matrix.exists_vecMul_eq_zero_iff` produces a nonzero integer
   vector `v` with `v ᵥ* C_z = 0`, and `M ↦ ∏_{i ∈ Irr_z} 2 ^ (v i * [M : S i])` is multiplicative
   in short exact sequences, equals `1` on every finitely generated projective `k[Δ]`-module (as
   `P` expands in `K₀(proj k[Δ])` as a combination of the `P j`, and `[P j : S i] = 0` for
   `j ∉ Irr_z`), yet differs from `1` at a simple module `S i₀` with `v i₀ ≠ 0`.

## Main results

* `TauCeti.indCyclicCoprimeK0_le_range_cartanMap`: classes induced from cyclic subgroups of order
  prime to `p` lie in the image of `cartanMap k[G]`.
* `TauCeti.natCard_nsmul_mem_range_cartanMap`: `|G| • x` lies in the image of `cartanMap k[G]`
  for every `x ∈ G₀(mod k[G])` and every field `k`.
* `TauCeti.det_cartanMatrix_dvd_natCard_pow`, `TauCeti.det_cartanMatrix_ne_zero`: the Cartan
  determinant of `k[G]` divides `|G| ^ |I|` and is nonzero (Serre, Theorem 35).
* `TauCeti.jordanHolderMultiplicity_projective_eq_sum_cartanMatrix`: the Jordan–Hölder
  multiplicity of a simple module `S i` in a finitely generated projective module `Q` is the
  `K₀`-coordinate combination of the `i`-th row of the Cartan matrix.
* `TauCeti.det_cartanZBlock_ne_zero`, `TauCeti.det_cartanOneBlock_ne_zero`: both diagonal blocks
  of the Cartan matrix relative to a central element have nonzero determinant.
* `TauCeti.det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one`: over a finite field `k` of
  characteristic `ℓ` and central `a ∈ k[Δ]`, `det C_z ≠ 0` holds if and only if every `ℚ≥0`-valued
  function multiplicative in short exact sequences on `𝒞` and equal to `1` on projective modules
  in `𝒞` is identically `1` on `𝒞`.
* `TauCeti.forall_multiplicative_eq_one`: unconditional multiplicative-function theorem over a
  finite field.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Theorem 35.
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, Lemma 2.10.
* Ibrahim Assem, Daniel Simson and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras I*, Chapter III, Section 3.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty ZeroObject
open scoped MonoidAlgebra Matrix

namespace TauCeti

universe u v

/-! ### Modular Artin induction into the image of the Cartan map -/

section CartanImage

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- **Classes induced from prime-to-`p` cyclic subgroups lie in the Cartan image.** In prime
characteristic `p`, every class induced from a cyclic subgroup of order prime to `p` lies in the
range of `TauCeti.cartanMap k[G]`. -/
theorem indCyclicCoprimeK0_le_range_cartanMap (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    indCyclicCoprimeK0 k G p ≤ (cartanMap k[G]).range := by
  refine (indClassesK0_le_iff k).mpr fun D hD y ↦ ?_
  have hndvd : ¬ p ∣ Nat.card D := (hp.out.coprime_iff_not_dvd).mp hD.2
  have hne : (Nat.card D : k) ≠ 0 := by
    rwa [Ne, CharP.cast_eq_zero_iff k p]
  have : NeZero (Nat.card D : k) := ⟨hne⟩
  obtain ⟨z, rfl⟩ := (cartanMap_bijective_of_isSemisimpleRing k[↥D]).surjective y
  refine ⟨projIndK0 k D z, ?_⟩
  have hcomp := DFunLike.congr_fun (Subgroup.cartanMap_comp_projIndK0 (k := k) D) z
  simpa only [AddMonoidHom.comp_apply] using hcomp

/-- **Serre's theorem on the cokernel of the Cartan map.** For any field `k` and finite group `G`,
`|G|` kills the cokernel of `TauCeti.cartanMap k[G]`: `|G| • x` lies in the image of the Cartan map
for every `x ∈ G₀(mod k[G])`. -/
theorem natCard_nsmul_mem_range_cartanMap
    (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    Nat.card G • x ∈ (cartanMap k[G]).range := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    exact indCyclicCoprimeK0_le_range_cartanMap p
      (modularArtin_natCard_nsmul_mem_indCyclicCoprimeK0 p x)
  · have : CharZero k := CharP.charP_to_charZero k
    have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    exact (cartanMap_bijective_of_isSemisimpleRing k[G]).surjective (Nat.card G • x)

end CartanImage

/-! ### Nonsingularity of the Cartan matrix and its `Irr_z` block -/

section Nonsingular

variable {k G : Type u} [Field k] [Group G] [Finite G]
variable {I : Type v} [Fintype I] [DecidableEq I]
variable (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
variable (S : I → FGModuleCat.{u} k[G]) [hS : ∀ i, IsSimpleModule k[G] (S i)]
variable (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
variable (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
variable (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
variable (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
variable (hSexhaustive : IsExhaustiveSimpleFamily S)

/-- **The Cartan determinant divides `|G| ^ |I|`.** For any field `k` and finite group `G`, the
determinant of the Cartan matrix of `k[G]` divides `|G| ^ |I|`. -/
theorem det_cartanMatrix_dvd_natCard_pow :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ∣
      (Nat.card G : ℤ) ^ Fintype.card I := by
  classical
  -- Lift `|G| • [S j]` along `cartanMap k[G]` to build `W : Matrix I I ℤ` with `C * W = |G| • 1`.
  set bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  set bS := simpleClassBasis S hSnoniso hSexhaustive
  have hlift (j : I) : ∃ y, cartanMap k[G] y = Nat.card G • bS j :=
    natCard_nsmul_mem_range_cartanMap (bS j)
  choose y hy using hlift
  let W : Matrix I I ℤ := Matrix.of fun i j ↦ bP.repr (y j) i
  have hmul : cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive * W =
      (Nat.card G : ℤ) • (1 : Matrix I I ℤ) := by
    rw [cartanMatrix_eq_toMatrix]
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hrepr : bS.repr (cartanMap k[G] (y j)) i =
        ∑ l : I,
          LinearMap.toMatrix bP bS (cartanMap k[G]).toIntLinearMap i l * W l j := by
      conv_lhs => rw [← bP.sum_repr (y j)]
      rw [map_sum, map_sum, ← FunLike.evalAddMonoidHom_apply (I →₀ ℤ) i, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [FunLike.evalAddMonoidHom_apply, map_zsmul, map_zsmul, LinearMap.toMatrix_apply,
        AddMonoidHom.coe_toIntLinearMap, FunLike.coe_smul, Pi.smul_apply, zsmul_eq_mul,
        Int.cast_id, mul_comm]
      rfl
    rw [← hrepr, hy j, map_nsmul, bS.repr_self, FunLike.coe_smul, Pi.smul_apply,
      Finsupp.single_apply, nsmul_eq_mul]
  refine ⟨W.det, ?_⟩
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  exact hdet.symm

/-- **Serre's Theorem 35: the Cartan matrix of a finite group algebra is nonsingular.** For any
field `k` and finite group `G`, the Cartan matrix of `k[G]` has nonzero determinant. -/
theorem det_cartanMatrix_ne_zero :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 := by
  intro h0
  have hdvd := det_cartanMatrix_dvd_natCard_pow P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  rw [h0, zero_dvd_iff] at hdvd
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hdvd

omit [DecidableEq I] in
/-- **Jordan–Hölder multiplicity of a projective module via the Cartan matrix.** For any finitely
generated projective `k[G]`-module `Q` and simple module `S i`, the multiplicity `[Q : S i]` is
the combination of the `i`-th row of the Cartan matrix weighted by the `K₀`-coordinates of `[Q]`
in the indecomposable projective basis. -/
theorem jordanHolderMultiplicity_projective_eq_sum_cartanMatrix
    (Q : (finiteProjectiveModules k[G]).FullSubcategory)
    [IsNoetherian k[G] Q.obj] [IsArtinian k[G] Q.obj] (i : I) :
    (jordanHolderMultiplicity k[G] Q.obj (S i) : ℤ) =
      ∑ j : I,
        (indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive).repr (ExactK0.of Q) j *
          cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j := by
  classical
  set bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  have h1 : jordanHolderCoordinate k[G] (S i) (cartanMap k[G] (ExactK0.of Q)) =
      (jordanHolderMultiplicity k[G] Q.obj (S i) : ℤ) := by
    rw [cartanMap_of, jordanHolderCoordinate_of]
  rw [← h1]
  conv_lhs => rw [← bP.sum_repr (ExactK0.of Q)]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, map_zsmul, indecomposableProjectiveClassBasis_apply, cartanMap_of,
    jordanHolderCoordinate_of, zsmul_eq_mul, cartanMatrix_apply, Int.cast_id]

section ZBlock

variable (a : k[G]) (ha : a ∈ Set.center k[G])
variable (π : ∀ j : I, (P j).obj →ₗ[k[G]] (S j).obj) (hπ : ∀ j, Function.Surjective (π j))

include π hπ ha in
open Classical in
/-- **Nonsingularity of the `Irr_z`-block of the Cartan matrix.** For any central element `a` of
`k[G]` and surjective covering maps `π j : P j ↠ S j`, the diagonal block `C_z` at the simple
modules moved by `a` has nonzero determinant. -/
theorem det_cartanZBlock_ne_zero :
    (cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 := by
  have hdet := det_cartanMatrix_ne_zero P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  rw [cartanMatrix_det_eq a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive π hπ ha] at hdet
  exact left_ne_zero_of_mul hdet

include π hπ ha in
open Classical in
/-- **Nonsingularity of the complementary block of the Cartan matrix.** For any central element `a`
of `k[G]` and surjective covering maps `π j : P j ↠ S j`, the diagonal block `C₁` at the simple
modules fixed by `a` has nonzero determinant. -/
theorem det_cartanOneBlock_ne_zero :
    (cartanOneBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 := by
  have hdet := det_cartanMatrix_ne_zero P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  rw [cartanMatrix_det_eq a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive π hπ ha] at hdet
  exact right_ne_zero_of_mul hdet

end ZBlock

end Nonsingular

/-! ### Equivalence with multiplicative functions on `𝒞` over a finite field -/

section MultiplicativeEquiv

/-- If left multiplication by `a - 1` is bijective on an `R`-module `M`, then `a` fixes no
nonzero vector in `M`. -/
private theorem eq_zero_of_smul_eq_self_of_bijective_smulLeft_sub_one {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] {a : R} {ha1 : a - 1 ∈ Set.center R}
    (hbij : Function.Bijective (Module.End.smulLeft (a - 1) ha1 : Module.End R M))
    (m : M) (hm : a • m = m) : m = 0 :=
  hbij.1 <| by rw [map_zero, Module.End.smulLeft_apply, sub_smul, one_smul, hm, sub_self]

/-- On an indecomposable projective cover `P j ↠ S j` with `S j ∈ Irr_z`, the central element `a`
fixes no nonzero vector. -/
private theorem eq_zero_of_smul_eq_self_of_isIrrZ {R P S : Type u} [Ring R] [IsArtinianRing R]
    [AddCommGroup P] [Module R P] [Module.Finite R P] (hind : IsIndecomposableModule R P)
    [AddCommGroup S] [Module R S] [IsSimpleModule R S]
    {a : R} (ha : a ∈ Set.center R) (π : P →ₗ[R] S) (hπ : Function.Surjective π)
    (hirr : IsIrrZ a S) (m : P) (hm : a • m = m) : m = 0 :=
  eq_zero_of_smul_eq_self_of_bijective_smulLeft_sub_one
    (bijective_smulLeft_sub_one_of_isIrrZ_of_surjective a ha hind π hπ hirr) m hm

open Classical in
/-- Log-kernel step: if `det C_z ≠ 0`, `φ(S i) ≠ 0`, and `∏ i, φ(S i) ^ C_z(i, j) = 1` for every
`j ∈ Irr_z`, then `φ(S i) = 1` for all `i ∈ Irr_z`. -/
private theorem eq_one_of_prod_pow_cartanZBlock_eq_one
    {k Δ : Type u} [Field k] [Group Δ] [Finite Δ] {a : k[Δ]}
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (finiteProjectiveModules k[Δ]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[Δ]) [∀ i, IsSimpleModule k[Δ] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[Δ] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[Δ]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[Δ]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (hdet : (cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0)
    (c : {j : I // IsIrrZ a (S j).obj} → ℚ≥0)
    (hc_ne : ∀ i, c i ≠ 0)
    (hprod : ∀ j : {j : I // IsIrrZ a (S j).obj},
      ∏ i : {j : I // IsIrrZ a (S j).obj},
        c i ^ jordanHolderMultiplicity k[Δ] (P j.val).obj (S i.val) = 1)
    (i : {j : I // IsIrrZ a (S j).obj}) : c i = 1 := by
  let Iz := {j : I // IsIrrZ a (S j).obj}
  set Cz := cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  let CzR : Matrix Iz Iz ℝ := (Int.castRingHom ℝ).mapMatrix Cz
  let v : Iz → ℝ := fun idx ↦ Real.log (c idx : ℝ)
  -- Taking real logarithms turns the multiplicative system into `CzRᵀ *ᵥ v = 0`.
  have hker : CzRᵀ *ᵥ v = 0 := by
    ext j
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hprodR : (∏ idx : Iz, (c idx : ℝ) ^
        jordanHolderMultiplicity k[Δ] (P j.val).obj (S idx.val)) = 1 := by
      simpa only [map_prod, map_pow, map_one, NNRat.coe_castHom] using
        congrArg (NNRat.castHom ℝ) (hprod j)
    have hlog := congrArg Real.log hprodR
    rw [Real.log_one, Real.log_prod fun idx _ ↦ pow_ne_zero _ (by exact_mod_cast hc_ne idx)] at hlog
    rw [← hlog]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Real.log_pow, Matrix.transpose_apply]
    simp only [CzR, RingHom.mapMatrix_apply, Matrix.map_apply, Cz, cartanZBlock_apply,
      cartanMatrix_apply, v, Int.coe_castRingHom, Int.cast_natCast]
  have hdetR : CzRᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, ← RingHom.map_det]
    simpa using hdet
  have hpos : (0 : ℝ) < (c i : ℝ) :=
    lt_of_le_of_ne (NNRat.cast_nonneg _) (Ne.symm (by exact_mod_cast hc_ne i))
  have hlog0 : Real.log (c i : ℝ) = 0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetR hker) i
  have hreal1 : (c i : ℝ) = 1 :=
    ((Real.log_eq_zero.mp hlog0).resolve_left hpos.ne').resolve_right (by linarith)
  exact_mod_cast hreal1

open Classical in
/-- Forward direction of `det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one`: if
`det C_z ≠ 0`, then every multiplicative function on `𝒞_k` equal to `1` on projectives is `1`. -/
private theorem forall_multiplicative_eq_one_of_det_cartanZBlock_ne_zero
    {k Δ : Type u} [Field k] [Finite k] [Group Δ] [Finite Δ]
    {ℓ : ℕ} [CharP k ℓ] {a : k[Δ]} (ha : a ∈ Set.center k[Δ])
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (finiteProjectiveModules k[Δ]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[Δ]) [∀ i, IsSimpleModule k[Δ] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[Δ] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[Δ]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[Δ]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (π : ∀ j : I, (P j).obj →ₗ[k[Δ]] (S j).obj) (hπ : ∀ j, Function.Surjective (π j))
    (hdet : (cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0) :
    ∀ φ : ModuleCat.{u} k[Δ] → ℚ≥0,
      MultiplicativeInClass a ℓ φ →
      (∀ Q : ModuleCat.{u} k[Δ], Finite Q → (∀ m : Q, ℓ • m = 0) →
        (∀ m : Q, a • m = m → m = 0) → Module.Projective k[Δ] Q → φ Q = 1) →
      ∀ M : ModuleCat.{u} k[Δ], Finite M → (∀ m : M, ℓ • m = 0) →
        (∀ m : M, a • m = m → m = 0) → φ M = 1 := by
  let Iz := {j : I // IsIrrZ a (S j).obj}
  have : Finite k[Δ] := Module.finite_of_finite k
  have hchar (N : Type u) [AddCommGroup N] [Module k[Δ] N] (m : N) : ℓ • m = 0 := by
    rw [← Nat.cast_smul_eq_nsmul k[Δ], ← map_natCast (algebraMap k k[Δ]),
      CharP.cast_eq_zero k ℓ, map_zero, zero_smul]
  have hnonisoZ : Pairwise fun i j : Iz ↦ IsEmpty ((S i.val : Type u) ≃ₗ[k[Δ]] S j.val) :=
    fun _ _ h ↦ hSnoniso (Subtype.coe_ne_coe.mpr h)
  have hexhZ : ∀ (T : Type u) [AddCommGroup T] [Module k[Δ] T], IsSimpleModule k[Δ] T →
      Finite T → (∀ m : T, ℓ • m = 0) → (∀ m : T, a • m = m → m = 0) →
      ∃ i : Iz, Nonempty (T ≃ₗ[k[Δ]] S i.val) := fun T _ _ hT _ _ hzT ↦ by
    obtain ⟨i, ⟨e⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive (FGModuleCat.of k[Δ] T) hT
    have : Nontrivial T := IsSimpleModule.nontrivial k[Δ] T
    obtain ⟨x, hx0⟩ := exists_ne (0 : T)
    exact ⟨⟨i, e.isIrrZ_iff.mp (isIrrZ_iff_exists.mpr ⟨x, fun hax ↦ hx0 (hzT x hax)⟩)⟩, ⟨e⟩⟩
  intro φ hmul hproj M _ hℓM hzM
  have : Subsingleton (0 : ModuleCat.{u} k[Δ]) := ModuleCat.subsingleton_of_isZero (isZero_zero _)
  have hφ0 : φ 0 = 1 :=
    hproj 0 Finite.of_subsingleton (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ ↦ Subsingleton.elim _ _) inferInstance
  -- Expand `φ(P j) = 1` over the composition factors in `Irr_z` and deduce `φ(S j) ≠ 0`.
  have hprod_Pj (j : Iz) :
      ∏ i : Iz, φ (ModuleCat.of k[Δ] (S i.val)) ^
        jordanHolderMultiplicity k[Δ] (P j.val).obj (S i.val) = 1 := by
    have ⟨_, hpr⟩ := finiteProjectiveModules_iff.mp (P j.val).property
    have : Finite (P j.val).obj := Module.finite_of_finite k[Δ]
    have hzP := eq_zero_of_smul_eq_self_of_isIrrZ (hind j.val) ha (π j.val) (hπ j.val) j.property
    have hPj : φ (P j.val).obj = 1 := hproj _ inferInstance (hchar _) hzP hpr
    exact (eq_prod_pow_jordanHolderMultiplicity_of_multiplicative (a := a) (ℓ := ℓ)
      (S := fun i : Iz ↦ (S i.val : Type u)) hmul hφ0 hnonisoZ hexhZ
      (P j.val).obj (hchar _) hzP).symm.trans hPj
  have hφS_ne_zero (j : Iz) : φ (ModuleCat.of k[Δ] (S j.val)) ≠ 0 := fun h0 ↦ by
    have ⟨_⟩ := (finiteProjectiveModules_iff.mp (P j.val).property).1
    have := (ModuleCat.isFG_iff (S j.val).obj).mp (S j.val).property
    have hpos : 0 < jordanHolderMultiplicity k[Δ] (P j.val).obj (S j.val) := by
      have h1 := jordanHolderMultiplicity_le_of_surjective (S := (S j.val : Type u))
        (π j.val) (hπ j.val)
      rwa [jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv (S j.val)
        (LinearEquiv.refl k[Δ] _)] at h1
    exact one_ne_zero ((hprod_Pj j).symm.trans
      (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0, zero_pow hpos.ne'])))
  -- Apply the log-kernel lemma to force `φ(S i) = 1` on `Irr_z`, hence `φ(M) = 1`.
  have hφS_eq_one (i : Iz) : φ (ModuleCat.of k[Δ] (S i.val)) = 1 :=
    eq_one_of_prod_pow_cartanZBlock_eq_one P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
      hdet (fun idx ↦ φ (ModuleCat.of k[Δ] (S idx.val))) hφS_ne_zero hprod_Pj i
  rw [eq_prod_pow_jordanHolderMultiplicity_of_multiplicative (a := a) (ℓ := ℓ)
    (S := fun i : Iz ↦ (S i.val : Type u)) hmul hφ0 hnonisoZ hexhZ M hℓM hzM]
  exact Finset.prod_eq_one fun i _ ↦ by rw [hφS_eq_one i, one_pow]

open Classical in
/-- The function `M ↦ ∏ i, 2 ^ (v i * [M : S i])` on finite-length `k[Δ]`-modules (extended by `1`
outside finite-length modules) is multiplicative in short exact sequences of finite modules. -/
private theorem multiplicativeInClass_prod_two_zpow
    {k Δ : Type u} [Field k] [Group Δ] [Finite Δ] {a : k[Δ]} {ℓ : ℕ}
    {I : Type v} [Fintype I] (S : I → FGModuleCat.{u} k[Δ]) (v : I → ℤ) :
    MultiplicativeInClass a ℓ fun M : ModuleCat.{u} k[Δ] ↦
      if h : IsNoetherian k[Δ] M ∧ IsArtinian k[Δ] M then
        letI := h.1; letI := h.2
        ∏ i : I, (2 : ℚ≥0) ^ (v i * (jordanHolderMultiplicity k[Δ] M (S i) : ℤ))
      else 1 := by
  intro T hT _ _ _
  have : Finite T.X₁ := Finite.of_injective T.f.hom hT.moduleCat_injective_f
  have : Finite T.X₃ := Finite.of_surjective T.g.hom hT.moduleCat_surjective_g
  have : Module.Finite k[Δ] T.X₁ := Module.Finite.of_finite
  have : Module.Finite k[Δ] T.X₂ := Module.Finite.of_finite
  have : Module.Finite k[Δ] T.X₃ := Module.Finite.of_finite
  have h2 : (2 : ℚ≥0) ≠ 0 := by norm_num
  have h1 : IsNoetherian k[Δ] T.X₁ ∧ IsArtinian k[Δ] T.X₁ := ⟨inferInstance, inferInstance⟩
  have h2' : IsNoetherian k[Δ] T.X₂ ∧ IsArtinian k[Δ] T.X₂ := ⟨inferInstance, inferInstance⟩
  have h3 : IsNoetherian k[Δ] T.X₃ ∧ IsArtinian k[Δ] T.X₃ := ⟨inferInstance, inferInstance⟩
  dsimp only
  simp only [h1, h2', h3, and_self, ↓reduceDIte, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← zpow_add₀ h2, ← mul_add, ← Nat.cast_add,
    jordanHolderMultiplicity_eq_add_of_exact (S := (S i : Type u)) T.f.hom T.g.hom
      hT.moduleCat_injective_f hT.moduleCat_surjective_g
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hT.exact)]

open Classical in
/-- If `v ᵥ* C_z = 0`, then `∏_{i ∈ Irr_z} 2 ^ (v i * [Q : S i]) = 1` for every finitely generated
projective `k[Δ]`-module `Q`. -/
private theorem prod_two_zpow_eq_one_of_projective
    {k Δ : Type u} [Field k] [Group Δ] [Finite Δ] {a : k[Δ]} (ha : a ∈ Set.center k[Δ])
    {I : Type v} [Fintype I]
    (P : I → (finiteProjectiveModules k[Δ]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[Δ]) [∀ i, IsSimpleModule k[Δ] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[Δ] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[Δ]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[Δ]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (π : ∀ j : I, (P j).obj →ₗ[k[Δ]] (S j).obj) (hπ : ∀ j, Function.Surjective (π j))
    {v : {j : I // IsIrrZ a (S j).obj} → ℤ}
    (hv_ker : v ᵥ* cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive = 0)
    (Q : ModuleCat.{u} k[Δ]) [Module.Finite k[Δ] Q] [Module.Projective k[Δ] Q] :
    ∏ i : {j : I // IsIrrZ a (S j).obj},
      (2 : ℚ≥0) ^ (v i * (jordanHolderMultiplicity k[Δ] Q (S i.val) : ℤ)) = 1 := by
  let Iz := {j : I // IsIrrZ a (S j).obj}
  let Qproj : (finiteProjectiveModules k[Δ]).FullSubcategory :=
    ⟨Q, finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  set bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  have hcoord (i : Iz) : (jordanHolderMultiplicity k[Δ] Q (S i.val) : ℤ) =
      ∑ j : I, bP.repr (ExactK0.of Qproj) j *
        cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i.val j :=
    jordanHolderMultiplicity_projective_eq_sum_cartanMatrix P S hind hPnoniso hPexhaustive
      hSnoniso hSexhaustive Qproj i.val
  have hsum_zero : ∑ i : Iz, v i * (jordanHolderMultiplicity k[Δ] Q (S i.val) : ℤ) = 0 := by
    simp_rw [hcoord, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : IsIrrZ a (S j).obj
    · calc ∑ i : Iz, v i * (bP.repr (ExactK0.of Qproj) j *
            cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i.val j)
        _ = bP.repr (ExactK0.of Qproj) j *
            (v ᵥ* cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive) ⟨j, hj⟩ := by
          rw [Matrix.vecMul, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [cartanZBlock_apply]; ring
        _ = 0 := by rw [hv_ker, Pi.zero_apply, mul_zero]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i.val j = 0 := by
        rw [cartanMatrix_apply]
        exact_mod_cast jordanHolderMultiplicity_eq_zero_of_isIrrZ_of_not_isIrrZ a P S hind
          π hπ ha i.val j i.property hj
      rw [h0, mul_zero, mul_zero]
  have h2 : (2 : ℚ≥0) ≠ 0 := by norm_num
  have hprod_zpow (s : Finset Iz) (f : Iz → ℤ) :
      ∏ i ∈ s, (2 : ℚ≥0) ^ f i = (2 : ℚ≥0) ^ ∑ i ∈ s, f i := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ h2]
  rw [hprod_zpow, hsum_zero, zpow_zero]

open Classical in
/-- Converse direction of `det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one`: if
`det C_z = 0`, a nonzero integer vector in `ker C_zᵀ` yields a nontrivial multiplicative function
on `𝒞_k` equal to `1` on projectives. -/
private theorem det_cartanZBlock_ne_zero_of_forall_multiplicative_eq_one
    {k Δ : Type u} [Field k] [Finite k] [Group Δ] [Finite Δ]
    {ℓ : ℕ} [CharP k ℓ] {a : k[Δ]} (ha : a ∈ Set.center k[Δ])
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (finiteProjectiveModules k[Δ]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[Δ]) [∀ i, IsSimpleModule k[Δ] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[Δ] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[Δ]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[Δ]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (π : ∀ j : I, (P j).obj →ₗ[k[Δ]] (S j).obj) (hπ : ∀ j, Function.Surjective (π j))
    (hforall : ∀ φ : ModuleCat.{u} k[Δ] → ℚ≥0,
      MultiplicativeInClass a ℓ φ →
      (∀ Q : ModuleCat.{u} k[Δ], Finite Q → (∀ m : Q, ℓ • m = 0) →
        (∀ m : Q, a • m = m → m = 0) → Module.Projective k[Δ] Q → φ Q = 1) →
      ∀ M : ModuleCat.{u} k[Δ], Finite M → (∀ m : M, ℓ • m = 0) →
        (∀ m : M, a • m = m → m = 0) → φ M = 1) :
    (cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 := by
  let Iz := {j : I // IsIrrZ a (S j).obj}
  have : Finite k[Δ] := Module.finite_of_finite k
  by_contra hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  -- Build the multiplicative function `φ(M) = ∏_{i ∈ Irr_z} 2 ^ (v i * [M : S i])`.
  let φ : ModuleCat.{u} k[Δ] → ℚ≥0 := fun M ↦
    if h : IsNoetherian k[Δ] M ∧ IsArtinian k[Δ] M then
      letI := h.1; letI := h.2
      ∏ i : Iz, (2 : ℚ≥0) ^ (v i * (jordanHolderMultiplicity k[Δ] M (S i.val) : ℤ))
    else 1
  have hmul : MultiplicativeInClass a ℓ φ :=
    multiplicativeInClass_prod_two_zpow (fun i : Iz ↦ S i.val) v
  have hproj (Q : ModuleCat.{u} k[Δ]) (_ : Finite Q) (_ : ∀ m : Q, ℓ • m = 0)
      (_ : ∀ m : Q, a • m = m → m = 0) (_ : Module.Projective k[Δ] Q) : φ Q = 1 := by
    have : Module.Finite k[Δ] Q := Module.Finite.of_finite
    have hfl : IsNoetherian k[Δ] Q ∧ IsArtinian k[Δ] Q := ⟨inferInstance, inferInstance⟩
    simpa only [φ, hfl, and_self, ↓reduceDIte] using
      prod_two_zpow_eq_one_of_projective ha P S hind hPnoniso hPexhaustive hSnoniso
        hSexhaustive π hπ hv_ker Q
  -- Evaluate `φ` at a simple module `S i₀` with `v i₀ ≠ 0` to get `2 ^ (v i₀) = 1`.
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Iz, v i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hv_ne (funext h)
  have := (ModuleCat.isFG_iff (S i₀.val).obj).mp (S i₀.val).property
  have hzS := eq_zero_of_smul_eq_self_of_bijective_smulLeft_sub_one
    ((isIrrZ_iff_bijective_smulLeft_sub_one ha).mp i₀.property)
  have hchar (m : (S i₀.val).obj) : ℓ • m = 0 := by
    rw [← Nat.cast_smul_eq_nsmul k[Δ], ← map_natCast (algebraMap k k[Δ]),
      CharP.cast_eq_zero k ℓ, map_zero, zero_smul]
  have hφ_eq := hforall φ hmul hproj (S i₀.val).obj (Module.finite_of_finite k[Δ]) hchar hzS
  have hφ_val : φ (S i₀.val).obj = (2 : ℚ≥0) ^ v i₀ := by
    have hfl : IsNoetherian k[Δ] (S i₀.val).obj ∧ IsArtinian k[Δ] (S i₀.val).obj :=
      ⟨inferInstance, inferInstance⟩
    simp only [φ, hfl, and_self, ↓reduceDIte]
    rw [Finset.prod_eq_single i₀]
    · rw [jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv (S i₀.val)
        (LinearEquiv.refl k[Δ] _), Nat.cast_one, mul_one]
    · intro i _ hi
      rw [jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
        (hSnoniso (Subtype.coe_ne_coe.mpr hi.symm)), Nat.cast_zero, mul_zero, zpow_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  have hpowR : (2 : ℝ) ^ v i₀ = 1 := by
    simpa only [map_zpow₀, map_one, NNRat.coe_castHom, NNRat.cast_ofNat] using
      congrArg (NNRat.castHom ℝ) (hφ_val.symm.trans hφ_eq)
  have hlog := congrArg Real.log hpowR
  rw [Real.log_zpow, Real.log_one] at hlog
  exact hi₀ (Int.cast_eq_zero.mp ((mul_eq_zero.mp hlog).resolve_right
    (Real.log_pos (by norm_num)).ne'))

open Classical in
/-- **Equivalence between nonsingularity of `C_z` and the multiplicative-function principle.**
Let `k` be a finite field of characteristic `ℓ`, `Δ` a finite group, `a ∈ Set.center k[Δ]`, and
`(P i)`, `(S i)` finite exhaustive families of pairwise nonisomorphic indecomposable projectives
and simple `k[Δ]`-modules with surjective covering maps `π j : P j ↠ S j`. Then `det C_z ≠ 0`
holds if and only if every `ℚ≥0`-valued function `φ`, multiplicative in short exact sequences on
finite `k[Δ]`-modules on which `a` fixes no nonzero vector and equal to `1` on projective such
modules, is identically `1` on all such modules. -/
theorem det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one
    {k Δ : Type u} [Field k] [Finite k] [Group Δ] [Finite Δ]
    {ℓ : ℕ} [CharP k ℓ] {a : k[Δ]} (ha : a ∈ Set.center k[Δ])
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (finiteProjectiveModules k[Δ]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[Δ]) [∀ i, IsSimpleModule k[Δ] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[Δ] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[Δ]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[Δ]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (π : ∀ j : I, (P j).obj →ₗ[k[Δ]] (S j).obj) (hπ : ∀ j, Function.Surjective (π j)) :
    (cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 ↔
      ∀ φ : ModuleCat.{u} k[Δ] → ℚ≥0,
        MultiplicativeInClass a ℓ φ →
        (∀ Q : ModuleCat.{u} k[Δ], Finite Q → (∀ m : Q, ℓ • m = 0) →
          (∀ m : Q, a • m = m → m = 0) → Module.Projective k[Δ] Q → φ Q = 1) →
        ∀ M : ModuleCat.{u} k[Δ], Finite M → (∀ m : M, ℓ • m = 0) →
          (∀ m : M, a • m = m → m = 0) → φ M = 1 :=
  ⟨forall_multiplicative_eq_one_of_det_cartanZBlock_ne_zero ha P S hind hPnoniso hPexhaustive
      hSnoniso hSexhaustive π hπ,
    det_cartanZBlock_ne_zero_of_forall_multiplicative_eq_one ha P S hind hPnoniso hPexhaustive
      hSnoniso hSexhaustive π hπ⟩

open Classical in
/-- **Multiplicative-function vanishing principle over a finite field.** Let `k` be a finite field
of characteristic `ℓ`, `Δ` a finite group, and `a ∈ Set.center k[Δ]`. Given finite exhaustive
families of pairwise nonisomorphic indecomposable projectives `(P i)` and simple `k[Δ]`-modules
`(S i)` with surjective covering maps `π j : P j ↠ S j`, every `ℚ≥0`-valued function `φ`,
multiplicative in short exact sequences on finite `k[Δ]`-modules on which `a` fixes no nonzero
vector and equal to `1` on projective such modules, is identically `1` on all such modules. -/
theorem forall_multiplicative_eq_one
    {k Δ : Type u} [Field k] [Finite k] [Group Δ] [Finite Δ]
    {ℓ : ℕ} [CharP k ℓ] {a : k[Δ]} (ha : a ∈ Set.center k[Δ])
    {I : Type v} [Finite I]
    (P : I → (finiteProjectiveModules k[Δ]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[Δ]) [∀ i, IsSimpleModule k[Δ] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[Δ] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[Δ]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[Δ]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (π : ∀ j : I, (P j).obj →ₗ[k[Δ]] (S j).obj) (hπ : ∀ j, Function.Surjective (π j))
    (φ : ModuleCat.{u} k[Δ] → ℚ≥0) (hmul : MultiplicativeInClass a ℓ φ)
    (hproj : ∀ Q : ModuleCat.{u} k[Δ], Finite Q → (∀ m : Q, ℓ • m = 0) →
      (∀ m : Q, a • m = m → m = 0) → Module.Projective k[Δ] Q → φ Q = 1)
    (M : ModuleCat.{u} k[Δ]) (hfinM : Finite M) (hℓM : ∀ m : M, ℓ • m = 0)
    (hzM : ∀ m : M, a • m = m → m = 0) :
    φ M = 1 := by
  classical
  let _ := Fintype.ofFinite I
  exact (det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one ha P S hind hPnoniso hPexhaustive
    hSnoniso hSexhaustive π hπ).mp
    (det_cartanZBlock_ne_zero P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive a ha π hπ)
    φ hmul hproj M hfinM hℓM hzM

end MultiplicativeEquiv

end TauCeti
