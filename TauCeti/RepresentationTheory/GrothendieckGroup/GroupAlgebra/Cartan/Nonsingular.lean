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

Finally, for a finite field `k` of characteristic `ℓ` and a central element `z` of `G`,
nonsingularity of the `Irr_z`-block `C_z` is shown to be equivalent to the vanishing principle for
`ℚ≥0`-valued functions multiplicative in short exact sequences on the class `𝒞` of finite
`k[G]`-modules on which `z` fixes no nonzero vector
(`TauCeti.det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one`): every such function equal
to `1` on projective modules is identically `1` on `𝒞`. Together with
`TauCeti.det_cartanZBlock_ne_zero` this gives a Cartan-matrix proof of the multiplicative-function
theorem over a finite field, completing §4.1 of `ShortGRH/AuxiliaryAlgebraAndAnalysisForThetaLifts`.

## Proof

1. **Semisimple rings**: when `R` is semisimple, every finitely generated module is projective, so
   `TauCeti.cartanMap R` is surjective (`TauCeti.cartanMap_surjective_of_isSemisimpleRing`).
2. **Modular Artin induction into the Cartan image**: in prime characteristic `p`, every subgroup
   `D ≤ G` with `¬ p ∣ |D|` has `k[D]` semisimple by Maschke's theorem, so `cartanMap k[D]` is
   surjective. Since `cartanMap` commutes with induction (`Subgroup.cartanMap_comp_projIndK0`),
   `TauCeti.indCyclicCoprimeK0 k G p ≤ (cartanMap k[G]).range`, and
   `TauCeti.modularArtin_natCard_nsmul_mem_indCyclicCoprimeK0` places `|G| • x` in the range of
   `cartanMap k[G]`. In characteristic zero, `k[G]` is already semisimple.
3. **Nonsingularity of `C` and `C_z`**: lifting `|G| • [S j]` along `cartanMap k[G]` gives an
   integer matrix `W` with `C * W = |G| • 1`, so `det C * det W = |G| ^ |I| ≠ 0`. Factoring
   `det C = det C_z * det C₁` gives `det C_z ≠ 0` and `det C₁ ≠ 0`.
4. **Equivalence with multiplicative functions on `𝒞`**: if `det C_z ≠ 0`, expanding `φ(P j) = 1`
   along composition factors gives `φ(S j) ≠ 0` (since `[P j : S j] ≥ 1`) and
   `(C_z)ᵀ (log φ(S i)) = 0`, forcing `φ(S i) = 1` for all `i ∈ Irr_z` and hence `φ(M) = 1` on `𝒞`.
   Conversely, if `det C_z = 0`, clearing denominators in a nonzero rational kernel vector of
   `C_zᵀ` gives a nonzero integer vector `v` with `∑_i C_z i j * v i = 0`, and
   `M ↦ ∏_{i ∈ Irr_z} 2 ^ (v i * [M : S i])` is multiplicative in short exact sequences, equals `1`
   on every finitely generated projective `k[G]`-module (as `P` expands in `K₀(proj k[G])` as a
   combination of the `P j`, and `[P j : S i] = 0` for `j ∉ Irr_z`), yet differs from `1` at a
   simple module `S i₀` with `v i₀ ≠ 0`.

## Main results

* `TauCeti.cartanMap_surjective_of_isSemisimpleRing`: the Cartan map of a semisimple ring is
  surjective.
* `TauCeti.indCyclicCoprimeK0_le_range_cartanMap`: classes induced from cyclic subgroups of order
  prime to `p` lie in the image of `cartanMap k[G]`.
* `TauCeti.natCard_nsmul_mem_range_cartanMap`: `|G| • x` lies in the image of `cartanMap k[G]`
  for every `x ∈ G₀(mod k[G])` and every field `k`.
* `TauCeti.det_cartanMatrix_dvd_natCard_pow`, `TauCeti.det_cartanMatrix_ne_zero`: the Cartan
  determinant of `k[G]` divides `|G| ^ |I|` and is nonzero (Serre, Theorem 35).
* `TauCeti.det_cartanZBlock_ne_zero`, `TauCeti.det_cartanOneBlock_ne_zero`: both diagonal blocks
  of the Cartan matrix relative to a central element have nonzero determinant.
* `TauCeti.det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one`: over a finite field `k` of
  prime characteristic `ℓ` and central `z ∈ G`, `det C_z ≠ 0` holds if and only if every
  `ℚ≥0`-valued function multiplicative in short exact sequences on `𝒞` and equal to `1` on
  projective modules in `𝒞` is identically `1` on `𝒞`.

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

/-! ### Surjectivity of the Cartan map over a semisimple ring -/

section Semisimple

variable (R : Type u) [Ring R] [IsSemisimpleRing R]

/-- **The Cartan map of a semisimple ring is surjective.** Every finitely generated module over a
semisimple ring is projective, so every generator `[M]` of `G₀(mod R)` lies in the image of
`TauCeti.cartanMap R`. -/
theorem cartanMap_surjective_of_isSemisimpleRing : Function.Surjective (cartanMap R) := by
  rw [← AddMonoidHom.range_eq_top, eq_top_iff]
  intro x hx
  clear hx
  induction x using ExactK0.induction_on with
  | zero => exact zero_mem _
  | of M =>
    have hproj : Module.Projective R M.obj := Module.projective_of_isSemisimpleRing R M.obj
    have hfg : Module.Finite R M.obj := (ModuleCat.isFG_iff M.obj).mp M.property
    refine ⟨ExactK0.of (⟨M.obj, finiteProjectiveModules_iff.mpr ⟨hfg, hproj⟩⟩ :
      (finiteProjectiveModules R).FullSubcategory), ?_⟩
    rw [cartanMap_of]
  | add x y hx hy => exact add_mem hx hy
  | neg x hx => exact neg_mem hx

end Semisimple

/-! ### Modular Artin induction into the image of the Cartan map -/

section CartanImage

variable {k G : Type u} [Field k] [Group G] [Finite G]

omit [Finite G] in
/-- **Maschke's theorem for a subgroup of order prime to the characteristic.** If `D` is a subgroup
of a finite group `G` and `|D|` is nonzero in `k`, then `k[D]` is semisimple and its Cartan map is
surjective. -/
private theorem cartanMap_surjective_subgroup (D : Subgroup G) (hD : (Nat.card D : k) ≠ 0) :
    Function.Surjective (cartanMap k[↥D]) := by
  have : NeZero (Nat.card D : k) := ⟨hD⟩
  exact cartanMap_surjective_of_isSemisimpleRing k[↥D]

/-- **Classes induced from prime-to-`p` cyclic subgroups lie in the Cartan image.** In prime
characteristic `p`, every class induced from a cyclic subgroup of order prime to `p` lies in the
range of `TauCeti.cartanMap k[G]`. -/
theorem indCyclicCoprimeK0_le_range_cartanMap (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    indCyclicCoprimeK0 k G p ≤ (cartanMap k[G]).range := by
  refine (indClassesK0_le_iff k).mpr fun D hD y ↦ ?_
  have hndvd : ¬ p ∣ Nat.card D := (hp.out.coprime_iff_not_dvd).mp hD.2
  have hne : (Nat.card D : k) ≠ 0 := by
    rwa [Ne, CharP.cast_eq_zero_iff k p]
  obtain ⟨z, rfl⟩ := cartanMap_surjective_subgroup D hne y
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
    have hsurj : Function.Surjective (cartanMap k[G]) :=
      cartanMap_surjective_of_isSemisimpleRing k[G]
    obtain ⟨z, hz⟩ := hsurj (Nat.card G • x)
    exact ⟨z, hz⟩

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

/-- **The Cartan determinant divides `|G| ^ |I|`.** Lifting `|G|` times each simple-class basis
vector along `TauCeti.cartanMap k[G]` produces an integer matrix `W` with `C * W = |G| • 1`, so
`det C ∣ |G| ^ |I|`. -/
theorem det_cartanMatrix_dvd_natCard_pow :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ∣
      (Nat.card G : ℤ) ^ Fintype.card I := by
  classical
  let bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  let bS := simpleClassBasis S hSnoniso hSexhaustive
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
          LinearMap.toMatrix bP bS (cartanMap k[G]).toIntLinearMap i l * bP.repr (y j) l := by
      have hsum (s : Finset I) (f : I → I →₀ ℤ) : (∑ l ∈ s, f l) i = ∑ l ∈ s, f l i := by
        induction s using Finset.cons_induction <;> simp [*]
      conv_lhs => rw [← bP.sum_repr (y j)]
      rw [map_sum, map_sum, hsum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_zsmul, map_zsmul, LinearMap.toMatrix_apply, AddMonoidHom.coe_toIntLinearMap,
        FunLike.coe_smul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, mul_comm]
    have hmul_eq : ∑ l : I,
        LinearMap.toMatrix bP bS (cartanMap k[G]).toIntLinearMap i l * W l j =
        bS.repr (cartanMap k[G] (y j)) i := hrepr.symm
    rw [show LinearMap.toMatrix (indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive)
        (simpleClassBasis S hSnoniso hSexhaustive) (cartanMap k[G]).toIntLinearMap =
        LinearMap.toMatrix bP bS (cartanMap k[G]).toIntLinearMap from rfl, hmul_eq, hy j,
      map_nsmul, bS.repr_self, FunLike.coe_smul, Pi.smul_apply, Finsupp.single_apply, nsmul_eq_mul]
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

/-- A singular integer matrix has a nonzero integer vector in the kernel of its transpose. -/
private theorem exists_ne_zero_transpose_mulVec_eq_zero_of_det_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} (hdet : M.det = 0) :
    ∃ v : ι → ℤ, v ≠ 0 ∧ ∀ j : ι, ∑ i : ι, M i j * v i = 0 := by
  let MQ : Matrix ι ι ℚ := M.map (Int.castRingHom ℚ)
  have hdetQ : MQᵀ.det = 0 := by
    rw [Matrix.det_transpose, show MQ = (Int.castRingHom ℚ).mapMatrix M from rfl,
      ← RingHom.map_det, hdet, map_zero]
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
  let D : ℕ := ∏ i : ι, (w i).den
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (w i).den_nz
  let v : ι → ℤ := fun i ↦ (w i).num * ((D / (w i).den : ℕ) : ℤ)
  have hv_cast (i : ι) : (v i : ℚ) = (D : ℚ) * w i := by
    have hdvd : (w i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hmul : ((D / (w i).den : ℕ) : ℚ) * ((w i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((w i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w i).den_nz
    have hdiv : ((D / (w i).den : ℕ) : ℚ) = (D : ℚ) / ((w i).den : ℚ) :=
      (eq_div_iff hden_ne).mpr hmul
    have hrat : ((w i).num : ℚ) / ((w i).den : ℚ) = w i := Rat.num_div_den (w i)
    calc (v i : ℚ)
      _ = ((w i).num : ℚ) * ((D / (w i).den : ℕ) : ℚ) := by
        simp only [v, Int.cast_mul, Int.cast_natCast]
      _ = ((w i).num : ℚ) * ((D : ℚ) / ((w i).den : ℚ)) := by rw [hdiv]
      _ = (D : ℚ) * (((w i).num : ℚ) / ((w i).den : ℚ)) := by ring
      _ = (D : ℚ) * w i := by rw [hrat]
  refine ⟨v, fun hv0 ↦ hw_ne (funext fun i ↦ ?_), fun j ↦ ?_⟩
  · have h0 : (D : ℚ) * w i = 0 := by rw [← hv_cast i, hv0, Pi.zero_apply, Int.cast_zero]
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hD_ne)
  · apply Int.cast_injective (α := ℚ)
    push_cast
    calc ∑ i : ι, (M i j : ℚ) * (v i : ℚ)
      _ = ∑ i : ι, (M i j : ℚ) * ((D : ℚ) * w i) := by simp_rw [hv_cast]
      _ = (D : ℚ) * ∑ i : ι, MQᵀ j i * w i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [MQ, Matrix.transpose_apply, Matrix.map_apply, Int.coe_castRingHom]
        ring
      _ = (D : ℚ) * (MQᵀ *ᵥ w) j := rfl
      _ = 0 := by rw [hw_ker, Pi.zero_apply, mul_zero]

/-- If `π : P →ₗ[R] S` is surjective onto a simple finite-length module `S`, then `S` occurs with
positive Jordan–Hölder multiplicity in `P`. -/
private theorem jordanHolderMultiplicity_pos_of_surjective {R : Type u} [Ring R] [IsArtinianRing R]
    {P S : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P]
    [AddCommGroup S] [Module R S] [Module.Finite R S] [IsSimpleModule R S]
    (π : P →ₗ[R] S) (hπ : Function.Surjective π) :
    0 < jordanHolderMultiplicity R P S := by
  have hex : Function.Exact (LinearMap.ker π).subtype π := LinearMap.exact_subtype_ker_map π
  have hadd := jordanHolderMultiplicity_eq_add_of_exact (S := S) (LinearMap.ker π).subtype π
    (Submodule.subtype_injective _) hπ hex
  rw [hadd,
    jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv S (LinearEquiv.refl R S)]
  exact Nat.succ_pos _

/-- The `MonoidAlgebra.of` image of a central group element lies in the centre of `R[G]`. -/
theorem of_mem_center_of_comm {R G : Type*} [CommSemiring R] [Monoid G] {z : G}
    (hz : ∀ g : G, z * g = g * z) :
    MonoidAlgebra.of R G z ∈ Set.center R[G] := by
  rw [Set.mem_center_iff]
  refine IsMulCentral.mk (fun x ↦ ?_) (fun _ _ ↦ (mul_assoc _ _ _).symm)
    (fun _ _ ↦ mul_assoc _ _ _)
  refine MonoidAlgebra.induction_linear x (Commute.zero_right _)
    (fun _ _ ha hb ↦ ha.add_right hb) (fun g r ↦ ?_)
  rw [Commute, SemiconjBy, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, hz g, one_mul, mul_one]

/-- Every finite `k[Δ]`-module over a finite field of characteristic `ℓ` is killed by `ℓ`. -/
private theorem nsmul_eq_zero_of_charP {k Δ : Type u} [Field k] [Group Δ]
    {ℓ : ℕ} [CharP k ℓ] (M : Type u) [AddCommGroup M] [Module k[Δ] M] (m : M) :
    ℓ • m = 0 := by
  rw [← Nat.cast_smul_eq_nsmul k[Δ] ℓ m, show (ℓ : k[Δ]) = algebraMap k k[Δ] (ℓ : k) from
    (map_natCast (algebraMap k k[Δ]) ℓ).symm, CharP.cast_eq_zero k ℓ, map_zero, zero_smul]

/-- Every finitely generated `k[Δ]`-module over a finite field `k` and finite group `Δ` is
finite. -/
private theorem finite_of_moduleFinite_monoidAlgebra {k Δ : Type u} [Field k] [Finite k]
    [Group Δ] [Finite Δ] (M : Type u) [AddCommGroup M] [Module k[Δ] M] [Module.Finite k[Δ] M] :
    Finite M := by
  let _ : Module k M := Module.restrictScalars k k[Δ] M
  have : IsScalarTower k k[Δ] M := IsScalarTower.restrictScalars k k[Δ] M
  have : Module.Finite k M := Module.Finite.trans k[Δ] M
  exact Module.finite_of_finite k

open Classical in
/-- Forward direction of `det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one`: if
`det C_z ≠ 0`, then every multiplicative function on `𝒞_k` vanishing on projectives is `1`. -/
private theorem forall_multiplicative_eq_one_of_det_cartanZBlock_ne_zero
    {k Δ : Type u} [Field k] [Finite k] [Group Δ] [Finite Δ]
    {ℓ : ℕ} [CharP k ℓ] {z : Δ} (hz : ∀ g : Δ, z * g = g * z)
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (finiteProjectiveModules k[Δ]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[Δ]) [∀ i, IsSimpleModule k[Δ] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[Δ] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[Δ]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[Δ]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (π : ∀ j : I, (P j).obj →ₗ[k[Δ]] (S j).obj) (hπ : ∀ j, Function.Surjective (π j))
    (hdet : (cartanZBlock (MonoidAlgebra.of k Δ z) P S hind hPnoniso hPexhaustive hSnoniso
      hSexhaustive).det ≠ 0) :
    ∀ φ : ModuleCat.{u} k[Δ] → ℚ≥0,
      MultiplicativeInClass (MonoidAlgebra.of k Δ z) ℓ φ →
      (∀ Q : ModuleCat.{u} k[Δ], Finite Q → (∀ m : Q, ℓ • m = 0) →
        (∀ m : Q, MonoidAlgebra.of k Δ z • m = m → m = 0) →
        Module.Projective k[Δ] Q → φ Q = 1) →
      ∀ M : ModuleCat.{u} k[Δ], Finite M → (∀ m : M, ℓ • m = 0) →
        (∀ m : M, MonoidAlgebra.of k Δ z • m = m → m = 0) → φ M = 1 := by
  classical
  set a : k[Δ] := MonoidAlgebra.of k Δ z
  have ha : a ∈ Set.center k[Δ] := of_mem_center_of_comm hz
  let Iz := {j : I // IsIrrZ a (S j).obj}
  set Cz := cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  have hnonisoZ : Pairwise fun i j : Iz ↦ IsEmpty ((S i.val : Type u) ≃ₗ[k[Δ]] S j.val) :=
    fun _ _ h ↦ hSnoniso (Subtype.coe_ne_coe.mpr h)
  have hexhZ : ∀ (T : Type u) [AddCommGroup T] [Module k[Δ] T], IsSimpleModule k[Δ] T →
      Finite T → (∀ m : T, ℓ • m = 0) → (∀ m : T, a • m = m → m = 0) →
      ∃ i : Iz, Nonempty (T ≃ₗ[k[Δ]] S i.val) := by
    intro T _ _ hT _ _ hzT
    obtain ⟨i, ⟨e⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive (FGModuleCat.of k[Δ] T) hT
    have hirr : IsIrrZ a (S i).obj := by
      have hnt : Nontrivial T := IsSimpleModule.nontrivial k[Δ] T
      obtain ⟨x, hx0⟩ := exists_ne (0 : T)
      exact (e.isIrrZ_iff).mp ((isIrrZ_iff_exists).mpr ⟨x, fun hax ↦ hx0 (hzT x hax)⟩)
    exact ⟨⟨i, hirr⟩, ⟨e⟩⟩
  intro φ hmul hproj M hfinM hℓM hzM
  have : Subsingleton (0 : ModuleCat.{u} k[Δ]) := ModuleCat.subsingleton_of_isZero (isZero_zero _)
  have hφ0 : φ 0 = 1 :=
    hproj 0 Finite.of_subsingleton (fun m ↦ Subsingleton.elim _ _)
      (fun m _ ↦ Subsingleton.elim _ _) inferInstance
  have hPj_eq_one (j : Iz) : φ (P j.val).obj = 1 := by
    have hfg : Module.Finite k[Δ] (P j.val).obj :=
      (finiteProjectiveModules_iff.mp (P j.val).property).1
    have hpr : Module.Projective k[Δ] (P j.val).obj :=
      (finiteProjectiveModules_iff.mp (P j.val).property).2
    have hbij := bijective_smulLeft_sub_one_of_isIrrZ_of_surjective a ha (hind j.val)
      (π j.val) (hπ j.val) j.property
    refine hproj (P j.val).obj
      (finite_of_moduleFinite_monoidAlgebra (k := k) (Δ := Δ) (P j.val).obj)
      (nsmul_eq_zero_of_charP (k := k) (Δ := Δ) (P j.val).obj) (fun m hm ↦ ?_) hpr
    apply hbij.1
    rw [map_zero, Module.End.smulLeft_apply, sub_smul, one_smul, hm, sub_self]
  have hprod_Pj (j : Iz) :
      ∏ i : Iz, φ (ModuleCat.of k[Δ] (S i.val)) ^
        jordanHolderMultiplicity k[Δ] (P j.val).obj (S i.val) = 1 := by
    have hfg : Module.Finite k[Δ] (P j.val).obj :=
      (finiteProjectiveModules_iff.mp (P j.val).property).1
    have : Finite (P j.val).obj :=
      finite_of_moduleFinite_monoidAlgebra (k := k) (Δ := Δ) (P j.val).obj
    have hbij := bijective_smulLeft_sub_one_of_isIrrZ_of_surjective a ha (hind j.val)
      (π j.val) (hπ j.val) j.property
    have hzP : ∀ m : (P j.val).obj, a • m = m → m = 0 := fun m hm ↦ hbij.1 <| by
      rw [map_zero, Module.End.smulLeft_apply, sub_smul, one_smul, hm, sub_self]
    have h := eq_prod_pow_jordanHolderMultiplicity_of_multiplicative (a := a) (ℓ := ℓ)
      (S := fun i : Iz ↦ (S i.val : Type u)) hmul hφ0 hnonisoZ hexhZ
      (P j.val).obj (nsmul_eq_zero_of_charP (k := k) (Δ := Δ) (P j.val).obj) hzP
    exact h.symm.trans (hPj_eq_one j)
  have hφS_ne_zero (j : Iz) : φ (ModuleCat.of k[Δ] (S j.val)) ≠ 0 := by
    intro h0
    have hfgP : Module.Finite k[Δ] (P j.val).obj :=
      (finiteProjectiveModules_iff.mp (P j.val).property).1
    have hfgS : Module.Finite k[Δ] (S j.val) :=
      (ModuleCat.isFG_iff (S j.val).obj).mp (S j.val).property
    have hpos : 0 < jordanHolderMultiplicity k[Δ] (P j.val).obj (S j.val) :=
      jordanHolderMultiplicity_pos_of_surjective (π j.val) (hπ j.val)
    have hprod0 : ∏ i : Iz, φ (ModuleCat.of k[Δ] (S i.val)) ^
        jordanHolderMultiplicity k[Δ] (P j.val).obj (S i.val) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0, zero_pow hpos.ne'])
    exact one_ne_zero ((hprod_Pj j).symm.trans hprod0)
  -- The log vector `v i = log (φ (S i))` is killed by `(C_z)ᵀ` over `ℝ`.
  let v : Iz → ℝ := fun i ↦ Real.log (φ (ModuleCat.of k[Δ] (S i.val)) : ℝ)
  let CzR : Matrix Iz Iz ℝ := Cz.map (Int.castRingHom ℝ)
  have hker : CzRᵀ *ᵥ v = 0 := by
    ext j
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hprodR : (∏ i : Iz, ((φ (ModuleCat.of k[Δ] (S i.val)) : ℝ) ^
        jordanHolderMultiplicity k[Δ] (P j.val).obj (S i.val))) = 1 := by
      have h := congrArg (NNRat.castHom ℝ) (hprod_Pj j)
      simpa only [map_prod, map_pow, map_one, NNRat.coe_castHom] using h
    have hlog := congrArg Real.log hprodR
    rw [Real.log_one, Real.log_prod (fun i _ ↦ pow_ne_zero _ (by
      exact_mod_cast hφS_ne_zero i))] at hlog
    rw [← hlog]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hCz : Cz i j = cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
        i.val j.val :=
      cartanZBlock_apply a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j
    rw [Real.log_pow, Matrix.transpose_apply, show CzR i j = (Cz i j : ℝ) from rfl,
      hCz, cartanMatrix_apply]
    simp [v]
  have hdetR : CzRᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, show CzR = (Int.castRingHom ℝ).mapMatrix Cz from rfl,
      ← RingHom.map_det]
    simpa using hdet
  have hv0 : v = 0 := by
    have hunit : IsUnit CzRᵀ :=
      (Matrix.isUnit_iff_isUnit_det CzRᵀ).mpr (isUnit_iff_ne_zero.mpr hdetR)
    obtain ⟨U, hU⟩ := hunit.exists_left_inv
    have := congrArg (fun x ↦ U *ᵥ x) hker
    simpa [Matrix.mulVec_mulVec, hU] using this
  have hφS_eq_one (i : Iz) : φ (ModuleCat.of k[Δ] (S i.val)) = 1 := by
    have hpos : (0 : ℝ) < (φ (ModuleCat.of k[Δ] (S i.val)) : ℝ) :=
      lt_of_le_of_ne (NNRat.cast_nonneg _) (Ne.symm (by exact_mod_cast hφS_ne_zero i))
    have hlog0 : Real.log (φ (ModuleCat.of k[Δ] (S i.val)) : ℝ) = 0 := congrFun hv0 i
    have hreal1 : (φ (ModuleCat.of k[Δ] (S i.val)) : ℝ) = 1 :=
      ((Real.log_eq_zero.mp hlog0).resolve_left hpos.ne').resolve_right (by linarith)
    exact_mod_cast hreal1
  rw [eq_prod_pow_jordanHolderMultiplicity_of_multiplicative (a := a) (ℓ := ℓ)
    (S := fun i : Iz ↦ (S i.val : Type u)) hmul hφ0 hnonisoZ hexhZ M hℓM hzM]
  exact Finset.prod_eq_one fun i _ ↦ by rw [hφS_eq_one i, one_pow]

open Classical in
/-- Converse direction of `det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one`: if
`det C_z = 0`, a nonzero integer vector in `ker C_zᵀ` yields a nontrivial multiplicative function
on `𝒞_k` equal to `1` on projectives. -/
private theorem det_cartanZBlock_ne_zero_of_forall_multiplicative_eq_one
    {k Δ : Type u} [Field k] [Finite k] [Group Δ] [Finite Δ]
    {ℓ : ℕ} [CharP k ℓ] {z : Δ} (hz : ∀ g : Δ, z * g = g * z)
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
      MultiplicativeInClass (MonoidAlgebra.of k Δ z) ℓ φ →
      (∀ Q : ModuleCat.{u} k[Δ], Finite Q → (∀ m : Q, ℓ • m = 0) →
        (∀ m : Q, MonoidAlgebra.of k Δ z • m = m → m = 0) →
        Module.Projective k[Δ] Q → φ Q = 1) →
      ∀ M : ModuleCat.{u} k[Δ], Finite M → (∀ m : M, ℓ • m = 0) →
        (∀ m : M, MonoidAlgebra.of k Δ z • m = m → m = 0) → φ M = 1) :
    (cartanZBlock (MonoidAlgebra.of k Δ z) P S hind hPnoniso hPexhaustive hSnoniso
      hSexhaustive).det ≠ 0 := by
  classical
  set a : k[Δ] := MonoidAlgebra.of k Δ z
  have ha : a ∈ Set.center k[Δ] := of_mem_center_of_comm hz
  let Iz := {j : I // IsIrrZ a (S j).obj}
  set Cz := cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  have hnonisoZ : Pairwise fun i j : Iz ↦ IsEmpty ((S i.val : Type u) ≃ₗ[k[Δ]] S j.val) :=
    fun _ _ h ↦ hSnoniso (Subtype.coe_ne_coe.mpr h)
  by_contra hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_ne_zero_transpose_mulVec_eq_zero_of_det_eq_zero hdet
  let φ : ModuleCat.{u} k[Δ] → ℚ≥0 := fun M ↦
    if h : IsNoetherian k[Δ] M ∧ IsArtinian k[Δ] M then
      letI := h.1
      letI := h.2
      ∏ i : Iz, (2 : ℚ≥0) ^ (v i * (jordanHolderMultiplicity k[Δ] M (S i.val) : ℤ))
    else 1
  have hφ_of_fl : ∀ (M : ModuleCat.{u} k[Δ]) [IsNoetherian k[Δ] M] [IsArtinian k[Δ] M],
      φ M = ∏ i : Iz, (2 : ℚ≥0) ^ (v i * (jordanHolderMultiplicity k[Δ] M (S i.val) : ℤ)) := by
    intro M hN hA
    simp [φ, hN, hA]
  have h2 : (2 : ℚ≥0) ≠ 0 := by norm_num
  have hmul : MultiplicativeInClass a ℓ φ := by
    intro T hT hfin2 _ _
    have : Finite T.X₁ := Finite.of_injective T.f.hom hT.moduleCat_injective_f
    have : Finite T.X₃ := Finite.of_surjective T.g.hom hT.moduleCat_surjective_g
    have : Module.Finite k[Δ] T.X₁ := Module.Finite.of_finite
    have : Module.Finite k[Δ] T.X₂ := Module.Finite.of_finite
    have : Module.Finite k[Δ] T.X₃ := Module.Finite.of_finite
    rw [hφ_of_fl T.X₂, hφ_of_fl T.X₁, hφ_of_fl T.X₃, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_add₀ h2, ← mul_add, ← Nat.cast_add,
      jordanHolderMultiplicity_eq_add_of_exact (S := (S i.val : Type u)) T.f.hom T.g.hom
        hT.moduleCat_injective_f hT.moduleCat_surjective_g
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hT.exact)]
  have hproj : ∀ Q : ModuleCat.{u} k[Δ], Finite Q → (∀ m : Q, ℓ • m = 0) →
      (∀ m : Q, a • m = m → m = 0) → Module.Projective k[Δ] Q → φ Q = 1 := by
    intro Q hfinQ _ _ hprQ
    have hfgQ : Module.Finite k[Δ] Q := Module.Finite.of_finite
    let Qproj : (finiteProjectiveModules k[Δ]).FullSubcategory :=
      ⟨Q, finiteProjectiveModules_iff.mpr ⟨hfgQ, hprQ⟩⟩
    let bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
    have hcoord (i : Iz) : (jordanHolderMultiplicity k[Δ] Q (S i.val) : ℤ) =
        ∑ j : I, bP.repr (ExactK0.of Qproj) j *
          cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i.val j := by
      have h1 : jordanHolderCoordinate k[Δ] (S i.val) (cartanMap k[Δ] (ExactK0.of Qproj)) =
          (jordanHolderMultiplicity k[Δ] Q (S i.val) : ℤ) := by
        rw [cartanMap_of, jordanHolderCoordinate_of]
      rw [← h1]
      conv_lhs => rw [← bP.sum_repr (ExactK0.of Qproj)]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, map_zsmul, indecomposableProjectiveClassBasis_apply, cartanMap_of,
        jordanHolderCoordinate_of, zsmul_eq_mul, cartanMatrix_apply, Int.cast_id]
    have hsum_zero : ∑ i : Iz, v i * (jordanHolderMultiplicity k[Δ] Q (S i.val) : ℤ) = 0 := by
      simp_rw [hcoord, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : IsIrrZ a (S j).obj
      · calc ∑ i : Iz, v i * (bP.repr (ExactK0.of Qproj) j *
              cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i.val j)
          _ = bP.repr (ExactK0.of Qproj) j * ∑ i : Iz, Cz i ⟨j, hj⟩ * v i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hCz : Cz i ⟨j, hj⟩ =
                cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i.val j :=
              cartanZBlock_apply a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i ⟨j, hj⟩
            rw [hCz]
            ring
          _ = 0 := by rw [hv_ker ⟨j, hj⟩, mul_zero]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 :
            cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i.val j = 0 := by
          rw [cartanMatrix_apply]
          exact_mod_cast jordanHolderMultiplicity_eq_zero_of_isIrrZ_of_not_isIrrZ a P S hind
            π hπ ha i.val j i.property hj
        rw [h0, mul_zero, mul_zero]
    have hprod_zpow : ∀ (s : Finset Iz) (f : Iz → ℤ),
        ∏ i ∈ s, (2 : ℚ≥0) ^ f i = (2 : ℚ≥0) ^ ∑ i ∈ s, f i := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ h2]
    rw [hφ_of_fl Q, hprod_zpow, hsum_zero, zpow_zero]
  -- Evaluate at `S i₀` where `v i₀ ≠ 0` to reach a contradiction.
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Iz, v i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_ne (funext h)
  have hfgS : Module.Finite k[Δ] (S i₀.val) :=
    (ModuleCat.isFG_iff (S i₀.val).obj).mp (S i₀.val).property
  have hbij := (isIrrZ_iff_bijective_smulLeft_sub_one ha).mp i₀.property
  have hzS : ∀ m : (S i₀.val).obj, a • m = m → m = 0 := fun m hm ↦ hbij.1 <| by
    rw [map_zero, Module.End.smulLeft_apply, sub_smul, one_smul, hm, sub_self]
  have hφ_eq := hforall φ hmul hproj (S i₀.val).obj
    (finite_of_moduleFinite_monoidAlgebra (k := k) (Δ := Δ) (S i₀.val).obj)
    (nsmul_eq_zero_of_charP (k := k) (Δ := Δ) (S i₀.val).obj) hzS
  have hφ_val : φ (S i₀.val).obj = (2 : ℚ≥0) ^ v i₀ := by
    rw [hφ_of_fl (S i₀.val).obj]
    rw [Finset.prod_eq_single i₀]
    · rw [jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv (S i₀.val)
        (LinearEquiv.refl k[Δ] _), Nat.cast_one, mul_one]
    · intro i _ hi
      rw [jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
        (hnonisoZ hi.symm), Nat.cast_zero, mul_zero, zpow_zero]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  have hpow_one : (2 : ℚ≥0) ^ v i₀ = 1 := hφ_val.symm.trans hφ_eq
  have hpowR : (2 : ℝ) ^ v i₀ = 1 := by
    have h := congrArg (NNRat.castHom ℝ) hpow_one
    simpa only [map_zpow₀, map_one, NNRat.coe_castHom, NNRat.cast_ofNat] using h
  have hlog := congrArg Real.log hpowR
  rw [Real.log_zpow, Real.log_one] at hlog
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  exact hi₀ (Int.cast_eq_zero.mp ((mul_eq_zero.mp hlog).resolve_right hlog2))

open Classical in
/-- **Equivalence between nonsingularity of `C_z` and the multiplicative-function principle.**
Let `k` be a finite field of characteristic `ℓ`, `Δ` a finite group, `z ∈ Δ` central, and
`(P i)`, `(S i)` finite exhaustive families of pairwise nonisomorphic indecomposable projectives
and simple `k[Δ]`-modules with surjective covering maps `π j : P j ↠ S j`. Then `det C_z ≠ 0`
holds if and only if every `ℚ≥0`-valued function `φ`, multiplicative in short exact sequences on
finite `k[Δ]`-modules on which `z` fixes no nonzero vector and equal to `1` on projective such
modules, is identically `1` on all such modules.

The forward implication deduces the multiplicative-function theorem over `k` directly from
`det C_z ≠ 0`; the converse constructs a counterexample `M ↦ ∏_i 2 ^ (v i * [M : S i])` from a
nonzero integer vector in `ker C_zᵀ`. -/
theorem det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one
    {k Δ : Type u} [Field k] [Finite k] [Group Δ] [Finite Δ]
    {ℓ : ℕ} [CharP k ℓ] {z : Δ} (hz : ∀ g : Δ, z * g = g * z)
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (finiteProjectiveModules k[Δ]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[Δ]) [∀ i, IsSimpleModule k[Δ] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[Δ] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[Δ]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[Δ]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (π : ∀ j : I, (P j).obj →ₗ[k[Δ]] (S j).obj) (hπ : ∀ j, Function.Surjective (π j)) :
    (cartanZBlock (MonoidAlgebra.of k Δ z) P S hind hPnoniso hPexhaustive hSnoniso
      hSexhaustive).det ≠ 0 ↔
      ∀ φ : ModuleCat.{u} k[Δ] → ℚ≥0,
        MultiplicativeInClass (MonoidAlgebra.of k Δ z) ℓ φ →
        (∀ Q : ModuleCat.{u} k[Δ], Finite Q → (∀ m : Q, ℓ • m = 0) →
          (∀ m : Q, MonoidAlgebra.of k Δ z • m = m → m = 0) →
          Module.Projective k[Δ] Q → φ Q = 1) →
        ∀ M : ModuleCat.{u} k[Δ], Finite M → (∀ m : M, ℓ • m = 0) →
          (∀ m : M, MonoidAlgebra.of k Δ z • m = m → m = 0) → φ M = 1 :=
  ⟨forall_multiplicative_eq_one_of_det_cartanZBlock_ne_zero hz P S hind hPnoniso hPexhaustive
      hSnoniso hSexhaustive π hπ,
    det_cartanZBlock_ne_zero_of_forall_multiplicative_eq_one hz P S hind hPnoniso hPexhaustive
      hSnoniso hSexhaustive π hπ⟩

end MultiplicativeEquiv

end TauCeti
