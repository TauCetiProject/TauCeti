/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Module.Digits
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# The tensor comparison for limits of polynomial module quotients

Let `g : ι → R[X]` be a family of polynomials, `L = lim_i R[X]/(g i)` its limit ring
`TauCeti.PolyFamilyLimit g`, and `M` an `R`-module. The comparison map

`TauCeti.PolyFamilyLimitModule.ofTensorProduct g M : L ⊗[R] M → lim_i M[q]/(g i)M[q]`

sends `a ⊗ m` to `a` times the image of the constant vector `m`. It is linear over `L` and natural
in `M`. As for Mathlib's `AdicCompletion.ofTensorProduct`, the ring is the left factor, so that
the tensor product is a module over it.

Assume that the family is directed for divisibility and has a countable cofinal subfamily. Then the
comparison is surjective for `M` finitely generated, since surjective maps of modules induce
surjective maps of limits. For any `M`, its image consists of the elements that come from the limit
for some finitely generated submodule of `M`.

Assume moreover that the family has a monic cofinal chain `1 = p 0 ∣ p 1 ∣ ⋯`
(`TauCeti.IsMonicCofinalChain`). Then the digits along the chain identify `L` with a power `R ^ I`
of `R`, the limit for `M` with `M ^ I`, and the comparison with the map `M ⊗ R ^ I → M ^ I`,
`m ⊗ r ↦ (r i • m)ᵢ`. Hence it is bijective for `M` finitely presented. For any `M`, an element lies
in its image exactly when its digits lie in a common finitely generated submodule of `M`. The index
set `I` may be infinite, and then the comparison need not be surjective.

## Main definitions

* `TauCeti.PolyFamilyLimitModule.ofTensorProduct g M`: the comparison map.

## Main results

* `TauCeti.PolyFamilyLimitModule.map_ofTensorProduct`: naturality in `M`.
* `TauCeti.PolyFamilyLimitModule.polyFamilyLimitModuleEquiv_symm_ofTensorProduct`: the case `M = R`.
* `TauCeti.PolyFamilyLimitModule.ofTensorProduct_surjective`: surjectivity for `M` finitely
  generated, for a directed family with a countable cofinal subfamily.
* `TauCeti.PolyFamilyLimitModule.ofTensorProduct_bijective`: bijectivity for `M` finitely presented,
  for a family with a monic cofinal chain.
* `TauCeti.PolyFamilyLimitModule.mem_range_ofTensorProduct_iff`: the image, for a directed family
  with a countable cofinal subfamily.
* `TauCeti.PolyFamilyLimitModule.mem_range_ofTensorProduct_iff_digitsEquiv`: the image in terms of
  the digits along a monic cofinal chain.
* `TauCeti.PolyFamilyLimitModule.mem_range_ofTensorProduct_iff_of_hasSum`: for a monic cofinal chain
  `p` of strictly increasing degrees, the sum of a series `∑ p n • b n` with `b n ∈ M` lies in the
  image exactly when the `b n` lie in a common finitely generated submodule.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §7.3, and the proof of Lemma 3.1 for the monic coefficient blocks.
-/

public section

open Polynomial PolynomialModule
open scoped TensorProduct

namespace TauCeti.PolyFamilyLimitModule

variable {R ι : Type*} [CommRing R] {g : ι → R[X]} {M : Type*} [AddCommGroup M] [Module R M]

variable (g M) in
/-- **The tensor comparison** `L ⊗[R] M → lim_i M[q]/(g i)M[q]`, for `L = lim_i R[X]/(g i)`. It is
`L`-linear, and sends `a ⊗ m` to `a` times the image of the constant vector `m`. -/
noncomputable def ofTensorProduct :
    PolyFamilyLimit g ⊗[R] M →ₗ[PolyFamilyLimit g]
      PolyFamilyLimitModule g (PolynomialModule R M) :=
  LinearMap.liftBaseChange _ (((of g _).restrictScalars R).comp (lsingle R 0))

/-- The comparison sends `a ⊗ m` to `a` times the image of the constant vector `m`. -/
@[simp]
theorem ofTensorProduct_tmul (a : PolyFamilyLimit g) (m : M) :
    ofTensorProduct g M (a ⊗ₜ m) = a • of g _ (single R 0 m) := by
  rw [ofTensorProduct, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, coe_lsingle]

/-- The comparison is natural in `M`. -/
@[simp]
theorem map_ofTensorProduct {M' : Type*} [AddCommGroup M'] [Module R M'] (φ : M →ₗ[R] M')
    (t : PolyFamilyLimit g ⊗[R] M) :
    map g (mapLinear φ) (ofTensorProduct g M t) =
      ofTensorProduct g M' (φ.baseChange (PolyFamilyLimit g) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For `M = R`, the comparison is the isomorphism `L ⊗[R] R ≃ L`, under the identification of the
limit for the module `PolynomialModule R R` with the limit ring `L`. -/
@[simp]
theorem polyFamilyLimitModuleEquiv_symm_ofTensorProduct (t : PolyFamilyLimit g ⊗[R] R) :
    equivPolynomialSelf.symm.polyFamilyLimitModuleEquiv.symm (ofTensorProduct g R t) =
      TensorProduct.AlgebraTensorModule.rid R (PolyFamilyLimit g) (PolyFamilyLimit g) t := by
  induction t using TensorProduct.inductionOn with
  | tmul a r =>
    have hr : equivPolynomialSelf (single R 0 r) = algebraMap R R[X] r := by
      simp [equivPolynomialSelf_apply_eq]
    rw [ofTensorProduct_tmul, _root_.map_smul, LinearEquiv.polyFamilyLimitModuleEquiv_symm_of,
      LinearEquiv.symm_symm, hr, AlgHom.commutes, smul_eq_mul, mul_comm, ← Algebra.smul_def,
      TensorProduct.AlgebraTensorModule.rid_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### Surjectivity and the image -/

section Image

variable (hg : Directed (· ∣ ·) g) {u : ℕ → ι} (hu : ∀ i, ∃ n, g i ∣ g (u n))

include hg hu

/-- The comparison is surjective for a finitely generated module `M`, if the family is directed for
divisibility and has a countable cofinal subfamily. -/
theorem ofTensorProduct_surjective [Module.Finite R M] :
    Function.Surjective (ofTensorProduct g M) := by
  obtain ⟨n, m, hm⟩ := Module.Finite.exists_fin (R := R) (M := M)
  intro x
  -- The map `R[X] ^ n → M[q]` given by the constant vectors `m j` is surjective.
  obtain ⟨y, rfl⟩ := map_surjective hg hu (fintypeLinearCombination_single_zero_surjective hm) x
  -- The coordinates of a lift `y` to the limit for `R[X] ^ n` are elements of the limit ring.
  let a (j : Fin n) : PolyFamilyLimit g :=
    (LinearEquiv.refl R[X] R[X]).polyFamilyLimitModuleEquiv.symm (map g (LinearMap.proj j) y)
  have ha (j : Fin n) : a j • of g _ (single R 0 (m j)) =
      map g ((LinearMap.toSpanSingleton R[X] _ (single R 0 (m j))).comp (LinearMap.proj j)) y := by
    have h : map g (LinearMap.proj j) y = a j • of g _ 1 := by
      rw [← LinearEquiv.refl_apply (R := R[X]) (1 : R[X]),
        ← LinearEquiv.polyFamilyLimitModuleEquiv_apply, LinearEquiv.apply_symm_apply]
    rw [map_comp, LinearMap.comp_apply, h, _root_.map_smul, map_of, LinearMap.toSpanSingleton_apply,
      one_smul]
  refine ⟨∑ j, a j ⊗ₜ m j, ?_⟩
  simp only [map_sum, ofTensorProduct_tmul, ha]
  refine ext fun i ↦ ?_
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (proj i y)
  simp only [map_sum, proj_map, ← hv, Submodule.mapQ_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.toSpanSingleton_apply, Fintype.linearCombination_apply]
  simp only [← Submodule.mkQ_apply, map_sum]

/-- **The image of the tensor comparison** consists of the elements that come from the limit for
some finitely generated submodule of `M`, if the family is directed for divisibility and has a
countable cofinal subfamily. -/
theorem mem_range_ofTensorProduct_iff {x : PolyFamilyLimitModule g (PolynomialModule R M)} :
    x ∈ LinearMap.range (ofTensorProduct g M) ↔
      ∃ P : Submodule R M, P.FG ∧ x ∈ LinearMap.range (map g (mapLinear P.subtype)) := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨P, hP, ht⟩ :=
      TensorProduct.exists_finite_submodule_right_of_setFinite {t} (Set.finite_singleton t)
    obtain ⟨s, rfl⟩ := ht rfl
    exact ⟨P, Module.Finite.iff_fg.1 hP, _,
      by simpa only [LinearMap.baseChange_eq_lTensor] using map_ofTensorProduct P.subtype s⟩
  · rintro ⟨P, hP, y, rfl⟩
    have := Module.Finite.iff_fg.2 hP
    obtain ⟨t, rfl⟩ := ofTensorProduct_surjective hg hu y
    exact ⟨_, (map_ofTensorProduct P.subtype t).symm⟩

end Image

variable {p : ℕ → R[X]} (hp : IsMonicCofinalChain g p)

/-- The digits of the image of `a ⊗ m` are those of the image of `a ⊗ 1`, multiplied by `m`. -/
theorem digitsEquiv_ofTensorProduct_tmul (a : PolyFamilyLimit g) (m : M) (n : ℕ)
    (k : Fin ((p (n + 1)).natDegree - (p n).natDegree)) :
    digitsEquiv M hp (ofTensorProduct g M (a ⊗ₜ m)) n k =
      digitsEquiv R hp (ofTensorProduct g R (a ⊗ₜ 1)) n k • m := by
  rw [← LinearMap.toSpanSingleton_apply R M m, ← digitsEquiv_map hp, map_ofTensorProduct,
    LinearMap.baseChange_tmul, LinearMap.toSpanSingleton_apply, one_smul]

/-! ### The comparison in digits -/

/-- The source of the comparison, with the limit ring identified with a power of `R`. -/
private noncomputable def tensorDigitsEquiv (M : Type*) [AddCommGroup M] [Module R M] :
    PolyFamilyLimit g ⊗[R] M ≃ₗ[R]
      M ⊗[R] ((Σ n, Fin ((p (n + 1)).natDegree - (p n).natDegree)) → R) :=
  (equivPolynomialSelf.symm.polyFamilyLimitModuleEquiv.restrictScalars R ≪≫ₗ
    digitsSigmaEquiv R hp).rTensor M ≪≫ₗ TensorProduct.comm R _ M

private theorem digitsSigmaEquiv_ofTensorProduct (t : PolyFamilyLimit g ⊗[R] M) :
    digitsSigmaEquiv M hp (ofTensorProduct g M t) =
      TensorProduct.piScalarRightHom R R M _ (tensorDigitsEquiv hp M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a m =>
    have ha : equivPolynomialSelf.symm.polyFamilyLimitModuleEquiv a =
        ofTensorProduct g R (a ⊗ₜ 1) := by
      rw [← LinearEquiv.eq_symm_apply, polyFamilyLimitModuleEquiv_symm_ofTensorProduct,
        TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]
    ext i
    rw [digitsSigmaEquiv_apply, digitsEquiv_ofTensorProduct_tmul, tensorDigitsEquiv,
      LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul, TensorProduct.comm_tmul,
      TensorProduct.piScalarRightHom_tmul]
    dsimp only
    rw [LinearEquiv.trans_apply, digitsSigmaEquiv_apply, LinearEquiv.restrictScalars_apply, ha]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem digitsSigmaEquiv_comp_ofTensorProduct :
    ⇑(digitsSigmaEquiv M hp) ∘ ⇑(ofTensorProduct g M) =
      ⇑(TensorProduct.piScalarRightHom R R M _) ∘ ⇑(tensorDigitsEquiv hp M) :=
  funext (digitsSigmaEquiv_ofTensorProduct hp)

/-! ### Bijectivity, and the image in digits -/

include hp

/-- **The tensor comparison is bijective** for a finitely presented module `M`, if the family has a
monic cofinal chain. -/
theorem ofTensorProduct_bijective [Module.FinitePresentation R M] :
    Function.Bijective (ofTensorProduct g M) := by
  rw [← EquivLike.comp_bijective _ (digitsSigmaEquiv M hp), digitsSigmaEquiv_comp_ofTensorProduct]
  exact (TensorProduct.piScalarRightHom_bijective_of_finitePresentation R R M _).comp
    (LinearEquiv.bijective _)

/-- An element of the limit lies in the image of the tensor comparison exactly when its digits along
a monic cofinal chain lie in a common finitely generated submodule of `M`. -/
theorem mem_range_ofTensorProduct_iff_digitsEquiv
    {x : PolyFamilyLimitModule g (PolynomialModule R M)} :
    x ∈ LinearMap.range (ofTensorProduct g M) ↔
      ∃ P : Submodule R M, P.FG ∧ ∀ n k, digitsEquiv M hp x n k ∈ P := by
  obtain ⟨u, hu⟩ := hp.exists_seq_forall_exists_dvd
  simp only [mem_range_ofTensorProduct_iff hp.directed hu, mem_range_map_subtype_iff hp]

/-- If the degrees of the chain are strictly increasing, the sum of a series `∑ p n • b n` with
constant vectors `b n ∈ M` lies in the image of the tensor comparison exactly when the `b n` lie in
a common finitely generated submodule of `M`. -/
theorem mem_range_ofTensorProduct_iff_of_hasSum
    (hdeg : ∀ n, (p n).natDegree < (p (n + 1)).natDegree) {b : ℕ → M}
    {x : PolyFamilyLimitModule g (PolynomialModule R M)}
    (hx : HasSum (fun n ↦ of g _ (p n • single R 0 (b n))) x) :
    x ∈ LinearMap.range (ofTensorProduct g M) ↔ ∃ P : Submodule R M, P.FG ∧ ∀ n, b n ∈ P := by
  have hpos (n : ℕ) : 0 < (p (n + 1)).natDegree - (p n).natDegree := Nat.sub_pos_of_lt (hdeg n)
  -- The `n`-th block of digits is `b n, 0, …, 0`.
  have hdigits : digitsEquiv M hp x = fun n k ↦ if k = ⟨0, hpos n⟩ then b n else 0 := by
    rw [← hasSum_iff_digitsEquiv_eq]
    refine hx.congr_fun fun n ↦ ?_
    rw [Finset.sum_eq_single ⟨0, hpos n⟩ (fun k _ hk ↦ by rw [ite_eq_right hk, single_zero])
      (by simp), ite_eq_left rfl]
  simp only [mem_range_ofTensorProduct_iff_digitsEquiv hp, hdigits]
  refine exists_congr fun P ↦ and_congr_right fun _ ↦ forall_congr' fun n ↦
    ⟨fun h ↦ by simpa using h ⟨0, hpos n⟩, fun h k ↦ ?_⟩
  split_ifs
  exacts [h, P.zero_mem]

end TauCeti.PolyFamilyLimitModule
