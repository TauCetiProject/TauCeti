/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.FiniteRank
public import TauCeti.RingTheory.MennickeSymbol.RelativeK1.Equiv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.CommutatorFormula
import TauCeti.RingTheory.StableRange.Commutative

/-!
# The finite-rank defects of the relative elementary subgroups

Let `A` be a Dedekind domain, `I` an ideal of `A` and `n ≥ 3`. This file computes the quotient
`SK₁,ₙ(A, I) = SLₙ(A, I) ⧸ Eₙ(A, I)` of the principal congruence subgroup by the relative
elementary subgroup (`TauCeti.unstableSpecialIdealAlgebraicK1`). It is the universal Mennicke
group `C_I`, by the isomorphism that sends `[b/a]` to the class of `g ⊕ 1`, where `g` is a matrix of
`SL₂(A, I)` with first row `(a, b)`. In particular it does not depend on `n`: the stabilization maps
and the homomorphism to the stable group `SK₁(A, I)` are isomorphisms.

The subgroup `Eₙ(A, I)` is therefore the commutator subgroup `⁅SLₙ(A), SLₙ(A, I)⁆`, and a matrix of
`GLₙ(A, I)` lies in it exactly when its class in `K₁(A, I)` is trivial. So the quotient of all of
`GLₙ(A, I)` is `K₁(A, I)`, which is the product of `SK₁(A, I)` and the group of units congruent to
`1` modulo `I` (`TauCeti.idealAlgebraicK1.equivUnitsProdSpecial`).

## Main definitions

* `TauCeti.unstableSpecialIdealAlgebraicK1.toStableEquiv`: the isomorphism
  `SK₁,ₙ(A, I) ≃* SK₁(A, I)`.
* `TauCeti.unstableSpecialIdealAlgebraicK1.mennickeGroupEquiv`: the isomorphism
  `C_I ≃* SK₁,ₙ(A, I)`.
* `TauCeti.unstableSpecialIdealAlgebraicK1.stabilizeEquiv`: the isomorphism
  `SK₁,ₘ(A, I) ≃* SK₁,ₙ(A, I)`.
* `TauCeti.idealAlgebraicK1.quotientFinRelativeElementarySubgroupGLEquiv`: the isomorphism
  `GLₙ(A, I) ⧸ Eₙ(A, I) ≃* K₁(A, I)`.

## Main results

* `TauCeti.idealAlgebraicK1.mkGL_eq_one_iff_mem_relativeElementarySubgroupGL`,
  `TauCeti.specialIdealAlgebraicK1.mkSL_eq_one_iff_mem_relativeElementarySubgroupGL`: for `n ≥ 3` a
  matrix has trivial class exactly when it lies in `Eₙ(A, I)`.
* `TauCeti.stabilizeGL_mem_relativeElementarySubgroupGL_iff`: injective stability for the relative
  elementary subgroups.
* `TauCeti.commutator_top_ker_map_quotientMk_eq_comap_toGL_relativeElementarySubgroupGL`:
  `Eₙ(A, I)` is the commutator subgroup `⁅SLₙ(A), SLₙ(A, I)⁆`.
* `TauCeti.unstableSpecialIdealAlgebraicK1.mk_extendSLKer_surjective`: `SLₙ(A, I)` is generated
  by `SL₂(A, I)` modulo `Eₙ(A, I)`.
* `TauCeti.unstableSpecialIdealAlgebraicK1.map_mennickeGroupEquiv`,
  `TauCeti.unstableSpecialIdealAlgebraicK1.stabilize_mennickeGroupEquiv`: the isomorphism with `C_I`
  is natural in the pair `(A, I)` and compatible with stabilization.
* `TauCeti.comap_toGL_relativeElementarySubgroupGL_eq_ker_map_quotientMk_iff`: all of `SLₙ(A, I)` is
  relatively elementary if and only if `C_I` is trivial.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, Theorem 4.1, Corollary 4.2
  and §11.
-/

public section

noncomputable section

open Ideal (MennickePair MennickeGroup)
open Matrix (GeneralLinearGroup SpecialLinearGroup)
open scoped MatrixGroups commutatorElement

namespace TauCeti

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  {m n : ℕ} {I : Ideal A} {J : Ideal B}

/-! ### Triviality of classes -/

/-- Over a Dedekind domain and for `n ≥ 3`, a matrix of `SLₙ(A, I)` has trivial class in
`SK₁(A, I)` exactly when it lies in the relative elementary subgroup `Eₙ(A, I)`. -/
theorem specialIdealAlgebraicK1.mkSL_eq_one_iff_mem_relativeElementarySubgroupGL (hn : 3 ≤ n)
    {g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker} :
    mkSL n I g = 1 ↔ SpecialLinearGroup.toGL (g : SpecialLinearGroup (Fin n) A) ∈
      relativeElementarySubgroupGL (Fin n) I.toTwoSided := by
  rw [mkSL_eq_one_iff_mem_commutator hn,
    commutator_comap_toGL_elementarySubgroup_ker_map_quotientMk (by simpa using hn),
    Subgroup.mem_comap]

/-- **The relative elementary subgroup is a commutator subgroup.** Over a Dedekind domain and for
`n ≥ 3`, the matrices of `Eₙ(A, I)` form the subgroup `⁅SLₙ(A), SLₙ(A, I)⁆`. -/
theorem commutator_top_ker_map_quotientMk_eq_comap_toGL_relativeElementarySubgroupGL (hn : 3 ≤ n) :
    ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin n) A)),
      (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker⁆ =
        (relativeElementarySubgroupGL (Fin n) I.toTwoSided).comap SpecialLinearGroup.toGL := by
  rw [specialIdealAlgebraicK1.commutator_top_ker_map_quotientMk I hn,
    commutator_comap_toGL_elementarySubgroup_ker_map_quotientMk (by simpa using hn)]

/-- Over a Dedekind domain and for `n ≥ 3`, a matrix of `GLₙ(A, I)` has trivial class in `K₁(A, I)`
exactly when it lies in the relative elementary subgroup `Eₙ(A, I)`. -/
theorem idealAlgebraicK1.mkGL_eq_one_iff_mem_relativeElementarySubgroupGL (hn : 3 ≤ n)
    {g : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker} :
    mkGL n I g = 1 ↔
      (g : GL (Fin n) A) ∈ relativeElementarySubgroupGL (Fin n) I.toTwoSided := by
  refine ⟨fun h ↦ ?_, fun h ↦ mkGL_eq_one_iff.2
    (StableGeneralLinearGroup.of_mem_relativeElementarySubgroup h)⟩
  -- the class of `g` lies in `SK₁(A, I)`, so `g` comes from `SLₙ(A, I)`
  obtain ⟨u, rfl⟩ := mkGL_mem_specialIdealAlgebraicK1_iff.1 (h ▸ one_mem _)
  rw [SpecialLinearGroup.coe_kerMapToGL]
  exact (specialIdealAlgebraicK1.mkSL_eq_one_iff_mem_relativeElementarySubgroupGL hn).1
    (Subtype.ext ((specialIdealAlgebraicK1.coe_mkSL u).trans h))

/-- **Injective stability for relative elementary matrices.** Over a Dedekind domain and for
`3 ≤ m ≤ n`, an invertible matrix of size `m` is relatively elementary as soon as its stabilization
to size `n` is. -/
theorem stabilizeGL_mem_relativeElementarySubgroupGL_iff (hm : 3 ≤ m) (hmn : m ≤ n)
    {u : GL (Fin m) A} :
    stabilizeGL A hmn u ∈ relativeElementarySubgroupGL (Fin n) I.toTwoSided ↔
      u ∈ relativeElementarySubgroupGL (Fin m) I.toTwoSided := by
  refine ⟨fun h ↦ ?_, fun h ↦ map_stabilizeGL_relativeElementarySubgroupGL_le hmn
    (Subgroup.mem_map_of_mem _ h)⟩
  have h' := StableGeneralLinearGroup.of_mem_relativeElementarySubgroup h
  rw [StableGeneralLinearGroup.of_stabilizeGL] at h'
  have hu : u ∈ (GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker :=
    StableGeneralLinearGroup.of_mem_congruenceSubgroup_toTwoSided_iff.1
      (StableGeneralLinearGroup.relativeElementarySubgroup_le_congruenceSubgroup h')
  exact (idealAlgebraicK1.mkGL_eq_one_iff_mem_relativeElementarySubgroupGL hm (g := ⟨u, hu⟩)).1
    (idealAlgebraicK1.mkGL_eq_one_iff.2 h')

/-! ### The group `SK₁,ₙ(A, I)` -/

namespace unstableSpecialIdealAlgebraicK1

variable [Fact (3 ≤ m)] [Fact (3 ≤ n)]

/-- **Injective stability**: over a Dedekind domain the homomorphism `SK₁,ₙ(A, I) →* SK₁(A, I)` is
injective for `n ≥ 3`. -/
theorem toStable_injective : Function.Injective (toStable n I) :=
  (injective_iff_map_eq_one _).2 fun x hx ↦ by
    obtain ⟨g, rfl⟩ := mk_surjective x
    rwa [toStable_mk, specialIdealAlgebraicK1.mkSL_eq_one_iff_mem_relativeElementarySubgroupGL
      Fact.out, ← mk_eq_one_iff] at hx

variable (n I) in
/-- **The finite-rank group is the stable one**: over a Dedekind domain and for `n ≥ 3` the
homomorphism `SK₁,ₙ(A, I) →* SK₁(A, I)` is an isomorphism. -/
def toStableEquiv : unstableSpecialIdealAlgebraicK1 n I ≃* specialIdealAlgebraicK1 I.toTwoSided :=
  MulEquiv.ofBijective (toStable n I) ⟨toStable_injective,
    toStable_surjective (hasStableRangeLE_two_of_dimensionLEOne A)
      (Nat.le_of_succ_le (Fact.out : 3 ≤ n))⟩

@[simp]
theorem toStableEquiv_apply (x : unstableSpecialIdealAlgebraicK1 n I) :
    toStableEquiv n I x = toStable n I x :=
  (rfl)

/-- The inverse isomorphism `SK₁(A, I) ≃* SK₁,ₙ(A, I)` sends the stable class of a matrix of
`SLₙ(A, I)` to its class. -/
@[simp]
theorem toStableEquiv_symm_mkSL
    (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    (toStableEquiv n I).symm (specialIdealAlgebraicK1.mkSL n I g) = mk n I g := by
  rw [MulEquiv.symm_apply_eq, toStableEquiv_apply, toStable_mk]

/-- The inverse isomorphism `SK₁(A, I) ≃* SK₁,ₙ(A, I)` is a left inverse of the homomorphism to the
stable group. -/
@[simp]
theorem toStableEquiv_symm_toStable (x : unstableSpecialIdealAlgebraicK1 n I) :
    (toStableEquiv n I).symm (toStable n I x) = x :=
  (toStableEquiv n I).symm_apply_apply x

/-- The inverse isomorphism `SK₁(A, I) ≃* SK₁,ₙ(A, I)` is a right inverse of the homomorphism to the
stable group. -/
@[simp]
theorem toStable_toStableEquiv_symm (y : specialIdealAlgebraicK1 I.toTwoSided) :
    toStable n I ((toStableEquiv n I).symm y) = y :=
  (toStableEquiv n I).apply_symm_apply y

/-- **Rank-two generation**: over a Dedekind domain and for `n ≥ 3`, every matrix of `SLₙ(A, I)` is
congruent modulo `Eₙ(A, I)` to the extension by the identity of a matrix of `SL₂(A, I)`. -/
theorem mk_extendSLKer_surjective : Function.Surjective fun
    g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker ↦
      mk n I ((Fin.castLEEmb (Nat.le_of_succ_le (Fact.out : 3 ≤ n))).extendSLKer
        (Ideal.Quotient.mk I) g) := fun x ↦ by
  obtain ⟨g, hg⟩ := specialIdealAlgebraicK1.mkSL_surjective
    (hasStableRangeLE_two_of_dimensionLEOne A) le_rfl (toStable n I x)
  exact ⟨g, toStable_injective (by simpa using hg)⟩

/-- **Stabilization is an isomorphism** `SK₁,ₘ(A, I) ≃* SK₁,ₙ(A, I)` for `3 ≤ m ≤ n`, over a
Dedekind domain. -/
def stabilizeEquiv (hmn : m ≤ n) :
    unstableSpecialIdealAlgebraicK1 m I ≃* unstableSpecialIdealAlgebraicK1 n I :=
  MulEquiv.ofBijective (stabilize hmn) <| by
    refine (Function.Bijective.of_comp_iff' (toStableEquiv n I).bijective _).1 ?_
    convert (toStableEquiv m I).bijective using 1
    exact funext fun x ↦ by simp

@[simp]
theorem stabilizeEquiv_apply (hmn : m ≤ n) (x : unstableSpecialIdealAlgebraicK1 m I) :
    stabilizeEquiv hmn x = stabilize hmn x :=
  (rfl)

/-- The inverse isomorphism `SK₁,ₙ(A, I) ≃* SK₁,ₘ(A, I)` is a left inverse of stabilization. -/
@[simp]
theorem stabilizeEquiv_symm_stabilize (hmn : m ≤ n) (x : unstableSpecialIdealAlgebraicK1 m I) :
    (stabilizeEquiv hmn).symm (stabilize hmn x) = x :=
  (stabilizeEquiv hmn).symm_apply_apply x

/-- The inverse isomorphism `SK₁,ₙ(A, I) ≃* SK₁,ₘ(A, I)` is a right inverse of stabilization. -/
@[simp]
theorem stabilize_stabilizeEquiv_symm (hmn : m ≤ n) (y : unstableSpecialIdealAlgebraicK1 n I) :
    stabilize hmn ((stabilizeEquiv hmn).symm y) = y :=
  (stabilizeEquiv hmn).apply_symm_apply y

/-- The inverse isomorphism `SK₁,ₙ(A, I) ≃* SK₁,ₘ(A, I)` sends the class of the extension by the
identity of a matrix of `SLₘ(A, I)` to the class of the matrix. -/
@[simp]
theorem stabilizeEquiv_symm_mk_extendSLKer (hmn : m ≤ n)
    (g : (SpecialLinearGroup.map (n := Fin m) (Ideal.Quotient.mk I)).ker) :
    (stabilizeEquiv hmn).symm
      (mk n I ((Fin.castLEEmb hmn).extendSLKer (Ideal.Quotient.mk I) g)) = mk m I g := by
  rw [MulEquiv.symm_apply_eq, stabilizeEquiv_apply, stabilize_mk]

/-! ### The comparison with the universal Mennicke group -/

variable (n I) in
/-- **The finite-rank defect is the universal Mennicke group.** Over a Dedekind domain and for
`n ≥ 3`, the isomorphism `C_I ≃* SK₁,ₙ(A, I)` sends `[b/a]` to the class of the extension by the
identity of a matrix of `SL₂(A, I)` with first row `(a, b)`. -/
def mennickeGroupEquiv : MennickeGroup I ≃* unstableSpecialIdealAlgebraicK1 n I :=
  (specialIdealAlgebraicK1.mennickeGroupEquiv I).trans (toStableEquiv n I).symm

/-- The isomorphism `C_I ≃* SK₁,ₙ(A, I)` is compatible with the homomorphisms to `SK₁(A, I)`. -/
@[simp]
theorem toStable_mennickeGroupEquiv (x : MennickeGroup I) :
    toStable n I (mennickeGroupEquiv n I x) = specialIdealAlgebraicK1.ofMennickeGroup I x := by
  rw [← toStableEquiv_apply, mennickeGroupEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    specialIdealAlgebraicK1.mennickeGroupEquiv_apply]

/-- The isomorphism `C_I ≃* SK₁,ₙ(A, I)` sends the first-row symbol of `g ∈ SL₂(A, I)` to the class
of the extension of `g` by the identity. -/
@[simp]
theorem mennickeGroupEquiv_of_ofSL
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    mennickeGroupEquiv n I (.of (.ofSL g)) =
      mk n I ((Fin.castLEEmb (Nat.le_of_succ_le (Fact.out : 3 ≤ n))).extendSLKer
        (Ideal.Quotient.mk I) g) :=
  toStable_injective (by simp)

/-- The isomorphism `C_I ≃* SK₁,ₙ(A, I)` sends the generator `[b/a]` to the class of the extension
by the identity of the matrix of `SL₂(A, I)` with first row `(a, b)` chosen in
`Ideal.MennickePair.toSL`. -/
theorem mennickeGroupEquiv_of (p : MennickePair I) :
    mennickeGroupEquiv n I (.of p) =
      mk n I ((Fin.castLEEmb (Nat.le_of_succ_le (Fact.out : 3 ≤ n))).extendSLKer
        (Ideal.Quotient.mk I) p.toSL) := by
  rw [← mennickeGroupEquiv_of_ofSL, MennickePair.ofSL_toSL]

/-- The inverse isomorphism `SK₁,ₙ(A, I) ≃* C_I` sends the class of the extension by the identity of
`g ∈ SL₂(A, I)` to the first-row symbol of `g`. -/
@[simp]
theorem mennickeGroupEquiv_symm_mk_extendSLKer
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    (mennickeGroupEquiv n I).symm
      (mk n I ((Fin.castLEEmb (Nat.le_of_succ_le (Fact.out : 3 ≤ n))).extendSLKer
        (Ideal.Quotient.mk I) g)) = .of (.ofSL g) := by
  rw [MulEquiv.symm_apply_eq, mennickeGroupEquiv_of_ofSL]

/-- The isomorphism `C_I ≃* SK₁,ₙ(A, I)` is natural in the pair `(A, I)`, in particular in
inclusions of ideals. -/
@[simp]
theorem map_mennickeGroupEquiv (f : A →+* B) (h : I ≤ J.comap f) (x : MennickeGroup I) :
    map f h (mennickeGroupEquiv n I x) = mennickeGroupEquiv n J (MennickeGroup.map f h x) :=
  toStable_injective (by simp)

/-- The isomorphisms `C_I ≃* SK₁,ₙ(A, I)` for varying `n` are compatible with stabilization. -/
@[simp]
theorem stabilize_mennickeGroupEquiv (hmn : m ≤ n) (x : MennickeGroup I) :
    stabilize hmn (mennickeGroupEquiv m I x) = mennickeGroupEquiv n I x :=
  toStable_injective (by simp)

end unstableSpecialIdealAlgebraicK1

/-- **Relative elementary generation and Mennicke symbols.** Over a Dedekind domain and for `n ≥ 3`,
every matrix of `SLₙ(A)` congruent to the identity modulo `I` lies in the relative elementary
subgroup `Eₙ(A, I)` if and only if the universal Mennicke group `C_I` is trivial. -/
theorem comap_toGL_relativeElementarySubgroupGL_eq_ker_map_quotientMk_iff (hn : 3 ≤ n) :
    (relativeElementarySubgroupGL (Fin n) I.toTwoSided).comap SpecialLinearGroup.toGL =
      (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker ↔
        Subsingleton (MennickeGroup I) := by
  have : Fact (3 ≤ n) := ⟨hn⟩
  rw [(unstableSpecialIdealAlgebraicK1.mennickeGroupEquiv n I).toEquiv.subsingleton_congr,
    QuotientGroup.subsingleton_iff, Subgroup.subgroupOf_eq_top]
  exact ⟨fun h ↦ h.ge, comap_toGL_relativeElementarySubgroupGL_le_ker_map_quotientMk.antisymm⟩

/-! ### The quotient of the general linear group -/

namespace idealAlgebraicK1

variable [Fact (3 ≤ n)]

variable (n I) in
/-- **`K₁(A, I)` in finite rank**: over a Dedekind domain and for `n ≥ 3` the class map induces an
isomorphism `GLₙ(A, I) ⧸ Eₙ(A, I) ≃* K₁(A, I)`. -/
def quotientFinRelativeElementarySubgroupGLEquiv :
    (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker ⧸
        (relativeElementarySubgroupGL (Fin n) I.toTwoSided).subgroupOf
          (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker ≃*
      idealAlgebraicK1 I.toTwoSided :=
  QuotientGroup.liftEquiv _ (mkGL_surjective (hasStableRangeLE_two_of_dimensionLEOne A)
    (Nat.le_of_succ_le (Fact.out : 3 ≤ n))) <| Subgroup.ext fun g ↦ by
      rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker,
        mkGL_eq_one_iff_mem_relativeElementarySubgroupGL Fact.out]

@[simp]
theorem quotientFinRelativeElementarySubgroupGLEquiv_mk
    (g : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    quotientFinRelativeElementarySubgroupGLEquiv n I (QuotientGroup.mk g) = mkGL n I g :=
  QuotientGroup.liftEquiv_mk ..

/-- The inverse isomorphism `K₁(A, I) ≃* GLₙ(A, I) ⧸ Eₙ(A, I)` sends the stable class of a matrix of
`GLₙ(A, I)` to its coset. -/
@[simp]
theorem quotientFinRelativeElementarySubgroupGLEquiv_symm_mkGL
    (g : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    (quotientFinRelativeElementarySubgroupGLEquiv n I).symm (mkGL n I g) = QuotientGroup.mk g := by
  rw [MulEquiv.symm_apply_eq, quotientFinRelativeElementarySubgroupGLEquiv_mk]

end idealAlgebraicK1

end TauCeti
