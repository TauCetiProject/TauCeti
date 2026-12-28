/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.IndEtale
public import TauCeti.RingTheory.RamificationInertia.TamelyRamifiedAlong
import Mathlib.FieldTheory.SeparableDegree
import TauCeti.RingTheory.Ideal.GoingDown
import TauCeti.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Ramification and ind-étale algebras

Let `S` be an ind-étale `R`-algebra, for instance a localization, a henselization or a strict
henselization. Although `S` need not be essentially of finite type over `R`, it is unramified in
the naive sense at every prime `Q`: with `P = Q ∩ R`, the ideal `P` generates the maximal ideal of
`S_Q`, so that the ramification index of `Q` is one, and the residue field extension `κ(Q) / κ(P)`
is separable algebraic.

Consequently ramification along a principal divisor `V(a)` is insensitive to ind-étale base change.
If `T` is an `R`-algebra which is unramified, or tamely ramified, along `a`, then so is the
base change `R' ⊗[R] T` over every ind-étale `R`-algebra `R'`. No flatness or finiteness of `T` is
needed. This carries tameness of a cover to the strict henselization of the base at a point.

## Main results

* `Ideal.map_under_eq_maximalIdeal_of_indEtale`, `Ideal.ramificationIdx_eq_one_of_indEtale`: the
  ramification index of a prime of an ind-étale algebra is one.
* `Ideal.isSeparable_residueField_of_indEtale`: the residue field extensions of an ind-étale algebra
  are separable.
* `TauCeti.Algebra.IsUnramifiedAlong.of_indEtale`,
  `TauCeti.Algebra.IsTamelyRamifiedAlong.of_indEtale`: ramification along a divisor in a commutative
  square with ind-étale vertical maps.
* `TauCeti.Algebra.IsUnramifiedAlong.tensorProduct_of_indEtale`,
  `TauCeti.Algebra.IsTamelyRamifiedAlong.tensorProduct_of_indEtale`: ind-étale base change.

## References

* [Stacks Project, Section 58.31](https://stacks.math.columbia.edu/tag/0BSE).
* [Stacks Project, Section 10.154](https://stacks.math.columbia.edu/tag/0BSG), for ind-étale
  algebras.
-/

public section

open IsLocalRing TauCeti.Algebra
open scoped TensorProduct

universe u

namespace Ideal

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [IndEtale R S]

/-- At a prime `Q` of an ind-étale `R`-algebra `S`, the contraction of `Q` to `R` generates the
maximal ideal of the local ring `S_Q`. -/
theorem map_under_eq_maximalIdeal_of_indEtale (Q : Ideal S) [Q.IsPrime] :
    (Q.under R).map (algebraMap R (Localization.AtPrime Q)) =
      maximalIdeal (Localization.AtPrime Q) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  refine le_antisymm ?_ (map_le_iff_le_comap.mpr fun x hx ↦ ?_)
  · rw [IsScalarTower.algebraMap_eq R S, ← map_map]
    exact map_mono map_comap_le
  -- `x ∈ Q` comes from an element of the contraction `q` of `Q` to an étale `R`-algebra `D`, where
  -- it lies in the extension of `Q ∩ R` to `D_q`.
  obtain ⟨D, _, _, _, g, y, rfl⟩ := IndEtale.exists_etale_algHom_apply_eq (R := R) x
  let q : Ideal D := Q.comap (g : D →+* S)
  have hq : q.under R = Q.under R := by
    rw [under_def, under_def, comap_comap, g.comp_algebraMap]
  have hy : algebraMap D (Localization.AtPrime q) y ∈
      (Q.under R).map (algebraMap R (Localization.AtPrime q)) := by
    rw [← hq, (ramificationIdx_eq_one_iff_map_eq_maximalIdeal q).mp (ramificationIdx_eq_one q R),
      ← Localization.AtPrime.map_eq_maximalIdeal]
    exact mem_map_of_mem _ hx
  -- Map this membership along `D_q → S_Q`, which is a map of `R`-algebras.
  have hcomp : (Localization.localRingHom q Q (g : D →+* S) rfl).comp
      (algebraMap R (Localization.AtPrime q)) = algebraMap R (Localization.AtPrime Q) := by
    ext r
    simp [IsScalarTower.algebraMap_apply R D (Localization.AtPrime q),
      IsScalarTower.algebraMap_apply R S (Localization.AtPrime Q)]
  have h := mem_map_of_mem (Localization.localRingHom q Q (g : D →+* S) rfl) hy
  rwa [Localization.localRingHom_to_map, map_map, hcomp] at h

/-- The ramification index of a prime of an ind-étale algebra is one. -/
theorem ramificationIdx_eq_one_of_indEtale (Q : Ideal S) [Q.IsPrime] : Q.ramificationIdx R = 1 :=
  (ramificationIdx_eq_one_iff_map_eq_maximalIdeal Q).mpr (map_under_eq_maximalIdeal_of_indEtale Q)

/-- The residue field extensions of an ind-étale algebra are separable. -/
theorem isSeparable_residueField_of_indEtale (Q : Ideal S) [Q.IsPrime]
    [Algebra (Q.under R).ResidueField Q.ResidueField]
    [IsScalarTower R (Q.under R).ResidueField Q.ResidueField] :
    Algebra.IsSeparable (Q.under R).ResidueField Q.ResidueField := by
  have key (s : S) : IsSeparable (Q.under R).ResidueField (algebraMap S Q.ResidueField s) := by
    obtain ⟨D, _, _, _, g, y, rfl⟩ := IndEtale.exists_etale_algHom_apply_eq (R := R) s
    let q : Ideal D := Q.comap (g : D →+* S)
    have : q.LiesOver (Q.under R) := ⟨by rw [under_def, under_def, comap_comap, g.comp_algebraMap]⟩
    let := Localization.AtPrime.algebraOfLiesOver (Q.under R) q
    let φ : q.ResidueField →ₐ[(Q.under R).ResidueField] Q.ResidueField :=
      { ResidueField.map q Q (g : D →+* S) rfl with
        commutes' := fun z ↦ by
          refine DFunLike.congr_fun (f := (ResidueField.map q Q (g : D →+* S) rfl).comp
            (algebraMap (Q.under R).ResidueField q.ResidueField)) (ResidueField.ringHom_ext ?_) z
          ext r
          simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
          rw [IsScalarTower.algebraMap_apply R D, ResidueField.map_algebraMap, RingHom.coe_coe,
            g.commutes, ← IsScalarTower.algebraMap_apply] }
    have h : φ (algebraMap D q.ResidueField y) = algebraMap S Q.ResidueField (g y) :=
      ResidueField.map_algebraMap _ _ _ _ _
    rw [← h]
    exact IsSeparable.map φ φ.injective (Algebra.IsSeparable.isSeparable _ _)
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨r, s, hs, h⟩ := ResidueField.exists_mul_algebraMap_eq Q z
  have hs₀ : algebraMap S Q.ResidueField s ≠ 0 := by rwa [Ne, algebraMap_residueField_eq_zero]
  rw [eq_div_of_mul_eq hs₀ h, div_eq_mul_inv]
  exact Field.isSeparable_mul (key r) (Field.isSeparable_inv (key s))

section Square

variable {R R' T T' : Type u} [CommRing R] [CommRing R'] [CommRing T] [CommRing T']
  [Algebra R R'] [Algebra R T] [Algebra R T'] [Algebra R' T'] [Algebra T T']
  [IsScalarTower R R' T'] [IsScalarTower R T T'] [IndEtale T T']

variable (R R' T) in
/-- In a commutative square with ind-étale vertical maps `R → R'` and `T → T'`, the ramification
index over `R'` of a prime of `T'` is the ramification index over `R` of its contraction to `T`. -/
theorem ramificationIdx_under_eq_of_indEtale [IndEtale R R'] (Q : Ideal T') [Q.IsPrime] :
    (Q.under T).ramificationIdx R = Q.ramificationIdx R' := by
  let := Localization.AtPrime.algebraOfLiesOver (Q.under R') Q
  -- Both indices are the length of the quotient of `T'_Q` by the extension of `Q ∩ R`.
  have h : (Q.under R').map (algebraMap R' (Localization.AtPrime Q)) =
      (Q.under R).map (algebraMap R (Localization.AtPrime Q)) := by
    rw [IsScalarTower.algebraMap_eq R' (Localization.AtPrime (Q.under R')), ← map_map,
      Localization.AtPrime.map_eq_maximalIdeal, ← map_under_eq_maximalIdeal_of_indEtale
        (R := R), map_map, ← IsScalarTower.algebraMap_eq, under_under]
  calc (Q.under T).ramificationIdx R
      = (Q.under T).ramificationIdx R * Q.ramificationIdx T := by
        rw [ramificationIdx_eq_one_of_indEtale (R := T) Q, mul_one]
    _ = Q.ramificationIdx R := (ramificationIdx_tower _ _).symm
    _ = Q.ramificationIdx R' := by rw [ramificationIdx_def, ramificationIdx_def, h]

variable (R R' T) in
/-- In a commutative square with `T → T'` ind-étale, separability of a residue field extension of
`T` over `R` passes to `T'` over `R'`. -/
theorem isSeparable_residueField_of_under_of_indEtale (Q : Ideal T') [Q.IsPrime]
    [Algebra ((Q.under T).under R).ResidueField (Q.under T).ResidueField]
    [IsScalarTower R ((Q.under T).under R).ResidueField (Q.under T).ResidueField]
    [Algebra (Q.under R').ResidueField Q.ResidueField]
    [IsScalarTower R' (Q.under R').ResidueField Q.ResidueField]
    [Algebra.IsSeparable ((Q.under T).under R).ResidueField (Q.under T).ResidueField] :
    Algebra.IsSeparable (Q.under R').ResidueField Q.ResidueField := by
  set P := (Q.under T).under R with hP
  have : Q.LiesOver P := ⟨by rw [hP, under_under]⟩
  have : (Q.under R').LiesOver P := ⟨by rw [hP, under_under, under_under]⟩
  let := Localization.AtPrime.algebraOfLiesOver (Q.under T) Q
  let := Localization.AtPrime.algebraOfLiesOver P Q
  let := Localization.AtPrime.algebraOfLiesOver P (Q.under R')
  have : IsScalarTower P.ResidueField (Q.under T).ResidueField Q.ResidueField :=
    ResidueField.isScalarTower _ _ _
  have : IsScalarTower P.ResidueField (Q.under R').ResidueField Q.ResidueField :=
    ResidueField.isScalarTower _ _ _
  have : Algebra.IsSeparable (Q.under T).ResidueField Q.ResidueField :=
    isSeparable_residueField_of_indEtale Q
  have : Algebra.IsSeparable P.ResidueField Q.ResidueField := .trans _ (Q.under T).ResidueField _
  exact Algebra.isSeparable_tower_top_of_isSeparable P.ResidueField _ _

end Square

end Ideal

namespace TauCeti.Algebra

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] {a : R}

section Square

variable {R' T' : Type u} [CommRing R'] [CommRing T'] [Algebra R R'] [Algebra R T'] [Algebra R' T']
  [Algebra T T'] [IsScalarTower R R' T'] [IsScalarTower R T T'] [IndEtale R R'] [IndEtale T T']

variable (T) in
omit [IndEtale R R'] in
/-- A component of `V(a)` in `T'` dominates one in `T`. -/
private theorem under_mem_minimalPrimes {Q : Ideal T'}
    (hQ : Q ∈ (Ideal.span {algebraMap R' T' (algebraMap R R' a)}).minimalPrimes) :
    Q.under T ∈ (Ideal.span {algebraMap R T a}).minimalPrimes := by
  apply Ideal.under_mem_minimalPrimes_of_mem_minimalPrimes_map
  rwa [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply R T,
    IsScalarTower.algebraMap_apply R R']

variable (T) in
omit [IndEtale T T'] in
/-- A component of `V(a)` in `R'` dominates one in `R`. -/
private theorem under_under_mem_minimalPrimes {Q : Ideal T'}
    (hQ : Q.under R' ∈ (Ideal.span {algebraMap R R' a}).minimalPrimes) :
    (Q.under T).under R ∈ (Ideal.span {a}).minimalPrimes := by
  rw [Ideal.under_under, ← Ideal.under_under (B := R')]
  apply Ideal.under_mem_minimalPrimes_of_mem_minimalPrimes_map
  rwa [Ideal.map_span, Set.image_singleton]

variable (R' T') in
/-- In a commutative square with ind-étale vertical maps `R → R'` and `T → T'`, if `T` is unramified
over `R` along `a`, then `T'` is unramified over `R'` along `a`. -/
theorem IsUnramifiedAlong.of_indEtale (h : IsUnramifiedAlong R T a) :
    IsUnramifiedAlong R' T' (algebraMap R R' a) := by
  refine isUnramifiedAlong_def.mpr fun Q _ hQ hP ↦ ?_
  let := Localization.AtPrime.algebraOfLiesOver ((Q.under T).under R) (Q.under T)
  let := Localization.AtPrime.algebraOfLiesOver (Q.under R') Q
  have hQ' := under_mem_minimalPrimes T hQ
  have hP' := under_under_mem_minimalPrimes T hP
  have := h.isSeparable _ hQ' hP'
  refine ⟨?_, Ideal.isSeparable_residueField_of_under_of_indEtale R R' T Q⟩
  rw [← Ideal.ramificationIdx_under_eq_of_indEtale R R' T, h.ramificationIdx_eq_one _ hQ' hP']

variable (R' T') in
/-- In a commutative square with ind-étale vertical maps `R → R'` and `T → T'`, if `T` is tamely
ramified over `R` along `a`, then `T'` is tamely ramified over `R'` along `a`. -/
theorem IsTamelyRamifiedAlong.of_indEtale (h : IsTamelyRamifiedAlong R T a) :
    IsTamelyRamifiedAlong R' T' (algebraMap R R' a) := by
  refine isTamelyRamifiedAlong_def.mpr fun Q _ hQ hP ↦ ?_
  let := Localization.AtPrime.algebraOfLiesOver ((Q.under T).under R) (Q.under T)
  let := Localization.AtPrime.algebraOfLiesOver (Q.under R') Q
  have hQ' := under_mem_minimalPrimes T hQ
  have hP' := under_under_mem_minimalPrimes T hP
  have := h.isSeparable _ hQ' hP'
  refine ⟨Ideal.isSeparable_residueField_of_under_of_indEtale R R' T Q, ?_⟩
  rw [← Ideal.ramificationIdx_under_eq_of_indEtale R R' T]
  have hu := (h.isUnit_ramificationIdx _ hQ' hP').map (Ideal.ResidueField.map
    ((Q.under T).under R) (Q.under R') (algebraMap R R') (by
      rw [Ideal.under_under, ← Ideal.under_under (B := R'), Ideal.under_def (A := R)]))
  rwa [map_natCast] at hu

end Square

section BaseChange

variable (R' : Type u) [CommRing R'] [Algebra R R'] [IndEtale R R']

attribute [local instance] Algebra.TensorProduct.rightAlgebra IndEtale.tensorProduct_right

/-- **Ind-étale base change of unramified covers.** If `T` is unramified over `R` along `a`, then
`R' ⊗[R] T` is unramified over `R'` along `a` for every ind-étale `R`-algebra `R'`. -/
theorem IsUnramifiedAlong.tensorProduct_of_indEtale (h : IsUnramifiedAlong R T a) :
    IsUnramifiedAlong R' (R' ⊗[R] T) (algebraMap R R' a) :=
  h.of_indEtale R' (R' ⊗[R] T)

/-- **Ind-étale base change of tamely ramified covers.** If `T` is tamely ramified over `R` along
`a`, then `R' ⊗[R] T` is tamely ramified over `R'` along `a` for every ind-étale `R`-algebra `R'`,
such as a strict henselization of `R` at a prime. -/
theorem IsTamelyRamifiedAlong.tensorProduct_of_indEtale (h : IsTamelyRamifiedAlong R T a) :
    IsTamelyRamifiedAlong R' (R' ⊗[R] T) (algebraMap R R' a) :=
  h.of_indEtale R' (R' ⊗[R] T)

end BaseChange

end TauCeti.Algebra
