/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Lift
public import TauCeti.RingTheory.Kaehler.DeRham.InverseCartier
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
public import TauCeti.RingTheory.Kaehler.DualDerivation
import TauCeti.Data.Multiset.Sort
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Shared Euler-operator and Cartier-form machinery

This file collects the coordinate-level Euler-operator, Cartan-homotopy, and Cartier-form lemmas
shared by the Cartier isomorphism in coordinates
(`TauCeti.RingTheory.Kaehler.DeRham.Cartier.Coordinates`) and the polynomial Cartier isomorphism
(`TauCeti.RingTheory.Kaehler.DeRham.Cartier.Isomorphism`).

## Main definitions

* `TauCeti.KaehlerDeRham.eulerLie`: the Lie derivative along the Euler derivation `s i • ∂ᵢ`.
* `TauCeti.KaehlerDeRham.cartierForm`: the closed form `(∏ i ∈ S, s i ^ (p - 1)) • ds_S`.

## Main results

* `eulerLie_algebraMap`, `eulerLie_smul`, `eulerLie_mul` and `extDeriv_eulerLie`:
  action on scalars and products and commutation with the exterior differential.
* `TauCeti.KaehlerDeRham.eulerLie_basis`: `eulerLie b s i` acts on `b.ExteriorAlgebra S` by the
  indicator of `i ∈ S`.
* `TauCeti.KaehlerDeRham.cartierLift_basis`: the local lift on any wedge basis element.
* `TauCeti.KaehlerDeRham.cartierForm_mem_cycles`, `TauCeti.KaehlerDeRham.inverseCartier_basis`:
  the Cartier forms are closed and represent `C⁻¹ (ds_S)`.
-/

public section

open KaehlerDifferential CliffordAlgebra Finset

namespace TauCeti.KaehlerDeRham

section EulerBasis

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (b : Module.Basis ι A Ω[A⁄R]) (s : ι → A)

/-- The Lie derivative along the Euler derivation `s i • ∂ᵢ`. -/
noncomputable def eulerLie (i : ι) : Module.End R (ExteriorAlgebra A Ω[A⁄R]) :=
  (s i • b.dualDerivation i).deRhamLieDeriv (s i • b.dualDerivation i).D_apply_algebraMap_eq_zero

/-- Unfolding of `eulerLie` as a `deRhamLieDeriv`. -/
theorem eulerLie_def (i : ι) :
    eulerLie b s i =
      (s i • b.dualDerivation i).deRhamLieDeriv
        (s i • b.dualDerivation i).D_apply_algebraMap_eq_zero :=
  (rfl)

/-- The Euler operator acts on scalars by the Euler derivation. -/
@[simp]
theorem eulerLie_algebraMap (i : ι) (a : A) :
    eulerLie b s i (algebraMap A (ExteriorAlgebra A Ω[A⁄R]) a) =
      algebraMap A _ ((s i • b.dualDerivation i) a) := by
  rw [eulerLie_def, Derivation.deRhamLieDeriv_algebraMap]

/-- Leibniz rule for a scalar multiple. -/
@[simp]
theorem eulerLie_smul (i : ι) (a : A) (z : ExteriorAlgebra A Ω[A⁄R]) :
    eulerLie b s i (a • z) =
      (s i • b.dualDerivation i) a • z + a • eulerLie b s i z := by
  rw [eulerLie_def, Derivation.deRhamLieDeriv_smul]

/-- Leibniz rule on the exterior algebra. -/
@[simp]
theorem eulerLie_mul (i : ι) (x y : ExteriorAlgebra A Ω[A⁄R]) :
    eulerLie b s i (x * y) = eulerLie b s i x * y + x * eulerLie b s i y := by
  rw [eulerLie_def, Derivation.deRhamLieDeriv_mul]

/-- Euler operators commute with the exterior differential. -/
theorem extDeriv_eulerLie (i : ι) (z : ExteriorAlgebra A Ω[A⁄R]) :
    extDeriv R A (eulerLie b s i z) = eulerLie b s i (extDeriv R A z) := by
  rw [eulerLie_def, Derivation.extDeriv_deRhamLieDeriv]

variable {b s} (hb : ∀ i, D R A (s i) = b i)

include hb in
/-- `eulerLie b s i` fixes `ι (b i)` and kills `ι (b j)` for `j ≠ i`. -/
theorem eulerLie_ι [DecidableEq ι] (i j : ι) :
    eulerLie b s i (ExteriorAlgebra.ι A (b j)) =
      (if j = i then 1 else 0 : A) • ExteriorAlgebra.ι A (b j) := by
  rw [eulerLie_def, ← hb, Derivation.deRhamLieDeriv_ι, Derivation.kaehlerLieDeriv_D,
    smul_apply, b.dualDerivation_apply_of_kaehlerD_eq hb]
  split_ifs with h <;> simp [h]

include hb in
/-- `eulerLie b s i` acts on the wedge basis element `b.ExteriorAlgebra S` by `1` if `i ∈ S` and
`0` otherwise. -/
theorem eulerLie_basis [LinearOrder ι] (i : ι) (S : Finset ι) :
    eulerLie b s i (b.ExteriorAlgebra S) = (if i ∈ S then 1 else 0 : A) • b.ExteriorAlgebra S := by
  have hE (j : ι) : (s i • b.dualDerivation i) (s j) = (Pi.single i 1 : ι → R) j • s j := by
    rw [smul_apply, b.dualDerivation_apply_of_kaehlerD_eq hb, Pi.single_apply]
    split_ifs with h <;> simp [h]
  have hsum : (S.sort.map (Pi.single i 1 : ι → R)).sum = if i ∈ S then 1 else 0 := by
    rw [← Finset.sort_val, Multiset.sum_map_sort, ← Finset.sum_eq_multiset_sum,
      Finset.sum_pi_single']
  rw [b.exteriorAlgebra_eq_prod_map_sort, List.map_map, Function.comp_def, eulerLie_def]
  simp_rw [← hb]
  rw [Derivation.deRhamLieDeriv_prod_ι_D hE, hsum]
  split <;> simp

end EulerBasis

section CartierForm

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [LinearOrder ι]
  (b : Module.Basis ι A Ω[A⁄R]) (s : ι → A) (p : ℕ)

/-- The closed form `(∏ i ∈ S, s i ^ (p - 1)) ds_S`, which represents the image of `ds_S` under the
inverse Cartier operator. -/
noncomputable def cartierForm (S : Finset ι) : ExteriorAlgebra A Ω[A⁄R] :=
  (∏ i ∈ S, s i ^ (p - 1)) • b.ExteriorAlgebra S

/-- Defining formula for `cartierForm`. -/
theorem cartierForm_def (S : Finset ι) :
    cartierForm b s p S = (∏ i ∈ S, s i ^ (p - 1)) • b.ExteriorAlgebra S :=
  (rfl)

/-- The form `(∏ i ∈ S, s i ^ (p - 1)) ds_S` has degree the cardinality of `S`. -/
theorem cartierForm_mem_exteriorPower (S : Finset ι) :
    cartierForm b s p S ∈ ⋀[A]^#S Ω[A⁄R] :=
  Submodule.smul_mem _ _ (ExteriorAlgebra.basis_mem_exteriorPower b S)

/-- The sorted product expansion of a Cartier form for any basis. -/
theorem cartierForm_eq_prod (S : Finset ι) : cartierForm b s p S =
    (S.sort.map fun j ↦ s j ^ (p - 1) • ExteriorAlgebra.ι A (b j)).prod := by
  have h (l : List ι) : (l.map fun j ↦ s j ^ (p - 1) • ExteriorAlgebra.ι A (b j)).prod =
      (l.map fun j ↦ s j ^ (p - 1)).prod •
        (l.map fun j ↦ ExteriorAlgebra.ι A (b j)).prod := by
    induction l with
    | nil => simp
    | cons j l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  have hprod : (S.sort.map fun j ↦ s j ^ (p - 1)).prod = ∏ j ∈ S, s j ^ (p - 1) :=
    Multiset.prod_map_sort (· ≤ ·) (fun j ↦ s j ^ (p - 1)) S.val
  rw [h, hprod, cartierForm_def, b.exteriorAlgebra_eq_prod_map_sort, List.map_map]
  rfl

variable {b s p} (hb : ∀ i, D R A (s i) = b i)

include hb in
/-- The forms `(∏ i ∈ S, s i ^ (p - 1)) ds_S` are closed. -/
theorem cartierForm_mem_cycles (S : Finset ι) :
    cartierForm b s p S ∈ (isDGAlgebra R A).cycles := by
  have h := prod_pow_smul_prod_ι_D_mem_cycles (R := R) (S.sort.map s) (p - 1)
  have hs : (S.sort.map s).prod = ∏ j ∈ S, s j := by
    rw [← Finset.sort_val, Multiset.prod_map_sort, Finset.prod_eq_multiset_prod]
  simpa only [hs, Finset.prod_pow, cartierForm_def, b.exteriorAlgebra_eq_prod_map_sort,
    List.map_map, Function.comp_def, hb] using h

variable (b s p) in
/-- The local Cartier lift sends a wedge basis element to its Cartier form. -/
@[simp]
theorem cartierLift_basis [Fact p.Prime] [CharP A p] (S : Finset ι) :
    cartierLift p b s (b.ExteriorAlgebra S) = cartierForm b s p S := by
  rw [cartierForm_eq_prod, b.exteriorAlgebra_eq_prod_map_sort, map_list_prod, List.map_map,
    List.map_map]
  simp only [Function.comp_def, cartierLift_ι_basis]

include hb in
/-- The inverse Cartier operator sends `ds_S` to the class of `(∏ i ∈ S, s i ^ (p - 1)) ds_S`. -/
theorem inverseCartier_basis [Fact p.Prime] [CharP A p] (S : Finset ι) :
    inverseCartier p R A (b.ExteriorAlgebra S) =
      Ideal.Quotient.mk _ ⟨cartierForm b s p S, cartierForm_mem_cycles hb S⟩ := by
  rw [← quotientMk_cartierLift p b s fun i ↦ (hb i).symm]
  exact congrArg _ (Subtype.ext (cartierLift_basis b s p S))

end CartierForm

end TauCeti.KaehlerDeRham
