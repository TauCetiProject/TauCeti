/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.RingTheory.Kaehler.DeRham.InverseCartier
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative
public import TauCeti.RingTheory.Kaehler.DualDerivation
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Data.Multiset.Sort
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Shared Euler-operator and Cartier-form machinery

This file collects the coordinate-level Euler-operator, Cartan-homotopy, Fermat, and Cartier-form
lemmas shared by the Cartier isomorphism in coordinates
(`TauCeti.RingTheory.Kaehler.DeRham.Cartier.Coordinates`) and the polynomial Cartier isomorphism
(`TauCeti.RingTheory.Kaehler.DeRham.Cartier.Isomorphism`).

## Main definitions

* `TauCeti.KaehlerDeRham.eulerLie`: the Lie derivative along the Euler derivation `s i • ∂ᵢ`.
* `TauCeti.KaehlerDeRham.cartierForm`: the closed form `(∏ i ∈ S, s i ^ (p - 1)) • ds_S`.

## Main results

* `TauCeti.KaehlerDeRham.natCast_pow_sub_one_eq_ite`: Fermat's little theorem in characteristic `p`,
  `(n : A) ^ (p - 1) = if p ∣ n then 0 else 1`.
* `TauCeti.KaehlerDeRham.extDeriv_deRhamLieDeriv_pow`,
  `TauCeti.KaehlerDeRham.deRhamLieDeriv_pow_succ_mem_range`: powers of any de Rham Lie derivative
  commute with `d` and send closed forms to exact forms.
* `TauCeti.KaehlerDeRham.eulerLie_basis`: `eulerLie b s i` acts on `b.ExteriorAlgebra S` by the
  indicator of `i ∈ S`.
* `TauCeti.KaehlerDeRham.cartierForm_mem_cycles`, `TauCeti.KaehlerDeRham.inverseCartier_basis`:
  the Cartier forms are closed and represent `C⁻¹ (ds_S)`.
-/

public section

open KaehlerDifferential CliffordAlgebra Finset

namespace TauCeti.KaehlerDeRham

section Fermat

/-- Fermat's little theorem for natural numbers cast into a commutative ring of prime
characteristic `p`. -/
theorem natCast_pow_sub_one_eq_ite {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [CharP A p]
    (n : ℕ) : (n : A) ^ (p - 1) = if p ∣ n then 0 else 1 := by
  have h := congrArg (ZMod.castHom (dvd_refl p) A) (ZMod.pow_card_sub_one (n : ZMod p))
  rw [map_pow, map_natCast] at h
  rw [h]
  by_cases hd : p ∣ n <;> simp [hd, ZMod.natCast_eq_zero_iff]

end Fermat

section CartanHomotopy

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Every power of the de Rham Lie derivative along an `R`-derivation commutes with `extDeriv`. -/
theorem extDeriv_deRhamLieDeriv_pow (D : Derivation R A A) (n : ℕ)
    (z : ExteriorAlgebra A Ω[A⁄R]) :
    extDeriv R A ((D.deRhamLieDeriv D.D_apply_algebraMap_eq_zero ^ n) z) =
      (D.deRhamLieDeriv D.D_apply_algebraMap_eq_zero ^ n) (extDeriv R A z) :=
  LinearMap.congr_fun (Commute.pow_right (a := extDeriv R A)
    (LinearMap.ext fun x ↦ D.extDeriv_deRhamLieDeriv _ x) n).eq z

/-- By the Cartan homotopy formula, any positive power of the de Rham Lie derivative along an
`R`-derivation sends a closed form to an exact form. -/
theorem deRhamLieDeriv_pow_succ_mem_range (D : Derivation R A A) (n : ℕ)
    {z : ExteriorAlgebra A Ω[A⁄R]} (hz : extDeriv R A z = 0) :
    (D.deRhamLieDeriv D.D_apply_algebraMap_eq_zero ^ (n + 1)) z ∈
      LinearMap.range (extDeriv R A) := by
  refine ⟨(D.deRhamLieDeriv D.D_apply_algebraMap_eq_zero ^ n)
    (contractLeft D.liftKaehlerDifferential z), ?_⟩
  rw [extDeriv_deRhamLieDeriv_pow, pow_succ, mul_apply_eq_comp,
    Derivation.deRhamLieDeriv_eq_extDeriv_contractLeft_add, hz, map_zero, add_zero]

/-- For a prime `p`, the `(p - 1)`-st power of the de Rham Lie derivative along an `R`-derivation
sends a closed form to an exact form. -/
theorem deRhamLieDeriv_pow_sub_one_mem_range (D : Derivation R A A) {p : ℕ} [Fact p.Prime]
    {z : ExteriorAlgebra A Ω[A⁄R]} (hz : extDeriv R A z = 0) :
    (D.deRhamLieDeriv D.D_apply_algebraMap_eq_zero ^ (p - 1)) z ∈
      LinearMap.range (extDeriv R A) := by
  obtain ⟨n, hn⟩ : ∃ n, p - 1 = n + 1 :=
    ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  rw [hn]
  exact deRhamLieDeriv_pow_succ_mem_range D n hz

end CartanHomotopy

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
/-- `eulerLie b s i` multiplies a product of coordinate differentials by the multiplicity of `i`. -/
theorem eulerLie_list_prod [DecidableEq ι] (i : ι) (l : List ι) :
    eulerLie b s i ((l.map fun j ↦ ExteriorAlgebra.ι A (b j)).prod) =
      (l.count i : A) • (l.map fun j ↦ ExteriorAlgebra.ι A (b j)).prod := by
  induction l with
  | nil => simp [eulerLie_def]
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, eulerLie_def, Derivation.deRhamLieDeriv_mul, ← eulerLie_def,
      ih, eulerLie_ι hb, List.count_cons]
    simp only [smul_mul_assoc, mul_smul_comm, ← add_smul, beq_iff_eq]
    congr 1
    split_ifs <;> simp [add_comm]

private theorem sort_count_eq_ite [LinearOrder ι] (S : Finset ι) (i : ι) :
    S.sort.count i = if i ∈ S then 1 else 0 := by
  split_ifs with hi
  · exact List.count_eq_one_of_mem (sort_nodup _ _) ((mem_sort _).2 hi)
  · exact List.count_eq_zero_of_not_mem (by simpa using hi)

include hb in
/-- `eulerLie b s i` acts on the wedge basis element `b.ExteriorAlgebra S` by `1` if `i ∈ S` and
`0` otherwise. -/
theorem eulerLie_basis [LinearOrder ι] (i : ι) (S : Finset ι) :
    eulerLie b s i (b.ExteriorAlgebra S) = (if i ∈ S then 1 else 0 : A) • b.ExteriorAlgebra S := by
  rw [b.exteriorAlgebra_eq_prod_map_sort, List.map_map, Function.comp_def, eulerLie_list_prod hb,
    sort_count_eq_ite]
  split_ifs <;> simp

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

variable {b s p} (hb : ∀ i, D R A (s i) = b i)

include hb in
/-- Expression of `cartierForm b s p S` as a sorted product of `s j ^ (p - 1) • d(s j)`. -/
theorem cartierForm_eq_prod (S : Finset ι) : cartierForm b s p S =
    (S.sort.map fun j ↦ s j ^ (p - 1) • ExteriorAlgebra.ι A (D R A (s j))).prod := by
  have h (l : List ι) : (l.map fun j ↦ s j ^ (p - 1) • ExteriorAlgebra.ι A (D R A (s j))).prod =
      (l.map fun j ↦ s j ^ (p - 1)).prod •
        (l.map fun j ↦ ExteriorAlgebra.ι A (D R A (s j))).prod := by
    induction l with
    | nil => simp
    | cons j l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  have hprod : (S.sort.map fun j ↦ s j ^ (p - 1)).prod = ∏ j ∈ S, s j ^ (p - 1) :=
    Multiset.prod_map_sort (· ≤ ·) (fun j ↦ s j ^ (p - 1)) S.val
  rw [h, hprod, cartierForm_def, b.exteriorAlgebra_eq_prod_map_sort, List.map_map]
  simp only [Function.comp_def, hb]

include hb in
/-- The forms `(∏ i ∈ S, s i ^ (p - 1)) ds_S` are closed. -/
theorem cartierForm_mem_cycles (S : Finset ι) :
    cartierForm b s p S ∈ (isDGAlgebra R A).cycles := by
  rw [cartierForm_eq_prod hb]
  refine Subalgebra.list_prod_mem _ fun ω hω ↦ ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hω
  exact pow_smul_ι_D_mem_cycles (s j) (p - 1)

include hb in
/-- The inverse Cartier operator sends `ds_S` to the class of `(∏ i ∈ S, s i ^ (p - 1)) ds_S`. -/
theorem inverseCartier_basis [Fact p.Prime] [CharP A p] (S : Finset ι) :
    inverseCartier p R A (b.ExteriorAlgebra S) =
      Ideal.Quotient.mk _ ⟨cartierForm b s p S, cartierForm_mem_cycles hb S⟩ := by
  have h : (⟨cartierForm b s p S, cartierForm_mem_cycles hb S⟩ : (isDGAlgebra R A).cycles) =
      (S.sort.map fun j ↦ (⟨_, pow_smul_ι_D_mem_cycles (R := R) (s j) (p - 1)⟩ :
        (isDGAlgebra R A).cycles)).prod := by
    refine Subtype.ext ?_
    refine (cartierForm_eq_prod hb S).trans ?_
    rw [← Subalgebra.coe_val, map_list_prod, List.map_map]
    rfl
  rw [h, b.exteriorAlgebra_eq_prod_map_sort, map_list_prod, map_list_prod, List.map_map,
    List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_apply, ← hb]
  exact inverseCartier_ι_D p R A (s j)

end CartierForm

end TauCeti.KaehlerDeRham
