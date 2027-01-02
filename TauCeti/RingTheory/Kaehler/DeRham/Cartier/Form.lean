/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Lift
public import TauCeti.RingTheory.Kaehler.DeRham.InverseCartier
import TauCeti.Data.Multiset.Sort
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Cartier forms in coordinates

Let `Ω[A⁄R]` have a basis of exact differentials `ds_i`. The *Cartier form* of a finite set `S` of
coordinates is `(∏ i ∈ S, s i ^ (p - 1)) ds_S`. It is closed, and in characteristic `p` it
represents the image of `ds_S` under the inverse Cartier operator.

## Main definitions

* `TauCeti.KaehlerDeRham.cartierForm`: the closed form `(∏ i ∈ S, s i ^ (p - 1)) • ds_S`.

## Main results

* `TauCeti.KaehlerDeRham.cartierLift_basis`: the local lift on any wedge basis element.
* `TauCeti.KaehlerDeRham.cartierForm_mem_cycles`, `TauCeti.KaehlerDeRham.inverseCartier_basis`:
  the Cartier forms are closed and represent `C⁻¹ (ds_S)`.
-/

public section

open KaehlerDifferential CliffordAlgebra Finset

namespace TauCeti.KaehlerDeRham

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

end TauCeti.KaehlerDeRham
