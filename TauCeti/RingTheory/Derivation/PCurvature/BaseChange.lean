/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.BaseChange.Basic
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Base change of `p`-curvature

Let `A → B` be a homomorphism of commutative algebras over a commutative square `R → S`,
`c : ModuleConnection (KaehlerDifferential.D R A) M` a connection on an `A`-module `M`, and
`c.baseChange (KaehlerDifferential.D S B) ((KaehlerDifferential.map R S A B).liftBaseChange B) _`
its pullback to `B ⊗[A] M`.

For compatible derivations `D_B : Derivation S B B`, `D_A : Derivation R A A`
(`D_B (algebraMap A B a) = algebraMap A B (D_A a)`), the `p`-curvature commutes with base change:

`(c.baseChange _ _ _).pCurvature p D_B = (c.pCurvature p D_A).baseChange B`

([Kat70, §5], [Kat72, (3.0.1)–(3.0.3)]).

## Main results

* `TauCeti.ModuleConnection.pCurvature_baseChange_tmul`:
  `pCurvature` of a base-changed connection on `b ⊗ₜ m`.
* `TauCeti.ModuleConnection.pCurvature_baseChange`:
  `(c.baseChange _ _ _).pCurvature p D_B = (c.pCurvature p D_A).baseChange B`.
* `TauCeti.ModuleConnection.pCurvature_baseChange_eq_zero_iff`: faithfully flat descent of the
  vanishing of the `p`-curvature along compatible derivations.
* `TauCeti.ModuleConnection.pCurvature_baseChange_tensorProduct`: change of base ring along
  `R → S`.
* `TauCeti.ModuleConnection.prod_pCurvature_baseChange_tmul`,
  `TauCeti.ModuleConnection.prod_pCurvature_baseChange`: products of `p`-curvatures along
  compatible lists of derivations commute with base change.
* `TauCeti.ModuleConnection.prod_pCurvature_baseChange_eq_zero_iff_of_injective`,
  `TauCeti.ModuleConnection.prod_pCurvature_baseChange_eq_zero_iff`: descent of vanishing of
  products of `p`-curvatures along compatible derivations.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  §5.
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (3.0.1)–(3.0.3).
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

section PCurvatureBaseChange

variable {R A S B M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing S] [CommRing B] [Algebra S B] [Algebra R S] [Algebra R B] [Algebra A B]
  [IsScalarTower R S B] [IsScalarTower R A B]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- On a pure tensor `b ⊗ₜ m`, the `p`-curvature of a base-changed connection along compatible
derivations equals `b ⊗ₜ c.pCurvature p D_A m`. -/
theorem pCurvature_baseChange_tmul (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p : ℕ) [ExpChar A p] [ExpChar B p] (D_A : Derivation R A A) (D_B : Derivation S B B)
    (hD : ∀ a : A, D_B (algebraMap A B a) = algebraMap A B (D_A a)) (b : B) (m : M) :
    (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).pCurvature p D_B (b ⊗ₜ[A] m) =
      b ⊗ₜ[A] c.pCurvature p D_A m := by
  have h1 : (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).pCurvature p D_B ((1 : B) ⊗ₜ[A] m) =
      (1 : B) ⊗ₜ[A] c.pCurvature p D_A m := by
    have hsemi : Function.Semiconj (fun x : M ↦ (1 : B) ⊗ₜ[A] x) (c.evalDerivation D_A)
        ((c.baseChange (KaehlerDifferential.D S B)
          ((KaehlerDifferential.map R S A B).liftBaseChange B)
          (fun a ↦ by simp)).evalDerivation D_B) := fun x ↦
      (evalDerivation_baseChange_one_tmul c D_A D_B hD x).symm
    have hpow :
        (((c.baseChange (KaehlerDifferential.D S B)
          ((KaehlerDifferential.map R S A B).liftBaseChange B)
          (fun a ↦ by simp)).evalDerivation D_B) ^ p) ((1 : B) ⊗ₜ[A] m) =
          (1 : B) ⊗ₜ[A] ((c.evalDerivation D_A ^ p) m) := by
      simpa only [pow_apply_eq_iterate] using (hsemi.iterate_right p m).symm
    have hDp : ∀ a : A, D_B.pPow p (algebraMap A B a) = algebraMap A B (D_A.pPow p a) := fun a ↦ by
      have hDsemi : Function.Semiconj (algebraMap A B) D_A D_B := fun x ↦ (hD x).symm
      simpa only [Derivation.pPow_apply] using (hDsemi.iterate_right p a).symm
    rw [pCurvature_apply, pCurvature_apply, hpow,
      evalDerivation_baseChange_one_tmul c (D_A.pPow p) (D_B.pPow p) hDp m, tmul_sub]
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, h1, smul_tmul', smul_eq_mul, mul_one]

/-- Base change commutes with `p`-curvature along compatible derivations:
`(c.baseChange _ _ _).pCurvature p D_B = (c.pCurvature p D_A).baseChange B`. -/
theorem pCurvature_baseChange (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p : ℕ) [ExpChar A p] [ExpChar B p] (D_A : Derivation R A A) (D_B : Derivation S B B)
    (hD : ∀ a : A, D_B (algebraMap A B a) = algebraMap A B (D_A a)) :
    (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).pCurvature p D_B =
      (c.pCurvature p D_A).baseChange B := by
  ext m
  simpa using pCurvature_baseChange_tmul c p D_A D_B hD 1 m


private theorem baseChange_eq_zero_iff_of_injective {f : M →ₗ[A] M}
    (hinj : Function.Injective (TensorProduct.mk A B M 1)) :
    f.baseChange B = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun m ↦ hinj ?_, fun h ↦ by rw [h, LinearMap.baseChange_zero]⟩
  have hm := LinearMap.congr_fun h ((1 : B) ⊗ₜ[A] m)
  simpa only [LinearMap.baseChange_tmul, TensorProduct.mk_apply, LinearMap.zero_apply,
    tmul_zero] using hm

/-- If `m ↦ 1 ⊗ₜ m` is injective on `M`, the `p`-curvature of the pullback to `B` vanishes along
`D_B` if and only if the `p`-curvature vanishes along a compatible derivation `D_A` of `A`. -/
theorem pCurvature_baseChange_eq_zero_iff_of_injective
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p : ℕ) [ExpChar A p] [ExpChar B p] (D_A : Derivation R A A) (D_B : Derivation S B B)
    (hD : ∀ a : A, D_B (algebraMap A B a) = algebraMap A B (D_A a))
    (hinj : Function.Injective (TensorProduct.mk A B M 1)) :
    (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).pCurvature p D_B = 0 ↔ c.pCurvature p D_A = 0 := by
  rw [pCurvature_baseChange c p D_A D_B hD, baseChange_eq_zero_iff_of_injective hinj]

/-- If `B` is faithfully flat over `A`, the `p`-curvature of the pullback to `B` vanishes along
`D_B` if and only if the `p`-curvature vanishes along a compatible derivation `D_A` of `A`. -/
theorem pCurvature_baseChange_eq_zero_iff (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p : ℕ) [ExpChar A p] [ExpChar B p] [Module.FaithfullyFlat A B]
    (D_A : Derivation R A A) (D_B : Derivation S B B)
    (hD : ∀ a : A, D_B (algebraMap A B a) = algebraMap A B (D_A a)) :
    (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).pCurvature p D_B = 0 ↔ c.pCurvature p D_A = 0 :=
  pCurvature_baseChange_eq_zero_iff_of_injective c p D_A D_B hD
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) M)

/-- Base change commutes with products of `p`-curvatures along compatible derivations. -/
theorem prod_pCurvature_baseChange (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p : ℕ) [ExpChar A p] [ExpChar B p] (L : List (Derivation R A A × Derivation S B B))
    (hL : ∀ pair ∈ L, ∀ a : A, pair.2 (algebraMap A B a) = algebraMap A B (pair.1 a)) :
    (L.map fun pair ↦ (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).pCurvature p pair.2).prod =
      ((L.map fun pair ↦ c.pCurvature p pair.1).prod).baseChange B := by
  have hmap : (L.map fun pair ↦ (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).pCurvature p pair.2) =
      (L.map fun pair ↦ c.pCurvature p pair.1).map (Module.End.baseChangeHom A B M) := by
    rw [List.map_map]
    exact List.map_congr_left fun pair hp ↦
      pCurvature_baseChange c p pair.1 pair.2 (hL pair hp)
  -- `Module.End.baseChangeHom A B M` applies `LinearMap.baseChange B` by definition.
  rw [hmap]
  exact (map_list_prod (Module.End.baseChangeHom A B M) _).symm

/-- On a pure tensor `b ⊗ₜ m`, a product of `p`-curvatures of a base-changed connection along
compatible lists of derivations equals `b ⊗ₜ (product of p-curvatures) m`. -/
theorem prod_pCurvature_baseChange_tmul (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p : ℕ) [ExpChar A p] [ExpChar B p] (L : List (Derivation R A A × Derivation S B B))
    (hL : ∀ pair ∈ L, ∀ a : A, pair.2 (algebraMap A B a) = algebraMap A B (pair.1 a))
    (b : B) (m : M) :
    (L.map fun pair ↦ (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).pCurvature p pair.2).prod (b ⊗ₜ[A] m) =
      b ⊗ₜ[A] ((L.map fun pair ↦ c.pCurvature p pair.1).prod m) := by
  rw [prod_pCurvature_baseChange c p L hL, LinearMap.baseChange_tmul]

/-- If `m ↦ 1 ⊗ₜ m` is injective on `M`, a product of `p`-curvatures of the base-changed
connection vanishes iff the corresponding product on `M` vanishes. -/
theorem prod_pCurvature_baseChange_eq_zero_iff_of_injective
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p : ℕ) [ExpChar A p] [ExpChar B p] (L : List (Derivation R A A × Derivation S B B))
    (hL : ∀ pair ∈ L, ∀ a : A, pair.2 (algebraMap A B a) = algebraMap A B (pair.1 a))
    (hinj : Function.Injective (TensorProduct.mk A B M 1)) :
    (L.map fun pair ↦ (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).pCurvature p pair.2).prod = 0 ↔
      (L.map fun pair ↦ c.pCurvature p pair.1).prod = 0 := by
  rw [prod_pCurvature_baseChange c p L hL, baseChange_eq_zero_iff_of_injective hinj]

/-- If `B` is faithfully flat over `A`, a product of `p`-curvatures of the base-changed connection
vanishes iff the corresponding product on `M` vanishes. -/
theorem prod_pCurvature_baseChange_eq_zero_iff
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p : ℕ) [ExpChar A p] [ExpChar B p] [Module.FaithfullyFlat A B]
    (L : List (Derivation R A A × Derivation S B B))
    (hL : ∀ pair ∈ L, ∀ a : A, pair.2 (algebraMap A B a) = algebraMap A B (pair.1 a)) :
    (L.map fun pair ↦ (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).pCurvature p pair.2).prod = 0 ↔
      (L.map fun pair ↦ c.pCurvature p pair.1).prod = 0 :=
  prod_pCurvature_baseChange_eq_zero_iff_of_injective c p L hL
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) M)

end PCurvatureBaseChange

section TensorProductBaseChange

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Change of the base ring along `R → S` commutes with the `p`-curvature, along the scalar
extension of a derivation of `A` to `S ⊗[R] A`. -/
@[simp]
theorem pCurvature_baseChange_tensorProduct (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p : ℕ) [ExpChar A p] (S : Type*) [CommRing S] [Algebra R S] [ExpChar (S ⊗[R] A) p]
    (D : Derivation R A A) :
    (c.baseChange (KaehlerDifferential.D S (S ⊗[R] A))
      ((KaehlerDifferential.map R S A (S ⊗[R] A)).liftBaseChange (S ⊗[R] A))
      (fun a ↦ by simp)).pCurvature p (D.baseChange S) =
      (c.pCurvature p D).baseChange (S ⊗[R] A) :=
  pCurvature_baseChange c p D _ fun a ↦ by
    simp [Algebra.TensorProduct.right_algebraMap_apply]

end TensorProductBaseChange

end TauCeti.ModuleConnection
