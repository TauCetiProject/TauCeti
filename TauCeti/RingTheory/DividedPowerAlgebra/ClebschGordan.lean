/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Square
public import TauCeti.RingTheory.DividedPowerAlgebra.Coproduct
public import TauCeti.RingTheory.DividedPowerAlgebra.TensorMap
public import TauCeti.LinearAlgebra.TensorPower.Symmetric.BaseChange
import TauCeti.RingTheory.GradedAlgebra.DecomposeTensor

/-!
# Integral Clebsch–Gordan maps

For a module `M` over a commutative ring `R` and `a b j : ℕ`, this file constructs the
Clebsch–Gordan map of Kings–Loeffler–Zerbes,
`Γ^{a+b}_R(M) ⊗[R] Γ^j_R(⋀²M) → Γ^{a+j}_R(M) ⊗[R] Γ^{b+j}_R(M)`,
in the divided-power model of symmetric tensors. With `k = a + j` and `k' = b + j` it is the map
`CG^{[k,k',j]} : TSym^{k+k'-2j} M ⊗ TSym^j(⋀²M) → TSym^k M ⊗ TSym^{k'} M`: split the first
argument by the coproduct `Γ^{a+b} → Γ^a ⊗ Γ^b`, and multiply the result by the image of the
second argument under the map `Γ^j(⋀²M) → Γ^j(M) ⊗ Γ^j(M)` induced by the antisymmetrization
`x ∧ y ↦ x ⊗ y - y ⊗ x`.

That second map sends `dp R j (x ∧ y)` to the `j`-th divided power of the antisymmetric tensor,
`∑_{p+q=j} (-1)^q p! q! • (x^{[p]} y^{[q]} ⊗ y^{[p]} x^{[q]})`, which is `(x ⊗ y - y ⊗ x)^j / j!`
whenever `j!` is invertible. This is the normalization of Kings–Loeffler–Zerbes, Definition 5.1.1:
the factorials of the explicit formula in the proof of their Proposition 5.1.2 are those of the
divided power, while the plain power `(x ⊗ y - y ⊗ x)^j` would carry an extra factor `j!`. (Their
displayed formula has the opposite sign `(-1)^j`, the orientation `y ⊗ x - x ⊗ y`; here the
antisymmetrization is `x ∧ y ↦ x ⊗ y - y ⊗ x`, as in their construction.) No factorial is
inverted, so the map is defined over every commutative ring and for every module.
It commutes with extension of scalars to any commutative `R`-algebra `S`, through the
identifications of `S ⊗[R] Γ^n_R(M)` with `Γ^n_S(S ⊗[R] M)` and of `S ⊗[R] ⋀²M` with
`⋀²(S ⊗[R] M)`. In particular it commutes with localization.

For a free module of rank two, `⋀²M` is the determinant line and `Γ^j(⋀²M)` its `j`-th power,
so currying the map in its second argument gives
`CG^{[k,k',j]} : TSym^{k+k'-2j} M → TSym^k M ⊗ TSym^{k'} M ⊗ det(M)^{-j}`.

## Main declarations

* `TauCeti.DividedPowerAlgebra.clebschGordan R M a b j`: the Clebsch–Gordan map.
* `TauCeti.DividedPowerAlgebra.mapIncl_clebschGordan_tmul`: inside `Γ_R(M) ⊗[R] Γ_R(M)` it is the
  coproduct multiplied by the divided powers of the antisymmetric tensor.
* `TauCeti.DividedPowerAlgebra.mapIncl_clebschGordan_dp_tmul_dp`: its value on
  `dp R (a + b) z ⊗ dp R j (x ∧ y)`.
* `homogeneousToTensorProduct_comp_mapHomogeneousSubmodule_antisymmetrizeTwo_comp_map`:
  naturality of the divided powers of the antisymmetric tensor.
* `TauCeti.DividedPowerAlgebra.clebschGordan_comp_map`: equivariance under linear maps of `M`.
* `TauCeti.TensorPower.symmetricTensorsClebschGordan R M a b j`: the same map on invariant tensors
  `TSym = TensorPower.symmetricTensors` of a projective module, through Roby's comparison.
* `TauCeti.TensorPower.symmetricTensorsClebschGordan_comp_map`: its equivariance under linear maps
  of projective modules.
* `TauCeti.DividedPowerAlgebra.clebschGordan_comp_baseChange` and
  `TauCeti.TensorPower.symmetricTensorsClebschGordan_comp_baseChange`: compatibility of the two
  maps with extension of scalars.

## References

* [G. Kings, D. Loeffler, S. L. Zerbes, *Rankin–Eisenstein classes for modular forms*,
  §5.1](https://arxiv.org/abs/1501.03289v2)
-/

public noncomputable section

open TensorProduct

universe u

namespace TauCeti.DividedPowerAlgebra

open _root_.DividedPowerAlgebra

variable {R : Type u} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

local notation "Γₙ" => homogeneousSubmodule (R := R) (M := M)

variable (R M) in
/-- The integral Clebsch–Gordan map `Γ^{a+b}_R(M) ⊗[R] Γ^j_R(⋀²M) → Γ^{a+j}_R(M) ⊗[R] Γ^{b+j}_R(M)`
of Kings–Loeffler–Zerbes. It splits its first argument by the coproduct
`homogeneousCoproduct R M a b` and multiplies, in both factors, by the image of its second argument
under the map induced by the antisymmetrization `x ∧ y ↦ x ⊗ y - y ⊗ x`
(`mapIncl_clebschGordan_tmul`). -/
def clebschGordan (a b j : ℕ) :
    Γₙ (a + b) ⊗[R] homogeneousSubmodule (R := R) (M := ⋀[R]^2 M) j →ₗ[R]
      Γₙ (a + j) ⊗[R] Γₙ (b + j) :=
  TensorProduct.map (TensorProduct.lift (DirectSum.gMulLHom R fun i ↦ Γₙ i))
      (TensorProduct.lift (DirectSum.gMulLHom R fun i ↦ Γₙ i)) ∘ₗ
    (tensorTensorTensorComm R _ _ _ _).toLinearMap ∘ₗ
      TensorProduct.map (homogeneousCoproduct R M a b)
        (homogeneousToTensorProduct R M M j ∘ₗ
          mapHomogeneousSubmodule exteriorPower.antisymmetrizeTwo j)

/-- Inside `Γ_R(M) ⊗[R] Γ_R(M)`, the Clebsch–Gordan map multiplies the coproduct of its first
argument by the image of its second argument under `Γ(⋀²M) → Γ(M ⊗ M) → Γ(M) ⊗ Γ(M)`, the
divided powers of the antisymmetric tensor. -/
theorem mapIncl_clebschGordan_tmul (a b j : ℕ) (t : Γₙ (a + b))
    (s : homogeneousSubmodule (R := R) (M := ⋀[R]^2 M) j) :
    mapIncl _ _ (clebschGordan R M a b j (t ⊗ₜ s)) =
      mapIncl _ _ (homogeneousCoproduct R M a b t) *
        toTensorProduct R M M (map R exteriorPower.antisymmetrizeTwo s) := by
  rw [clebschGordan, LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, TauCeti.DirectSum.mapIncl_map_lift_gMulLHom, LinearMap.comp_apply,
    mapIncl_homogeneousToTensorProduct, coe_mapHomogeneousSubmodule_apply]

/-- The value of the Clebsch–Gordan map on `dp R (a + b) z ⊗ dp R j (x ∧ y)`: the coproduct
`dp R a z ⊗ dp R b z` multiplied by the `j`-th divided power of `x ⊗ y - y ⊗ x`,
`∑_{p+q=j} (-1)^q p! q! • (x^{[p]} y^{[q]} ⊗ y^{[p]} x^{[q]})`. -/
theorem mapIncl_clebschGordan_dp_tmul_dp (a b j : ℕ) (z x y : M) :
    mapIncl _ _ (clebschGordan R M a b j
        (⟨dp R (a + b) z, dp_mem_homogeneousSubmodule _ _⟩ ⊗ₜ
          ⟨dp R j (exteriorPower.ιMulti R 2 ![x, y]), dp_mem_homogeneousSubmodule _ _⟩)) =
      ∑ p ∈ Finset.antidiagonal j, (-1 : R) ^ p.2 • (p.1.factorial * p.2.factorial) •
        ((dp R a z * dp R p.1 x * dp R p.2 y) ⊗ₜ[R] (dp R b z * dp R p.1 y * dp R p.2 x)) := by
  have hneg : x ⊗ₜ[R] y - y ⊗ₜ[R] x = x ⊗ₜ[R] y + (-1 : R) • (y ⊗ₜ[R] x) := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [mapIncl_clebschGordan_tmul, homogeneousCoproduct_dp, map_apply_dp,
    exteriorPower.antisymmetrizeTwo_ιMulti, hneg, dp_add, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_mul, dp_smul, map_smul, toTensorProduct_dp_tmul, toTensorProduct_dp_tmul]
  simp only [mapIncl, TensorProduct.map_tmul, Submodule.subtype_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_smul_comm, smul_mul_assoc, smul_smul,
    mul_assoc, Nat.mul_comm p.2.factorial]

/-- The divided powers of the antisymmetric tensor are natural: the map
`Γ^j_R(⋀²M) → Γ^j_R(M) ⊗[R] Γ^j_R(M)` through which `clebschGordan` acts on its second argument
commutes with the maps induced by a linear map `f : M → N`, acting on `⋀²M` through `⋀²f`. -/
theorem homogeneousToTensorProduct_comp_mapHomogeneousSubmodule_antisymmetrizeTwo_comp_map
    (j : ℕ) (f : M →ₗ[R] N) :
    homogeneousToTensorProduct R N N j ∘ₗ
        mapHomogeneousSubmodule exteriorPower.antisymmetrizeTwo j ∘ₗ
          mapHomogeneousSubmodule (exteriorPower.map 2 f) j =
      TensorProduct.map (mapHomogeneousSubmodule f j) (mapHomogeneousSubmodule f j) ∘ₗ
        homogeneousToTensorProduct R M M j ∘ₗ
          mapHomogeneousSubmodule exteriorPower.antisymmetrizeTwo j := by
  rw [mapHomogeneousSubmodule_comp, exteriorPower.antisymmetrizeTwo_comp_map,
    ← mapHomogeneousSubmodule_comp, ← LinearMap.comp_assoc,
    homogeneousToTensorProduct_comp_mapHomogeneousSubmodule, LinearMap.comp_assoc]

/-- The Clebsch–Gordan map is equivariant: it commutes with the maps induced by a linear map
`f : M → N`, acting on `⋀²M` through `⋀²f`. -/
theorem clebschGordan_comp_map (a b j : ℕ) (f : M →ₗ[R] N) :
    clebschGordan R N a b j ∘ₗ TensorProduct.map (mapHomogeneousSubmodule f (a + b))
        (mapHomogeneousSubmodule (exteriorPower.map 2 f) j) =
      TensorProduct.map (mapHomogeneousSubmodule f (a + j)) (mapHomogeneousSubmodule f (b + j)) ∘ₗ
        clebschGordan R M a b j := by
  refine TensorProduct.ext' fun t s ↦ ?_
  have hΔ := LinearMap.congr_fun (homogeneousCoproduct_comp_mapHomogeneousSubmodule a b f) t
  have hθ := LinearMap.congr_fun
    (homogeneousToTensorProduct_comp_mapHomogeneousSubmodule_antisymmetrizeTwo_comp_map j f) s
  simp only [LinearMap.comp_apply] at hΔ hθ
  simp only [clebschGordan, LinearMap.comp_apply, TensorProduct.map_tmul, hΔ, hθ,
    LinearEquiv.coe_toLinearMap]
  -- Both sides are now bilinear in the coproduct and the antisymmetric power.
  generalize homogeneousCoproduct R M a b t = X
  generalize homogeneousToTensorProduct R M M j
    (mapHomogeneousSubmodule exteriorPower.antisymmetrizeTwo j s) = Y
  induction X using TensorProduct.inductionOn with
  | tmul x₁ x₂ =>
    induction Y using TensorProduct.inductionOn with
    | tmul y₁ y₂ =>
      simp only [TensorProduct.map_tmul, tensorTensorTensorComm_tmul,
        mapHomogeneousSubmodule_lift_gMulLHom]
    | add Y Y' hY hY' => simp only [tmul_add, map_add, hY, hY']
  | add X X' hX hX' => simp only [add_tmul, map_add, hX, hX']

section BaseChange

open TensorProduct.AlgebraTensorModule in
/-- The divided powers of the antisymmetric tensor commute with extension of scalars to a
commutative `R`-algebra `S`: `⋀²` and `Γ^j` are identified with their scalar extensions by
Mathlib's `exteriorPower.baseChangeEquiv` and by `baseChangeHomogeneousEquiv`. -/
theorem homogeneousToTensorProduct_comp_mapHomogeneousSubmodule_antisymmetrizeTwo_comp_baseChange
    (S : Type u) [CommRing S] [Algebra R S] (j : ℕ) :
    homogeneousToTensorProduct S (S ⊗[R] M) (S ⊗[R] M) j ∘ₗ
        mapHomogeneousSubmodule exteriorPower.antisymmetrizeTwo j ∘ₗ
          mapHomogeneousSubmodule (exteriorPower.baseChangeEquiv R M S 2).toLinearMap j ∘ₗ
            (baseChangeHomogeneousEquiv R (⋀[R]^2 M) S j).toLinearMap =
      TensorProduct.map (baseChangeHomogeneousEquiv R M S j).toLinearMap
          (baseChangeHomogeneousEquiv R M S j).toLinearMap ∘ₗ
        (distribBaseChange R S _ _).toLinearMap ∘ₗ
          (homogeneousToTensorProduct R M M j ∘ₗ
            mapHomogeneousSubmodule exteriorPower.antisymmetrizeTwo j).baseChange S := by
  rw [← LinearMap.comp_assoc _ (mapHomogeneousSubmodule _ j)
      (mapHomogeneousSubmodule exteriorPower.antisymmetrizeTwo j), mapHomogeneousSubmodule_comp,
    exteriorPower.antisymmetrizeTwo_comp_baseChangeEquiv, ← mapHomogeneousSubmodule_comp,
    LinearMap.comp_assoc, mapHomogeneousSubmodule_baseChange_comp_baseChangeHomogeneousEquiv,
    ← LinearMap.comp_assoc _ _ (mapHomogeneousSubmodule _ j), ← LinearMap.comp_assoc _ _
      (homogeneousToTensorProduct S (S ⊗[R] M) (S ⊗[R] M) j),
    homogeneousToTensorProduct_comp_baseChangeHomogeneousEquiv, LinearMap.baseChange_comp]
  simp only [LinearMap.comp_assoc]

open TensorProduct.AlgebraTensorModule in
/-- The Clebsch–Gordan map commutes with extension of scalars to a commutative `R`-algebra `S`:
the homogeneous divided powers of `M` and of `⋀²M` are identified with their scalar extensions
by `baseChangeHomogeneousEquiv` and Mathlib's `exteriorPower.baseChangeEquiv`, and scalar
extension is distributed over the tensor factors of the source and of the target. -/
theorem clebschGordan_comp_baseChange (S : Type u) [CommRing S] [Algebra R S] (a b j : ℕ) :
    clebschGordan S (S ⊗[R] M) a b j ∘ₗ
        TensorProduct.map (baseChangeHomogeneousEquiv R M S (a + b)).toLinearMap
          (mapHomogeneousSubmodule (exteriorPower.baseChangeEquiv R M S 2).toLinearMap j ∘ₗ
            (baseChangeHomogeneousEquiv R (⋀[R]^2 M) S j).toLinearMap) ∘ₗ
          (distribBaseChange R S _ _).toLinearMap =
      TensorProduct.map (baseChangeHomogeneousEquiv R M S (a + j)).toLinearMap
          (baseChangeHomogeneousEquiv R M S (b + j)).toLinearMap ∘ₗ
        (distribBaseChange R S _ _).toLinearMap ∘ₗ (clebschGordan R M a b j).baseChange S := by
  apply (LinearMap.liftBaseChangeEquiv S).symm.injective
  refine TensorProduct.ext' fun t s ↦ ?_
  have hΔ := LinearMap.congr_fun (homogeneousCoproduct_comp_baseChangeHomogeneousEquiv S a b)
    (1 ⊗ₜ t)
  have hθ := LinearMap.congr_fun
    (homogeneousToTensorProduct_comp_mapHomogeneousSubmodule_antisymmetrizeTwo_comp_baseChange
      (M := M) S j) (1 ⊗ₜ s)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul]
    at hΔ hθ
  simp only [LinearMap.liftBaseChangeEquiv_symm_apply, clebschGordan, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, distribBaseChange_tmul, TensorProduct.map_tmul,
    LinearMap.baseChange_tmul, hΔ, hθ]
  -- Both sides are now bilinear in the coproduct and the antisymmetric power.
  generalize homogeneousCoproduct R M a b t = X
  generalize homogeneousToTensorProduct R M M j
    (mapHomogeneousSubmodule exteriorPower.antisymmetrizeTwo j s) = Y
  induction X using TensorProduct.inductionOn with
  | tmul x₁ x₂ =>
    induction Y using TensorProduct.inductionOn with
    | tmul y₁ y₂ =>
      simp only [distribBaseChange_tmul, TensorProduct.map_tmul,
        TensorProduct.tensorTensorTensorComm_tmul, LinearEquiv.coe_toLinearMap,
        ← baseChangeHomogeneousEquiv_tmul_lift_gMulLHom, mul_one]
    | add Y Y' hY hY' => simp only [tmul_add, map_add, hY, hY']
  | add X X' hX hX' => simp only [add_tmul, tmul_add, map_add, hX, hX']

end BaseChange

end TauCeti.DividedPowerAlgebra

namespace TauCeti.TensorPower

open _root_.DividedPowerAlgebra _root_.TensorPower TauCeti.DividedPowerAlgebra

variable {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  [Module.Projective R M]

variable (R M) in
/-- The integral Clebsch–Gordan map
`TSym^{a+b}(M) ⊗[R] TSym^j(⋀²M) → TSym^{a+j}(M) ⊗[R] TSym^{b+j}(M)` on invariant tensors of a
projective module, transported from `clebschGordan` through Roby's comparison. -/
def symmetricTensorsClebschGordan (a b j : ℕ) :
    symmetricTensors R M (a + b) ⊗[R] symmetricTensors R (⋀[R]^2 M) j →ₗ[R]
      symmetricTensors R M (a + j) ⊗[R] symmetricTensors R M (b + j) :=
  (TensorProduct.congr (symmetricTensorEquiv R M (a + b))
      (symmetricTensorEquiv R (⋀[R]^2 M) j)).arrowCongr
    (TensorProduct.congr (symmetricTensorEquiv R M (a + j)) (symmetricTensorEquiv R M (b + j)))
    (clebschGordan R M a b j)

/-- Roby's comparison intertwines the Clebsch–Gordan maps on divided powers and on invariant
tensors. -/
@[simp]
theorem symmetricTensorsClebschGordan_symmetricTensorMap_tmul (a b j : ℕ)
    (t : homogeneousSubmodule (R := R) (M := M) (a + b))
    (s : homogeneousSubmodule (R := R) (M := ⋀[R]^2 M) j) :
    symmetricTensorsClebschGordan R M a b j
        (symmetricTensorMap R M (a + b) t ⊗ₜ symmetricTensorMap R (⋀[R]^2 M) j s) =
      TensorProduct.map (symmetricTensorMap R M (a + j)) (symmetricTensorMap R M (b + j))
        (clebschGordan R M a b j (t ⊗ₜ s)) := by
  simp only [symmetricTensorsClebschGordan, LinearEquiv.arrowCongr_apply,
    ← toLinearMap_symmetricTensorEquiv, ← TensorProduct.toLinearMap_congr,
    LinearEquiv.coe_toLinearMap, ← TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply]

/-- Roby's comparison intertwines the Clebsch–Gordan maps as linear maps. -/
theorem symmetricTensorsClebschGordan_comp_map_symmetricTensorMap (a b j : ℕ) :
    symmetricTensorsClebschGordan R M a b j ∘ₗ
        TensorProduct.map (symmetricTensorMap R M (a + b)) (symmetricTensorMap R (⋀[R]^2 M) j) =
      TensorProduct.map (symmetricTensorMap R M (a + j)) (symmetricTensorMap R M (b + j)) ∘ₗ
        clebschGordan R M a b j :=
  TensorProduct.ext' (symmetricTensorsClebschGordan_symmetricTensorMap_tmul a b j)

/-- The Clebsch–Gordan map on invariant tensors is equivariant: it commutes with the maps induced
by a linear map `f : M → N` of projective modules, acting on `⋀²M` through `⋀²f`. -/
theorem symmetricTensorsClebschGordan_comp_map {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Projective R N] (a b j : ℕ) (f : M →ₗ[R] N) :
    symmetricTensorsClebschGordan R N a b j ∘ₗ
        TensorProduct.map (mapSymmetricTensors f (a + b))
          (mapSymmetricTensors (exteriorPower.map 2 f) j) =
      TensorProduct.map (mapSymmetricTensors f (a + j)) (mapSymmetricTensors f (b + j)) ∘ₗ
        symmetricTensorsClebschGordan R M a b j := by
  refine TensorProduct.ext' fun x y ↦ ?_
  obtain ⟨t, rfl⟩ := (symmetricTensorMap_bijective (a + b)).surjective x
  obtain ⟨s, rfl⟩ := (symmetricTensorMap_bijective j).surjective y
  have h := LinearMap.congr_fun (clebschGordan_comp_map a b j f) (t ⊗ₜ s)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at h
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, mapSymmetricTensors_symmetricTensorMap,
    symmetricTensorsClebschGordan_symmetricTensorMap_tmul, h, TensorProduct.map_map,
    symmetricTensorMap_comp_mapHomogeneousSubmodule]

/-- Pointwise form of `symmetricTensorsBaseChangeEquiv_comp_baseChange_symmetricTensorMap` on
`1 ⊗ x`. -/
private theorem symmetricTensorsBaseChangeEquiv_one_tmul_symmetricTensorMap {P : Type*}
    [AddCommMonoid P] [Module R P] [Module.Projective R P] (S : Type*) [CommSemiring S]
    [Algebra R S] (n : ℕ) (x : homogeneousSubmodule (R := R) (M := P) n) :
    symmetricTensorsBaseChangeEquiv R P S n (1 ⊗ₜ symmetricTensorMap R P n x) =
      symmetricTensorMap S (S ⊗[R] P) n (baseChangeHomogeneousEquiv R P S n (1 ⊗ₜ x)) := by
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul]
    using LinearMap.congr_fun
      (symmetricTensorsBaseChangeEquiv_comp_baseChange_symmetricTensorMap R P S n) (1 ⊗ₜ x)

open TensorProduct.AlgebraTensorModule in
/-- The Clebsch–Gordan map on invariant tensors of a projective module commutes with extension of
scalars to a commutative `R`-algebra `S`: the invariant tensors of `M` and of `⋀²M` are
identified with their scalar extensions by `symmetricTensorsBaseChangeEquiv` and Mathlib's
`exteriorPower.baseChangeEquiv`, and scalar extension is distributed over the tensor factors of
the source and of the target. -/
theorem symmetricTensorsClebschGordan_comp_baseChange (S : Type u) [CommRing S] [Algebra R S]
    (a b j : ℕ) :
    symmetricTensorsClebschGordan S (S ⊗[R] M) a b j ∘ₗ
        TensorProduct.map (symmetricTensorsBaseChangeEquiv R M S (a + b)).toLinearMap
          (mapSymmetricTensors (exteriorPower.baseChangeEquiv R M S 2).toLinearMap j ∘ₗ
            (symmetricTensorsBaseChangeEquiv R (⋀[R]^2 M) S j).toLinearMap) ∘ₗ
          (distribBaseChange R S _ _).toLinearMap =
      TensorProduct.map (symmetricTensorsBaseChangeEquiv R M S (a + j)).toLinearMap
          (symmetricTensorsBaseChangeEquiv R M S (b + j)).toLinearMap ∘ₗ
        (distribBaseChange R S _ _).toLinearMap ∘ₗ
          (symmetricTensorsClebschGordan R M a b j).baseChange S := by
  apply (LinearMap.liftBaseChangeEquiv S).symm.injective
  refine TensorProduct.ext' fun x y ↦ ?_
  obtain ⟨t, rfl⟩ := (symmetricTensorMap_bijective (a + b)).surjective x
  obtain ⟨s, rfl⟩ := (symmetricTensorMap_bijective j).surjective y
  have h := LinearMap.congr_fun (clebschGordan_comp_baseChange (M := M) S a b j) (1 ⊗ₜ (t ⊗ₜ s))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, distribBaseChange_tmul,
    TensorProduct.map_tmul, LinearMap.baseChange_tmul] at h
  simp only [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, distribBaseChange_tmul, TensorProduct.map_tmul,
    LinearMap.baseChange_tmul, symmetricTensorsBaseChangeEquiv_one_tmul_symmetricTensorMap,
    mapSymmetricTensors_symmetricTensorMap, symmetricTensorsClebschGordan_symmetricTensorMap_tmul,
    h]
  generalize clebschGordan R M a b j (t ⊗ₜ s) = w
  induction w using TensorProduct.inductionOn with
  | tmul x₁ x₂ =>
    simp only [distribBaseChange_tmul, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
      symmetricTensorsBaseChangeEquiv_one_tmul_symmetricTensorMap]
  | add w w' hw hw' => simp only [tmul_add, map_add, hw, hw']

end TauCeti.TensorPower
