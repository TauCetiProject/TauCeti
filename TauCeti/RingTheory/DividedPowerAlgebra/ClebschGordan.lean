/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.Square
public import TauCeti.RingTheory.DividedPowerAlgebra.Coproduct
public import TauCeti.RingTheory.DividedPowerAlgebra.TensorMap
public import TauCeti.LinearAlgebra.TensorPower.Symmetric.BaseChange
public import TauCeti.RingTheory.DividedPowerAlgebra.TensorZPow
import TauCeti.LinearAlgebra.Determinant.Trivialization
import TauCeti.LinearAlgebra.ExteriorPower.Determinant
import TauCeti.LinearAlgebra.TensorProduct.Decomposition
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
On the monomials `x^{[s]} y^{[t]}` of a pair of vectors the map has an explicit formula with
signs, factorials and binomial coefficients, which gives its coordinates in the monomial bases
when `x, y` is a basis of `M`. Contracting the first factor with a linear form killing `x` and
the second with one killing `y` leaves a single term, the formula of Kings–Loeffler–Zerbes,
Proposition 5.1.2.
It commutes with extension of scalars to any commutative `R`-algebra `S`, through the
identifications of `S ⊗[R] Γ^n_R(M)` with `Γ^n_S(S ⊗[R] M)` and of `S ⊗[R] ⋀²M` with
`⋀²(S ⊗[R] M)`. In particular it commutes with localization.

When the determinant line `det(M) = ⋀²M` is free of rank one (for instance when `M` is free of
rank two), `Γ^j(⋀²M)` is its `j`-th tensor power `det(M)^{⊗j}`
(`DividedPowerAlgebra.tensorZPowEquiv`), and currying the map in its second argument gives the map
in the form of Kings–Loeffler–Zerbes,
`CG^{[k,k',j]} : TSym^{k+k'-2j} M → TSym^k M ⊗ TSym^{k'} M ⊗ det(M)^{⊗(-j)}`, with values in the
integer tensor power `TauCeti.tensorZPow`. In a trivialization `e` of `⋀²M` it is
`t ↦ CG(t ⊗ (e 1)^{[j]}) ⊗ (e 1)^{⊗(-j)}`. It is equivariant for linear equivalences
`g : M ≃ N`, which act on `det(M)^{⊗(-j)}` through `⋀²g`, so that an automorphism of a free
module of rank two acts on the twist by `det(g)^{-j}`. For the Tate module `H` of an elliptic
curve, the Weil pairing identifies `det(H)` with `ℤ_p(1)`, so this twist is the Tate twist by `-j`.

## Main declarations

* `TauCeti.DividedPowerAlgebra.clebschGordan R M a b j`: the Clebsch–Gordan map.
* `TauCeti.DividedPowerAlgebra.mapIncl_clebschGordan_tmul`: inside `Γ_R(M) ⊗[R] Γ_R(M)` it is the
  coproduct multiplied by the divided powers of the antisymmetric tensor.
* `TauCeti.DividedPowerAlgebra.mapIncl_clebschGordan_dp_tmul_dp`: its value on
  `dp R (a + b) z ⊗ dp R j (x ∧ y)`.
* `TauCeti.DividedPowerAlgebra.toTensorProduct_map_antisymmetrizeTwo_dp`: the divided powers of
  the antisymmetric tensor `x ⊗ y - y ⊗ x`.
* `TauCeti.DividedPowerAlgebra.mapIncl_clebschGordan_dp_mul_dp_tmul_dp`: the value of the
  Clebsch–Gordan map on `x^{[s]} y^{[t]} ⊗ dp R j (x ∧ y)`, the explicit basis formula.
* `TauCeti.DividedPowerAlgebra.map_mapHomogeneousSubmodule_clebschGordan_dp_mul_dp_tmul_dp`:
  the contraction of Kings–Loeffler–Zerbes, Proposition 5.1.2.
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
* `TauCeti.DividedPowerAlgebra.clebschGordanTwist R M a b j`: the map with values in the twist
  by `det(M)^{⊗(-j)}`, and `TauCeti.DividedPowerAlgebra.clebschGordanTwist_apply`, its value in a
  trivialization of `⋀²M`.
* `TauCeti.DividedPowerAlgebra.rid_lTensor_clebschGordanTwist`: contracting the twist with
  `Γ^j(⋀²M) ≃ det(M)^{⊗j}` recovers `clebschGordan`.
* `TauCeti.DividedPowerAlgebra.clebschGordanTwist_comp_map` and
  `TauCeti.DividedPowerAlgebra.clebschGordanTwist_comp_map_eq_det_zpow_smul`: equivariance, with
  the action of an automorphism `g` of a free module of rank two on the twist by `det(g)^{-j}`.
* `TauCeti.TensorPower.symmetricTensorsClebschGordanTwist R M a b j`: the twisted map on invariant
  tensors, with `TauCeti.TensorPower.symmetricTensorsClebschGordanTwist_apply`,
  `TauCeti.TensorPower.rid_lTensor_symmetricTensorsClebschGordanTwist`,
  `TauCeti.TensorPower.symmetricTensorsClebschGordanTwist_comp_map` and
  `TauCeti.TensorPower.symmetricTensorsClebschGordanTwist_comp_map_eq_det_zpow_smul`.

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

/-- The `j`-th divided power of the antisymmetric tensor `x ⊗ y - y ⊗ x`: the image of
`dp R j (x ∧ y)` under `Γ(⋀²M) → Γ(M ⊗ M) → Γ(M) ⊗ Γ(M)` is
`∑_{p+q=j} (-1)^q p! q! • (x^{[p]} y^{[q]} ⊗ y^{[p]} x^{[q]})`. -/
theorem toTensorProduct_map_antisymmetrizeTwo_dp (j : ℕ) (x y : M) :
    toTensorProduct R M M (map R exteriorPower.antisymmetrizeTwo
        (dp R j (exteriorPower.ιMulti R 2 ![x, y]))) =
      ∑ p ∈ Finset.antidiagonal j, (-1 : R) ^ p.2 • (p.1.factorial * p.2.factorial) •
        ((dp R p.1 x * dp R p.2 y) ⊗ₜ[R] (dp R p.1 y * dp R p.2 x)) := by
  have hneg : x ⊗ₜ[R] y - y ⊗ₜ[R] x = x ⊗ₜ[R] y + (-1 : R) • (y ⊗ₜ[R] x) := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [map_apply_dp, exteriorPower.antisymmetrizeTwo_ιMulti, hneg, dp_add, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_mul, dp_smul, map_smul, toTensorProduct_dp_tmul, toTensorProduct_dp_tmul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_smul_comm, smul_mul_assoc, smul_smul,
    Nat.mul_comm p.2.factorial]

/-- The value of the Clebsch–Gordan map on `dp R (a + b) z ⊗ dp R j (x ∧ y)`: the coproduct
`dp R a z ⊗ dp R b z` multiplied by the `j`-th divided power of `x ⊗ y - y ⊗ x`,
`∑_{p+q=j} (-1)^q p! q! • (x^{[p]} y^{[q]} ⊗ y^{[p]} x^{[q]})`. -/
theorem mapIncl_clebschGordan_dp_tmul_dp (a b j : ℕ) (z x y : M) :
    mapIncl _ _ (clebschGordan R M a b j
        (⟨dp R (a + b) z, dp_mem_homogeneousSubmodule _ _⟩ ⊗ₜ
          ⟨dp R j (exteriorPower.ιMulti R 2 ![x, y]), dp_mem_homogeneousSubmodule _ _⟩)) =
      ∑ p ∈ Finset.antidiagonal j, (-1 : R) ^ p.2 • (p.1.factorial * p.2.factorial) •
        ((dp R a z * dp R p.1 x * dp R p.2 y) ⊗ₜ[R] (dp R b z * dp R p.1 y * dp R p.2 x)) := by
  rw [mapIncl_clebschGordan_tmul, homogeneousCoproduct_dp, toTensorProduct_map_antisymmetrizeTwo_dp,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [mapIncl, TensorProduct.map_tmul, Submodule.subtype_apply, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]

/-- The explicit formula for the Clebsch–Gordan map on the monomials of a pair `x, y`, as in the
proof of Kings–Loeffler–Zerbes, Proposition 5.1.2. Its value on `x^{[s]} y^{[t]} ⊗ (x ∧ y)^{[j]}`
is the sum, over `p₁ + p₂ = a`, `q₁ + q₂ = b` with `p₁ + q₁ = s` and over `i₁ + i₂ = j`, of
`(-1)^{i₂} c • (x^{[p₁+i₁]} y^{[p₂+i₂]} ⊗ x^{[q₁+i₂]} y^{[q₂+i₁]})`, where
`c = i₁! i₂! binom(p₁+i₁, p₁) binom(p₂+i₂, p₂) binom(q₁+i₂, q₁) binom(q₂+i₁, q₂)`, that is
`(p₁+i₁)! (p₂+i₂)! (q₁+i₂)! (q₂+i₁)! / (p₁! p₂! q₁! q₂! i₁! i₂!)`.
Different summands may give the same monomial. When `x, y` is a basis of `M`, collecting the
summands with the same monomial gives the coordinates of the map in the monomial bases. -/
theorem mapIncl_clebschGordan_dp_mul_dp_tmul_dp (a b j : ℕ) {s t : ℕ} (hst : s + t = a + b)
    (x y : M) :
    mapIncl _ _ (clebschGordan R M a b j
        (⟨dp R s x * dp R t y, dp_mul_dp_mem_homogeneousSubmodule hst x y⟩ ⊗ₜ
          ⟨dp R j (exteriorPower.ιMulti R 2 ![x, y]), dp_mem_homogeneousSubmodule _ _⟩)) =
      ∑ pq ∈ Finset.antidiagonal a ×ˢ Finset.antidiagonal b with pq.1.1 + pq.2.1 = s,
        ∑ i ∈ Finset.antidiagonal j, (-1 : R) ^ i.2 •
          (i.1.factorial * i.2.factorial * ((pq.1.1 + i.1).choose pq.1.1 *
            (pq.1.2 + i.2).choose pq.1.2 * (pq.2.1 + i.2).choose pq.2.1 *
            (pq.2.2 + i.1).choose pq.2.2)) •
          ((dp R (pq.1.1 + i.1) x * dp R (pq.1.2 + i.2) y) ⊗ₜ[R]
            (dp R (pq.2.1 + i.2) x * dp R (pq.2.2 + i.1) y)) := by
  rw [mapIncl_clebschGordan_tmul, mapIncl_homogeneousCoproduct_dp_mul_dp _ _ hst,
    toTensorProduct_map_antisymmetrizeTwo_dp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h₁ : dp R pq.1.1 x * dp R pq.1.2 y * (dp R i.1 x * dp R i.2 y) =
      dp R pq.1.1 x * dp R i.1 x * (dp R pq.1.2 y * dp R i.2 y) := mul_mul_mul_comm ..
  have h₂ : dp R pq.2.1 x * dp R pq.2.2 y * (dp R i.1 y * dp R i.2 x) =
      dp R pq.2.1 x * dp R i.2 x * (dp R pq.2.2 y * dp R i.1 y) := by ring
  simp only [mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, h₁, h₂, dp_mul]
  simp only [← Nat.cast_smul_eq_nsmul R, smul_tmul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- Kings–Loeffler–Zerbes, Proposition 5.1.2: the Clebsch–Gordan map followed by linear maps
`φ` on the first factor and `ψ` on the second, with `φ x = 0` and `ψ y = 0`. On
`x^{[s]} y^{[t]} ⊗ (x ∧ y)^{[j]}` the result vanishes unless `s = b`, where it is
`(-1)^j j! binom(a+j, a) binom(b+j, b) • (φ(y)^{[a+j]} ⊗ ψ(x)^{[b+j]})`. With `k = a + j`,
`k' = b + j` the coefficient is `(-1)^j k! k'! / (j! (k-j)! (k'-j)!)`.
For a basis `x, y` of `M`, take `φ = y^∨` and `ψ = x^∨`, the coordinate functions. After
identifying `Γ^k_R(R)` with `R` by `dp R k 1 ↦ 1`, the map induced by `y^∨` on `Γ^k_R(M)` is the
pairing with the dual monomial `(y^∨)^k ∈ Sym^k(M^∨)`, and likewise for `x^∨`. So this is the
value of the trilinear form of that proposition on these monomials. The sign `(-1)^j` comes from
the antisymmetrization `x ∧ y ↦ x ⊗ y - y ⊗ x`, opposite to the orientation of that
proposition. -/
theorem map_mapHomogeneousSubmodule_clebschGordan_dp_mul_dp_tmul_dp {P Q : Type*}
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] (a b j : ℕ) {s t : ℕ}
    (hst : s + t = a + b) {x y : M} (φ : M →ₗ[R] P) (ψ : M →ₗ[R] Q) (hφ : φ x = 0)
    (hψ : ψ y = 0) :
    TensorProduct.map (mapHomogeneousSubmodule φ (a + j)) (mapHomogeneousSubmodule ψ (b + j))
        (clebschGordan R M a b j
          (⟨dp R s x * dp R t y, dp_mul_dp_mem_homogeneousSubmodule hst x y⟩ ⊗ₜ
            ⟨dp R j (exteriorPower.ιMulti R 2 ![x, y]), dp_mem_homogeneousSubmodule _ _⟩)) =
      if s = b then
        (-1 : R) ^ j • (j.factorial * (a + j).choose a * (b + j).choose b) •
          (⟨dp R (a + j) (φ y), dp_mem_homogeneousSubmodule _ _⟩ ⊗ₜ[R]
            ⟨dp R (b + j) (ψ x), dp_mem_homogeneousSubmodule _ _⟩)
      else 0 := by
  apply TauCeti.DirectSum.mapIncl_injective
  have hmap (w : Γₙ (a + j) ⊗[R] Γₙ (b + j)) :
      mapIncl _ _ (TensorProduct.map (mapHomogeneousSubmodule φ (a + j))
        (mapHomogeneousSubmodule ψ (b + j)) w) =
      TensorProduct.map (map R φ).toLinearMap (map R ψ).toLinearMap (mapIncl _ _ w) := by
    induction w using TensorProduct.inductionOn with
    | tmul u v => simp [mapIncl]
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [hmap, mapIncl_clebschGordan_dp_mul_dp_tmul_dp _ _ _ hst, ← Finset.sum_product']
  simp only [map_sum, map_smul, map_nsmul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    map_mul, map_apply_dp, hφ, hψ, dp_null]
  -- A term survives only if `x` is absent from the first factor and `y` from the second.
  have hvan : ∀ pqi ∈ (Finset.antidiagonal a ×ˢ Finset.antidiagonal b).filter
      (fun pq ↦ pq.1.1 + pq.2.1 = s) ×ˢ Finset.antidiagonal j,
      pqi ≠ (((0, a), (b, 0)), (0, j)) → pqi.1.1.1 + pqi.2.1 ≠ 0 ∨ pqi.1.2.2 + pqi.2.1 ≠ 0 := by
    rintro ⟨⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩, ⟨i₁, i₂⟩⟩ hmem hne
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_antidiagonal] at hmem
    simp only [ne_eq, Prod.mk.injEq, not_and] at hne ⊢
    omega
  by_cases hs : s = b
  · subst hs
    rw [Finset.sum_eq_single (((0, a), (s, 0)), (0, j))]
    · simp [mapIncl, mul_assoc]
    · intro pqi hmem hne
      rcases hvan pqi hmem hne with h | h <;>
        simp only [h, ite_false, zero_mul, mul_zero, zero_tmul, tmul_zero, smul_zero]
    · intro h
      simp [Finset.mem_antidiagonal] at h
  · simp only [hs, ite_false, map_zero]
    refine Finset.sum_eq_zero fun pqi hmem ↦ ?_
    have hne : pqi ≠ (((0, a), (b, 0)), (0, j)) := by
      rintro rfl
      simp only [Finset.mem_product, Finset.mem_filter] at hmem
      exact hs (by simpa using hmem.1.2.symm)
    rcases hvan pqi hmem hne with h | h <;>
      simp only [h, ite_false, zero_mul, mul_zero, zero_tmul, tmul_zero, smul_zero]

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
    (S : Type*) [CommRing S] [Algebra R S] (j : ℕ) :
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
theorem clebschGordan_comp_baseChange (S : Type*) [CommRing S] [Algebra R S] (a b j : ℕ) :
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

section DeterminantTwist

open TauCeti

variable [Nonempty (R ≃ₗ[R] ⋀[R]^2 M)]

variable (R M) in
/-- **The Clebsch–Gordan map in the normalization of Kings–Loeffler–Zerbes**,
`Γ^{a+b}_R(M) → Γ^{a+j}_R(M) ⊗[R] Γ^{b+j}_R(M) ⊗[R] det(M)^{⊗(-j)}`, for a module `M` whose
determinant line `det(M) = ⋀²M` is free of rank one. With `k = a + j` and `k' = b + j` it is
`CG^{[k,k',j]} : TSym^{k+k'-2j} M → TSym^k M ⊗ TSym^{k'} M ⊗ det(M)^{-j}`.
It is `clebschGordan R M a b j` curried in its second argument through the identification
`Γ^j_R(⋀²M) ≃ det(M)^{⊗j}` and the duality of `det(M)^{⊗j}` with `det(M)^{⊗(-j)}`
(`rid_lTensor_clebschGordanTwist`). For every trivialization `e` of `⋀²M` it sends `t` to
`clebschGordan R M a b j (t ⊗ (e 1)^{[j]}) ⊗ (e 1)^{⊗(-j)}` (`clebschGordanTwist_apply`). -/
def clebschGordanTwist (a b j : ℕ) :
    Γₙ (a + b) →ₗ[R] (Γₙ (a + j) ⊗[R] Γₙ (b + j)) ⊗[R] tensorZPow R (⋀[R]^2 M) (-j) :=
  let e : R ≃ₗ[R] ⋀[R]^2 M := Classical.arbitrary _
  (TensorProduct.mk R _ _).flip (tensorZPow.trivialization e (-j) 1) ∘ₗ clebschGordan R M a b j ∘ₗ
    (TensorProduct.mk R _ _).flip ⟨dp R j (e 1), dp_mem_homogeneousSubmodule j (e 1)⟩

/-- The value of the Clebsch–Gordan map with determinant twist in a trivialization `e` of the
determinant line `⋀²M`: it sends `t` to `clebschGordan R M a b j (t ⊗ (e 1)^{[j]})` tensored with
the basis vector `(e 1)^{⊗(-j)}` of `det(M)^{⊗(-j)}`. The result does not depend on `e`, because
`(u • e 1)^{[j]} = u ^ j • (e 1)^{[j]}` while `(u • e 1)^{⊗(-j)} = u ^ (-j) • (e 1)^{⊗(-j)}`. -/
theorem clebschGordanTwist_apply (a b j : ℕ) (e : R ≃ₗ[R] ⋀[R]^2 M) (t : Γₙ (a + b)) :
    clebschGordanTwist R M a b j t =
      clebschGordan R M a b j (t ⊗ₜ ⟨dp R j (e 1), dp_mem_homogeneousSubmodule j (e 1)⟩) ⊗ₜ
        tensorZPow.trivialization e (-j) 1 := by
  let e₀ : R ≃ₗ[R] ⋀[R]^2 M := Classical.arbitrary _
  -- `e = u • e₀` for a unit `u`, and the factors `u ^ j` and `u ^ (-j)` cancel
  set u := LinearEquiv.det (e.trans e₀.symm)
  have he : u • e₀ = e := LinearEquiv.det_trans_symm_smul e₀ e
  have hdp : (⟨dp R j (e 1), dp_mem_homogeneousSubmodule j (e 1)⟩ :
      homogeneousSubmodule (R := R) (M := ⋀[R]^2 M) j) =
        (u : R) ^ j • ⟨dp R j (e₀ 1), dp_mem_homogeneousSubmodule j (e₀ 1)⟩ := by
    ext
    simp only [← he, LinearEquiv.smul_apply, dp_smul, Submodule.coe_smul]
  have hu : ((u : R) ^ j) * ((u ^ (-j : ℤ) : Rˣ) : R) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add, add_neg_cancel,
      zpow_zero, Units.val_one]
  rw [hdp, ← he, tensorZPow.trivialization_smul, tmul_smul, map_smul, LinearEquiv.smul_apply,
    smul_tmul_smul, hu, one_smul]
  -- the remaining identity is the definition of `clebschGordanTwist`, which uses `e₀`
  rfl

/-- **The Clebsch–Gordan map is recovered from its determinant twist** by contracting the factor
`det(M)^{⊗(-j)}` with the image of `s ∈ Γ^j_R(⋀²M)` in `det(M)^{⊗j}`. -/
theorem rid_lTensor_clebschGordanTwist (a b j : ℕ) (t : Γₙ (a + b))
    (s : homogeneousSubmodule (R := R) (M := ⋀[R]^2 M) j) :
    TensorProduct.rid R _ (LinearMap.lTensor _
        ((tensorZPow.dualEquiv R (⋀[R]^2 M) j).toLinearMap.flip
          (_root_.DividedPowerAlgebra.tensorZPowEquiv R _ j s))
        (clebschGordanTwist R M a b j t)) =
      clebschGordan R M a b j (t ⊗ₜ s) := by
  obtain ⟨e⟩ := ‹Nonempty (R ≃ₗ[R] ⋀[R]^2 M)›
  -- `s` is a multiple of `(e 1)^{[j]}`
  obtain ⟨r, rfl⟩ : ∃ r : R, r • (⟨dp R j (e 1), dp_mem_homogeneousSubmodule j (e 1)⟩ :
      homogeneousSubmodule (R := R) (M := ⋀[R]^2 M) j) = s :=
    ⟨_, by rw [← _root_.DividedPowerAlgebra.tensorZPowEquiv_symm_trivialization,
      tensorZPow.trivialization_val, LinearEquiv.symm_apply_apply]⟩
  have he : _root_.DividedPowerAlgebra.tensorZPowEquiv R _ j
      ⟨dp R j (e 1), dp_mem_homogeneousSubmodule j (e 1)⟩ = tensorZPow.trivialization e j 1 := by
    simpa using _root_.DividedPowerAlgebra.tensorZPowEquiv_dp j e 1
  rw [clebschGordanTwist_apply a b j e, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
    he, tmul_smul, map_smul]
  simp

/-- **Equivariance of the Clebsch–Gordan map with determinant twist**: it commutes with the maps
induced by a linear equivalence `g : M ≃ N`, which acts on `det(M)^{⊗(-j)}` through `⋀²g`. -/
theorem clebschGordanTwist_comp_map {N : Type*} [AddCommGroup N] [Module R N]
    [Nonempty (R ≃ₗ[R] ⋀[R]^2 N)] (a b j : ℕ) (g : M ≃ₗ[R] N) :
    clebschGordanTwist R N a b j ∘ₗ mapHomogeneousSubmodule g.toLinearMap (a + b) =
      TensorProduct.map (TensorProduct.map (mapHomogeneousSubmodule g.toLinearMap (a + j))
          (mapHomogeneousSubmodule g.toLinearMap (b + j)))
        (tensorZPow.congr (-j) (g.exteriorPower 2)).toLinearMap ∘ₗ
        clebschGordanTwist R M a b j := by
  obtain ⟨e⟩ := ‹Nonempty (R ≃ₗ[R] ⋀[R]^2 M)›
  refine LinearMap.ext fun t ↦ ?_
  have h := LinearMap.congr_fun (clebschGordan_comp_map a b j g.toLinearMap)
    (t ⊗ₜ ⟨dp R j (e 1), dp_mem_homogeneousSubmodule j (e 1)⟩)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, ← LinearEquiv.exteriorPower_toLinearMap,
    mapHomogeneousSubmodule_dp, LinearEquiv.coe_toLinearMap] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, clebschGordanTwist_apply a b j e,
    clebschGordanTwist_apply a b j (e.trans (g.exteriorPower 2)), TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, tensorZPow.congr_trivialization, LinearEquiv.trans_apply, ← h]

/-- An automorphism `g` of a free module of rank two acts on `det(M)^{⊗(-j)}` by `det(g) ^ (-j)`. -/
private theorem toLinearMap_tensorZPow_congr_exteriorPower_two [Module.Free R M] (j : ℕ)
    (g : M ≃ₗ[R] M) : (tensorZPow.congr (-j) (g.exteriorPower 2)).toLinearMap =
      ((LinearEquiv.det g ^ (-j : ℤ) : Rˣ) : R) • LinearMap.id :=
  LinearMap.ext fun f ↦ by
    rw [LinearEquiv.coe_toLinearMap, tensorZPow.congr_eq_det_zpow_smul,
      LinearEquiv.det_exteriorPower_of_nonempty_linearEquiv g two_pos, Units.smul_def,
      LinearMap.smul_apply, LinearMap.id_apply]

/-- **The general linear group acts on the determinant twist through the determinant**: for an
automorphism `g` of a free module `M` of rank two, the Clebsch–Gordan map with determinant twist
intertwines the action of `g` on `Γ^{a+b}_R(M)` with `det(g) ^ (-j)` times its action on
`Γ^{a+j}_R(M) ⊗ Γ^{b+j}_R(M)`. -/
theorem clebschGordanTwist_comp_map_eq_det_zpow_smul [Module.Free R M] (a b j : ℕ)
    (g : M ≃ₗ[R] M) :
    clebschGordanTwist R M a b j ∘ₗ mapHomogeneousSubmodule g.toLinearMap (a + b) =
      ((LinearEquiv.det g ^ (-j : ℤ) : Rˣ) : R) •
        (LinearMap.rTensor _ (TensorProduct.map (mapHomogeneousSubmodule g.toLinearMap (a + j))
          (mapHomogeneousSubmodule g.toLinearMap (b + j))) ∘ₗ clebschGordanTwist R M a b j) := by
  rw [clebschGordanTwist_comp_map, toLinearMap_tensorZPow_congr_exteriorPower_two,
    TensorProduct.map_smul_right, LinearMap.smul_comp, LinearMap.rTensor_def]

end DeterminantTwist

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

open TensorProduct.AlgebraTensorModule in
/-- The Clebsch–Gordan map on invariant tensors of a projective module commutes with extension of
scalars to a commutative `R`-algebra `S`: the invariant tensors of `M` and of `⋀²M` are
identified with their scalar extensions by `symmetricTensorsBaseChangeEquiv` and Mathlib's
`exteriorPower.baseChangeEquiv`, and scalar extension is distributed over the tensor factors of
the source and of the target. -/
theorem symmetricTensorsClebschGordan_comp_baseChange (S : Type*) [CommRing S] [Algebra R S]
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
    LinearMap.baseChange_tmul, ← symmetricTensorMap_baseChangeHomogeneousEquiv_tmul,
    mapSymmetricTensors_symmetricTensorMap, symmetricTensorsClebschGordan_symmetricTensorMap_tmul,
    h]
  generalize clebschGordan R M a b j (t ⊗ₜ s) = w
  induction w using TensorProduct.inductionOn with
  | tmul x₁ x₂ =>
    simp only [distribBaseChange_tmul, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
      ← symmetricTensorMap_baseChangeHomogeneousEquiv_tmul]
  | add w w' hw hw' => simp only [tmul_add, map_add, hw, hw']


section DeterminantTwist

open TauCeti

variable [Nonempty (R ≃ₗ[R] ⋀[R]^2 M)]

variable (R M) in
/-- The Clebsch–Gordan map with determinant twist
`TSym^{a+b}(M) → TSym^{a+j}(M) ⊗[R] TSym^{b+j}(M) ⊗[R] det(M)^{⊗(-j)}` on invariant tensors of a
projective module whose determinant line `⋀²M` is free of rank one, transported from
`clebschGordanTwist` through Roby's comparison. -/
def symmetricTensorsClebschGordanTwist (a b j : ℕ) :
    symmetricTensors R M (a + b) →ₗ[R]
      (symmetricTensors R M (a + j) ⊗[R] symmetricTensors R M (b + j)) ⊗[R]
        tensorZPow R (⋀[R]^2 M) (-j) :=
  LinearMap.rTensor _
      (TensorProduct.map (symmetricTensorMap R M (a + j)) (symmetricTensorMap R M (b + j))) ∘ₗ
    clebschGordanTwist R M a b j ∘ₗ (symmetricTensorEquiv R M (a + b)).symm.toLinearMap

/-- Roby's comparison intertwines the Clebsch–Gordan maps with determinant twist on divided powers
and on invariant tensors. -/
@[simp]
theorem symmetricTensorsClebschGordanTwist_symmetricTensorMap (a b j : ℕ)
    (t : homogeneousSubmodule (R := R) (M := M) (a + b)) :
    symmetricTensorsClebschGordanTwist R M a b j (symmetricTensorMap R M (a + b) t) =
      LinearMap.rTensor _
        (TensorProduct.map (symmetricTensorMap R M (a + j)) (symmetricTensorMap R M (b + j)))
        (clebschGordanTwist R M a b j t) := by
  rw [symmetricTensorsClebschGordanTwist, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, ← symmetricTensorEquiv_apply, LinearEquiv.symm_apply_apply]

/-- The value of the Clebsch–Gordan map with determinant twist on invariant tensors in a
trivialization `e` of the determinant line `⋀²M`: it sends `x` to
`symmetricTensorsClebschGordan R M a b j (x ⊗ (e 1)^{⊗j})` tensored with the basis vector
`(e 1)^{⊗(-j)}` of `det(M)^{⊗(-j)}`. -/
theorem symmetricTensorsClebschGordanTwist_apply (a b j : ℕ) (e : R ≃ₗ[R] ⋀[R]^2 M)
    (x : symmetricTensors R M (a + b)) :
    symmetricTensorsClebschGordanTwist R M a b j x =
      symmetricTensorsClebschGordan R M a b j
          (x ⊗ₜ ⟨PiTensorProduct.tprod R fun _ ↦ e 1, tprod_const_mem_symmetricTensors (e 1)⟩) ⊗ₜ
        tensorZPow.trivialization e (-j) 1 := by
  obtain ⟨t, rfl⟩ := (symmetricTensorMap_bijective (a + b)).surjective x
  rw [symmetricTensorsClebschGordanTwist_symmetricTensorMap, clebschGordanTwist_apply a b j e,
    LinearMap.rTensor_tmul, ← symmetricTensorMap_dp,
    symmetricTensorsClebschGordan_symmetricTensorMap_tmul]

/-- **The Clebsch–Gordan map on invariant tensors is recovered from its determinant twist** by
contracting the factor `det(M)^{⊗(-j)}` with the image of `y ∈ TSym^j(⋀²M)` in `det(M)^{⊗j}`. -/
theorem rid_lTensor_symmetricTensorsClebschGordanTwist (a b j : ℕ)
    (x : symmetricTensors R M (a + b)) (y : symmetricTensors R (⋀[R]^2 M) j) :
    TensorProduct.rid R _ (LinearMap.lTensor _
        ((tensorZPow.dualEquiv R (⋀[R]^2 M) j).toLinearMap.flip
          (tensorZPow.tensorPowerEquiv R _ j y))
        (symmetricTensorsClebschGordanTwist R M a b j x)) =
      symmetricTensorsClebschGordan R M a b j (x ⊗ₜ y) := by
  obtain ⟨t, rfl⟩ := (symmetricTensorMap_bijective (a + b)).surjective x
  obtain ⟨s, rfl⟩ := (symmetricTensorMap_bijective j).surjective y
  rw [symmetricTensorsClebschGordanTwist_symmetricTensorMap,
    symmetricTensorsClebschGordan_symmetricTensorMap_tmul, ← rid_lTensor_clebschGordanTwist,
    coe_symmetricTensorMap_apply, ← _root_.DividedPowerAlgebra.tensorZPowEquiv_apply]
  -- contracting the twist commutes with Roby's comparison on the other factors
  generalize clebschGordanTwist R M a b j t = w
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      map_smul]
  | add w w' hw hw' => simp only [map_add, hw, hw']

/-- **Equivariance of the Clebsch–Gordan map with determinant twist on invariant tensors**: it
commutes with the maps induced by a linear equivalence `g : M ≃ N` of projective modules, which
acts on `det(M)^{⊗(-j)}` through `⋀²g`. -/
theorem symmetricTensorsClebschGordanTwist_comp_map {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Projective R N] [Nonempty (R ≃ₗ[R] ⋀[R]^2 N)] (a b j : ℕ) (g : M ≃ₗ[R] N) :
    symmetricTensorsClebschGordanTwist R N a b j ∘ₗ mapSymmetricTensors g.toLinearMap (a + b) =
      TensorProduct.map (TensorProduct.map (mapSymmetricTensors g.toLinearMap (a + j))
          (mapSymmetricTensors g.toLinearMap (b + j)))
        (tensorZPow.congr (-j) (g.exteriorPower 2)).toLinearMap ∘ₗ
        symmetricTensorsClebschGordanTwist R M a b j := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨t, rfl⟩ := (symmetricTensorMap_bijective (a + b)).surjective x
  have h := LinearMap.congr_fun (clebschGordanTwist_comp_map a b j g) t
  -- Roby's comparison commutes with the maps induced by `g` in each factor
  have hcomm : LinearMap.rTensor _
        (TensorProduct.map (symmetricTensorMap R N (a + j)) (symmetricTensorMap R N (b + j))) ∘ₗ
      TensorProduct.map (TensorProduct.map (mapHomogeneousSubmodule g.toLinearMap (a + j))
          (mapHomogeneousSubmodule g.toLinearMap (b + j)))
        (tensorZPow.congr (-j) (g.exteriorPower 2)).toLinearMap =
      TensorProduct.map (TensorProduct.map (mapSymmetricTensors g.toLinearMap (a + j))
          (mapSymmetricTensors g.toLinearMap (b + j)))
        (tensorZPow.congr (-j) (g.exteriorPower 2)).toLinearMap ∘ₗ
      LinearMap.rTensor _
        (TensorProduct.map (symmetricTensorMap R M (a + j)) (symmetricTensorMap R M (b + j))) := by
    simp only [LinearMap.rTensor_def, ← TensorProduct.map_comp,
      symmetricTensorMap_comp_mapHomogeneousSubmodule, LinearMap.id_comp, LinearMap.comp_id]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapSymmetricTensors_symmetricTensorMap,
    symmetricTensorsClebschGordanTwist_symmetricTensorMap, ← LinearMap.comp_apply
      (clebschGordanTwist R N a b j), h, LinearMap.comp_apply,
    symmetricTensorsClebschGordanTwist_symmetricTensorMap]
  exact LinearMap.congr_fun hcomm (clebschGordanTwist R M a b j t)

/-- **The general linear group acts on the determinant twist through the determinant**, on
invariant tensors: for an automorphism `g` of a free module `M` of rank two, the Clebsch–Gordan
map with determinant twist intertwines the action of `g` on `TSym^{a+b}(M)` with `det(g) ^ (-j)`
times its action on `TSym^{a+j}(M) ⊗ TSym^{b+j}(M)`. -/
theorem symmetricTensorsClebschGordanTwist_comp_map_eq_det_zpow_smul [Module.Free R M]
    (a b j : ℕ) (g : M ≃ₗ[R] M) :
    symmetricTensorsClebschGordanTwist R M a b j ∘ₗ mapSymmetricTensors g.toLinearMap (a + b) =
      ((LinearEquiv.det g ^ (-j : ℤ) : Rˣ) : R) •
        (LinearMap.rTensor _ (TensorProduct.map (mapSymmetricTensors g.toLinearMap (a + j))
          (mapSymmetricTensors g.toLinearMap (b + j))) ∘ₗ
            symmetricTensorsClebschGordanTwist R M a b j) := by
  rw [symmetricTensorsClebschGordanTwist_comp_map, toLinearMap_tensorZPow_congr_exteriorPower_two,
    TensorProduct.map_smul_right, LinearMap.smul_comp, LinearMap.rTensor_def]

end DeterminantTwist

end TauCeti.TensorPower
