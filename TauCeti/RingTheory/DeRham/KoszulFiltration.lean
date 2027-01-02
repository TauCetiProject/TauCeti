/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ExtensionFiltration
public import TauCeti.RingTheory.DeRham.Pullback
import TauCeti.LinearAlgebra.Quotient.Map
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# The Koszul filtration of the de Rham complex of a tower

For a tower of commutative rings `R → A → S`, the forms `Ωⁿ_(S/R)` carry the decreasing
**Koszul filtration** `Kʳ Ωⁿ_(S/R)`: the span of the wedges `ω₁ ∧ ⋯ ∧ ωₙ` at least `r` of whose
factors lie in the image of `S ⊗[A] Ω[A⁄R] → Ω[S⁄R]`, i.e. are combinations of differentials of
elements of `A`. It is the exterior-power extension filtration
`Submodule.exteriorPowerFiltration` of that image, so it starts at `K⁰ = Ωⁿ`, vanishes for
`r > n`, and is multiplicative, `Kʳ ∧ Kˢ ⊆ Kʳ⁺ˢ` (`Submodule.wedge_mem_exteriorPowerFiltration`).

This file proves that the Koszul filtration is a filtration of the de Rham complex `Ω•_(S/R)` by
subcomplexes, and computes the differential on its graded pieces. The graded piece `Kʳ ⧸ Kʳ⁺¹` of
`Ωʳ⁺ʲ_(S/R)` is the image of the canonical map

`Ωʳ_(A/R) ⊗[A] Ωʲ_(S/A) → Ωʳ⁺ʲ_(S/R) ⧸ Kʳ⁺¹`, `α ⊗ η ↦ α ∧ ξ`,

where `α` is pulled back to `S` and `ξ` is any lift of `η` along `Ω•_(S/R) → Ω•_(S/A)`. Under
this map the de Rham differential becomes `(-1)ʳ (id ⊗ d_(S/A))`. The map is injective as soon as
the cotangent sequence `0 → S ⊗[A] Ω[A⁄R] → Ω[S⁄R] → Ω[S⁄A] → 0` is exact on the left and
`Ω[S⁄A]` is projective, both of which hold when `S` is smooth over `A`. In that case the graded
complex `grʳ_K Ω•_(S/R)` is `Ωʳ_(A/R) ⊗[A] Ω•_(S/A)` shifted by `r`, with differential
`(-1)ʳ (id ⊗ d)`. This is the affine form of the Koszul filtration from which Katz and Oda
construct the Gauss–Manin connection.

For `a : A` and a form `ω` of `S` over `R`, the Leibniz rule reads `d(a ω) - a dω = da ∧ ω`. Modulo
`K²` the right-hand side is the image of `da ⊗ ξ` under the comparison map, so it depends only on
the relative form `ξ` of `ω`. This is the Leibniz rule behind the Katz–Oda connection
(`TauCeti.DeRham.koszulQuotientD_smul_sub_smul_eq_wedgeLeft`,
`TauCeti.DeRham.mk_d_smul_sub_smul_eq_koszulGradedMap`).

## Main definitions

* `TauCeti.DeRham.koszulFiltration R A S n r`: the Koszul filtration `Kʳ Ωⁿ_(S/R)`.
* `TauCeti.DeRham.koszulQuotientD R A S n r`: the de Rham differential induced on
  `Ωⁿ_(S/R) ⧸ Kʳ`.
* `TauCeti.DeRham.koszulGradedMap R A S r j`: the comparison
  `Ωʳ_(A/R) ⊗[A] Ωʲ_(S/A) → Ωʳ⁺ʲ_(S/R) ⧸ Kʳ⁺¹`.
* `TauCeti.DeRham.koszulGradedEquiv R A S r j`: for a left exact cotangent sequence with
  `Ω[S⁄A]` projective, the isomorphism of `Ωʳ_(A/R) ⊗[A] Ωʲ_(S/A)` with the graded piece
  `Kʳ ⧸ Kʳ⁺¹` of `Ωʳ⁺ʲ_(S/R)`.

## Main results

* `TauCeti.DeRham.pullback_mem_koszulFiltration`: an `r`-form pulled back from `A` lies in
  `Kʳ Ωʳ_(S/R)`.
* `TauCeti.DeRham.d_mem_koszulFiltration`: the de Rham differential preserves `Kʳ`.
* `TauCeti.DeRham.koszulGradedMap_tmul_map`: the comparison map sends `α ⊗ η` to the class of
  `α ∧ ξ`, for any lift `ξ` of `η`.
* `TauCeti.DeRham.koszulGradedMap_tmul_eq_wedgeLeft`: for a `1`-form `θ` of `A` over `R`, the
  comparison map sends `θ ⊗ ξ` to the class of `θ ∧ η`, for any lift `η` of `ξ`.
* `TauCeti.DeRham.koszulQuotientD_smul_sub_smul_eq_wedgeLeft`: `d(a ω) - a dω` is the class of
  `da ∧ η` modulo `Kʳ⁺¹`, for any `η` congruent to `ω` modulo `Kʳ`.
* `TauCeti.DeRham.mk_d_smul_sub_smul_eq_koszulGradedMap`: modulo `K²`, `d(a ω) - a dω` is the image
  of `da ⊗ ξ` under the comparison map, for the relative form `ξ` of `ω`.
* `TauCeti.DeRham.relative_closed_iff_exists_koszulGradedMap` gives a tensor representative
  of the absolute differential modulo K² for a relative cycle, a step toward constructing
  the Katz–Oda connecting map.
* `TauCeti.DeRham.range_koszulGradedMap` and `TauCeti.DeRham.koszulGradedMap_injective`: its
  range is the image of `Kʳ`, and it is injective for a left exact cotangent sequence with
  `Ω[S⁄A]` projective.
* `TauCeti.DeRham.koszulQuotientD_koszulQuotientD`: the induced differential squares to zero.
* `TauCeti.DeRham.koszulQuotientD_koszulGradedMap`: the differential of the graded pieces is
  `(-1)ʳ (id ⊗ d_(S/A))`, using that `Ω•_(S/R) → Ω•_(S/A)` commutes with `d`
  (`TauCeti.DeRham.exteriorPower_map_map_d`).
* `TauCeti.DeRham.exists_koszulGradedMap_eq_mk_iff` characterizes membership in `Kʳ` by the
  existence of a tensor representative.
* `TauCeti.DeRham.d_mem_koszulFiltration_iff_lTensor_eq_zero` tests a representative for
  relative closedness. `TauCeti.DeRham.mem_koszulFiltration_and_d_mem_iff` detects cycles
  using a single closed representative when the comparison in the next degree is injective.
* `TauCeti.DeRham.koszulGradedMap_sub_boundary` identifies the signed relative boundary
  that makes the Katz–Oda boundary class independent of the chosen lift.

* `TauCeti.DeRham.koszulGradedMap_leibniz`: scaling a lift adds a term involving the
  differential of the scalar and the relative class of the lift.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, J. Math. Kyoto Univ. **8** (1968), 199–213, §2.
* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS **39** (1970), (3.1)–(3.2).
* The Stacks Project, Tag 0FMK.
-/

public section

noncomputable section

open KaehlerDifferential TensorProduct Submodule

namespace TauCeti.DeRham

variable (R A S : Type*) [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
  [Algebra A S] [IsScalarTower R A S]

/-! ### The Koszul filtration -/

/-- The **Koszul filtration** `Kʳ Ωⁿ_(S/R)` of a tower `R → A → S`: the `S`-submodule of
`Ωⁿ_(S/R)` spanned by the wedges `ω₁ ∧ ⋯ ∧ ωₙ` at least `r` of whose factors lie in the image of
`S ⊗[A] Ω[A⁄R] → Ω[S⁄R]`, the `S`-span of the differentials of elements of `A`. It is the
exterior-power extension filtration of that image, so the general API of
`Submodule.exteriorPowerFiltration` (`K⁰ = Ωⁿ`, `Kʳ = 0` for `r > n`, monotonicity and
multiplicativity) applies to it. -/
abbrev koszulFiltration (n r : ℕ) : Submodule S (Forms R S n) :=
  (LinearMap.range (mapBaseChange R A S)).exteriorPowerFiltration n r

/-- An `r`-form pulled back from the base `A` lies in `Kʳ Ωʳ_(S/R)`. -/
theorem pullback_mem_koszulFiltration {r : ℕ} (α : Forms R A r) :
    pullback (IsScalarTower.toAlgHom R A S) r α ∈ koszulFiltration R A S r r := by
  rw [← exteriorPower_map_mapBaseChange_baseChangeEquiv]
  exact (mapBaseChange R A S).map_mem_exteriorPowerFiltration_range _

/-- The wedge of the image of `1 ⊗ α` in `Ωʳ_(S/R)` with `η` is the wedge of the pullback of `α`
with `η`. -/
private theorem exteriorPowerWedge_baseChangeEquiv_one_tmul {r j : ℕ} (α : Forms R A r)
    (η : Forms R S j) :
    (mapBaseChange R A S).exteriorPowerWedge r j
        (exteriorPower.baseChangeEquiv A Ω[A⁄R] S r (1 ⊗ₜ α) ⊗ₜ η) =
      exteriorPower.wedge S Ω[S⁄R] r j (pullback (IsScalarTower.toAlgHom R A S) r α) η :=
  Subtype.ext (by rw [LinearMap.coe_exteriorPowerWedge_tmul, exteriorPower.coe_wedge,
    ← exteriorPower_map_mapBaseChange_baseChangeEquiv, exteriorPower.coe_map])

/-- For an `r`-form `α` on `A` and a `j`-form `η` on `S`, the de Rham differential of `α ∧ η`
is `(-1)ʳ α ∧ dη` modulo `Kʳ⁺¹`: by the Leibniz rule, the difference is `dα ∧ η`, and `dα` is
pulled back from `A`. -/
private theorem d_wedge_pullback_sub_mem {r j : ℕ} (α : Forms R A r) (η : Forms R S j) :
    d R S (r + j)
        (exteriorPower.wedge S Ω[S⁄R] r j (pullback (IsScalarTower.toAlgHom R A S) r α) η) -
      (-1 : ℤ) ^ r • exteriorPower.wedge S Ω[S⁄R] r (j + 1)
        (pullback (IsScalarTower.toAlgHom R A S) r α) (d R S j η) ∈
      koszulFiltration R A S (r + j + 1) (r + 1) := by
  rw [← add_zero (r + 1)]
  refine mem_exteriorPowerFiltration_of_coe_eq_mul
    (pullback_mem_koszulFiltration R A S (d R A r α))
    (by simp : η ∈ koszulFiltration R A S j 0) ?_
  rw [Submodule.coe_sub, d_leibniz, Submodule.coe_smul_of_tower, exteriorPower.coe_wedge,
    pullback_d]
  abel

/-- For `a ∈ ⋀ʳ (S ⊗[A] Ω[A⁄R])` and `b ∈ Ωʲ_(S/R)`, the de Rham differential of the wedge of
the image of `a` in `Ωʳ_(S/R)` with `b` lies in `Kʳ Ωʳ⁺ʲ⁺¹_(S/R)`. -/
private theorem d_exteriorPowerWedge_tmul_mem {r j : ℕ} (a : ⋀[S]^r (S ⊗[A] Ω[A⁄R]))
    (b : Forms R S j) :
    d R S (r + j) ((mapBaseChange R A S).exteriorPowerWedge r j (a ⊗ₜ b)) ∈
      koszulFiltration R A S (r + j + 1) r := by
  obtain ⟨t, rfl⟩ := (exteriorPower.baseChangeEquiv A Ω[A⁄R] S r).surjective a
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, add_tmul, map_add, map_add]; exact add_mem hx hy
  | tmul s α =>
    set x := exteriorPower.baseChangeEquiv A Ω[A⁄R] S r (1 ⊗ₜ α)
    rw [tmul_eq_smul_one_tmul s α, map_smul, ← smul_tmul', map_smul, d_smul]
    refine add_mem ?_ (smul_mem _ s ?_)
    · have hω : (mapBaseChange R A S).exteriorPowerWedge r j (x ⊗ₜ b) ∈
          koszulFiltration R A S (r + j) r := by
        rw [koszulFiltration, exteriorPowerFiltration_range_eq_range]
        exact LinearMap.mem_range_self _ _
      have := mem_exteriorPowerFiltration_of_coe_eq_mul
        (x := ⟨ExteriorAlgebra.ι S (D R S s), ExteriorAlgebra.ι_mem_exteriorPower_one _⟩)
        (by simp : _ ∈ koszulFiltration R A S 1 0) hω
        (TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply _ _ _)
      rwa [zero_add] at this
    -- The image of `x` is the pullback of `α`, and `d (α ∧ b) = (-1)ʳ α ∧ db` modulo `Kʳ⁺¹`.
    have hw := wedge_mem_exteriorPowerFiltration (pullback_mem_koszulFiltration R A S α)
      (by simp : d R S j b ∈ koszulFiltration R A S (j + 1) 0)
    rw [add_zero] at hw
    rw [exteriorPowerWedge_baseChangeEquiv_one_tmul, ← sub_add_cancel (d R S (r + j) _)]
    exact add_mem (exteriorPowerFiltration_antitone _ _ r.le_succ
      (d_wedge_pullback_sub_mem R A S α b)) (zsmul_mem hw _)

/-- **The Koszul filtration is a filtration by subcomplexes**: the de Rham differential carries
`Kʳ Ωⁿ_(S/R)` into `Kʳ Ωⁿ⁺¹_(S/R)`. -/
theorem d_mem_koszulFiltration {n r : ℕ} {ω : Forms R S n}
    (hω : ω ∈ koszulFiltration R A S n r) :
    d R S n ω ∈ koszulFiltration R A S (n + 1) r := by
  obtain h | ⟨j, rfl⟩ : n < r ∨ ∃ j, n = r + j :=
    (lt_or_ge n r).imp_right Nat.exists_eq_add_of_le
  · rw [koszulFiltration, exteriorPowerFiltration_eq_bot_of_lt _ h, mem_bot] at hω
    simp [hω]
  rw [koszulFiltration, exteriorPowerFiltration_range_eq_range] at hω
  obtain ⟨t, rfl⟩ := hω
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul a b => exact d_exteriorPowerWedge_tmul_mem R A S a b

/-- The de Rham differential `Ωⁿ_(S/R) ⧸ Kʳ → Ωⁿ⁺¹_(S/R) ⧸ Kʳ` induced on the quotients by the
Koszul filtration (`d_mem_koszulFiltration`). -/
def koszulQuotientD (n r : ℕ) :
    Forms R S n ⧸ koszulFiltration R A S n r →ₗ[R]
      Forms R S (n + 1) ⧸ koszulFiltration R A S (n + 1) r :=
  (Quotient.restrictScalarsEquiv R _).toLinearMap ∘ₗ
    ((koszulFiltration R A S n r).restrictScalars R).mapQ
      ((koszulFiltration R A S (n + 1) r).restrictScalars R) (d R S n)
      (fun _ h ↦ d_mem_koszulFiltration R A S h) ∘ₗ
    (Quotient.restrictScalarsEquiv R _).symm.toLinearMap

/-- The induced differential sends the class of `ω` to the class of `d ω`. -/
@[simp]
theorem koszulQuotientD_mk {n r : ℕ} (ω : Forms R S n) :
    koszulQuotientD R A S n r (Submodule.Quotient.mk ω) = Submodule.Quotient.mk (d R S n ω) :=
  (rfl)

/-- For `a : A`, the commutator `d(a ω) - a dω` of the induced differential with multiplication by
`a` is the class of `da ∧ η` modulo `Kʳ⁺¹`, for any `η` congruent to `ω` modulo `Kʳ`. -/
theorem koszulQuotientD_smul_sub_smul_eq_wedgeLeft (a : A) {n r : ℕ} {ω η : Forms R S n}
    (h : ω - η ∈ koszulFiltration R A S n r) :
    koszulQuotientD R A S n (r + 1) (Submodule.Quotient.mk (algebraMap A S a • ω)) -
        algebraMap A S a • koszulQuotientD R A S n (r + 1) (Submodule.Quotient.mk ω) =
      Submodule.Quotient.mk (TauCeti.ExteriorAlgebra.wedgeLeft (D R S (algebraMap A S a)) n η) := by
  simp only [koszulQuotientD_mk]
  simp only [d_smul, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, add_sub_cancel_right]
  rw [Submodule.Quotient.eq, ← map_sub, Nat.add_comm r 1]
  refine mem_exteriorPowerFiltration_of_coe_eq_mul
    (pullback_mem_koszulFiltration R A S ((exteriorPower.oneEquiv A Ω[A⁄R]).symm (D R A a))) h ?_
  rw [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, ← exteriorPower.ι_oneEquiv]
  simp only [oneEquiv_pullback, LinearEquiv.apply_symm_apply, mapSemilinear_D,
    IsScalarTower.coe_toAlgHom']

/-- The induced differential squares to zero. -/
@[simp]
theorem koszulQuotientD_koszulQuotientD {n r : ℕ} (x : Forms R S n ⧸ koszulFiltration R A S n r) :
    koszulQuotientD R A S (n + 1) r (koszulQuotientD R A S n r x) = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H ω => rw [koszulQuotientD_mk, koszulQuotientD_mk, d_d, Submodule.Quotient.mk_zero]

/-- The induced differential squares to zero, as a composite of linear maps. -/
@[simp]
theorem koszulQuotientD_comp_koszulQuotientD (n r : ℕ) :
    koszulQuotientD R A S (n + 1) r ∘ₗ koszulQuotientD R A S n r = 0 :=
  LinearMap.ext (koszulQuotientD_koszulQuotientD R A S)

/-! ### The graded pieces -/

/-- The canonical map `Ωʳ_(A/R) ⊗[A] Ωʲ_(S/A) → Ωʳ⁺ʲ_(S/R) ⧸ Kʳ⁺¹` onto the graded piece
`Kʳ ⧸ Kʳ⁺¹` of the Koszul filtration. It sends `α ⊗ η` to the class of `α ∧ ξ`, where `α` is
pulled back to `S` and `ξ` is any lift of `η` along `Ω•_(S/R) → Ω•_(S/A)`
(`koszulGradedMap_tmul_map`). Its range is the image of `Kʳ` (`range_koszulGradedMap`), and it is
injective when `S ⊗[A] Ω[A⁄R] → Ω[S⁄R]` is injective and `Ω[S⁄A]` is projective
(`koszulGradedMap_injective`). It intertwines `(-1)ʳ (id ⊗ d)` with the de Rham differential
(`koszulQuotientD_koszulGradedMap`). -/
def koszulGradedMap (r j : ℕ) :
    Forms R A r ⊗[A] Forms A S j →ₗ[A]
      Forms R S (r + j) ⧸ koszulFiltration R A S (r + j) (r + 1) :=
  ((exact_mapBaseChange_map R A S).exteriorPowerGradedMap (map_surjective R A S) r j ∘ₗ
      (exteriorPower.baseChangeEquiv A Ω[A⁄R] S r).toLinearMap.rTensor
        (Forms A S j)).restrictScalars A ∘ₗ
    (cancelBaseChangeLeft A S (Forms R A r) (Forms A S j)).symm.toLinearMap

/-- The comparison map sends `α ⊗ η` to the class of the wedge of the pullback of `α` with any
lift `ξ` of `η`. -/
@[simp]
theorem koszulGradedMap_tmul_map {r j : ℕ} (α : Forms R A r) (η : Forms R S j) :
    koszulGradedMap R A S r j (α ⊗ₜ exteriorPower.map j (map R A S S) η) =
      Submodule.Quotient.mk (exteriorPower.wedge S Ω[S⁄R] r j
        (pullback (IsScalarTower.toAlgHom R A S) r α) η) := by
  simp only [koszulGradedMap, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    Function.comp_apply, LinearEquiv.coe_toLinearMap, cancelBaseChangeLeft_symm_tmul,
    LinearMap.rTensor_tmul, Function.Exact.exteriorPowerGradedMap_tmul_map]
  rw [exteriorPowerWedge_baseChangeEquiv_one_tmul]

/-- For `r = 1`, the comparison map sends `θ ⊗ ξ` to the class of the wedge of the pullback of `θ`
with any lift `η` of `ξ`. The wedge `wedgeLeft` has degree `n + 1`, so the representative is
retyped as a form of degree `1 + n`. -/
theorem koszulGradedMap_tmul_eq_wedgeLeft (θ : Ω[A⁄R]) {n : ℕ} {ξ : Forms A S n}
    {η : Forms R S n} (h : exteriorPower.map n (map R A S S) η = ξ) :
    koszulGradedMap R A S 1 n ((exteriorPower.oneEquiv A Ω[A⁄R]).symm θ ⊗ₜ ξ) =
      Submodule.Quotient.mk
        (⟨(TauCeti.ExteriorAlgebra.wedgeLeft
            (mapSemilinear (IsScalarTower.toAlgHom R A S) θ) n η).val, by
          rw [Nat.add_comm 1 n]; exact Subtype.property _⟩ : Forms R S (1 + n)) := by
  rw [← h, koszulGradedMap_tmul_map]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  rw [exteriorPower.coe_wedge, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply,
    ← exteriorPower.ι_oneEquiv]
  simp only [oneEquiv_pullback, LinearEquiv.apply_symm_apply]

/-- For `a : A`, the class of `d(a ω) - a dω` modulo `K²` is the image under `koszulGradedMap` of
`da ⊗ ξ`, where `ξ` is the image of `ω` in `Forms A S n`. As in
`koszulGradedMap_tmul_eq_wedgeLeft`, the representative is retyped as a form of degree `1 + n`. -/
theorem mk_d_smul_sub_smul_eq_koszulGradedMap (a : A) {n : ℕ} (ω : Forms R S n) :
    Submodule.Quotient.mk
        (⟨(d R S n (algebraMap A S a • ω) - algebraMap A S a • d R S n ω).val, by
          rw [Nat.add_comm 1 n]; exact Subtype.property _⟩ : Forms R S (1 + n)) =
      koszulGradedMap R A S 1 n ((exteriorPower.oneEquiv A Ω[A⁄R]).symm (D R A a) ⊗ₜ
        exteriorPower.map n (map R A S S) ω) := by
  rw [koszulGradedMap_tmul_eq_wedgeLeft R A S (D R A a) (η := ω) rfl]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  simp only [d_smul, add_sub_cancel_right, mapSemilinear_D, IsScalarTower.coe_toAlgHom']

/-- If `t` represents the differential of an absolute lift `ω` modulo the second Koszul step,
then `a t + da ⊗ ωrel` represents the differential of the scaled lift. Here `ωrel` is the
image of `ω` in `Forms A S n`.
The local function δ writes the output degree as 1 + n for the comparison map. -/
theorem koszulGradedMap_leibniz {n : ℕ} (a : A) (ω : Forms R S n)
    (t : Forms R A 1 ⊗[A] Forms A S n) :
    let δ := fun ξ : Forms R S n ↦
      (⟨(d R S n ξ).val, by rw [Nat.add_comm 1 n]; exact (d R S n ξ).property⟩ :
        Forms R S (1 + n))
    koszulGradedMap R A S 1 n t = Submodule.Quotient.mk (δ ω) →
      koszulGradedMap R A S 1 n
        (a • t + (exteriorPower.oneEquiv A Ω[A⁄R]).symm (D R A a) ⊗ₜ
          exteriorPower.map n (map R A S S) ω) =
        Submodule.Quotient.mk (δ (algebraMap A S a • ω)) := by
  intro δ ht
  rw [map_add, _root_.map_smul, ht, koszulGradedMap_tmul_map,
    ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simp only [δ, Submodule.coe_add, Submodule.coe_smul_of_tower, exteriorPower.coe_wedge,
    d_smul, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply]
  rw [algebraMap_smul]
  rw [← exteriorPower.ι_oneEquiv, oneEquiv_pullback, LinearEquiv.apply_symm_apply,
    mapSemilinear_D, IsScalarTower.coe_toAlgHom', add_comm]

/-- The range of the comparison map is the image of `Kʳ Ωʳ⁺ʲ_(S/R)` in `Ωʳ⁺ʲ_(S/R) ⧸ Kʳ⁺¹`. -/
theorem range_koszulGradedMap (r j : ℕ) :
    LinearMap.range (koszulGradedMap R A S r j) =
      ((koszulFiltration R A S (r + j) r).map (mkQ _)).restrictScalars A := by
  rw [koszulGradedMap, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (LinearEquiv.surjective _)), LinearMap.range_restrictScalars,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (LinearMap.rTensor_surjective _ (LinearEquiv.surjective _))),
    Function.Exact.range_exteriorPowerGradedMap]

/-- A form belongs to `Kʳ` exactly when its class modulo `Kʳ⁺¹` has a tensor representative. -/
theorem exists_koszulGradedMap_eq_mk_iff {r j : ℕ} (ω : Forms R S (r + j)) :
    (∃ t, koszulGradedMap R A S r j t = Submodule.Quotient.mk ω) ↔
      ω ∈ koszulFiltration R A S (r + j) r := by
  rw [← LinearMap.mem_range, range_koszulGradedMap, Submodule.restrictScalars_mem]
  exact Submodule.Quotient.mk_mem_map_mkQ_iff
    (exteriorPowerFiltration_antitone _ _ r.le_succ) ω

/-- The relative image of an absolute form is closed exactly when its absolute
differential modulo K² is represented by a tensor with one base differential.
Here δ records the same differential in degree 1 + n. -/
theorem relative_closed_iff_exists_koszulGradedMap {n : ℕ} (ω : Forms R S n) :
    let δ : Forms R S (1 + n) :=
      ⟨(d R S n ω).val, by rw [Nat.add_comm 1 n]; exact (d R S n ω).property⟩
    d A S n (exteriorPower.map n (map R A S S) ω) = 0 ↔
      ∃ t, koszulGradedMap R A S 1 n t = Submodule.Quotient.mk δ := by
  intro δ
  have shift {m : ℕ} (e : n + 1 = m) (x : Forms R S m)
      (hx : x.val = (d R S n ω).val) :
      d R S n ω ∈ koszulFiltration R A S (n + 1) 1 ↔ x ∈ koszulFiltration R A S m 1 := by
    subst m
    rw [Subtype.ext hx]
  rw [← exteriorPower_map_map_d, ← LinearMap.mem_ker,
    TauCeti.exteriorPower.ker_map_of_surjective (map_surjective R A S),
    (exact_mapBaseChange_map R A S).linearMap_ker_eq]
  rw [shift (Nat.add_comm n 1) δ (by simp only [δ]),
    ← exists_koszulGradedMap_eq_mk_iff R A S (r := 1) (j := n) δ]

/-- If `S ⊗[A] Ω[A⁄R] → Ω[S⁄R]` is injective and `Ω[S⁄A]` is projective, as for `S` smooth
over `A`, the comparison map
`Ωʳ_(A/R) ⊗[A] Ωʲ_(S/A) → Ωʳ⁺ʲ_(S/R) ⧸ Kʳ⁺¹` is injective. -/
theorem koszulGradedMap_injective [Module.Projective S Ω[S⁄A]]
    (hf : Function.Injective (mapBaseChange R A S)) (r j : ℕ) :
    Function.Injective (koszulGradedMap R A S r j) := by
  rw [koszulGradedMap, LinearMap.coe_comp, LinearMap.coe_restrictScalars, LinearMap.coe_comp]
  exact ((exact_mapBaseChange_map R A S).exteriorPowerGradedMap_injective hf
    (map_surjective R A S) r j).comp
      ((LinearEquiv.rTensor _ _).injective.comp (LinearEquiv.injective _))

/-- **The graded pieces of the Koszul filtration.** If `S ⊗[A] Ω[A⁄R] → Ω[S⁄R]` is injective and
`Ω[S⁄A]` is projective (both hold when `S` is smooth over `A`), then `Ωʳ_(A/R) ⊗[A] Ωʲ_(S/A)` is
isomorphic to the graded piece `Kʳ ⧸ Kʳ⁺¹` of `Ωʳ⁺ʲ_(S/R)`, realized as the image of `Kʳ` in
`Ωʳ⁺ʲ_(S/R) ⧸ Kʳ⁺¹`. It sends `α ⊗ η` to the class of `α ∧ ξ`, for any lift `ξ` of `η`
(`koszulGradedMap_tmul_map`). -/
def koszulGradedEquiv [Module.Projective S Ω[S⁄A]]
    (hf : Function.Injective (mapBaseChange R A S)) (r j : ℕ) :
    Forms R A r ⊗[A] Forms A S j ≃ₗ[A]
      ((koszulFiltration R A S (r + j) r).map
        (koszulFiltration R A S (r + j) (r + 1)).mkQ).restrictScalars A :=
  (LinearEquiv.ofInjective _ (koszulGradedMap_injective R A S hf r j)).trans
    (LinearEquiv.ofEq _ _ (range_koszulGradedMap R A S r j))

/-- The graded-piece isomorphism is the comparison map `koszulGradedMap`. -/
@[simp]
theorem coe_koszulGradedEquiv_apply [Module.Projective S Ω[S⁄A]]
    (hf : Function.Injective (mapBaseChange R A S)) {r j : ℕ} (t : Forms R A r ⊗[A] Forms A S j) :
    (koszulGradedEquiv R A S hf r j t :
        Forms R S (r + j) ⧸ koszulFiltration R A S (r + j) (r + 1)) =
      koszulGradedMap R A S r j t :=
  (rfl)

/-- The differential of the graded pieces of the Koszul filtration is `(-1)ʳ (id ⊗ d_(S/A))`:
for `α ⊗ η` and a lift `ξ` of `η`, the de Rham differential of `α ∧ ξ` is `(-1)ʳ α ∧ dξ`
modulo `Kʳ⁺¹`. -/
theorem koszulQuotientD_koszulGradedMap {r j : ℕ} (t : Forms R A r ⊗[A] Forms A S j) :
    koszulQuotientD R A S (r + j) (r + 1) (koszulGradedMap R A S r j t) =
      (-1 : ℤ) ^ r • koszulGradedMap R A S r (j + 1) ((d A S j).lTensor (Forms R A r) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul α η =>
    obtain ⟨η, rfl⟩ := exteriorPower.map_surjective (n := j) (map_surjective R A S) η
    rw [LinearMap.lTensor_tmul, ← exteriorPower_map_map_d, koszulGradedMap_tmul_map,
      koszulGradedMap_tmul_map, koszulQuotientD_mk, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.eq]
    exact d_wedge_pullback_sub_mem R A S α η

/-- If `t` represents the class of `ω` modulo `Kʳ⁺¹`, its relative differential vanishes
exactly when `dω` lies in `Kʳ⁺¹`, provided the comparison map in the next degree is injective. -/
theorem d_mem_koszulFiltration_iff_lTensor_eq_zero {r j : ℕ} (ω : Forms R S (r + j))
    {t : Forms R A r ⊗[A] Forms A S j}
    (hi : Function.Injective (koszulGradedMap R A S r (j + 1)))
    (ht : koszulGradedMap R A S r j t = Submodule.Quotient.mk ω) :
    d R S (r + j) ω ∈ koszulFiltration R A S (r + j + 1) (r + 1) ↔
      (d A S j).lTensor (Forms R A r) t = 0 := by
  rw [← Submodule.Quotient.mk_eq_zero, ← koszulQuotientD_mk, ← ht,
    koszulQuotientD_koszulGradedMap]
  have hu : IsUnit ((-1 : ℤ) ^ r) := isUnit_one.neg.pow r
  rw [hu.smul_eq_zero, map_eq_zero_iff _ hi]

/-- A form represents a cycle in the graded piece exactly when its class admits a tensor
representative with vanishing relative differential. Only the next comparison must be injective. -/
theorem mem_koszulFiltration_and_d_mem_iff {r j : ℕ} (ω : Forms R S (r + j))
    (hi : Function.Injective (koszulGradedMap R A S r (j + 1))) :
    ω ∈ koszulFiltration R A S (r + j) r ∧
        d R S (r + j) ω ∈ koszulFiltration R A S (r + j + 1) (r + 1) ↔
      ∃ t, koszulGradedMap R A S r j t = Submodule.Quotient.mk ω ∧
        (d A S j).lTensor (Forms R A r) t = 0 := by
  constructor
  · rintro ⟨hω, hd⟩
    obtain ⟨t, ht⟩ := (exists_koszulGradedMap_eq_mk_iff R A S (r := r) (j := j) ω).2 hω
    exact ⟨t, ht, (d_mem_koszulFiltration_iff_lTensor_eq_zero R A S ω hi ht).1 hd⟩
  · rintro ⟨t, ht, hdt⟩
    exact ⟨(exists_koszulGradedMap_eq_mk_iff R A S (r := r) (j := j) ω).1 ⟨t, ht⟩,
      (d_mem_koszulFiltration_iff_lTensor_eq_zero R A S ω hi ht).2 hdt⟩

/-- Suppose `ω` and `η` agree modulo Kʳ and `t` and `u` represent their respective
differentials modulo Kʳ⁺¹. If the graded comparison is injective in bidegree `(r, j + 1)`,
then `t - u` is the signed relative differential of a representative of `ω - η`.
For the Katz–Oda boundary (`r = 1`), the sign is negative. -/
theorem koszulGradedMap_sub_boundary {r j : ℕ} {ω η : Forms R S (r + j)}
    (h : ω - η ∈ koszulFiltration R A S (r + j) r)
    (hi : Function.Injective (koszulGradedMap R A S r (j + 1)))
    {t u : Forms R A r ⊗[A] Forms A S (j + 1)}
    (ht : koszulGradedMap R A S r (j + 1) t = Submodule.Quotient.mk (d R S (r + j) ω))
    (hu : koszulGradedMap R A S r (j + 1) u = Submodule.Quotient.mk (d R S (r + j) η)) :
    ∃ v, koszulGradedMap R A S r j v = Submodule.Quotient.mk (ω - η) ∧
      t - u = (-1 : ℤ) ^ r • (d A S j).lTensor (Forms R A r) v := by
  obtain ⟨v, hv⟩ :=
    (exists_koszulGradedMap_eq_mk_iff R A S (r := r) (j := j) (ω - η)).2 h
  refine ⟨v, hv, hi ?_⟩
  rw [map_sub, ht, hu, ← Submodule.Quotient.mk_sub, ← map_sub]
  rw [map_zsmul, ← koszulQuotientD_koszulGradedMap, hv, koszulQuotientD_mk]

end TauCeti.DeRham
