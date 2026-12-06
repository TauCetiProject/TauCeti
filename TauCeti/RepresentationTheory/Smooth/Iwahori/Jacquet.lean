/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.RepresentationTheory.Smooth.Iwahori.UOperatorBijective

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Localization
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RingTheory.Valuation.Integers
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

/-!
# Pro-`p` Iwahori invariants and the unnormalised Jacquet module

Let `K` be a valued field with valuation subring `𝒪 = (Valued.v (R := K)).valuationSubring` and
let `I₁ ⊆ GL_m(K)` be the image of the pro-`p` Iwahori subgroup `TauCeti.iwahoriOne m 𝒪`, assumed
compact with invertible pro-order over a commutative ring `R` (`TauCeti.HasUnitProOrder R I₁`).
Let `𝒩 = TauCeti.upperUnitriangularGroup m K` be the upper-unitriangular subgroup, `𝒯` the diagonal
torus `m → Kˣ` embedded via `TauCeti.diagGL`, and `𝒯₁ := I₁.comap diagGL` the subgroup of diagonal
matrices congruent to `1` modulo the maximal ideal of `𝒪`.

For any smooth `R`-linear representation `ρ` of `GL_m(K)` on an `R`-module `V`, the unnormalised
Jacquet module is the coinvariants module `V_𝒩 = Coinvariants (ρ.comp 𝒩.subtype)` with projection
`pr_𝒩 = Coinvariants.mk (ρ.comp 𝒩.subtype)`. Since `𝒯` normalises `𝒩`, `ρ` descends to a torus
representation `ρ_𝒩 = ρ.jacquetRep` on `V_𝒩`.

## Main definitions

* `Representation.jacquetRep`: the diagonal torus representation `ρ_𝒩` on the unnormalised Jacquet
  module `Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)`.
* `Representation.iwahoriInvariantsToJacquetInvariants`: the restriction of `pr_𝒩` to a linear map
  from `V^{I₁}` into `(V_𝒩)^{𝒯₁}`.
* `Representation.iwahoriInvariantsEquivJacquetInvariants`: the `R`-linear equivalence
  `V^{I₁} ≃ₗ[R] (V_𝒩)^{𝒯₁}` for `m = Fin N` when `𝒪` has a uniformizer and multiplicatively
  Archimedean value group.

## Main results

* `Representation.jacquetRep_apply_mk`: `ρ.jacquetRep t (pr_𝒩 v) = pr_𝒩 (ρ (diagGL t) v)`.
* `Representation.coinvariantsMk_uOperator_iwahoriOne`: `pr_𝒩 (U_t x) = ρ_𝒩 t (pr_𝒩 x)` for
  `x ∈ V^{I₁}` and every dominant `t`.
* `Representation.coinvariantsMk_doubleCosetOperator_diagGL`: `pr_𝒩` intertwines the double-coset
  operator of `I₁ · diagGL t · I₁` with `deg(t) • ρ_𝒩 t`.
* `Representation.coe_iwahoriInvariantsToJacquetInvariants_apply` and
  `Representation.coe_iwahoriInvariantsEquivJacquetInvariants_apply`: underlying value of the map
  and equivalence on `V^{I₁}`.
* `Representation.eventually_smoothAverage_diagGL_pow_eq_zero_of_mem_coinvariantsKer`: for
  `y ∈ Coinvariants.ker (ρ.comp 𝒩.subtype)`, `e_{I₁} (ρ (diagGL (t ^ k)) y) = 0` for large `k`.
* `Representation.coinvariantsMk_smoothAverage_diagGL_eq`: `pr_𝒩 (e_{I₁} (ρ (diagGL s) v)) =
  ρ_𝒩 s (pr_𝒩 v)` whenever `pr_𝒩 v` is `𝒯₁`-invariant and `(diagGL s)⁻¹ * l₀ * diagGL s` fixes `v`
  for every lower-unitriangular `l₀ ∈ I₁`.
* `Representation.iwahoriInvariantsToJacquetInvariants_injective`,
  `Representation.iwahoriInvariantsToJacquetInvariants_surjective`, and
  `Representation.iwahoriInvariantsToJacquetInvariants_bijective`: `pr_𝒩` maps `V^{I₁}`
  bijectively onto `(V_𝒩)^{𝒯₁}`.
* `Representation.forall_uOperator_eq_smul_iff_jacquetRep_eq_smul` and
  `Representation.ne_zero_and_forall_uOperator_eq_smul_iff`: a (nonzero) vector `x ∈ V^{I₁}` is a
  joint eigenvector of the dominant `U_t` operators for `ξ` if and only if `pr_𝒩 x` is a
  (nonzero) `ξ`-eigenvector of `ρ_𝒩` on the whole torus `𝒯`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups I*, Compositio Math. **40**
  (1980), Propositions 2.4–2.5.
* Adapted from `src/Lib/LocalGL/Iwahori/` in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace Representation

section JacquetRep

variable {R K m V : Type*} [CommRing R] [Field K] [Fintype m] [LinearOrder m]
  [AddCommGroup V] [Module R V]

/-- The diagonal torus representation `ρ_𝒩` on the unnormalised Jacquet module
`V_𝒩 = Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)`. -/
noncomputable def jacquetRep (ρ : Representation R (GL m K) V) :
    Representation R (m → Kˣ)
      (Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)) where
  toFun t :=
    Coinvariants.lift (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
      ((Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)).comp
        (ρ (TauCeti.diagGL t))) fun u ↦ by
      ext v
      have hconj : (TauCeti.UpperUnitriangularGroup.diagGLConj t u : GL m K) =
          TauCeti.diagGL t * u.val * (TauCeti.diagGL t)⁻¹ :=
        TauCeti.UpperUnitriangularGroup.coe_diagGLConj_apply t u
      have hmul : TauCeti.diagGL t * u.val =
          (TauCeti.UpperUnitriangularGroup.diagGLConj t u).val * TauCeti.diagGL t := by
        rw [hconj]; group
      have hv : ρ (TauCeti.diagGL t) (ρ u.val v) =
          ρ (TauCeti.UpperUnitriangularGroup.diagGLConj t u).val (ρ (TauCeti.diagGL t) v) := by
        rw [← mul_apply_eq_comp, ← map_mul, hmul, map_mul, mul_apply_eq_comp]
      simpa only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, hv] using
        Coinvariants.mk_self_apply (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
          (TauCeti.UpperUnitriangularGroup.diagGLConj t u) (ρ (TauCeti.diagGL t) v)
  map_one' := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ y
    simp [Coinvariants.lift_mk, Module.End.one_eq_id]
  map_mul' t₁ t₂ := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ y
    simp [Coinvariants.lift_mk, map_mul, mul_apply_eq_comp]

/-- The diagonal torus action `ρ_𝒩` on a class `pr_𝒩 v` in the unnormalised Jacquet module is
`pr_𝒩 (ρ (diagGL t) v)`. -/
@[simp]
theorem jacquetRep_apply_mk (ρ : Representation R (GL m K) V) (t : m → Kˣ) (v : V) :
    ρ.jacquetRep t (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) v) =
      Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
        (ρ (TauCeti.diagGL t) v) := by
  simp [jacquetRep]

end JacquetRep

section Intertwining

variable {R K Γ₀ m V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [Fintype m] [LinearOrder m] [AddCommGroup V] [Module R V]

/-- On pro-`p` Iwahori invariants `V^{I₁}`, the projection `pr_𝒩` to the unnormalised Jacquet module
intertwines every dominant `U_t` operator with the torus action `ρ_𝒩(t)`. -/
theorem coinvariantsMk_uOperator_iwahoriOne (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {t : m → Kˣ} (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
        (ρ.uOperator _ hI (TauCeti.diagGL t) x) =
      ρ.jacquetRep t
        (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) x) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  let pr := Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
  rw [uOperator_apply, jacquetRep_apply_mk]
  refine σ.map_smoothAverage_of_forall_apply_eq hI pr fun c ↦ ?_
  obtain ⟨u, hu_ut, hu_mem, hlow⟩ :=
    𝒪.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul c.prop
  have hl_conj : (TauCeti.diagGL t)⁻¹ * (u⁻¹ * c.val) * TauCeti.diagGL t ∈ I₁ :=
    TauCeti.diagGL_inv_mul_mul_mem_map_iwahoriOne_of_isLowerTriangular 𝒪 ht
      (mul_mem (inv_mem hu_mem) c.prop) hlow
  have hfac : c.val * TauCeti.diagGL t =
      u * TauCeti.diagGL t * ((TauCeti.diagGL t)⁻¹ * (u⁻¹ * c.val) * TauCeti.diagGL t) := by
    group
  have hx_l : ρ ((TauCeti.diagGL t)⁻¹ * (u⁻¹ * c.val) * TauCeti.diagGL t) x = x := hx ⟨_, hl_conj⟩
  have hact : σ c (ρ (TauCeti.diagGL t) x) = ρ u (ρ (TauCeti.diagGL t) x) := by
    calc σ c (ρ (TauCeti.diagGL t) x)
        = ρ (c.val * TauCeti.diagGL t) x := by simp [σ, map_mul]
      _ = ρ u (ρ (TauCeti.diagGL t)
            (ρ ((TauCeti.diagGL t)⁻¹ * (u⁻¹ * c.val) * TauCeti.diagGL t) x)) := by
          rw [hfac, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
      _ = ρ u (ρ (TauCeti.diagGL t) x) := by rw [hx_l]
  rw [hact]
  exact Coinvariants.mk_self_apply (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
    ⟨u, hu_ut⟩ (ρ (TauCeti.diagGL t) x)

/-- On `V^{I₁}`, the projection `pr_𝒩` intertwines the pro-`p` Iwahori double-coset operator of
`I₁ · diagGL t · I₁` with `deg(t) • ρ_𝒩(t)`. -/
theorem coinvariantsMk_doubleCosetOperator_diagGL (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {t : m → Kˣ} (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
        (ρ.doubleCosetOperator
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K)))
          (TauCeti.diagGL t) x) =
      (∏ p : {p : m × m // p.1 < p.2},
        ((Valued.v (R := K)).valuationSubring.valuation.leAddSubgroup
          ((Valued.v (R := K)).valuationSubring.valuation
            ((t p.val.1 : K) / t p.val.2))).relIndex
          (Valued.v (R := K)).valuationSubring.toSubring.toAddSubgroup) •
        ρ.jacquetRep t
          (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) x) := by
  rw [doubleCosetOperator_diagGL_apply_eq_prod_relIndex_smul_uOperator ρ hI ht hx,
    map_nsmul, coinvariantsMk_uOperator_iwahoriOne ρ hI ht hx]

/-- The restriction of `pr_𝒩 : V →ₗ[R] V_𝒩` to pro-`p` Iwahori invariants `V^{I₁}`, landing in the
`𝒯₁`-invariants `(V_𝒩)^{𝒯₁}` where `𝒯₁ = I₁.comap diagGL`. -/
noncomputable def iwahoriInvariantsToJacquetInvariants (ρ : Representation R (GL m K) V) :
    invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) →ₗ[R]
    invariants (ρ.jacquetRep.comp
      (((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).comap
          (TauCeti.diagGL (k := K) (ι := m))).subtype)
    where
  toFun x :=
    ⟨Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) x.val, fun t ↦ by
      have hx_t : ρ (TauCeti.diagGL t.val) x.val = x.val := x.prop ⟨TauCeti.diagGL t.val, t.prop⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, jacquetRep_apply_mk, hx_t]⟩
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' r x := Subtype.ext (map_smul _ r x.val)

/-- Underlying value of `iwahoriInvariantsToJacquetInvariants`. -/
@[simp]
theorem coe_iwahoriInvariantsToJacquetInvariants_apply (ρ : Representation R (GL m K) V)
    (x : invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (ρ.iwahoriInvariantsToJacquetInvariants x :
        Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)) =
      Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) x.val := by
  simp only [iwahoriInvariantsToJacquetInvariants, LinearMap.coe_mk, AddHom.coe_mk]

end Intertwining

section Bijectivity

variable {R K Γ₀ V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V]

/-- Every element `y` of the coinvariant kernel `Coinvariants.ker (ρ.comp 𝒩.subtype)` is
eventually annihilated by `e_{I₁} ∘ ρ (diagGL (t ^ k))` for any strictly dominant `t`. -/
theorem eventually_smoothAverage_diagGL_pow_eq_zero_of_mem_coinvariantsKer
    {m : Type*} [Fintype m] [LinearOrder m] [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {t : m → Kˣ} (ht : StrictMono fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    {y : V} (hy : y ∈ Coinvariants.ker (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)) :
    ∀ᶠ k : ℕ in Filter.atTop,
      Representation.smoothAverage (σ := ρ.comp
        ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
        (ρ (TauCeti.diagGL (t ^ k)) y) = 0 := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  have ht_v : StrictMono fun i ↦ Valued.v (t i : K) := fun i j hij ↦
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).lt_iff_lt.mpr (ht hij)
  rw [Coinvariants.ker] at hy
  refine Submodule.span_induction (p := fun y _ ↦ ∀ᶠ k : ℕ in Filter.atTop,
      σ.smoothAverage hI (ρ (TauCeti.diagGL (t ^ k)) y) = 0)
    (fun z hz ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by
      filter_upwards [h₁, h₂] with k hk₁ hk₂; rw [map_add, map_add, hk₁, hk₂, add_zero])
    (fun r _ _ h₁ ↦ by
      filter_upwards [h₁] with k hk₁; rw [map_smul, map_smul, hk₁, smul_zero]) hy
  obtain ⟨⟨u, v⟩, rfl⟩ := hz
  have hu_ut := (Matrix.isUpperUnitriangular_iff _).mp
    (TauCeti.UpperUnitriangularGroup.mem_iff.mp u.prop)
  filter_upwards [(Valued.v (R := K)).eventually_map_mul_pow_le_one ht_v
    fun a b ↦ (u.val : Matrix m m K) a b] with k hk
  have hconj_mem : TauCeti.diagGL (t ^ k) * u.val * (TauCeti.diagGL (t ^ k))⁻¹ ∈ I₁ := by
    rw [TauCeti.mem_map_iwahoriOne_iff_valued]
    refine ⟨fun a b ↦ ?_, fun a b hba ↦ ?_, fun a ↦ ?_⟩
    · rcases lt_trichotomy a b with hab | rfl | hba
      · rw [TauCeti.diagGL_mul_mul_inv_apply]
        simpa only [Pi.pow_apply, Units.val_pow_eq_pow_val, inv_pow,
          Units.val_inv_eq_inv_val] using hk hab
      · rw [TauCeti.diagGL_mul_mul_inv_apply_self, hu_ut.2 a, map_one]
      · rw [TauCeti.diagGL_mul_mul_inv_apply, hu_ut.1 hba, mul_zero, zero_mul, map_zero]
        exact zero_le_one
    · rw [TauCeti.diagGL_mul_mul_inv_apply, hu_ut.1 hba, mul_zero, zero_mul, map_zero]
      exact zero_lt_one
    · rw [TauCeti.diagGL_mul_mul_inv_apply_self, hu_ut.2 a, sub_self, map_zero]
      exact zero_lt_one
  have heq : ρ (TauCeti.diagGL (t ^ k))
      ((ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) u v - v) =
      ρ (TauCeti.diagGL (t ^ k) * u.val * (TauCeti.diagGL (t ^ k))⁻¹)
        (ρ (TauCeti.diagGL (t ^ k)) v) - ρ (TauCeti.diagGL (t ^ k)) v := by
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_sub]
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]; simp [mul_assoc]
  have hdrop : σ.smoothAverage hI (ρ (TauCeti.diagGL (t ^ k) * u.val * (TauCeti.diagGL (t ^ k))⁻¹)
      (ρ (TauCeti.diagGL (t ^ k)) v)) = σ.smoothAverage hI (ρ (TauCeti.diagGL (t ^ k)) v) :=
    σ.smoothAverage_apply_apply hI ⟨_, hconj_mem⟩ _
  rw [heq, map_sub, hdrop, sub_self]

/-- **Injectivity of `pr_𝒩` on `V^{I₁}`.** For `GL_N(K)` over a valued field with a uniformizer
and multiplicatively Archimedean value group, `pr_𝒩 : V^{I₁} → (V_𝒩)^{𝒯₁}` is injective for every
smooth representation `ρ`. -/
theorem iwahoriInvariantsToJacquetInvariants_injective {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K)) :
    Function.Injective ρ.iwahoriInvariantsToJacquetInvariants := by
  obtain ⟨t, ht_strict, ht_bij⟩ :=
    exists_strictMono_iwahoriUOperatorHom_bijective ρ hI hϖ hϖ_max
  rw [injective_iff_map_eq_zero]; intro x hx
  have hker : x.val ∈ Coinvariants.ker
      (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) :=
    (Coinvariants.mk_eq_zero _).mp (congrArg Subtype.val hx)
  obtain ⟨k, hk⟩ :=
    (eventually_smoothAverage_diagGL_pow_eq_zero_of_mem_coinvariantsKer ρ hI ht_strict hker).exists
  have hUk_zero : ((ρ.iwahoriUOperatorHom hI
      ⟨TauCeti.diagGL t,
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht_strict.monotone⟩) ^ k) x = 0 := by
    apply Subtype.ext
    rw [← map_pow, coe_iwahoriUOperatorHom_apply, uOperator_apply, SubmonoidClass.coe_pow,
      ← map_pow]
    exact hk
  have hpow_inj : Function.Injective ((ρ.iwahoriUOperatorHom hI
      ⟨TauCeti.diagGL t,
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht_strict.monotone⟩) ^ k) := by
    simpa only [FunLike.coe_pow_eq_iterate] using ht_bij.1.iterate k
  exact hpow_inj (hUk_zero.trans (map_zero _).symm)

/-- If `pr_𝒩 v` is `𝒯₁`-invariant and `(diagGL s)⁻¹ * l₀ * diagGL s` fixes `v` for every
lower-unitriangular `l₀ ∈ I₁`, then `pr_𝒩 (e_{I₁} (ρ (diagGL s) v)) = ρ_𝒩 s (pr_𝒩 v)`. -/
theorem coinvariantsMk_smoothAverage_diagGL_eq {m : Type*} [Fintype m] [LinearOrder m]
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {s : m → Kˣ} {v : V}
    (hw : Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) v ∈
      invariants (ρ.jacquetRep.comp
        (((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))).comap
            (TauCeti.diagGL (k := K) (ι := m))).subtype))
    (hfix : ∀ l₀ ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)),
      (l₀ : Matrix m m K).IsLowerTriangular → (∀ i, l₀ i i = 1) →
      ρ ((TauCeti.diagGL s)⁻¹ * l₀ * TauCeti.diagGL s) v = v) :
    Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
        (Representation.smoothAverage (σ := ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI (ρ (TauCeti.diagGL s) v)) =
      ρ.jacquetRep s
        (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) v) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  let pr := Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
  have hconst (c : I₁) : pr (σ c (ρ (TauCeti.diagGL s) v)) = ρ.jacquetRep s (pr v) := by
    obtain ⟨u, δ, l₀, hu_ut, _, hδ_mem, hl₀_mem, hl₀_low, hl₀_diag, hc_eq⟩ :=
      TauCeti.exists_iwahoriOne_factor_upper_diag_lower 𝒪 c.prop
    have hfac : c.val * TauCeti.diagGL s = u * TauCeti.diagGL (s * δ) *
        ((TauCeti.diagGL s)⁻¹ * l₀ * TauCeti.diagGL s) := by
      have hcomm : TauCeti.diagGL δ * TauCeti.diagGL s = TauCeti.diagGL (s * δ) := by
        rw [← map_mul, mul_comm]
      calc c.val * TauCeti.diagGL s
          = u * (TauCeti.diagGL δ * TauCeti.diagGL s) *
              ((TauCeti.diagGL s)⁻¹ * l₀ * TauCeti.diagGL s) := by rw [hc_eq]; group
        _ = _ := by rw [hcomm]
    have hact : σ c (ρ (TauCeti.diagGL s) v) = ρ u (ρ (TauCeti.diagGL (s * δ)) v) := by
      calc σ c (ρ (TauCeti.diagGL s) v)
          = ρ (c.val * TauCeti.diagGL s) v := by simp [σ, map_mul]
        _ = ρ u (ρ (TauCeti.diagGL (s * δ))
              (ρ ((TauCeti.diagGL s)⁻¹ * l₀ * TauCeti.diagGL s) v)) := by
            rw [hfac, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
        _ = ρ u (ρ (TauCeti.diagGL (s * δ)) v) := by rw [hfix l₀ hl₀_mem hl₀_low hl₀_diag]
    have hw_fix : ρ.jacquetRep δ (pr v) = pr v := hw ⟨δ, hδ_mem⟩
    have hdrop : pr (ρ u (ρ (TauCeti.diagGL (s * δ)) v)) = pr (ρ (TauCeti.diagGL (s * δ)) v) :=
      Coinvariants.mk_self_apply (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
        ⟨u, hu_ut⟩ (ρ (TauCeti.diagGL (s * δ)) v)
    rw [hact, hdrop, ← jacquetRep_apply_mk, map_mul, mul_apply_eq_comp, hw_fix]
  have havg := σ.map_smoothAverage_of_forall_apply_eq hI pr fun c ↦ by
    rw [hconst c, ← hconst 1]; simp
  exact havg.trans (by simpa only [map_one, one_apply_eq_self] using hconst 1)

/-- **Surjectivity of `pr_𝒩` onto `(V_𝒩)^{𝒯₁}`.** For `GL_N(K)` over a valued field with a
uniformizer and multiplicatively Archimedean value group, `pr_𝒩 : V^{I₁} → (V_𝒩)^{𝒯₁}` is
surjective for every smooth representation `ρ`. -/
theorem iwahoriInvariantsToJacquetInvariants_surjective {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K)) :
    Function.Surjective ρ.iwahoriInvariantsToJacquetInvariants := by
  classical
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne (Fin N) 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  let pr := Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype)
  obtain ⟨t, ht_strict, ht_bij⟩ :=
    exists_strictMono_iwahoriUOperatorHom_bijective ρ hI hϖ hϖ_max
  intro w
  obtain ⟨v, hv⟩ := Coinvariants.mk_surjective _ w.val
  obtain ⟨k, hk⟩ := (TauCeti.eventually_diagGL_inv_pow_mul_lowerUnitriangular_mem ht_strict
    ((IsSmooth.isOpen_stabilizer v).mem_nhds (ρ.stabilizer v).one_mem)).exists
  let y : invariants σ :=
    ⟨σ.smoothAverage hI (ρ (TauCeti.diagGL (t ^ k)) v), σ.smoothAverage_apply_mem_invariants hI _⟩
  have hy_pr : pr y.val = ρ.jacquetRep (t ^ k) w.val := by
    simpa only [y, hv] using coinvariantsMk_smoothAverage_diagGL_eq ρ hI (hv.symm ▸ w.prop) hk
  obtain ⟨x, hx⟩ := (by simpa only [FunLike.coe_pow_eq_iterate] using ht_bij.2.iterate k :
    Function.Surjective ((ρ.iwahoriUOperatorHom hI
      ⟨TauCeti.diagGL t,
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht_strict.monotone⟩) ^ k)) y
  refine ⟨x, Subtype.ext ?_⟩
  have hx_eq : ρ.jacquetRep (t ^ k) (pr x.val) = ρ.jacquetRep (t ^ k) w.val := by
    rw [← hy_pr, ← hx, ← map_pow, coe_iwahoriUOperatorHom_apply]
    simpa only [SubmonoidClass.coe_pow, ← map_pow] using
      (coinvariantsMk_uOperator_iwahoriOne ρ hI
        (𝒪.valuation.monotone_pow ht_strict.monotone k) x.prop).symm
  exact (ρ.jacquetRep.apply_bijective (t ^ k)).1 hx_eq

/-- **Bijectivity of `pr_𝒩 : V^{I₁} → (V_𝒩)^{𝒯₁}`.** -/
theorem iwahoriInvariantsToJacquetInvariants_bijective {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K)) :
    Function.Bijective ρ.iwahoriInvariantsToJacquetInvariants :=
  ⟨iwahoriInvariantsToJacquetInvariants_injective ρ hI hϖ hϖ_max,
    iwahoriInvariantsToJacquetInvariants_surjective ρ hI hϖ hϖ_max⟩

/-- The canonical `R`-linear equivalence `V^{I₁} ≃ₗ[R] (V_𝒩)^{𝒯₁}` induced by `pr_𝒩`. -/
noncomputable def iwahoriInvariantsEquivJacquetInvariants {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K)) :
    invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) ≃ₗ[R]
    invariants (ρ.jacquetRep.comp
      (((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).comap
          (TauCeti.diagGL (k := K) (ι := Fin N))).subtype) :=
  LinearEquiv.ofBijective ρ.iwahoriInvariantsToJacquetInvariants
    (iwahoriInvariantsToJacquetInvariants_bijective ρ hI hϖ hϖ_max)

/-- Underlying value of `iwahoriInvariantsEquivJacquetInvariants`. -/
@[simp]
theorem coe_iwahoriInvariantsEquivJacquetInvariants_apply {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (x : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (ρ.iwahoriInvariantsEquivJacquetInvariants hI hϖ hϖ_max x :
        Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype)) =
      Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val := by
  simp only [iwahoriInvariantsEquivJacquetInvariants, LinearEquiv.ofBijective_apply,
    coe_iwahoriInvariantsToJacquetInvariants_apply]

/-- **Iwahori eigenvectors and Jacquet eigenvectors.** A vector `x ∈ V^{I₁}` satisfies
`U_t x = ξ t • x` for all dominant `t` if and only if `pr_𝒩 x` satisfies
`ρ_𝒩 t (pr_𝒩 x) = ξ t • pr_𝒩 x` for all `t : Fin N → Kˣ`. -/
theorem forall_uOperator_eq_smul_iff_jacquetRep_eq_smul {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (ξ : (Fin N → Kˣ) →* Rˣ)
    (x : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (∀ t : Fin N → Kˣ,
        (Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)) →
        ρ.uOperator _ hI (TauCeti.diagGL t) x.val = (ξ t : R) • x.val) ↔
      (∀ t : Fin N → Kˣ,
        ρ.jacquetRep t
          (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val) =
          (ξ t : R) •
            Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype)
              x.val) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let pr := Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype)
  have hinj := iwahoriInvariantsToJacquetInvariants_injective ρ hI hϖ hϖ_max
  obtain ⟨s, hs_strict, _⟩ := exists_strictMono_iwahoriUOperatorHom_bijective ρ hI hϖ hϖ_max
  have hs_strict_v : StrictMono fun i ↦ Valued.v (s i : K) := fun i j hij ↦
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).lt_iff_lt.mpr (hs_strict hij)
  refine ⟨fun hU t ↦ ?_, fun hJ t ht ↦ ?_⟩
  · obtain ⟨k, hk⟩ :=
      (Valuation.eventually_pow_mul_mem_dominantTorus (Valued.v (R := K)) hs_strict_v t).exists
    have hsk_mono := 𝒪.valuation.monotone_pow hs_strict.monotone k
    have hskt_mono : Monotone fun i ↦ 𝒪.valuation ((s ^ k * t) i : K) := fun i j hij ↦
      (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).le_iff_le.mp
        ((TauCeti.mem_dominantTorus_iff (Fin N) (Valued.v (R := K))).mp hk hij)
    have h1 : ρ.jacquetRep (s ^ k) (pr x.val) = (ξ (s ^ k) : R) • pr x.val := by
      rw [← coinvariantsMk_uOperator_iwahoriOne ρ hI hsk_mono x.prop,
        hU (s ^ k) hsk_mono, map_smul]
    have h2 : ρ.jacquetRep (s ^ k * t) (pr x.val) =
        (ξ (s ^ k * t) : R) • pr x.val := by
      rw [← coinvariantsMk_uOperator_iwahoriOne ρ hI hskt_mono x.prop,
        hU (s ^ k * t) hskt_mono, map_smul]
    have hcancel : (ξ (s ^ k) : R) • ρ.jacquetRep t (pr x.val) =
        (ξ (s ^ k) : R) • ((ξ t : R) • pr x.val) := by
      rw [← map_smul, ← h1, ← mul_apply_eq_comp, ← map_mul, mul_comm t (s ^ k), h2,
        map_mul, Units.val_mul, mul_smul]
    have hinv := congrArg (((ξ (s ^ k))⁻¹ : Rˣ) • ·) hcancel
    simpa only [← Units.smul_def, inv_smul_smul] using hinv
  · let lhs : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) 𝒪).map
        (GeneralLinearGroup.map (algebraMap 𝒪 K))).subtype) :=
      ⟨ρ.uOperator _ hI (TauCeti.diagGL t) x.val, ρ.uOperator_apply_mem_invariants _ hI _ _⟩
    let rhs : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) 𝒪).map
        (GeneralLinearGroup.map (algebraMap 𝒪 K))).subtype) :=
      (ξ t : R) • x
    have heq : lhs = rhs := hinj (Subtype.ext (by
      rw [coe_iwahoriInvariantsToJacquetInvariants_apply,
        coe_iwahoriInvariantsToJacquetInvariants_apply]
      exact (coinvariantsMk_uOperator_iwahoriOne ρ hI ht x.prop).trans
        ((hJ t).trans (map_smul pr (ξ t : R) x.val).symm)))
    exact congrArg Subtype.val heq

/-- **Nonzero Iwahori eigenvectors and nonzero Jacquet eigenvectors.** A vector `x ∈ V^{I₁}` is
nonzero and satisfies `U_t x = ξ t • x` for all dominant `t` if and only if `pr_𝒩 x` is nonzero and
satisfies `ρ_𝒩 t (pr_𝒩 x) = ξ t • pr_𝒩 x` for all `t : Fin N → Kˣ`. -/
theorem ne_zero_and_forall_uOperator_eq_smul_iff {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (ξ : (Fin N → Kˣ) →* Rˣ)
    (x : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (x.val ≠ 0 ∧ ∀ t : Fin N → Kˣ,
        (Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)) →
        ρ.uOperator _ hI (TauCeti.diagGL t) x.val = (ξ t : R) • x.val) ↔
      (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val ≠ 0 ∧
        ∀ t : Fin N → Kˣ,
          ρ.jacquetRep t
            (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val) =
            (ξ t : R) •
              Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype)
                x.val) := by
  have hne : x.val ≠ 0 ↔
      Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val ≠ 0 := by
    have hinj := iwahoriInvariantsToJacquetInvariants_injective ρ hI hϖ hϖ_max
    rw [not_iff_not]
    constructor
    · intro hx; rw [hx, map_zero]
    · intro hpr
      exact congrArg Subtype.val (hinj (a₁ := x) (a₂ := 0) (Subtype.ext (by simpa using hpr)))
  exact and_congr hne (forall_uOperator_eq_smul_iff_jacquetRep_eq_smul ρ hI hϖ hϖ_max ξ x)

end Bijectivity

end Representation
