/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Immersion
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Tangent.Power
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.FiberProduct

/-!
# Analytic families and jets on group schemes

Let `A` be a monoid or group scheme over `Spec k`, and let `𝕜` be a nontrivially normed `k`-algebra
field. Pointwise multiplication, inversion, division and integer powers preserve analyticity of
families of `𝕜`-points of `A` and act compatibly on their jets over the dual numbers `𝕜[ε]`.

Over any commutative `k`-algebra `R` and `R`-module `M`, a `(TrivSqZeroExt R M)`-point of a group
scheme `A` over `Spec k` that reduces to the identity modulo `M` and has trivial `n`-th power is
itself the identity whenever `(n : R)` is a unit
(`TauCeti.SchemePointTopology.eq_one_of_mapAlgHom_fstHom_eq_one_of_zpow_eq_one`). This is proved
by base-changing `A` to `Spec R` and applying the scaling law for powers on split square-zero
thickenings (`TauCeti.GroupScheme.eq_one_of_zpow_eq_one_of_tangentTestReduction_comp_eq_one`),
with no smoothness assumption on `A`.

Combining jet functoriality with this cancellation yields the group-scheme criterion for
first-order constancy: for a commutative group scheme `A` over `Spec k`, a family `φ` analytic at
`w`, and an integer (or natural number) `n` with `(n : 𝕜) ≠ 0`, `z ↦ φ z ^ n` is constant to first
order at `w` in the direction `v` if and only if `φ` is
(`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.isFirstOrderConstAt_zpow_iff`), and `z ↦ φ z ^ n`
is an analytic immersion at `w` if and only if `φ` is
(`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.isAnalyticImmersionAt_zpow_iff`). At the identity
point `φ w = 1`, commutativity is not needed.

## Main results

* `TauCeti.SchemePointTopology.eq_one_of_mapAlgHom_fstHom_eq_one_of_zpow_eq_one`: a first-order
  point at the identity of a group scheme over `Spec k` with trivial `n`-th power is `1` when
  `IsUnit (n : R)`.
* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.mul`, `.inv`, `.div`, `.pow`, `.zpow`: group
  operations preserve analyticity of families of points.
* `TauCeti.SchemePointTopology.IsJet.mul`, `.inv`, `.div`, `.pow`, `.zpow`: group operations act
  pointwise on jets of analytic families.
* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.isFirstOrderConstAt_of_zpow_of_apply_eq_one`:
  cancellation of powers for first-order constancy at the identity of any group scheme.
* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.isFirstOrderConstAt_of_zpow`,
  `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.isFirstOrderConstAt_zpow_iff`,
  `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.isFirstOrderConstAt_pow_iff`: cancellation of
  powers for first-order constancy on a commutative group scheme.
* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.isAnalyticImmersionAt_zpow_iff`,
  `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.isAnalyticImmersionAt_pow_iff`: passing to the
  `n`-th power preserves and reflects analytic immersions when `(n : 𝕜) ≠ 0`.

## References

* [Stacks Project, Tag 0BF5](https://stacks.math.columbia.edu/tag/0BF5), for the action of powers
  on first-order infinitesimal points of a group scheme without smoothness.
* Compare `New.HolomorphicAt.isFirstOrderConst_of_nsmul`
  (`Lib/Shimura/Uniformisation/HolomorphicFamilies`, in the folder `grh` of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
  Copyright 2026 Anthropic, PBC), where smoothness of the commutative group scheme is assumed.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonObj TrivSqZeroExt
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme

open scoped DualNumber

universe u

namespace TauCeti.SchemePointTopology

section FirstOrderCancellation

variable {k R M : Type u} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [Module k M] [IsScalarTower k R M]

/-- **First-order power cancellation for points of a group scheme.** Let `A` be a group scheme over
`Spec k`, `R` a commutative `k`-algebra and `M` an `R`-module. Any `(TrivSqZeroExt R M)`-point `x`
of `A` that reduces to `1` along `fstHom k R M` and satisfies `x ^ n = 1` is itself `1`, whenever
`(n : R)` is a unit. No smoothness or commutativity assumption on `A` is required. -/
theorem eq_one_of_mapAlgHom_fstHom_eq_one_of_zpow_eq_one
    {A : Over (Spec (.of k))} [GrpObj A] {x : Points (R := TrivSqZeroExt R M) A.hom}
    (hx : mapAlgHom (fstHom k R M) x = 1) {n : ℤ} (hn : IsUnit (n : R)) (hxn : x ^ n = 1) :
    x = 1 := by
  let s : Spec (.of R) ⟶ Spec (.of k) := Spec.algebraMap k R
  let e : (Over.map s).obj (tangentTest R M) ≅
      Over.mk (Spec.algebraMap k (TrivSqZeroExt R M)) :=
    Over.isoMk (Iso.refl _) (by
      simp only [Over.map_obj_hom, tangentTest, Over.mk_hom, Iso.refl_hom, Category.id_comp, s,
        Spec.algebraMap, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext
        (IsScalarTower.algebraMap_eq k R (TrivSqZeroExt R M)).symm))
  let Φ : (tangentTest R M ⟶ ((Over.pullback s).mapGrp.obj (Grp.mk A)).X) ≃*
      Points (R := TrivSqZeroExt R M) A.hom :=
    ((baseChangePointMulEquiv s (Grp.mk A) (tangentTest R M)).trans
      (((yonedaGrpObj A).mapIso e.symm.op).groupIsoToMulEquiv)).trans
      (overHomMulEquiv (TrivSqZeroExt R M) A)
  set y : tangentTest R M ⟶ ((Over.pullback s).mapGrp.obj (Grp.mk A)).X := Φ.symm x
  have hred : tangentTestReduction R M ≫ y = 1 := by
    apply (baseChangePointMulEquiv s (Grp.mk A) (Over.mk (𝟙 (Spec (.of R))))).injective
    rw [map_one]
    apply Over.OverMorphism.ext
    have hfst := congrArg Subtype.val ((Φ.apply_symm_apply x).symm ▸ hx)
    rw [mapAlgHom_val, one_val] at hfst
    have hΦ : (Φ y).val = (baseChangePointMulEquiv s (Grp.mk A) (tangentTest R M) y).left := by
      change (overHomMulEquiv (TrivSqZeroExt R M) A
        (e.inv ≫ baseChangePointMulEquiv s (Grp.mk A) (tangentTest R M) y)).val = _
      rw [coe_overHomMulEquiv, overHomEquiv_apply_val]
      simp [e]
    have h1 : (baseChangePointMulEquiv s (Grp.mk A) (Over.mk (𝟙 (Spec (.of R))))
        (tangentTestReduction R M ≫ y)).left =
        (tangentTestReduction R M).left ≫ (Φ y).val := by
      rw [baseChangePointMulEquiv_apply_left, hΦ, baseChangePointMulEquiv_apply_left]
      exact Category.assoc (tangentTestReduction R M).left y.left (pullback.fst A.hom s)
    rw [h1, tangentTestReduction_left]
    change Spec.map (CommRingCat.ofHom (fstHom k R M).toRingHom) ≫ (Φ y).val = _
    rw [hfst]
    simp [Hom.one_def, s, Over.map_obj_hom]
  have hyn : y ^ n = 1 := Φ.injective (by rw [map_zpow, Φ.apply_symm_apply, hxn, map_one])
  have hy1 : y = 1 :=
    eq_one_of_zpow_eq_one_of_tangentTestReduction_comp_eq_one y hred hn hyn
  calc
    x = Φ y := (Φ.apply_symm_apply x).symm
    _ = 1 := by rw [hy1, map_one]

/-- Natural-power form of `eq_one_of_mapAlgHom_fstHom_eq_one_of_zpow_eq_one`. -/
theorem eq_one_of_mapAlgHom_fstHom_eq_one_of_pow_eq_one
    {A : Over (Spec (.of k))} [GrpObj A] {x : Points (R := TrivSqZeroExt R M) A.hom}
    (hx : mapAlgHom (fstHom k R M) x = 1) {n : ℕ} (hn : IsUnit (n : R)) (hxn : x ^ n = 1) :
    x = 1 :=
  eq_one_of_mapAlgHom_fstHom_eq_one_of_zpow_eq_one hx (n := (n : ℤ))
    (by simpa using hn) (by simpa using hxn)

end FirstOrderCancellation

section AnalyticOperations

variable {k 𝕜 : Type u} [CommRing k] [NontriviallyNormedField 𝕜] [Algebra k 𝕜]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] {w v : P}

section Pair

variable {A : Over (Spec (.of k))}

/-- Pairing two `R`-points of `A` into the fibre product `A ×_{Spec k} A`. -/
private noncomputable def pairPoints {R : Type u} [CommRing R] [Algebra k R]
    (a b : Points (R := R) A.hom) :
    Points (R := R) (pullback.fst A.hom A.hom ≫ A.hom) :=
  ⟨pullback.lift a.val b.val (a.property.trans b.property.symm), by simp [a.property]⟩

@[simp]
private theorem map_fst_pairPoints {R : Type u} [CommRing R] [Algebra k R]
    (a b : Points (R := R) A.hom) :
    map (pullback.fst A.hom A.hom) rfl (pairPoints a b) = a :=
  Subtype.ext (by simp [pairPoints])

@[simp]
private theorem map_snd_pairPoints {R : Type u} [CommRing R] [Algebra k R]
    (a b : Points (R := R) A.hom) :
    map (pullback.snd A.hom A.hom) pullback.condition.symm (pairPoints a b) = b :=
  Subtype.ext (by simp [pairPoints])

end Pair

section Monoid

variable {A : Over (Spec (.of k))} [MonObj A]
  {φ ψ : P → Points (R := 𝕜) A.hom} {x y : Points (R := 𝕜[ε]) A.hom}

private theorem mul_eq_map_pairPoints {R : Type u} [CommRing R] [Algebra k R]
    (a b : Points (R := R) A.hom) :
    a * b = map μ[A].left (by simp [Over.w]) (pairPoints a b) :=
  Subtype.ext (by simp [mul_val, pairPoints])

/-- **Pointwise multiplication preserves analyticity** of families of points of a monoid scheme. -/
theorem IsAnalyticFamilyAt.mul (hφ : IsAnalyticFamilyAt φ w) (hψ : IsAnalyticFamilyAt ψ w) :
    IsAnalyticFamilyAt (fun z ↦ φ z * ψ z) w := by
  have hpair : IsAnalyticFamilyAt (fun z ↦ pairPoints (φ z) (ψ z)) w :=
    (isAnalyticFamilyAt_iff_of_isPullback (IsPullback.of_hasPullback A.hom A.hom)
      rfl pullback.condition.symm).2 (by simpa using ⟨hφ, hψ⟩)
  simpa only [mul_eq_map_pairPoints] using hpair.map μ[A].left (by simp [Over.w])

/-- **Pointwise natural powers preserve analyticity** of families of points of a monoid scheme. -/
theorem IsAnalyticFamilyAt.pow (hφ : IsAnalyticFamilyAt φ w) (n : ℕ) :
    IsAnalyticFamilyAt (fun z ↦ φ z ^ n) w := by
  induction n with
  | zero => simpa using isAnalyticFamilyAt_const (P := P) (w := w) (1 : Points (R := 𝕜) A.hom)
  | succ n ih => simpa only [pow_succ] using ih.mul hφ

/-- **Product rule for jets**: for families `φ` and `ψ` analytic at `w` with jets `x` and `y`,
the jet of `φ * ψ` is `x * y`. -/
theorem IsJet.mul (hφ : IsAnalyticFamilyAt φ w) (hψ : IsAnalyticFamilyAt ψ w)
    (hx : IsJet φ w v x) (hy : IsJet ψ w v y) :
    IsJet (fun z ↦ φ z * ψ z) w v (x * y) := by
  have hpair : IsAnalyticFamilyAt (fun z ↦ pairPoints (φ z) (ψ z)) w :=
    (isAnalyticFamilyAt_iff_of_isPullback (IsPullback.of_hasPullback A.hom A.hom)
      rfl pullback.condition.symm).2 (by simpa using ⟨hφ, hψ⟩)
  obtain ⟨q, hq⟩ := hpair.exists_isJet v
  have hq₁ : SchemePointTopology.map (pullback.fst A.hom A.hom) rfl q = x :=
    IsJet.unique (by simpa using hq.map (pullback.fst A.hom A.hom) rfl) hx
  have hq₂ : SchemePointTopology.map (pullback.snd A.hom A.hom) pullback.condition.symm q = y :=
    IsJet.unique (by simpa using hq.map (pullback.snd A.hom A.hom) pullback.condition.symm) hy
  have hq_eq : q = pairPoints x y := by
    refine Subtype.ext (pullback.hom_ext ?_ ?_)
    · simpa [pairPoints] using congrArg Subtype.val hq₁
    · simpa [pairPoints] using congrArg Subtype.val hq₂
  simpa only [mul_eq_map_pairPoints, ← hq_eq] using hq.map μ[A].left (by simp [Over.w])

/-- **Power rule for jets**: for a family `φ` analytic at `w` with jet `x`, the jet of `z ↦ φ z ^ n`
is `x ^ n`. -/
theorem IsJet.pow (hφ : IsAnalyticFamilyAt φ w) (hx : IsJet φ w v x) (n : ℕ) :
    IsJet (fun z ↦ φ z ^ n) w v (x ^ n) := by
  induction n with
  | zero => simpa using isJet_const (w := w) (v := v) (1 : Points (R := 𝕜) A.hom)
  | succ n ih => simpa only [pow_succ] using ih.mul (hφ.pow n) hφ hx

/-- Pointwise multiplication preserves constancy to first order for analytic families. -/
theorem IsFirstOrderConstAt.mul (hφ : IsAnalyticFamilyAt φ w) (hψ : IsAnalyticFamilyAt ψ w)
    (hφc : IsFirstOrderConstAt φ w v) (hψc : IsFirstOrderConstAt ψ w v) :
    IsFirstOrderConstAt (fun z ↦ φ z * ψ z) w v := by
  have h := (isFirstOrderConstAt_iff_isJet.1 hφc).mul hφ hψ (isFirstOrderConstAt_iff_isJet.1 hψc)
  rw [← mapAlgHomMonoidHom_apply, ← mapAlgHomMonoidHom_apply, ← map_mul,
    mapAlgHomMonoidHom_apply] at h
  exact isFirstOrderConstAt_iff_isJet.2 h

/-- Taking a natural power preserves constancy to first order for an analytic family. -/
theorem IsFirstOrderConstAt.pow (hφ : IsAnalyticFamilyAt φ w)
    (hφc : IsFirstOrderConstAt φ w v) (n : ℕ) :
    IsFirstOrderConstAt (fun z ↦ φ z ^ n) w v := by
  have h := (isFirstOrderConstAt_iff_isJet.1 hφc).pow hφ n
  rw [← mapAlgHomMonoidHom_apply, ← map_pow, mapAlgHomMonoidHom_apply] at h
  exact isFirstOrderConstAt_iff_isJet.2 h

end Monoid

section Group

variable {A : Over (Spec (.of k))} [GrpObj A]
  {φ ψ : P → Points (R := 𝕜) A.hom} {x y : Points (R := 𝕜[ε]) A.hom}

/-- **Pointwise inversion preserves analyticity** of families of points of a group scheme. -/
theorem IsAnalyticFamilyAt.inv (hφ : IsAnalyticFamilyAt φ w) :
    IsAnalyticFamilyAt (fun z ↦ (φ z)⁻¹) w := by
  simpa only [inv_eq_map_inv] using hφ.map ι[A].left (Over.w ι[A])

/-- **Pointwise division preserves analyticity** of families of points of a group scheme. -/
theorem IsAnalyticFamilyAt.div (hφ : IsAnalyticFamilyAt φ w) (hψ : IsAnalyticFamilyAt ψ w) :
    IsAnalyticFamilyAt (fun z ↦ φ z / ψ z) w := by
  simpa only [div_eq_mul_inv] using hφ.mul hψ.inv

/-- **Pointwise integer powers preserve analyticity** of families of points of a group scheme. -/
theorem IsAnalyticFamilyAt.zpow (hφ : IsAnalyticFamilyAt φ w) (n : ℤ) :
    IsAnalyticFamilyAt (fun z ↦ φ z ^ n) w := by
  cases n with
  | ofNat n => simpa using hφ.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hφ.pow (n + 1)).inv

/-- **Inversion rule for jets**: the jet of `z ↦ (φ z)⁻¹` is `x⁻¹`. -/
theorem IsJet.inv (hx : IsJet φ w v x) : IsJet (fun z ↦ (φ z)⁻¹) w v x⁻¹ := by
  simpa only [inv_eq_map_inv] using hx.map ι[A].left (Over.w ι[A])

/-- **Division rule for jets**: for analytic families `φ` and `ψ` with jets `x` and `y`, the jet
of `φ / ψ` is `x / y`. -/
theorem IsJet.div (hφ : IsAnalyticFamilyAt φ w) (hψ : IsAnalyticFamilyAt ψ w)
    (hx : IsJet φ w v x) (hy : IsJet ψ w v y) :
    IsJet (fun z ↦ φ z / ψ z) w v (x / y) := by
  simpa only [div_eq_mul_inv] using hx.mul hφ hψ.inv hy.inv

/-- **Integer-power rule for jets**: for a family `φ` analytic at `w` with jet `x`, the jet of
`z ↦ φ z ^ n` is `x ^ n`. -/
theorem IsJet.zpow (hφ : IsAnalyticFamilyAt φ w) (hx : IsJet φ w v x) (n : ℤ) :
    IsJet (fun z ↦ φ z ^ n) w v (x ^ n) := by
  cases n with
  | ofNat n => simpa using hx.pow hφ n
  | negSucc n => simpa only [zpow_negSucc] using (hx.pow hφ (n + 1)).inv

/-- Pointwise inversion preserves constancy to first order. -/
theorem IsFirstOrderConstAt.inv (hφc : IsFirstOrderConstAt φ w v) :
    IsFirstOrderConstAt (fun z ↦ (φ z)⁻¹) w v := by
  have h := (isFirstOrderConstAt_iff_isJet.1 hφc).inv
  rw [← mapAlgHomMonoidHom_apply, ← map_inv, mapAlgHomMonoidHom_apply] at h
  exact isFirstOrderConstAt_iff_isJet.2 h

/-- Pointwise inversion preserves and reflects constancy to first order. -/
@[simp]
theorem isFirstOrderConstAt_inv_iff :
    IsFirstOrderConstAt (fun z ↦ (φ z)⁻¹) w v ↔ IsFirstOrderConstAt φ w v :=
  ⟨fun h ↦ by simpa using h.inv, IsFirstOrderConstAt.inv⟩

/-- Pointwise division preserves constancy to first order for analytic families. -/
theorem IsFirstOrderConstAt.div (hφ : IsAnalyticFamilyAt φ w) (hψ : IsAnalyticFamilyAt ψ w)
    (hφc : IsFirstOrderConstAt φ w v) (hψc : IsFirstOrderConstAt ψ w v) :
    IsFirstOrderConstAt (fun z ↦ φ z / ψ z) w v := by
  simpa only [div_eq_mul_inv] using hφc.mul hφ hψ.inv hψc.inv

/-- Taking an integer power preserves constancy to first order for an analytic family. -/
theorem IsFirstOrderConstAt.zpow (hφ : IsAnalyticFamilyAt φ w)
    (hφc : IsFirstOrderConstAt φ w v) (n : ℤ) :
    IsFirstOrderConstAt (fun z ↦ φ z ^ n) w v := by
  have h := (isFirstOrderConstAt_iff_isJet.1 hφc).zpow hφ n
  rw [← mapAlgHomMonoidHom_apply, ← map_zpow, mapAlgHomMonoidHom_apply] at h
  exact isFirstOrderConstAt_iff_isJet.2 h

/-- **Power cancellation at the identity of any group scheme.** If `φ` is analytic at `w` with
`φ w = 1`, `(n : 𝕜) ≠ 0`, and `z ↦ φ z ^ n` is constant to first order at `w` in the direction `v`,
then `φ` is constant to first order at `w` in the direction `v`. -/
theorem IsAnalyticFamilyAt.isFirstOrderConstAt_of_zpow_of_apply_eq_one
    (hφ : IsAnalyticFamilyAt φ w) (hw : φ w = 1) {n : ℤ} (hn : (n : 𝕜) ≠ 0)
    (hc : IsFirstOrderConstAt (fun z ↦ φ z ^ n) w v) : IsFirstOrderConstAt φ w v := by
  obtain ⟨x, hx⟩ := hφ.exists_isJet v
  have hxn : x ^ n = 1 := by
    have h := (hx.zpow hφ n).unique (isFirstOrderConstAt_iff_isJet.1 hc)
    simpa [hw] using h
  have hx1 : x = 1 :=
    eq_one_of_mapAlgHom_fstHom_eq_one_of_zpow_eq_one (hx.mapAlgHom_fstHom.trans hw) hn.isUnit hxn
  exact isFirstOrderConstAt_iff_isJet.2 (by simpa [hw, hx1] using hx)

/-- Natural-power form of `IsAnalyticFamilyAt.isFirstOrderConstAt_of_zpow_of_apply_eq_one`. -/
theorem IsAnalyticFamilyAt.isFirstOrderConstAt_of_pow_of_apply_eq_one
    (hφ : IsAnalyticFamilyAt φ w) (hw : φ w = 1) {n : ℕ} (hn : (n : 𝕜) ≠ 0)
    (hc : IsFirstOrderConstAt (fun z ↦ φ z ^ n) w v) : IsFirstOrderConstAt φ w v :=
  hφ.isFirstOrderConstAt_of_zpow_of_apply_eq_one hw (n := (n : ℤ)) (by simpa using hn)
    (by simpa using hc)

end Group

section CommGroup

variable {A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]
  {φ : P → Points (R := 𝕜) A.hom}

/-- **Power cancellation on a commutative group scheme.** Let `A` be a commutative group scheme
over `Spec k`, `φ` a family of `𝕜`-points analytic at `w`, and `n : ℤ` with `(n : 𝕜) ≠ 0`. If
`z ↦ φ z ^ n` is constant to first order at `w` in the direction `v`, then so is `φ`. -/
theorem IsAnalyticFamilyAt.isFirstOrderConstAt_of_zpow (hφ : IsAnalyticFamilyAt φ w)
    {n : ℤ} (hn : (n : 𝕜) ≠ 0) (hc : IsFirstOrderConstAt (fun z ↦ φ z ^ n) w v) :
    IsFirstOrderConstAt φ w v := by
  obtain ⟨x, hx⟩ := hφ.exists_isJet v
  set x₀ : Points (R := 𝕜[ε]) A.hom := mapAlgHom (inlAlgHom k 𝕜 𝕜) (φ w)
  have hpow : x ^ n = x₀ ^ n := by
    have h := (hx.zpow hφ n).unique (isFirstOrderConstAt_iff_isJet.1 hc)
    rwa [← mapAlgHomMonoidHom_apply, map_zpow, mapAlgHomMonoidHom_apply] at h
  have hred : mapAlgHom (fstHom k 𝕜 𝕜) (x * x₀⁻¹) = 1 := by
    rw [← mapAlgHomMonoidHom_apply, map_mul, map_inv, mapAlgHomMonoidHom_apply,
      mapAlgHomMonoidHom_apply, hx.mapAlgHom_fstHom]
    have hx₀ : mapAlgHom (fstHom k 𝕜 𝕜) x₀ = φ w := by
      have hid : (fstHom k 𝕜 𝕜).comp (inlAlgHom k 𝕜 𝕜) = AlgHom.id k 𝕜 := by
        ext a; simp
      rw [← mapAlgHomMonoidHom_apply]
      dsimp only [x₀]
      rw [← mapAlgHomMonoidHom_apply, ← MonoidHom.comp_apply, ← mapAlgHomMonoidHom_comp, hid,
        mapAlgHomMonoidHom_id, MonoidHom.id_apply]
    rw [hx₀, mul_inv_cancel]
  have hdiff : (x * x₀⁻¹) ^ n = 1 := by
    rw [mul_zpow, inv_zpow, hpow, mul_inv_cancel]
  have h1 : x * x₀⁻¹ = 1 :=
    eq_one_of_mapAlgHom_fstHom_eq_one_of_zpow_eq_one hred hn.isUnit hdiff
  rw [isFirstOrderConstAt_iff_isJet]
  rwa [mul_inv_eq_one.mp h1] at hx

/-- On a commutative group scheme, for an analytic family `φ` and an integer `n` with `(n : 𝕜) ≠ 0`,
`z ↦ φ z ^ n` is constant to first order at `w` in the direction `v` if and only if `φ` is. -/
theorem IsAnalyticFamilyAt.isFirstOrderConstAt_zpow_iff (hφ : IsAnalyticFamilyAt φ w)
    {n : ℤ} (hn : (n : 𝕜) ≠ 0) :
    IsFirstOrderConstAt (fun z ↦ φ z ^ n) w v ↔ IsFirstOrderConstAt φ w v :=
  ⟨hφ.isFirstOrderConstAt_of_zpow hn, fun hc ↦ hc.zpow hφ n⟩

/-- Natural-power form of `IsAnalyticFamilyAt.isFirstOrderConstAt_of_zpow`. -/
theorem IsAnalyticFamilyAt.isFirstOrderConstAt_of_pow (hφ : IsAnalyticFamilyAt φ w)
    {n : ℕ} (hn : (n : 𝕜) ≠ 0) (hc : IsFirstOrderConstAt (fun z ↦ φ z ^ n) w v) :
    IsFirstOrderConstAt φ w v :=
  hφ.isFirstOrderConstAt_of_zpow (n := (n : ℤ)) (by simpa using hn) (by simpa using hc)

/-- Natural-power form of `IsAnalyticFamilyAt.isFirstOrderConstAt_zpow_iff`. -/
theorem IsAnalyticFamilyAt.isFirstOrderConstAt_pow_iff (hφ : IsAnalyticFamilyAt φ w)
    {n : ℕ} (hn : (n : 𝕜) ≠ 0) :
    IsFirstOrderConstAt (fun z ↦ φ z ^ n) w v ↔ IsFirstOrderConstAt φ w v :=
  ⟨hφ.isFirstOrderConstAt_of_pow hn, fun hc ↦ hc.pow hφ n⟩

/-- On a commutative group scheme, for an analytic family `φ` and an integer `n` with `(n : 𝕜) ≠ 0`,
`z ↦ φ z ^ n` is an analytic immersion at `w` if and only if `φ` is. -/
theorem IsAnalyticFamilyAt.isAnalyticImmersionAt_zpow_iff (hφ : IsAnalyticFamilyAt φ w)
    {n : ℤ} (hn : (n : 𝕜) ≠ 0) :
    IsAnalyticImmersionAt (fun z ↦ φ z ^ n) w ↔ IsAnalyticImmersionAt φ w := by
  simp only [isAnalyticImmersionAt_iff, hφ, hφ.zpow n, true_and,
    hφ.isFirstOrderConstAt_zpow_iff hn]

/-- Natural-power form of `IsAnalyticFamilyAt.isAnalyticImmersionAt_zpow_iff`. -/
theorem IsAnalyticFamilyAt.isAnalyticImmersionAt_pow_iff (hφ : IsAnalyticFamilyAt φ w)
    {n : ℕ} (hn : (n : 𝕜) ≠ 0) :
    IsAnalyticImmersionAt (fun z ↦ φ z ^ n) w ↔ IsAnalyticImmersionAt φ w :=
  hφ.isAnalyticImmersionAt_zpow_iff (n := (n : ℤ)) (by simpa using hn)

end CommGroup

end AnalyticOperations

end TauCeti.SchemePointTopology
