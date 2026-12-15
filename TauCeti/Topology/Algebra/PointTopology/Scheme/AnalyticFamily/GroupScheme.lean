/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Immersion
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.FiberProduct
import TauCeti.Topology.Algebra.PointTopology.Scheme.Group.FirstOrder
import TauCeti.Topology.Algebra.PointTopology.Scheme.TopologicalGroup

/-!
# Analytic families and jets on group schemes

Let `A` be a monoid or group scheme over `Spec k`, and let `𝕜` be a nontrivially normed `k`-algebra
field. Pointwise multiplication, inversion, division and integer powers preserve analyticity of
families of `𝕜`-points of `A` and act compatibly on their jets over the dual numbers `𝕜[ε]`.

Combining jet functoriality with first-order power cancellation on group schemes
(`TauCeti.SchemePointTopology.eq_one_of_mapAlgHom_fstHom_eq_one_of_zpow_eq_one`, proved without
smoothness via [Stacks Project, Tag 0BF5](https://stacks.math.columbia.edu/tag/0BF5)) yields the
group-scheme criterion for first-order constancy: for a commutative group scheme `A` over `Spec k`,
a family `φ` analytic at `w`, and an integer (or natural number) `n` with `(n : 𝕜) ≠ 0`,
`z ↦ φ z ^ n` is constant to first order at `w` in the direction `v` if and only if `φ` is
(`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.isFirstOrderConstAt_zpow_iff`), and `z ↦ φ z ^ n`
is an analytic immersion at `w` if and only if `φ` is
(`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.isAnalyticImmersionAt_zpow_iff`). At the identity
point `φ w = 1`, commutativity is not needed.

## Main results

* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.mul`, `.inv`, `.div`, `.pow`, `.zpow`: group
  operations preserve analyticity of families of points.
* `TauCeti.SchemePointTopology.IsJet.mul`, `.inv`, `.div`, `.pow`, `.zpow`: group operations act
  pointwise on jets of analytic families.
* `TauCeti.SchemePointTopology.IsFirstOrderConstAt.mul`, `.pow`, `.inv`, `.div`, `.zpow`: group
  operations preserve constancy to first order.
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

open scoped DualNumber

universe u

namespace TauCeti.SchemePointTopology

variable {k 𝕜 : Type u} [CommRing k] [NontriviallyNormedField 𝕜] [Algebra k 𝕜]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] {w v : P}

section Monoid

variable {A : Over (Spec (.of k))} [MonObj A]
  {φ ψ : P → Points (R := 𝕜) A.hom} {x y : Points (R := 𝕜[ε]) A.hom}

omit [MonObj A] in
/-- Pairing two analytic families of `𝕜`-points of `A` gives an analytic family of `𝕜`-points of
the fibre product `A ×_{Spec k} A`. -/
private theorem IsAnalyticFamilyAt.pair (hφ : IsAnalyticFamilyAt φ w)
    (hψ : IsAnalyticFamilyAt ψ w) :
    IsAnalyticFamilyAt (fun z ↦
      (pointsProdEquivOfIsPullback (IsPullback.of_hasPullback A.hom A.hom)
        (Over.tensorObj_hom A A).symm).symm (φ z, ψ z)) w :=
  (isAnalyticFamilyAt_iff_of_isPullback (IsPullback.of_hasPullback A.hom A.hom)
    (Over.tensorObj_hom A A).symm
    (pullback.condition.symm.trans (Over.tensorObj_hom A A).symm)).2
    (by simpa using ⟨hφ, hψ⟩)

/-- **Pointwise multiplication preserves analyticity** of families of points of a monoid scheme. -/
theorem IsAnalyticFamilyAt.mul (hφ : IsAnalyticFamilyAt φ w) (hψ : IsAnalyticFamilyAt ψ w) :
    IsAnalyticFamilyAt (fun z ↦ φ z * ψ z) w := by
  simpa only [mul_eq_map_mul] using (hφ.pair hψ).map μ[A].left (Over.w μ[A])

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
  obtain ⟨q, hq⟩ := (hφ.pair hψ).exists_isJet v
  have hq₁ : SchemePointTopology.map (pullback.fst A.hom A.hom)
      (Over.tensorObj_hom A A).symm q = x :=
    IsJet.unique (by simpa using hq.map (pullback.fst A.hom A.hom) (Over.tensorObj_hom A A).symm) hx
  have hq₂ : SchemePointTopology.map (pullback.snd A.hom A.hom)
      (pullback.condition.symm.trans (Over.tensorObj_hom A A).symm) q = y :=
    IsJet.unique (by
      simpa using hq.map (pullback.snd A.hom A.hom)
        (pullback.condition.symm.trans (Over.tensorObj_hom A A).symm)) hy
  have hq_eq : (pointsProdEquivOfIsPullback (IsPullback.of_hasPullback A.hom A.hom)
      (Over.tensorObj_hom A A).symm).symm (x, y) = q :=
    (pointsProdEquivOfIsPullback (IsPullback.of_hasPullback A.hom A.hom)
      (Over.tensorObj_hom A A).symm).symm_apply_eq.mpr (by
        rw [pointsProdEquivOfIsPullback_apply, hq₁, hq₂])
  simpa only [mul_eq_map_mul, hq_eq] using hq.map μ[A].left (Over.w μ[A])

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
  rw [← mapAlgHom_mul] at h
  exact isFirstOrderConstAt_iff_isJet.2 h

/-- Taking a natural power preserves constancy to first order for an analytic family. -/
theorem IsFirstOrderConstAt.pow (hφ : IsAnalyticFamilyAt φ w)
    (hφc : IsFirstOrderConstAt φ w v) (n : ℕ) :
    IsFirstOrderConstAt (fun z ↦ φ z ^ n) w v := by
  have h := (isFirstOrderConstAt_iff_isJet.1 hφc).pow hφ n
  rw [← mapAlgHom_pow] at h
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
  rw [← mapAlgHom_inv] at h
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
  rw [← mapAlgHom_zpow] at h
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
    simpa only [x₀, mapAlgHom_zpow] using h
  have hred : mapAlgHom (fstHom k 𝕜 𝕜) (x * x₀⁻¹) = 1 := by
    rw [mapAlgHom_mul, mapAlgHom_inv, hx.mapAlgHom_fstHom, mapAlgHom_fstHom_mapAlgHom_inlAlgHom,
      mul_inv_cancel]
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

end TauCeti.SchemePointTopology
