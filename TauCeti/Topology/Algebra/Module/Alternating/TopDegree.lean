/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Alternating.TopDegree
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Top-degree continuous alternating forms

Top-degree continuous alternating maps over any semiring, with values in any module, are determined
by their value on a basis (`ContinuousAlternatingMap.map_basis_inj`), which vanishes only for the
zero map (`ContinuousAlternatingMap.map_basis_eq_zero_iff`). Hence proportionality on a basis
extends to every tuple, even across an equivalence of finite index types
(`ContinuousAlternatingMap.apply_comp_equiv_eq_smul_of_apply_basis`, with a `Fin.cast`
specialization `ContinuousAlternatingMap.apply_comp_fin_cast_eq_smul_of_apply_basis`). Over a
commutative semiring, any scalar-valued top-degree form `ω` and module-valued top-degree map `ω'`
satisfy `ω u • ω' v = ω v • ω' u` (`ContinuousAlternatingMap.apply_smul_apply_comm`). On a free
module of rank the degree, `ω u = 1` turns this into `ω' v = ω v • ω' u`
(`ContinuousAlternatingMap.apply_eq_smul_of_apply_eq_one`).

Over a commutative ring the value on a tuple is the value on the basis times a determinant
(`ContinuousAlternatingMap.apply_eq_det_smul`). Pullback by
a continuous linear endomorphism scales the map by its determinant
(`ContinuousAlternatingMap.compContinuousLinearMap_eq_det_smul`), and pullback along a continuous
linear map `A : E → F` scales the value on a basis `b` of `E` by `det (C⁻¹ ∘ A)` for any linear
equivalence `C : E ≃ F`, with the target evaluated on the transported basis `C ∘ b`
(`ContinuousAlternatingMap.compContinuousLinearMap_apply_basis_map`).

Above the top degree, over any domain, continuous alternating maps valued in a torsion-free module
vanish whenever the cardinal rank of the domain is strictly less than the cardinality of the index
type (`ContinuousAlternatingMap.eq_zero_of_rank_lt`), and so do pullbacks along continuous linear
maps whose range has cardinal rank less than that cardinality
(`ContinuousAlternatingMap.compContinuousLinearMap_eq_zero_of_rank_range_lt`). Over a domain
satisfying the strong rank condition, `Module.finrank` agrees with `Module.rank` on finitely
generated modules, yielding the `finrank` corollaries
(`ContinuousAlternatingMap.eq_zero_of_finrank_lt` and
`ContinuousAlternatingMap.compContinuousLinearMap_eq_zero_of_finrank_range_lt`).

A top-degree form on `ι → R`, with values in any module, that is the determinant times a fixed
vector vanishes exactly when that vector does
(`ContinuousAlternatingMap.eq_zero_iff_of_apply_eq_det_smul`).

Over a division ring, if a scalar-valued top-degree form `ω` does not vanish on a tuple `u`, then
every module-valued top-degree map `ω'` satisfies `ω' v = (ω v / ω u) • ω' u`
(`ContinuousAlternatingMap.apply_eq_div_smul`).

Over a commutative semiring, a top-degree form on a product `V × W` that agrees with a product of
top-degree forms on `V` and `W` on one block basis `((B₁, 0), (0, B₂))` agrees with it on every
block family `((u, 0), (0, w))`
(`ContinuousAlternatingMap.apply_sumElim_eq_smul_of_apply_basis` and
`ContinuousAlternatingMap.apply_append_eq_smul_of_apply_basis`). Here the form on `W`, and with it
the form on `V × W`, may take values in any module.

No compatibility between the topology and the module structure is required for those statements,
except that writing the pullback as a scalar multiple of the map needs continuous scalar
multiplication on the codomain.
-/

public section

namespace ContinuousAlternatingMap

section Semiring

variable {R E F ι : Type*} [Semiring R]
  [AddCommMonoid E] [Module R E] [TopologicalSpace E]
  [AddCommMonoid F] [Module R F] [TopologicalSpace F]

/-- **A top-degree continuous alternating map is determined by its value on a basis.** Neither the
scalars nor the modules need subtraction, and the scalars need not commute. -/
theorem map_basis_inj [Finite ι] (b : Module.Basis ι R E) {ω ω' : E [⋀^ι]→L[R] F} :
    ω b = ω' b ↔ ω = ω' :=
  (AlternatingMap.map_basis_inj b (f := ω.toAlternatingMap) (g := ω'.toAlternatingMap)).trans
    toAlternatingMap_injective.eq_iff

/-- A top-degree continuous alternating map vanishes on a basis exactly when it is zero. -/
@[simp]
theorem map_basis_eq_zero_iff [Finite ι] (ω : E [⋀^ι]→L[R] F) (b : Module.Basis ι R E) :
    ω b = 0 ↔ ω = 0 :=
  map_basis_inj b (ω' := 0)

/-- A nonzero top-degree continuous alternating map is nonzero on every basis. -/
theorem map_basis_ne_zero_iff [Finite ι] (ω : E [⋀^ι]→L[R] F) (b : Module.Basis ι R E) :
    ω b ≠ 0 ↔ ω ≠ 0 :=
  not_congr (ω.map_basis_eq_zero_iff b)

/-- Proportionality of top-degree continuous alternating maps on a basis extends to every tuple,
even when their finite index types are identified by an equivalence. The factor may be any
scalar whose action on the codomain commutes with that of `R`. -/
theorem apply_comp_equiv_eq_smul_of_apply_basis {ι' S : Type*} [Finite ι]
    [DistribSMul S F] [SMulCommClass R S F] (e : ι' ≃ ι) (α : E [⋀^ι']→L[R] F)
    (ω : E [⋀^ι]→L[R] F) (B : Module.Basis ι R E) (c : S) (hB : α (B ∘ e) = c • ω B)
    (v : ι → E) :
    α (v ∘ e) = c • ω v :=
  AlternatingMap.apply_comp_equiv_eq_smul_of_apply_basis e α.toAlternatingMap ω.toAlternatingMap
    B c hB v

/-- `Fin.cast` specialization of
`ContinuousAlternatingMap.apply_comp_equiv_eq_smul_of_apply_basis`. -/
theorem apply_comp_fin_cast_eq_smul_of_apply_basis {S : Type*} [DistribSMul S F]
    [SMulCommClass R S F] {m n : ℕ} (h : m = n) (α : E [⋀^Fin m]→L[R] F)
    (ω : E [⋀^Fin n]→L[R] F) (B : Module.Basis (Fin n) R E) (c : S)
    (hB : α (B ∘ Fin.cast h) = c • ω B) (v : Fin n → E) :
    α (v ∘ Fin.cast h) = c • ω v :=
  AlternatingMap.apply_comp_fin_cast_eq_smul_of_apply_basis h α.toAlternatingMap
    ω.toAlternatingMap B c hB v

end Semiring

section CommSemiring

variable {R E F ι : Type*} [CommSemiring R] [TopologicalSpace R]
  [AddCommMonoid E] [Module R E] [TopologicalSpace E]
  [AddCommMonoid F] [Module R F] [TopologicalSpace F]

/-- **Proportionality of top-degree continuous alternating maps over a commutative semiring.**
Given a finite basis `b` of `E`, any scalar-valued top-degree form `ω` and module-valued top-degree
map `ω'` satisfy `ω u • ω' v = ω v • ω' u` for all tuples `u` and `v`. -/
theorem apply_smul_apply_comm [Finite ι] (b : Module.Basis ι R E)
    (ω : E [⋀^ι]→L[R] R) (ω' : E [⋀^ι]→L[R] F) (u v : ι → E) :
    ω u • ω' v = ω v • ω' u :=
  AlternatingMap.apply_smul_apply_comm b ω.toAlternatingMap ω'.toAlternatingMap u v

/-- **A top-degree map is determined by its value where a scalar form takes the value `1`**: on a
free module whose rank is the number of variables, `φ v = ω v • φ b` whenever `ω b = 1`, for `φ`
with values in any module. -/
theorem apply_eq_smul_of_apply_eq_one [Fintype ι] [Module.Free R E]
    (h : Module.finrank R E = Fintype.card ι) (φ : E [⋀^ι]→L[R] F) (ω : E [⋀^ι]→L[R] R)
    {b : ι → E} (hb : ω b = 1) (v : ι → E) : φ v = ω v • φ b :=
  AlternatingMap.apply_eq_smul_of_apply_eq_one h φ.toAlternatingMap ω.toAlternatingMap hb v

end CommSemiring

section CommRing

variable {R E F ι : Type*} [CommRing R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]

/-- A top-degree continuous alternating map is determined by its value on a basis. -/
theorem apply_eq_det_smul [Fintype ι] [DecidableEq ι] (ω : E [⋀^ι]→L[R] F)
    (b : Module.Basis ι R E) (v : ι → E) :
    ω v = b.det v • ω b := by
  simpa only [coe_toAlternatingMap, AlternatingMap.smulRight_apply] using
    congr($(AlternatingMap.eq_basis_det_smulRight b ω.toAlternatingMap) v)

/-- A top-degree scalar-valued continuous alternating form is determined by its scalar coefficient
in a basis. -/
theorem apply_eq_det_mul [TopologicalSpace R] [Fintype ι] [DecidableEq ι] (ω : E [⋀^ι]→L[R] R)
    (b : Module.Basis ι R E) (v : ι → E) :
    ω v = b.det v * ω b := by
  rw [apply_eq_det_smul ω b v, smul_eq_mul]

/-- **An endomorphism scales a top-degree continuous alternating map by its determinant.** Here
`ω` is of top degree in the sense that its index type indexes a basis `b` of `E`; the basis does
not occur in the conclusion. -/
theorem compContinuousLinearMap_eq_det_smul [Finite ι] [ContinuousConstSMul R F]
    (b : Module.Basis ι R E) (ω : E [⋀^ι]→L[R] F) (A : E →L[R] E) :
    ω.compContinuousLinearMap A = A.toLinearMap.det • ω :=
  toAlternatingMap_injective <| AlternatingMap.compLinearMap_eq_det_smul b ω.toAlternatingMap
    A.toLinearMap

/-- Pullback along a continuous linear map `A : E → F` scales the value of a top-degree
continuous alternating map on a basis `b` of `E` by the determinant of `C⁻¹ ∘ A` for any linear
equivalence `C : E ≃ F`, with the target evaluated on the transported basis `C ∘ b` of `F`. -/
theorem compContinuousLinearMap_apply_basis_map [Finite ι] {G : Type*} [AddCommGroup G]
    [Module R G] [TopologicalSpace G] (ω : F [⋀^ι]→L[R] G) (b : Module.Basis ι R E)
    (A : E →L[R] F) (C : E ≃ₗ[R] F) :
    (ω.compContinuousLinearMap A) b =
      ((C.symm : F →ₗ[R] E) ∘ₗ (A : E →ₗ[R] F)).det • ω (b.map C) := by
  have h := congr($(AlternatingMap.compLinearMap_eq_det_smul b
    (ω.toAlternatingMap.compLinearMap (C : E →ₗ[R] F))
    ((C.symm : F →ₗ[R] E) ∘ₗ (A : E →ₗ[R] F))) b)
  simpa [Function.comp_def, Module.Basis.coe_map] using h

/-- Pullback by a continuous linear endomorphism scales the value of a top-degree continuous
alternating map on a basis by the determinant. Unlike
`ContinuousAlternatingMap.compContinuousLinearMap_eq_det_smul`, this does not need scalar
multiplication on the codomain to be continuous. -/
theorem compContinuousLinearMap_apply_basis [Finite ι] (ω : E [⋀^ι]→L[R] F)
    (b : Module.Basis ι R E) (A : E →L[R] E) :
    (ω.compContinuousLinearMap A) b = A.toLinearMap.det • ω b := by
  simpa [Module.Basis.coe_map, Function.comp_def] using
    compContinuousLinearMap_apply_basis_map ω b A (LinearEquiv.refl R E)

/-- A top-degree form on `ι → R` with values in any module, which is the determinant form times
a fixed vector `c`, vanishes exactly when `c` does. -/
theorem eq_zero_iff_of_apply_eq_det_smul [TopologicalSpace R] [Fintype ι] [DecidableEq ι]
    {G : Type*} [AddCommMonoid G] [Module R G] [TopologicalSpace G]
    {ω : (ι → R) [⋀^ι]→L[R] G} {c : G} (h : ∀ v, ω v = (Matrix.of v).det • c) :
    ω = 0 ↔ c = 0 := by
  refine ⟨fun hω ↦ ?_, fun hc ↦ ext fun v ↦ by simp [h, hc]⟩
  have hI : (Matrix.of fun i : ι ↦ (Pi.single i 1 : ι → R)) = 1 :=
    Matrix.ext fun _ _ ↦ Matrix.one_eq_pi_single.symm
  simpa [hω, hI] using (h fun i ↦ Pi.single i 1).symm

end CommRing

section AboveTopDegree

universe uE uF uG uι

variable {K : Type*} {E : Type uE} {F : Type uF} {ι : Type uι} [Ring K] [IsDomain K]
  [AddCommGroup E] [Module K E] [TopologicalSpace E]
  [AddCommGroup F] [Module K F] [TopologicalSpace F]

/-- Over any domain, a continuous alternating map valued in a torsion-free module vanishes when the
cardinal rank of its domain is strictly less than the cardinality of its index type. -/
theorem eq_zero_of_rank_lt [Module.IsTorsionFree K F] (f : E [⋀^ι]→L[K] F)
    (h : Cardinal.lift.{uι} (Module.rank K E) < Cardinal.lift.{uE} (Cardinal.mk ι)) : f = 0 :=
  toAlternatingMap_injective (AlternatingMap.eq_zero_of_rank_lt f.toAlternatingMap h)

/-- Over any domain, the pullback of a continuous alternating map valued in a torsion-free module
along a continuous linear map vanishes when the cardinal rank of the map's range is strictly less
than the cardinality of the index type. -/
theorem compContinuousLinearMap_eq_zero_of_rank_range_lt {G : Type uG} [AddCommGroup G]
    [Module K G] [TopologicalSpace G] [Module.IsTorsionFree K G] (f : F [⋀^ι]→L[K] G)
    (A : E →L[K] F)
    (h : Cardinal.lift.{uι} (Module.rank K (LinearMap.range (A : E →ₗ[K] F))) <
      Cardinal.lift.{uF} (Cardinal.mk ι)) :
    f.compContinuousLinearMap A = 0 :=
  toAlternatingMap_injective
    (AlternatingMap.compLinearMap_eq_zero_of_rank_range_lt f.toAlternatingMap A.toLinearMap h)

/-- Over a domain satisfying the strong rank condition, a continuous alternating map from a
finitely generated module to a torsion-free module vanishes when the domain's `finrank` is strictly
less than the number of variables. -/
theorem eq_zero_of_finrank_lt [StrongRankCondition K] [Module.Finite K E] [Module.IsTorsionFree K F]
    [Fintype ι] (f : E [⋀^ι]→L[K] F) (h : Module.finrank K E < Fintype.card ι) : f = 0 :=
  eq_zero_of_rank_lt f <| by
    rw [← Module.finrank_eq_rank, Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast]
    exact Nat.cast_lt.mpr h

/-- Over a domain satisfying the strong rank condition, the pullback of a continuous alternating
map valued in a torsion-free module along a continuous linear map whose range is finitely generated
with `finrank` strictly less than the number of variables is zero. -/
theorem compContinuousLinearMap_eq_zero_of_finrank_range_lt {G : Type uG} [AddCommGroup G]
    [Module K G] [TopologicalSpace G] [StrongRankCondition K] [Module.IsTorsionFree K G]
    [Fintype ι] (f : F [⋀^ι]→L[K] G) (A : E →L[K] F)
    [Module.Finite K (LinearMap.range (A : E →ₗ[K] F))]
    (h : Module.finrank K (LinearMap.range (A : E →ₗ[K] F)) < Fintype.card ι) :
    f.compContinuousLinearMap A = 0 :=
  compContinuousLinearMap_eq_zero_of_rank_range_lt f A <| by
    rw [← Module.finrank_eq_rank, Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast]
    exact Nat.cast_lt.mpr h

end AboveTopDegree

section DivisionRing

variable {K E F ι : Type*} [DivisionRing K] [TopologicalSpace K]
  [AddCommGroup E] [Module K E] [TopologicalSpace E]
  [AddCommGroup F] [Module K F] [TopologicalSpace F]

/-- **A top-degree continuous alternating map is determined by any tuple on which a scalar
top-degree form does not vanish.** Over a division ring `K`, if `ω` is a scalar-valued top-degree
form on `E` with `ω u ≠ 0`, then every module-valued top-degree map `ω'` on `E` satisfies
`ω' v = (ω v / ω u) • ω' u`. -/
theorem apply_eq_div_smul [Fintype ι] (hE : Module.finrank K E = Fintype.card ι)
    (ω : E [⋀^ι]→L[K] K) (ω' : E [⋀^ι]→L[K] F) {u : ι → E} (hω : ω u ≠ 0) (v : ι → E) :
    ω' v = (ω v / ω u) • ω' u :=
  AlternatingMap.apply_eq_div_smul hE ω.toAlternatingMap ω'.toAlternatingMap hω v

end DivisionRing

section Prod

variable {R V W : Type*} [CommSemiring R] [TopologicalSpace R]
  [AddCommMonoid V] [Module R V] [TopologicalSpace V]
  [AddCommMonoid W] [Module R W] [TopologicalSpace W]
  {N : Type*} [AddCommMonoid N] [Module R N] [TopologicalSpace N]

/-- **Top-degree forms on a product are multiplicative on block families once they are on one
block basis.** Let `Φ`, `Φ₁`, and `Φ₂` be top-degree forms on `V × W`, `V`, and `W`, where `Φ₁` is
scalar-valued and `Φ` and `Φ₂` take values in the same module. If
`Φ((B₁, 0), (0, B₂)) = Φ₁(B₁) • Φ₂(B₂)` for bases `B₁` of `V` and `B₂` of `W`, then
`Φ((u, 0), (0, w)) = Φ₁(u) • Φ₂(w)` for all families `u` in `V` and `w` in `W`. -/
theorem apply_sumElim_eq_smul_of_apply_basis {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (Φ : (V × W) [⋀^ι₁ ⊕ ι₂]→L[R] N) (Φ₁ : V [⋀^ι₁]→L[R] R) (Φ₂ : W [⋀^ι₂]→L[R] N)
    (B₁ : Module.Basis ι₁ R V) (B₂ : Module.Basis ι₂ R W)
    (h : Φ (Sum.elim (fun i ↦ (B₁ i, (0 : W))) (fun j ↦ ((0 : V), B₂ j))) = Φ₁ B₁ • Φ₂ B₂)
    (u : ι₁ → V) (w : ι₂ → W) :
    Φ (Sum.elim (fun i ↦ (u i, (0 : W))) (fun j ↦ ((0 : V), w j))) = Φ₁ u • Φ₂ w :=
  AlternatingMap.apply_sumElim_eq_smul_of_apply_basis Φ.toAlternatingMap Φ₁.toAlternatingMap
    Φ₂.toAlternatingMap B₁ B₂ h u w

/-- `Fin.append` form of `ContinuousAlternatingMap.apply_sumElim_eq_smul_of_apply_basis`: if a
top-degree form `Φ` on `V × W` agrees with `Φ₁ • Φ₂` on the concatenated block basis
`((B₁, 0), (0, B₂))`, then it agrees with `Φ₁ • Φ₂` on every concatenated block family
`((u, 0), (0, w))`. -/
theorem apply_append_eq_smul_of_apply_basis {k l K : ℕ} (hK : K = k + l)
    (Φ : (V × W) [⋀^Fin K]→L[R] N) (Φ₁ : V [⋀^Fin k]→L[R] R) (Φ₂ : W [⋀^Fin l]→L[R] N)
    (B₁ : Module.Basis (Fin k) R V) (B₂ : Module.Basis (Fin l) R W)
    (h : Φ (fun r ↦ Fin.append (fun i ↦ (B₁ i, (0 : W))) (fun j ↦ ((0 : V), B₂ j))
      (Fin.cast hK r)) = Φ₁ B₁ • Φ₂ B₂) (u : Fin k → V) (w : Fin l → W) :
    Φ (fun r ↦ Fin.append (fun i ↦ (u i, (0 : W))) (fun j ↦ ((0 : V), w j)) (Fin.cast hK r)) =
      Φ₁ u • Φ₂ w :=
  AlternatingMap.apply_append_eq_smul_of_apply_basis hK Φ.toAlternatingMap Φ₁.toAlternatingMap
    Φ₂.toAlternatingMap B₁ B₂ h u w

end Prod

end ContinuousAlternatingMap
