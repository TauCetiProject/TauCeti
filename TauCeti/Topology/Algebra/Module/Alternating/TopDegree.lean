/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Top-degree continuous alternating forms

Top-degree scalar-valued continuous alternating forms over a commutative ring are determined
by their basis coefficient, which vanishes only for the zero form. On a finite free module of
rank the degree, every top-degree form `φ`, with values in any module, satisfies
`φ v = ω v • φ b` for any scalar form `ω` with `ω b = 1`
(`ContinuousAlternatingMap.apply_eq_smul_of_apply_eq_one`), so a scalar form is a multiple of `ω`
(`ContinuousAlternatingMap.eq_smul_of_apply_eq_one`). Pullback by a continuous
linear endomorphism multiplies that coefficient, and so the form itself, by its determinant.
Pullback along a continuous linear map `A : E → F` multiplies the coefficient by the determinant
of `C⁻¹ ∘ A` for any continuous linear equivalence `C : E ≃ F`, the target coefficient being taken
in the transported basis. Above the
top degree, continuous alternating maps on a finite-dimensional space over a division ring vanish,
and so do their pullbacks along continuous linear maps of rank less than the degree.
A top-degree form on `ι → R`, with values in any module, that is the determinant times a fixed
vector vanishes exactly when that vector does
(`ContinuousAlternatingMap.eq_zero_iff_of_apply_eq_det_smul`).
A top-degree form on a product `V × W` that agrees with a product of top-degree forms on `V` and
`W` on one block basis `((B₁, 0), (0, B₂))` agrees with it on every block family
`((u, 0), (0, w))`.
On a plane, a linear map intertwining two rotations `J`, `J'` tamed by two-forms `ω`, `ω'` pulls
`ω'` back to a nonnegative multiple of `ω`.
No compatibility between the topology and the module structure is required for those statements,
except that writing the pullback as a scalar multiple of the form needs continuous scalar
multiplication on the ring.
-/

public section

namespace ContinuousAlternatingMap

variable {R E ι : Type*} [CommRing R] [TopologicalSpace R]
  [AddCommGroup E] [Module R E] [TopologicalSpace E] [Fintype ι] [DecidableEq ι]

/-- A top-degree alternating form is determined by its scalar coefficient in a basis. -/
theorem apply_eq_det_mul (ω : E [⋀^ι]→L[R] R) (b : Module.Basis ι R E) (v : ι → E) :
    ω v = b.det v * ω b := by
  have h := congrArg (fun f : E [⋀^ι]→ₗ[R] R ↦ f v) (ω.toAlternatingMap.eq_smul_basis_det b)
  simpa only [coe_toAlternatingMap, _root_.smul_apply, smul_eq_mul, mul_comm] using h

omit [Fintype ι] [DecidableEq ι] in
/-- Proportionality of top-degree forms on a basis extends to every tuple, even when their
finite index types are identified by an equality of degrees. -/
theorem apply_comp_fin_cast_eq_mul_of_apply_basis {m n : ℕ} (h : m = n)
    (α : E [⋀^Fin m]→L[R] R) (ω : E [⋀^Fin n]→L[R] R)
    (B : Module.Basis (Fin n) R E) (c : R)
    (hB : α (B ∘ Fin.cast h) = c * ω B) (v : Fin n → E) :
    α (v ∘ Fin.cast h) = c * ω v := by
  subst n
  simp only [Fin.cast_refl, Function.comp_id] at hB ⊢
  rw [apply_eq_det_mul α B, apply_eq_det_mul ω B, hB]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Pullback of a top-degree coefficient multiplies by the determinant. -/
theorem compContinuousLinearMap_apply_basis [Finite ι] (ω : E [⋀^ι]→L[R] R)
    (b : Module.Basis ι R E) (A : E →L[R] E) :
    (ω.compContinuousLinearMap A) b = A.toLinearMap.det * ω b := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [compContinuousLinearMap_apply, apply_eq_det_mul ω b]
  simp only [← ContinuousLinearMap.coe_coe A, b.det_comp, b.det_self, mul_one]

omit [Fintype ι] [DecidableEq ι] in
/-- **An endomorphism scales a top-degree continuous alternating form by its determinant.** Here
`ω` is of top degree in the sense that its index type indexes a basis `b` of `E`; the basis does
not occur in the conclusion. -/
theorem compContinuousLinearMap_eq_det_smul [Finite ι] [ContinuousConstSMul R R]
    (b : Module.Basis ι R E) (ω : E [⋀^ι]→L[R] R) (A : E →L[R] E) :
    ω.compContinuousLinearMap A = A.toLinearMap.det • ω :=
  toAlternatingMap_injective <| AlternatingMap.compLinearMap_eq_det_smul b ω.toAlternatingMap
    A.toLinearMap

omit [Fintype ι] [DecidableEq ι] in
/-- Pullback along a continuous linear map `A : E → F` multiplies the coefficient of a
top-degree form by the determinant of `A` read in `E` through a continuous linear equivalence
`C : E ≃ F`: the coefficient of `A^* ω` in a basis `b` of `E` is `det (C⁻¹ ∘ A)` times the
coefficient of `ω` in the basis `C ∘ b` of `F`. -/
theorem compContinuousLinearMap_apply_basis_map [Finite ι] {F : Type*} [AddCommGroup F]
    [Module R F] [TopologicalSpace F] (ω : F [⋀^ι]→L[R] R) (b : Module.Basis ι R E)
    (A : E →L[R] F) (C : E ≃L[R] F) :
    (ω.compContinuousLinearMap A) b =
      ((C.symm : F →L[R] E) ∘L A).toLinearMap.det * ω (b.map C.toLinearEquiv) := by
  have hA : ω.compContinuousLinearMap A =
      (ω.compContinuousLinearMap (C : E →L[R] F)).compContinuousLinearMap
        ((C.symm : F →L[R] E) ∘L A) := by
    ext v
    simp [Function.comp_def]
  rw [hA, compContinuousLinearMap_apply_basis, compContinuousLinearMap_apply,
    Module.Basis.coe_map, ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.coe_coe]

omit [Fintype ι] [DecidableEq ι] in
/-- A top-degree alternating form vanishes on a basis exactly when it is zero. -/
@[simp]
theorem map_basis_eq_zero_iff [Finite ι] (ω : E [⋀^ι]→L[R] R) (b : Module.Basis ι R E) :
    ω b = 0 ↔ ω = 0 := by
  rw [← coe_toAlternatingMap, AlternatingMap.map_basis_eq_zero_iff,
    ← toAlternatingMap_zero, toAlternatingMap_injective.eq_iff]

omit [Fintype ι] [DecidableEq ι] in
/-- A nonzero top-degree alternating form is nonzero on every basis. -/
theorem map_basis_ne_zero_iff [Finite ι] (ω : E [⋀^ι]→L[R] R) (b : Module.Basis ι R E) :
    ω b ≠ 0 ↔ ω ≠ 0 :=
  not_congr (ω.map_basis_eq_zero_iff b)

omit [DecidableEq ι] in
/-- **A top-degree form is determined by its value where a scalar form takes the value `1`**: on a
finite free module of rank the number of variables, `φ v = ω v • φ b` whenever `ω b = 1`, for `φ`
with values in any module. -/
theorem apply_eq_smul_of_apply_eq_one {N : Type*} [AddCommGroup N] [Module R N]
    [TopologicalSpace N] [StrongRankCondition R] [Module.Free R E] [Module.Finite R E]
    (h : Module.finrank R E = Fintype.card ι) (φ : E [⋀^ι]→L[R] N) (ω : E [⋀^ι]→L[R] R)
    {b : ι → E} (hb : ω b = 1) (v : ι → E) : φ v = ω v • φ b := by
  classical
  let e := (Module.finBasisOfFinrankEq R E h).reindex (Fintype.equivFin ι).symm
  have hφ (w : ι → E) : φ w = e.det w • φ e := by
    simpa using congr($(AlternatingMap.eq_basis_det_smulRight e φ.toAlternatingMap) w)
  rw [ω.apply_eq_det_mul e] at hb
  rw [hφ v, hφ b, ω.apply_eq_det_mul e v, smul_smul, mul_assoc, mul_comm (ω e), hb, mul_one]

omit [DecidableEq ι] in
/-- **A top-degree form is a multiple of any form taking the value `1`**: on a finite free module
of rank the number of variables, `φ = φ b • ω` whenever `ω b = 1`. -/
theorem eq_smul_of_apply_eq_one [StrongRankCondition R] [Module.Free R E] [Module.Finite R E]
    [ContinuousConstSMul R R] (h : Module.finrank R E = Fintype.card ι) (φ ω : E [⋀^ι]→L[R] R)
    {b : ι → E} (hb : ω b = 1) : φ = φ b • ω := by
  ext v
  rw [smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul]
  exact apply_eq_smul_of_apply_eq_one h φ ω hb v

/-- A top-degree form on `ι → R` with values in any module, which is the determinant form times
a fixed vector `c`, vanishes exactly when `c` does. -/
theorem eq_zero_iff_of_apply_eq_det_smul {F : Type*} [AddCommGroup F] [Module R F]
    [TopologicalSpace F] {ω : (ι → R) [⋀^ι]→L[R] F} {c : F}
    (h : ∀ v, ω v = (Matrix.of v).det • c) : ω = 0 ↔ c = 0 := by
  refine ⟨fun hω ↦ ?_, fun hc ↦ ext fun v ↦ by simp [h, hc]⟩
  have hI : (Matrix.of fun i : ι ↦ (Pi.single i 1 : ι → R)) = 1 :=
    Matrix.ext fun _ _ ↦ Matrix.one_eq_pi_single.symm
  simpa [hω, hI] using (h fun i ↦ Pi.single i 1).symm

section AboveTopDegree

variable {K E F ι : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
  [TopologicalSpace E] [AddCommGroup F] [Module K F] [TopologicalSpace F]

/-- A continuous alternating map in more variables than the dimension of its domain is zero. -/
theorem eq_zero_of_finrank_lt [Module.Finite K E] [Fintype ι] (f : E [⋀^ι]→L[K] F)
    (h : Module.finrank K E < Fintype.card ι) : f = 0 := by
  ext v
  exact f.toAlternatingMap.map_linearDependent v fun hv ↦ hv.fintype_card_le_finrank.not_gt h

/-- The pullback of a continuous alternating map along a continuous linear map whose range has
dimension less than the number of variables is zero. -/
theorem compContinuousLinearMap_eq_zero_of_finrank_range_lt {G : Type*} [AddCommGroup G]
    [Module K G] [TopologicalSpace G] [Module.Finite K E] [Fintype ι] (f : F [⋀^ι]→L[K] G)
    (A : E →L[K] F) (h : Module.finrank K (LinearMap.range (A : E →ₗ[K] F)) < Fintype.card ι) :
    f.compContinuousLinearMap A = 0 := by
  ext v
  rw [compContinuousLinearMap_apply, FunLike.coe_zero, Pi.zero_apply]
  refine f.toAlternatingMap.map_linearDependent _ fun hv ↦ ?_
  -- The family `A ∘ v` lies in the range of `A`, whose dimension is too small.
  have hv' : LinearIndependent K fun i ↦
      (⟨A (v i), LinearMap.mem_range_self _ _⟩ : LinearMap.range (A : E →ₗ[K] F)) :=
    LinearIndependent.of_comp (LinearMap.range (A : E →ₗ[K] F)).subtype hv
  exact hv'.fintype_card_le_finrank.not_gt h

end AboveTopDegree

section Plane

variable {K V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V] [AddCommGroup W] [Module K W]
  [TopologicalSpace W]

/-- **Maps intertwining tamed rotations in dimension two.** Let `ω` be a two-form on a plane `V`
with `ω(u, J u) > 0` for every nonzero `u`, and `ω'` a two-form on `W` with `ω'(w, J' w) ≥ 0` for
every `w`. A linear map `T : V → W` with `T ∘ J = J' ∘ T` pulls `ω'` back to a nonnegative
multiple of `ω`. Here `J` and `J'` are arbitrary maps, for instance complex structures tamed by
`ω` and `ω'`. -/
theorem exists_nonneg_apply_map_eq_mul (hV : Module.finrank K V = 2)
    (ω : V [⋀^Fin 2]→L[K] K) (ω' : W [⋀^Fin 2]→L[K] K) {J : V → V} {J' : W → W}
    (hω : ∀ u, u ≠ 0 → 0 < ω ![u, J u]) (hω' : ∀ w, 0 ≤ ω' ![w, J' w]) (T : V →L[K] W)
    (hT : ∀ u, T (J u) = J' (T u)) :
    ∃ c, 0 ≤ c ∧ ∀ v v', ω' ![T v, T v'] = c * ω ![v, v'] := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hpos := hω u hu
  -- `u` and `J u` form a basis, since `ω` does not vanish on them.
  have hli : LinearIndependent K ![u, J u] := by
    by_contra hli
    exact hpos.ne' (ω.toAlternatingMap.map_linearDependent _ hli)
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hV])
  have hb : ⇑b = ![u, J u] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  refine ⟨ω' ![T u, J' (T u)] / ω ![u, J u], div_nonneg (hω' _) hpos.le, fun v v' ↦ ?_⟩
  -- Both top-degree forms on `V` are determined by their values on the basis `(u, J u)`.
  have h := (ω'.compContinuousLinearMap T).apply_eq_det_mul b ![v, v']
  have hTv : ⇑T ∘ ![v, v'] = ![T v, T v'] := by
    ext i
    fin_cases i <;> rfl
  have hTb : ⇑T ∘ ⇑b = ![T u, J' (T u)] := by
    rw [hb, ← hT]
    ext i
    fin_cases i <;> rfl
  rw [compContinuousLinearMap_apply, compContinuousLinearMap_apply, hTv, hTb] at h
  rw [h, ω.apply_eq_det_mul b ![v, v'], hb]
  field_simp

end Plane

section Prod

variable {V W : Type*} [AddCommGroup V] [Module R V] [TopologicalSpace V] [AddCommGroup W]
  [Module R W] [TopologicalSpace W] {k l K : ℕ}

/-- **Top-degree forms on a product are multiplicative on block families once they are on one
block basis.** Let `Φ`, `Φ₁` and `Φ₂` be top-degree forms on `V × W`, `V` and `W`. If
`Φ((B₁, 0), (0, B₂)) = Φ₁(B₁) · Φ₂(B₂)` for bases `B₁` of `V` and `B₂` of `W`, then
`Φ((u, 0), (0, w)) = Φ₁(u) · Φ₂(w)` for all families `u` in `V` and `w` in `W`: these are the
images of the bases under linear maps `f₁` and `f₂`, and the block family is their image under
`f₁ × f₂`, of determinant `det f₁ · det f₂`. -/
theorem apply_append_eq_mul_of_apply_basis (hK : K = k + l) (Φ : (V × W) [⋀^Fin K]→L[R] R)
    (Φ₁ : V [⋀^Fin k]→L[R] R) (Φ₂ : W [⋀^Fin l]→L[R] R) (B₁ : Module.Basis (Fin k) R V)
    (B₂ : Module.Basis (Fin l) R W) (B : Module.Basis (Fin K) R (V × W))
    (hB : ⇑B = fun r ↦ Fin.append (fun i ↦ (B₁ i, (0 : W))) (fun j ↦ ((0 : V), B₂ j))
      (Fin.cast hK r))
    (h : Φ B = Φ₁ B₁ * Φ₂ B₂) (u : Fin k → V) (w : Fin l → W) :
    Φ (fun r ↦ Fin.append (fun i ↦ (u i, (0 : W))) (fun j ↦ ((0 : V), w j)) (Fin.cast hK r)) =
      Φ₁ u * Φ₂ w := by
  have := Module.Free.of_basis B₁
  have := Module.Free.of_basis B₂
  have := Module.Finite.of_basis B₁
  have := Module.Finite.of_basis B₂
  set f₁ := B₁.constr R u
  set f₂ := B₂.constr R w
  have hu : u = f₁ ∘ B₁ := funext fun i ↦ (B₁.constr_basis R u i).symm
  have hw : w = f₂ ∘ B₂ := funext fun j ↦ (B₂.constr_basis R w j).symm
  have happ : (fun r ↦ Fin.append (fun i ↦ (u i, (0 : W))) (fun j ↦ ((0 : V), w j))
      (Fin.cast hK r)) = (f₁.prodMap f₂) ∘ B := by
    rw [hB]
    funext r
    simp only [Function.comp_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) (Fin.cast hK r) <;> simp [f₁, f₂]
  rw [happ, apply_eq_det_mul Φ B, h, B.det_comp, B.det_self, LinearMap.det_prodMap, hu, hw,
    apply_eq_det_mul Φ₁ B₁ (f₁ ∘ B₁), B₁.det_comp, B₁.det_self, apply_eq_det_mul Φ₂ B₂ (f₂ ∘ B₂),
    B₂.det_comp, B₂.det_self]
  ring

end Prod

end ContinuousAlternatingMap
