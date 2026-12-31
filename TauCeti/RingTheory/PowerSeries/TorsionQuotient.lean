/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.LinearAlgebra.TensorProduct.KoszulDiff
public import TauCeti.RingTheory.Adjoin.Polynomial.Basic
public import TauCeti.RingTheory.Flat.Extensions
public import TauCeti.RingTheory.PowerSeries.Cartier
public import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Spectrum.Prime.Rank.BaseChange

/-!
# Submodules of power-series modules with an `X`-power-torsion quotient

Let `R` be a commutative ring, `F` a module over `R⟦X⟧` and `Λ ⊆ F` a submodule containing
`X ^ k F` for some `k`, so that the quotient `Q = F ⧸ Λ` is killed by `X ^ k`. For `F` free of
finite rank, the `R⟦X⟧`-submodules of `R⸨X⸩ⁿ` between `X ^ N R⟦X⟧ⁿ` and `X ^ (-N) R⟦X⟧ⁿ` are of
this form. This file compares projectivity of `Λ` over `R⟦X⟧` with projectivity of `Q` over the
coefficient ring `R`, for arbitrary `R`, including nonreduced and non-Noetherian ones.

* If `F` is projective and `Q` is projective over `R`, then `Λ` is projective over `R⟦X⟧`
  (`TauCeti.PowerSeries.projective_of_projective_quotient`). The proof resolves `Q` by
  `0 → R⟦X⟧ ⊗[R] Q → R⟦X⟧ ⊗[R] Q → Q → 0`, whose first map is `X ⊗ 1 - 1 ⊗ X`
  (`TauCeti.koszulDiff`): for every module killed by a power of `X`, its range is the
  kernel of the multiplication map (`TauCeti.PowerSeries.range_koszulDiff`) and it is injective
  (`TauCeti.PowerSeries.koszulDiff_injective`). Schanuel's lemma then compares the two
  presentations `F → Q` and `R⟦X⟧ ⊗[R] Q → Q`.
* If `Λ` is flat over `R⟦X⟧` and `F ⧸ Λ₀` is flat over `R` for a submodule `Λ₀ ≤ Λ`, then `Q` is
  flat over `R` (`TauCeti.PowerSeries.flat_quotient_of_flat`). The point is that for an ideal `I`
  of `R`, `X` is a nonzerodivisor on `Λ ⧸ I Λ`, so `Λ ∩ I F = I Λ`
  (`TauCeti.PowerSeries.mem_smul_of_mem_of_mem_smul_top`).

The second statement is applied with `Λ₀ = X ^ N R⟦X⟧ⁿ ⊆ F = X ^ (-N) R⟦X⟧ⁿ`, where `F ⧸ Λ₀` is
free of finite rank over `R`; together with finite presentation it gives projectivity of `Q`.

For submodules `P` and `Q` of an `R⟦X⟧`-module with `X P ⊆ Q`, the subquotient `P / Q` is killed by
`X`, so it is a module over `R⟦X⟧ ⧸ (X) = R`. It is finite projective of constant rank over
`R⟦X⟧ ⧸ (X)` exactly when it is so over `R`
(`TauCeti.PowerSeries.finite_projective_rankAtStalk_subquotient_iff`).

Finally an `R`-submodule whose elements are killed by powers of `X` and that is stable under `X`
is stable under all of `R⟦X⟧` (`TauCeti.PowerSeries.smul_mem_of_forall_X_smul_mem`), so it is an
`R⟦X⟧`-submodule (`TauCeti.PowerSeries.submoduleOfXSMulMem`).

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  §1.1, the description of lattices of bounded pole order.
-/

public section

open scoped Polynomial PowerSeries TensorProduct
open TensorProduct LinearMap PowerSeries

namespace TauCeti.PowerSeries

variable {R : Type*} [CommRing R]

section Ideal

/-- In a flat `R⟦X⟧`-module `P`, divisibility of `X ^ k • p` by the extension of an ideal of `R`
implies that of `p`: `X` is a nonzerodivisor on `P ⧸ I P`. -/
theorem mem_map_C_smul_top_of_X_pow_smul_mem {P : Type*} [AddCommGroup P] [Module R⟦X⟧ P]
    [Module.Flat R⟦X⟧ P] {I : Ideal R} {k : ℕ} {p : P}
    (h : (X ^ k : R⟦X⟧) • p ∈ I.map C • (⊤ : Submodule R⟦X⟧ P)) :
    p ∈ I.map C • (⊤ : Submodule R⟦X⟧ P) := by
  set J := I.map (C : R →+* R⟦X⟧)
  have hreg : IsSMulRegular (R⟦X⟧ ⧸ J) (X ^ k : R⟦X⟧) :=
    (isSMulRegular_quotient_iff_mem_of_smul_mem J _).mpr fun _ ha ↦
      (X_pow_mul_mem_map_C_iff k).mp ha
  let e := quotTensorEquivQuotSMul P J
  have he : (X ^ k : R⟦X⟧) • e.symm (Submodule.Quotient.mk p) = (X ^ k : R⟦X⟧) • 0 := by
    rw [← map_smul, ← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).mpr h,
      map_zero, smul_zero]
  rw [← Submodule.Quotient.mk_eq_zero, ← e.symm.map_eq_zero_iff]
  exact IsSMulRegular.rTensor P hreg he

/-- Let `Λ ⊆ F` be a flat `R⟦X⟧`-submodule containing `X ^ k F`. Then `Λ ∩ I F = I Λ` for every
ideal `I` of `R`. -/
theorem mem_smul_of_mem_of_mem_smul_top {F : Type*} [AddCommGroup F] [Module R⟦X⟧ F]
    [Module R F] [IsScalarTower R R⟦X⟧ F] {Λ : Submodule R⟦X⟧ F} [Module.Flat R⟦X⟧ Λ] {k : ℕ}
    (hk : ∀ f : F, (X ^ k : R⟦X⟧) • f ∈ Λ) {I : Ideal R} {m : F} (hm : m ∈ Λ)
    (hmI : m ∈ I • (⊤ : Submodule R F)) : m ∈ I • Λ.restrictScalars R := by
  let f := (Algebra.lsmul R R F (X ^ k : R⟦X⟧)).codRestrict (Λ.restrictScalars R) hk
  have hsmul : (X ^ k : R⟦X⟧) • m ∈ I • Λ.restrictScalars R :=
    (Submodule.mem_smul_top_iff I (Λ.restrictScalars R) (f m)).mp
      (Submodule.smul_top_le_comap_smul_top I f hmI)
  rw [← Ideal.smul_restrictScalars, Submodule.restrictScalars_mem, algebraMap_eq] at hsmul ⊢
  have hX : (X ^ k : R⟦X⟧) • (⟨m, hm⟩ : Λ) ∈ I.map C • (⊤ : Submodule R⟦X⟧ Λ) :=
    (Submodule.mem_smul_top_iff _ Λ _).mpr hsmul
  exact (Submodule.mem_smul_top_iff _ Λ ⟨m, hm⟩).mp (mem_map_C_smul_top_of_X_pow_smul_mem hX)

/-- **Flatness of an `X`-power-torsion quotient.** Let `Λ₀ ≤ Λ` be `R⟦X⟧`-submodules of `F` such
that `Λ` contains `X ^ k F`, `Λ` is flat over `R⟦X⟧` and `F ⧸ Λ₀` is flat over `R`. Then `F ⧸ Λ`
is flat over `R`. -/
theorem flat_quotient_of_flat {F : Type*} [AddCommGroup F] [Module R⟦X⟧ F] [Module R F]
    [IsScalarTower R R⟦X⟧ F] {Λ₀ Λ : Submodule R⟦X⟧ F} (hΛ₀ : Λ₀ ≤ Λ) {k : ℕ}
    (hk : ∀ f : F, (X ^ k : R⟦X⟧) • f ∈ Λ) [Module.Flat R⟦X⟧ Λ] [Module.Flat R (F ⧸ Λ₀)] :
    Module.Flat R (F ⧸ Λ) := by
  let g : (F ⧸ Λ₀) →ₗ[R] F ⧸ Λ := (Submodule.factor hΛ₀).restrictScalars R
  let q : F →ₗ[R] F ⧸ Λ₀ := Λ₀.mkQ.restrictScalars R
  have hq : Function.Surjective q := Λ₀.mkQ_surjective
  refine Module.Flat.of_surjective_of_ker_inf_smul_top_le g (Submodule.factor_surjective hΛ₀)
    fun I _ y ⟨hy, hyI⟩ ↦ ?_
  rw [← LinearMap.range_eq_top.mpr hq, LinearMap.range_eq_map, ← Submodule.map_smul''] at hyI
  obtain ⟨m, hmI, rfl⟩ := hyI
  have hm : m ∈ Λ := by
    simpa [g, q, Submodule.Quotient.mk_eq_zero] using LinearMap.mem_ker.mp hy
  have hle : (Λ.restrictScalars R).map q ≤ LinearMap.ker g := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [g, q, Submodule.Quotient.mk_eq_zero] using hx
  refine Submodule.smul_mono le_rfl hle ?_
  rw [← Submodule.map_smul'']
  exact Submodule.mem_map_of_mem (mem_smul_of_mem_of_mem_smul_top hk hm hmI)

end Ideal

section XStable

variable {R : Type*} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R⟦X⟧ M] [Module R M] [IsScalarTower R R⟦X⟧ M]
  {k : ℕ}

/-- An `R`-submodule stable under `X` contains every power-series multiple of each of its
`X`-power-torsion elements. -/
theorem smul_mem_of_forall_X_smul_mem {w : M} (hk : (X ^ k : R⟦X⟧) • w = 0)
    {W : Submodule R M} (hW : ∀ w ∈ W, (X : R⟦X⟧) • w ∈ W) (a : R⟦X⟧) (hw : w ∈ W) :
    a • w ∈ W := by
  rw [eq_shift_mul_X_pow_add_trunc k a, add_smul, mul_smul, hk, smul_zero, zero_add,
    ← Polynomial.eval₂_C_X_eq_coe, ← algebraMap_eq, ← Polynomial.aeval_def]
  exact Polynomial.aeval_apply_smul_mem_of_le_comap' hw _ X hW

/-- An `R`-submodule stable under `X` whose elements are killed by powers of `X`, as an
`R⟦X⟧`-submodule. -/
def submoduleOfXSMulMem {W : Submodule R M}
    (hk : ∀ w ∈ W, ∃ k : ℕ, (X ^ k : R⟦X⟧) • w = 0)
    (hW : ∀ w ∈ W, (X : R⟦X⟧) • w ∈ W) : Submodule R⟦X⟧ M where
  toAddSubmonoid := W.toAddSubmonoid
  smul_mem' a w hw := by
    obtain ⟨k, hkw⟩ := hk w hw
    exact smul_mem_of_forall_X_smul_mem hkw hW a hw

@[simp]
theorem mem_submoduleOfXSMulMem {W : Submodule R M}
    {hk : ∀ w ∈ W, ∃ k : ℕ, (X ^ k : R⟦X⟧) • w = 0}
    {hW : ∀ w ∈ W, (X : R⟦X⟧) • w ∈ W} {m : M} : m ∈ submoduleOfXSMulMem hk hW ↔ m ∈ W :=
  Iff.rfl

@[simp]
theorem restrictScalars_submoduleOfXSMulMem {W : Submodule R M}
    (hk : ∀ w ∈ W, ∃ k : ℕ, (X ^ k : R⟦X⟧) • w = 0)
    (hW : ∀ w ∈ W, (X : R⟦X⟧) • w ∈ W) :
    (submoduleOfXSMulMem hk hW).restrictScalars R = W :=
  Submodule.ext fun _ ↦ Iff.rfl

/-- An `R⟦X⟧`-submodule whose elements are killed by powers of `X` is recovered by restricting
scalars and applying `submoduleOfXSMulMem`. -/
@[simp]
theorem submoduleOfXSMulMem_restrictScalars {W : Submodule R⟦X⟧ M}
    (hk : ∀ w ∈ W, ∃ k : ℕ, (X ^ k : R⟦X⟧) • w = 0)
    (hW : ∀ w ∈ W.restrictScalars R, (X : R⟦X⟧) • w ∈ W.restrictScalars R) :
    submoduleOfXSMulMem (W := W.restrictScalars R) hk hW = W :=
  Submodule.ext fun _ ↦ Iff.rfl

/-- A finitely generated `R⟦X⟧`-submodule whose elements are killed by powers of `X` is finitely
generated over `R`: it is spanned by the `X ^ i • x` with `x` among its generators and `i` below
an exponent killing `x`. -/
theorem fg_restrictScalars_of_fg_of_forall_X_pow_smul_eq_zero {W : Submodule R⟦X⟧ M}
    (hk : ∀ w ∈ W, ∃ k : ℕ, (X ^ k : R⟦X⟧) • w = 0) (hW : W.FG) : (W.restrictScalars R).FG := by
  let : Module R[X] M := Module.compHom M (algebraMap R[X] R⟦X⟧)
  have : IsScalarTower R[X] R⟦X⟧ M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R R[X] M := IsScalarTower.of_algebraMap_smul fun r m ↦ by
    -- The polynomial module was defined by restriction along this algebra map.
    change (algebraMap R[X] R⟦X⟧ (Polynomial.C r)) • m = r • m
    simp [← algebraMap_eq]
  let W' := W.restrictScalars R[X]
  have hW' : W'.FG := by
    obtain ⟨s, hs⟩ := hW
    let P := Submodule.span R[X] (s : Set M)
    have hPW : P ≤ W' := Submodule.span_le.mpr fun x hx ↦ by
      -- Restriction of scalars retains the carrier of the power-series submodule.
      change x ∈ W
      rw [← hs]
      exact Submodule.subset_span hx
    refine ⟨s, le_antisymm hPW ?_⟩
    have hP : ∀ w ∈ P.restrictScalars R, (X : R⟦X⟧) • w ∈ P.restrictScalars R := by
      intro w hw
      have h := P.smul_mem Polynomial.X hw
      -- The polynomial action is restriction along the power-series algebra map.
      change (algebraMap R[X] R⟦X⟧ Polynomial.X) • w ∈ P at h
      simpa [algebraMap_apply'] using h
    -- Both scalar restrictions retain their carriers; use power-series closure of `P`.
    change W ≤ submoduleOfXSMulMem (W := P.restrictScalars R)
      (fun w hw ↦ hk w (hPW hw)) hP
    rw [← hs]
    exact Submodule.span_le.mpr fun x hx ↦ Submodule.subset_span hx
  exact TauCeti.Algebra.fg_restrictScalars_of_forall_pow_smul_eq_zero
    (Polynomial.adjoin_X (R := R)) hW' (fun y hy ↦ by
      obtain ⟨k, hky⟩ := hk y hy
      refine ⟨k, ?_⟩
      -- Compute the restricted polynomial action through the defining algebra map.
      change (algebraMap R[X] R⟦X⟧ (Polynomial.X ^ k)) • y = 0
      simpa [algebraMap_apply'] using hky)

end XStable

section Resolution

variable {Q : Type*} [AddCommGroup Q] [Module R⟦X⟧ Q] [Module R Q] [IsScalarTower R R⟦X⟧ Q]

/-- For `Q` killed by `X ^ k`, the image of `X ⊗ 1 - 1 ⊗ X` is the kernel of the multiplication
map `R⟦X⟧ ⊗[R] Q → Q`. -/
theorem range_koszulDiff {k : ℕ} (hk : ∀ q : Q, (X ^ k : R⟦X⟧) • q = 0) :
    LinearMap.range (koszulDiff R (X : R⟦X⟧) Q) =
      LinearMap.ker ((LinearMap.id : Q →ₗ[R] Q).liftBaseChange R⟦X⟧) := by
  refine range_koszulDiff_eq_ker fun a q ↦ ?_
  have hpoly (p : R[X]) : (p : R⟦X⟧) ⊗ₜ q - 1 ⊗ₜ ((p : R⟦X⟧) • q) ∈
      LinearMap.range (koszulDiff R (X : R⟦X⟧) Q) := by
    simpa only [Polynomial.aeval_def, algebraMap_eq, Polynomial.eval₂_C_X_eq_coe] using
      aeval_tmul_sub_mem_range_koszulDiff (z := (X : R⟦X⟧)) p q
  -- Write `a = b X ^ k + p` with `p` a polynomial. As `X ^ k` kills `q`, the relation for `b X ^ k`
  -- is `b` times the one for `X ^ k`.
  have hpow := Submodule.smul_mem _ (mk fun i ↦ coeff (i + k) a) (hpoly (.X ^ k))
  rw [eq_shift_mul_X_pow_add_trunc k a]
  simpa [add_tmul, add_smul, mul_smul, hk, smul_tmul', add_sub_assoc] using
    add_mem hpow (hpoly (trunc k a))

/-- For `Q` killed by a power of `X`, the map `X ⊗ 1 - 1 ⊗ X` on `R⟦X⟧ ⊗[R] Q` is injective. -/
theorem koszulDiff_injective {k : ℕ} (hk : ∀ q : Q, (X ^ k : R⟦X⟧) • q = 0) :
    Function.Injective (koszulDiff R (X : R⟦X⟧) Q) := by
  set f : Module.End R Q := Algebra.lsmul R R Q (X : R⟦X⟧)
  set x : Module.End R⟦X⟧ (R⟦X⟧ ⊗[R] Q) := f.baseChange R⟦X⟧
  set y : Module.End R⟦X⟧ (R⟦X⟧ ⊗[R] Q) := (X : R⟦X⟧) • 1
  have hf (n : ℕ) (q : Q) : (f ^ n) q = (X ^ n : R⟦X⟧) • q := by
    simp [f, ← map_pow]
  have hfk : f ^ k = 0 := LinearMap.ext fun q ↦ by simp [hf, hk]
  have hxk : x ^ k = 0 := by
    rw [← LinearMap.baseChange_pow, hfk, LinearMap.baseChange_zero]
  -- `(∑ yⁱ x^(k-1-i)) (y - x) = y ^ k - x ^ k = X ^ k`, and `X ^ k ⊗ 1` has a left inverse.
  have hd : koszulDiff R (X : R⟦X⟧) Q = y - x :=
    AlgebraTensorModule.curry_injective <| LinearMap.ext₂ fun a q ↦ by
      simp [x, y, f, smul_tmul']
  have hgeom : (∑ i ∈ Finset.range k, y ^ i * x ^ (k - 1 - i)) * koszulDiff R (X : R⟦X⟧) Q =
      y ^ k := by
    have hc : Commute y x := (Commute.one_left x).smul_left (X : R⟦X⟧)
    rw [hd, Commute.geom_sum₂_mul (R := Module.End R⟦X⟧ (R⟦X⟧ ⊗[R] Q)) hc k, hxk]
    exact sub_zero (y ^ k)
  have hyk : y ^ k = (X ^ k : R⟦X⟧) • 1 := by simp [y, smul_pow]
  have hy (z : R⟦X⟧ ⊗[R] Q) : (y ^ k) z = (LinearMap.mulLeft R (X ^ k : R⟦X⟧)).rTensor Q z := by
    rw [hyk]
    exact AlgebraTensorModule.smul_eq_lsmul_rTensor (R := R) (M := R⟦X⟧) _ _
  -- Multiplication by `X ^ k` on `R⟦X⟧` has the `R`-linear left inverse shifting coefficients.
  have hl : Function.LeftInverse ((cartier R 1 k).rTensor Q)
      ((LinearMap.mulLeft R (X ^ k : R⟦X⟧)).rTensor Q) :=
    fun z ↦ by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        cartier_one_comp_mulLeft_X_pow, LinearMap.rTensor_id,
        LinearMap.id_apply]
  have hinj : Function.Injective (y ^ k) := fun u v h ↦ by
    rw [hy, hy] at h
    exact hl.injective h
  intro u v huv
  apply hinj
  rw [← hgeom, mul_apply_eq_comp, mul_apply_eq_comp]
  exact congrArg _ huv

/-- **Projectivity of a submodule with `X`-power-torsion quotient.** Let `F` be a projective
`R⟦X⟧`-module and `Λ ⊆ F` a submodule containing `X ^ k F`. If `F ⧸ Λ` is projective over `R`,
then `Λ` is projective over `R⟦X⟧`. -/
theorem projective_of_projective_quotient {F : Type*} [AddCommGroup F] [Module R⟦X⟧ F]
    [Module R F] [IsScalarTower R R⟦X⟧ F] [Module.Projective R⟦X⟧ F] {Λ : Submodule R⟦X⟧ F}
    {k : ℕ} (hk : ∀ f : F, (X ^ k : R⟦X⟧) • f ∈ Λ) [Module.Projective R (F ⧸ Λ)] :
    Module.Projective R⟦X⟧ Λ := by
  have hkQ (q : F ⧸ Λ) : (X ^ k : R⟦X⟧) • q = 0 := by
    induction q using Submodule.Quotient.induction_on
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hk _
  exact projective_of_koszulDiff_injective (koszulDiff_injective hkQ) (range_koszulDiff hkQ)

end Resolution

section Subquotient

/-- **Subquotients killed by `X`.** Let `P` and `Q` be submodules of an `R⟦X⟧`-module with
`X P ⊆ Q`. The base change of `P / Q` to `R⟦X⟧ ⧸ (X)`, which is `P / Q` itself, is finite projective
of constant rank `r` over `R⟦X⟧ ⧸ (X)` exactly when `P / Q` is so over the coefficient ring `R`. -/
theorem finite_projective_rankAtStalk_subquotient_iff {M : Type*} [AddCommGroup M] [Module R⟦X⟧ M]
    [Module R M] [IsScalarTower R R⟦X⟧ M] {P Q : Submodule R⟦X⟧ M}
    (h : ∀ v ∈ P, (X : R⟦X⟧) • v ∈ Q) {r : ℕ} :
    (Module.Finite (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)})
          ((R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)}) ⊗[R⟦X⟧] P.Subquotient Q) ∧
        Module.Projective (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)})
          ((R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)}) ⊗[R⟦X⟧] P.Subquotient Q) ∧
        ∀ 𝔭, Module.rankAtStalk (R := R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)})
          ((R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)}) ⊗[R⟦X⟧] P.Subquotient Q) 𝔭 = r) ↔
      Module.Finite R (P.Subquotient Q) ∧ Module.Projective R (P.Subquotient Q) ∧
        ∀ 𝔭, Module.rankAtStalk (R := R) (P.Subquotient Q) 𝔭 = r := by
  refine TauCeti.Module.finite_projective_rankAtStalk_tensorProduct_quotient_iff
    (bijective_algebraMap_of_linearEquiv (quotientSpanXAlgEquiv R R).symm.toLinearEquiv) ?_
  rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top,
    Submodule.annihilator_subquotient P Q, Ideal.span_singleton_le_iff_mem, Submodule.mem_colon]
  exact h

end Subquotient

end TauCeti.PowerSeries
