/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.LocalProperties.Invertible
import TauCeti.RingTheory.Finiteness.Nakayama.Basic

/-!
# Invertibility from one-dimensional fibres

A finite module `M` over a commutative ring `R` all of whose fibres have dimension at most one is
locally cyclic, but need not be invertible: `R ⧸ I` is an example. The obstruction is the
annihilator. If the annihilator of `M` dies in an `R`-algebra `A` and the fibres of `A ⊗[R] M` at
the maximal ideals of `A` have dimension at most one, then `A ⊗[R] M` is invertible over `A`. In
particular a faithful finite module with fibres of dimension at most one is invertible. The
annihilator of `M` dies in `A` for instance when `A` acts faithfully on the module of `R`-linear
maps `M → A`.

No flatness is assumed, and `A` may have nilpotents. This is what turns a condition on fibres,
together with the vanishing of an ideal, into a statement about line bundles over a nonreduced base.

## Main results

* `Module.annihilator_le_ker_algebraMap`: if `A` acts faithfully on the `R`-linear maps `M → A`,
  the annihilator of `M` dies in `A`.
* `Module.Invertible.tensorProduct_of_annihilator_le_ker`: invertibility of `A ⊗[R] M`.
* `Module.Invertible.of_faithfulSMul_of_finrank_residueField_le_one`: the case `A = R`.
-/

public section

open TensorProduct

/-- If an `R`-algebra `A` acts faithfully on the module of `R`-linear maps `M → A`, then the
annihilator of `M` vanishes in `A`. -/
theorem Module.annihilator_le_ker_algebraMap {R A M : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [FaithfulSMul A (M →ₗ[R] A)] :
    annihilator R M ≤ RingHom.ker (algebraMap R A) := by
  refine fun r hr ↦ RingHom.mem_ker.2 (FaithfulSMul.eq_of_smul_eq_smul (α := M →ₗ[R] A) fun φ ↦ ?_)
  ext x
  rw [LinearMap.smul_apply, algebraMap_smul, ← φ.map_smul, mem_annihilator.1 hr, φ.map_zero,
    zero_smul, LinearMap.zero_apply]

namespace Module.Invertible

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Let `v : M` generate `M` after multiplication by an element `r : R` that is invertible in an
`R`-algebra `C`. If the annihilator of `M` dies in `C`, then `1 ⊗ v` is a basis of `C ⊗[R] M`. -/
private theorem nonempty_linearEquiv_of_smul_mem_span_singleton {C : Type*} [CommRing C]
    [Algebra R C] (hM : annihilator R M ≤ RingHom.ker (algebraMap R C)) {v : M} {r : R}
    (hr : IsUnit (algebraMap R C r)) (hv : ∀ x : M, r • x ∈ Submodule.span R {v}) :
    Nonempty (C ⊗[R] M ≃ₗ[C] C) := by
  -- A scalar killing `v` dies in `C`, since its product with `r` kills `M`.
  have key {s t : R} (h : s • v = t • v) : algebraMap R C s = algebraMap R C t := by
    rw [← sub_eq_zero, ← map_sub, ← hr.mul_right_eq_zero, ← map_mul]
    refine hM (mem_annihilator.2 fun x ↦ ?_)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hv x)
    rw [mul_comm, mul_smul, ← ha, smul_comm, sub_smul, h, sub_self, smul_zero]
  choose a ha using fun x ↦ Submodule.mem_span_singleton.1 (hv x)
  obtain ⟨u, hu⟩ := hr
  -- The coordinate `x ↦ r⁻¹ a(x)`, where `r x = a(x) v`.
  let ψ : M →ₗ[R] C :=
    { toFun x := u⁻¹ • algebraMap R C (a x)
      map_add' x y := by
        rw [← smul_add, ← map_add, key (t := a x + a y) (by rw [ha, add_smul, ha, ha, smul_add])]
      map_smul' s x := by
        rw [RingHom.id_apply, smul_comm, Algebra.smul_def s, ← map_mul,
          key (t := s * a x) (by rw [ha, mul_smul, ha, smul_comm])] }
  refine ⟨.ofLinearMap (ψ.liftBaseChange C) (LinearMap.toSpanSingleton C _ (1 ⊗ₜ v)) ?_ ?_⟩
  · ext
    have : algebraMap R C (a v) = u := (key (ha v)).trans hu.symm
    simp [ψ, this, Units.smul_def]
  · ext x
    have : algebraMap R C (a x) ⊗ₜ[R] v = (u : C) ⊗ₜ[R] x := by
      rw [Algebra.algebraMap_eq_smul_one, smul_tmul, ha, tmul_smul, smul_tmul', hu,
        ← Algebra.algebraMap_eq_smul_one]
    have hψ : ψ x ⊗ₜ[R] v = (1 : C) ⊗ₜ[R] x := by
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Units.smul_def]
      rw [← smul_tmul', this, smul_tmul', smul_eq_mul, Units.inv_mul]
    simpa [smul_tmul'] using hψ

/-- **Invertibility from one-dimensional fibres.** Let `M` be a finite `R`-module whose annihilator
dies in the `R`-algebra `A`. If the fibres of `A ⊗[R] M` at the maximal ideals of `A` have
dimension at most one, then `A ⊗[R] M` is an invertible `A`-module. -/
theorem tensorProduct_of_annihilator_le_ker {A : Type*} [CommRing A] [Algebra R A]
    [Module.Finite R M] (hM : annihilator R M ≤ RingHom.ker (algebraMap R A))
    (h : ∀ (m : Ideal A) [m.IsMaximal],
      finrank m.ResidueField (m.ResidueField ⊗[R] M) ≤ 1) :
    Module.Invertible A (A ⊗[R] M) := by
  refine .of_localized_maximal fun m _ ↦ ?_
  let C := Localization.AtPrime m
  obtain ⟨v, r, hr, hv⟩ := exists_smul_mem_span_range_of_finrank_le (R := R) (h m)
  have hrC : IsUnit (algebraMap R C r) := by
    rw [IsScalarTower.algebraMap_apply R A C, IsLocalization.AtPrime.isUnit_to_map_iff C m]
    rwa [IsScalarTower.algebraMap_apply R A, ne_eq, Ideal.algebraMap_residueField_eq_zero] at hr
  have hMC : annihilator R M ≤ RingHom.ker (algebraMap R C) := by
    rw [IsScalarTower.algebraMap_eq R A C]
    exact hM.trans fun _ hx ↦ by simp [RingHom.mem_ker.1 hx]
  obtain ⟨e⟩ := nonempty_linearEquiv_of_smul_mem_span_singleton hMC (v := v 0) hrC
    (by simpa [Set.range_unique] using hv)
  exact .congr ((LocalizedModule.equivTensorProduct m.primeCompl (A ⊗[R] M)) ≪≫ₗ
    AlgebraTensorModule.cancelBaseChange R A C C M ≪≫ₗ e).symm

/-- A faithful finite module whose fibres at the maximal ideals have dimension at most one is
invertible. -/
theorem of_faithfulSMul_of_finrank_residueField_le_one [Module.Finite R M] [FaithfulSMul R M]
    (h : ∀ (m : Ideal R) [m.IsMaximal],
      finrank m.ResidueField (m.ResidueField ⊗[R] M) ≤ 1) :
    Module.Invertible R M :=
  have := tensorProduct_of_annihilator_le_ker (R := R) (M := M) (A := R)
    (by rw [annihilator_eq_bot.2 inferInstance]; exact bot_le) h
  .congr (TensorProduct.lid R M)

end Module.Invertible
