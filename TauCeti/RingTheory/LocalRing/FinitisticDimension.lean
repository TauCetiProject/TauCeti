/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.CategoryTheory.Abelian.FinitisticDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Module.Projective.Jacobson
import TauCeti.Algebra.Module.ProjectiveCover.ModuleCat
import TauCeti.RingTheory.LocalRing.Module

/-!
# The finitistic dimension of a local semiprimary ring

Over a local ring with nilpotent Jacobson radical, a module of finite projective dimension is
projective. The ring need not be commutative and the module need not be finitely generated.

If a module `M` is not projective, then the kernel of its projective cover `P → M` lies in `J P`
and is nonzero. It is annihilated by a nonzero element `s` with `s J = 0`. A nonzero projective
module over a local ring has an element with a coordinate equal to `1`, so it is not annihilated
by `s`. Hence the kernel is not projective, and `M` does not have projective dimension one.

## Main results

* `TauCeti.projective_of_projectiveDimension_lt_top_of_isLocalRing`: a module of finite projective
  dimension over a local semiprimary ring is projective.
* `TauCeti.finitisticDimension_le_zero_of_isLocalRing`: the finitistic dimension of a local
  semiprimary ring is at most zero.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*, Trans.
  Amer. Math. Soc. 95 (1960), 466–488, Theorem 6.3.
* I. Ágoston, D. Happel, E. Lukács, L. Unger, *Finitistic dimension of standardly stratified
  algebras*, Comm. Algebra 28 (2000), 2745–2752, Lemma 2.3.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti

universe u v

variable {R : Type u} [Ring R] [IsLocalRing R] [IsSemiprimaryRing R]

/-- A local ring with nilpotent Jacobson radical has a nonzero element annihilating the radical
from the left. -/
private theorem exists_ne_zero_forall_mul_jacobson_eq_zero :
    ∃ s : R, s ≠ 0 ∧ ∀ x ∈ Ring.jacobson R, s * x = 0 := by
  classical
  have hJ := IsSemiprimaryRing.isNilpotent (R := R)
  -- Take `s` in the last nonzero power of the radical.
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hJ = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦ by
    have h1 := Nat.find_spec hJ
    rw [h, Submodule.pow_zero, Submodule.one_eq_span] at h1
    exact one_ne_zero ((Submodule.mem_bot R).mp (h1.le (Submodule.mem_span_singleton_self (1 : R))))
  have hmin : Ring.jacobson R ^ n ≠ 0 := Nat.find_min hJ (by omega)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmin
  refine ⟨s, hs0, fun x hx ↦ (Submodule.mem_bot R).mp ?_⟩
  have h := Ideal.mul_mem_mul hs hx
  rwa [← Submodule.pow_succ, ← hn, Nat.find_spec hJ] at h

/-- Over a local semiprimary ring, a projective submodule of the radical of a module is zero. -/
private theorem eq_bot_of_projective_of_le_jacobson_smul_top {M : Type*} [AddCommGroup M]
    [Module R M] {K : Submodule R M} [Module.Projective R K]
    (hK : K ≤ Ring.jacobson R • (⊤ : Submodule R M)) : K = ⊥ := by
  by_contra h
  have := Submodule.nontrivial_iff_ne_bot.mpr h
  obtain ⟨x, d, hd⟩ := Module.Projective.exists_dual_apply_eq_one_of_isLocalRing (R := R) (M := K)
  obtain ⟨s, hs, hsJ⟩ := exists_ne_zero_forall_mul_jacobson_eq_zero (R := R)
  have hsx : s • (x : M) = 0 := by
    refine Submodule.smul_induction_on (hK x.property) (fun r hr m _ ↦ ?_) fun a b ha hb ↦ ?_
    · rw [smul_smul, hsJ r hr, zero_smul]
    · rw [smul_add, ha, hb, add_zero]
  have hsx' : s • x = 0 := Subtype.ext hsx
  apply hs
  simpa [hd] using congrArg d hsx'

variable [Small.{v} R]

/-- **Over a local semiprimary ring, a module of finite projective dimension is projective.** -/
theorem projective_of_projectiveDimension_lt_top_of_isLocalRing {M : ModuleCat.{v} R}
    (hM : projectiveDimension M < ⊤) : Projective M := by
  obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff M).mp hM.ne
  clear hM
  induction n generalizing M with
  | zero => exact (projective_iff_hasProjectiveDimensionLE_zero M).mpr hn
  | succ n ih =>
    obtain ⟨P, π, hP, hπ⟩ := exists_essentialEpi_projective R M
    have hcov := isProjectiveCover_iff_projective_and_isEssentialEpi.mpr ⟨hP, hπ⟩
    have hS := LinearMap.shortExact_shortComplexKer hcov.surjective
    have := ih (M := ModuleCat.of R (LinearMap.ker π.hom))
      ((hS.hasProjectiveDimensionLT_X₃_iff n hP).mp hn)
    have := (IsProjective.iff_projective (R := R) (LinearMap.ker π.hom)).mpr this
    have := hcov.projective
    have hker := eq_bot_of_projective_of_le_jacobson_smul_top
      (hcov.ker_le_jacobson.trans_eq (jacobson_eq_jacobson_smul_top_of_projective R P))
    have e := LinearEquiv.ofBijective π.hom ⟨LinearMap.ker_eq_bot.mp hker, hcov.surjective⟩
    exact Projective.of_iso e.toModuleIso hP

/-- The finitistic dimension of a local semiprimary ring is at most zero. -/
theorem finitisticDimension_le_zero_of_isLocalRing :
    finitisticDimension (ModuleCat.{v} R) ≤ 0 :=
  (finitisticDimension_le_natCast_iff _ 0).2 fun _ hX ↦
    (projective_iff_hasProjectiveDimensionLE_zero _).1
      (projective_of_projectiveDimension_lt_top_of_isLocalRing hX)

end TauCeti
