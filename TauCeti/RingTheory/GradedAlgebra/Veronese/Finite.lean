/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Veronese.Subalgebra
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Integrality and finiteness over a Veronese subalgebra

A graded commutative ring is integral over each positive Veronese subalgebra. An algebra
of finite type over the base is therefore finite over its Veronese subalgebra.

A separate finiteness criterion, for graded domains with Noetherian Veronese subalgebra,
is adapted from [Axiom Math's `MMP`](https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/RingTheory/GradedAlgebra/VeroneseFinite.lean#L22-L125).
Each residue class of degrees embeds in the Veronese by multiplication with a suitable
power of a nonzero homogeneous element.
-/

public section

namespace TauCeti.GradedAlgebra

open _root_.DirectSum

section Veronese

variable {A R : Type*} [CommSemiring A] [CommSemiring R] [Algebra A R]
  (𝒜 : ℕ → Submodule A R) [GradedAlgebra 𝒜]

/-- The `R^(d)`-submodule of `R` spanned by the components `R_n` with `n % d = i`. -/
private def residueSpan (d i : ℕ) : Submodule (veronese 𝒜 d) R :=
  Submodule.span _ {r | ∃ n, n % d = i ∧ r ∈ 𝒜 n}

variable {𝒜} in
private theorem pow_mul_mem_of_mem {d e n : ℕ} (hd : 0 < d) (hen : e % d = n % d) {t r : R}
    (ht : t ∈ 𝒜 e) (hr : r ∈ 𝒜 n) : t ^ (d - 1) * r ∈ veronese 𝒜 d := by
  have hmem : t ^ (d - 1) * r ∈ 𝒜 ((d - 1) * e + n) :=
    SetLike.mul_mem_graded (by simpa [smul_eq_mul] using SetLike.pow_mem_graded (d - 1) ht) hr
  have hdvd : d ∣ (d - 1) * e + n := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, hen, ← Nat.mul_mod, ← Nat.add_mod, ← Nat.succ_mul,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hd, Nat.mul_mod_right]
  obtain ⟨m, hm⟩ := hdvd
  exact mem_veronese_of_mem (hm ▸ hmem)

variable {𝒜} in
private theorem pow_mul_mem_of_mem_residueSpan {d e i : ℕ} (hd : 0 < d) (hei : e % d = i)
    {t : R} (ht : t ∈ 𝒜 e) {x : R} (hx : x ∈ residueSpan 𝒜 d i) :
    t ^ (d - 1) * x ∈ veronese 𝒜 d := by
  induction hx using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨n, hn, hr⟩ := hr
    exact pow_mul_mem_of_mem hd (hei.trans hn.symm) ht hr
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]
    exact mul_mem b.property hx

private theorem residueSpan_fg [IsDomain R] {d : ℕ} (hd : 0 < d)
    [IsNoetherianRing (veronese 𝒜 d)] (i : ℕ) : (residueSpan 𝒜 d i).FG := by
  by_cases h : ∃ e t, e % d = i ∧ t ∈ 𝒜 e ∧ t ≠ 0
  · obtain ⟨e, t, hei, ht, ht0⟩ := h
    set B := veronese 𝒜 d
    let f : residueSpan 𝒜 d i →ₗ[B] B :=
      { toFun x := ⟨t ^ (d - 1) * x, pow_mul_mem_of_mem_residueSpan hd hei ht x.property⟩
        map_add' x y := Subtype.ext (by simp [mul_add])
        map_smul' b x := Subtype.ext (by
          simp only [SetLike.val_smul, Subalgebra.smul_def, RingHom.id_apply,
            MulMemClass.coe_mul, smul_eq_mul]
          ring) }
    have hf : Function.Injective f := fun x y hxy =>
      Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ ht0) (congrArg Subtype.val hxy))
    exact (Submodule.fg_top _).mp
      (Submodule.fg_of_fg_map_injective f hf (IsNoetherian.noetherian _))
  · push Not at h
    rw [residueSpan, Submodule.span_eq_bot.mpr]
    · exact Submodule.fg_bot
    · rintro r ⟨n, hn, hr⟩
      exact h n r hn hr

end Veronese

/-- A graded domain `R` is a finite module over its `d`-th Veronese subalgebra `R^(d)`,
`d ≥ 1`, as soon as `R^(d)` is a Noetherian ring. -/
theorem module_finite_veronese_of_isNoetherianRing {A R : Type*} [CommSemiring A]
    [CommSemiring R] [IsDomain R] [Algebra A R] (𝒜 : ℕ → Submodule A R) [GradedAlgebra 𝒜]
    {d : ℕ} (hd : 0 < d) [IsNoetherianRing (veronese 𝒜 d)] :
    Module.Finite (veronese 𝒜 d) R := by
  classical
  rw [Module.finite_def]
  have hsup : (⊤ : Submodule (veronese 𝒜 d) R) =
      ⨆ i : Fin d, residueSpan 𝒜 d i := by
    refine (eq_top_iff.mpr fun x _ => ?_).symm
    rw [← sum_support_decompose 𝒜 x]
    refine Submodule.sum_mem _ fun n _ => ?_
    exact Submodule.mem_iSup_of_mem (⟨n % d, Nat.mod_lt _ hd⟩ : Fin d)
      (Submodule.subset_span ⟨n, rfl, (decompose 𝒜 x n).property⟩)
  rw [hsup]
  exact Submodule.fg_iSup _ fun i => residueSpan_fg 𝒜 hd i

section Integral

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- Each homogeneous component is integral over the positive Veronese, so their sums are
integral as well. -/
theorem isIntegral_veronese {d : ℕ} (hd : 0 < d) : Algebra.IsIntegral (veronese 𝒜 d) A := by
  classical
  refine ⟨fun x ↦ ?_⟩
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  apply IsIntegral.sum
  intro n _
  apply IsIntegral.of_pow hd
  have hpow : (DirectSum.decompose 𝒜 x n : A) ^ d ∈ veronese 𝒜 d :=
    mem_veronese_of_mem (by simpa only [smul_eq_mul] using
      SetLike.pow_mem_graded d (DirectSum.decompose 𝒜 x n).property)
  exact isIntegral_algebraMap (x := (⟨_, hpow⟩ : veronese 𝒜 d))

/-- A finite-type graded algebra is finite over its positive Veronese subalgebra. -/
theorem module_finite_veronese_of_finiteType [Algebra.FiniteType R A] {d : ℕ} (hd : 0 < d) :
    Module.Finite (veronese 𝒜 d) A := by
  have : Algebra.FiniteType (veronese 𝒜 d) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ A
  exact (isIntegral_veronese 𝒜 hd).finite

end Integral

end TauCeti.GradedAlgebra
