/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.InverseCartier

/-!
# Local Cartier lifting on a coordinate chart

Let `B` be a commutative `R`-algebra of prime characteristic `p` equipped with coordinates
`x : σ → B` whose differentials `D R B (x i)` form a `B`-basis `b : Module.Basis σ B Ω[B⁄R]`.
Using `ExteriorAlgebra.semilinearMap` along `frobenius B p`, this file constructs the unique
`p`-semilinear graded ring endomorphism

`ℱ = KaehlerDeRham.cartierLift p b x` on `ExteriorAlgebra B Ω[B⁄R]`

satisfying `ℱ (algebraMap B _ h) = algebraMap B _ (h ^ p)` and `ℱ (dx_i) = x_i ^ (p - 1) • dx_i`
(Katz, (3.4.1.8)–(3.4.1.9) and (3.5.0.1)).

We show that:
* `ℱ` preserves each exterior power `⋀[B]^n Ω[B⁄R]` (`cartierLift_mem_exteriorPower`);
* `ℱ` takes values in closed forms (`extDeriv_cartierLift`);
* `ℱ` lifts the inverse Cartier operator `inverseCartier p R B` to the cycle level
  (`quotientMk_cartierLift`).

## Main definitions

* `TauCeti.KaehlerDeRham.cartierLiftOneForm`: the `frobenius B p`-semilinear endomorphism of
  `Ω[B⁄R]` sending `b i` to `x i ^ (p - 1) • b i`.
* `TauCeti.KaehlerDeRham.cartierLift`: the `p`-semilinear ring endomorphism `ℱ` of
  `ExteriorAlgebra B Ω[B⁄R]` on a coordinate chart.

## Main results

* `TauCeti.KaehlerDeRham.cartierLift_algebraMap`, `TauCeti.KaehlerDeRham.cartierLift_ι_basis`,
  `TauCeti.KaehlerDeRham.cartierLift_smul`: action of `ℱ` on scalars, coordinate differentials,
  and scalar multiples.
* `TauCeti.KaehlerDeRham.cartierLift_mem_exteriorPower`: `ℱ` preserves exterior degree.
* `TauCeti.KaehlerDeRham.extDeriv_cartierLift`: every value of `ℱ` is closed.
* `TauCeti.KaehlerDeRham.quotientMk_cartierLift`: `[ℱ ω] = inverseCartier p R B ω`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (3.4.1.8)–(3.4.1.9) and (3.5.0.1).
-/

public section

open KaehlerDifferential

namespace TauCeti.KaehlerDeRham

variable (p : ℕ) [hp : Fact p.Prime] {R B σ : Type*} [CommRing R] [CommRing B] [Algebra R B]
  [CharP B p]

/-- The `frobenius B p`-semilinear endomorphism of `Ω[B⁄R]` sending the basis vector `b i` to
`x i ^ (p - 1) • b i`. -/
noncomputable def cartierLiftOneForm (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B) :
    Ω[B⁄R] →ₛₗ[frobenius B p] Ω[B⁄R] where
  toFun ω := (b.repr ω).sum fun i c ↦ (c ^ p * x i ^ (p - 1)) • b i
  map_add' ω₁ ω₂ := by
    rw [map_add, Finsupp.sum_add_index']
    · intro i; simp [zero_pow hp.out.ne_zero]
    · intro i c₁ c₂
      rw [add_pow_char c₁ c₂, add_mul, add_smul]
  map_smul' r ω := by
    rw [_root_.map_smul b.repr r ω, frobenius_def, Finsupp.smul_sum]
    have hsum : (r • b.repr ω).sum (fun i c ↦ (c ^ p * x i ^ (p - 1)) • b i) =
        (b.repr ω).sum (fun i c ↦ ((r * c) ^ p * x i ^ (p - 1)) • b i) := by
      refine (Finsupp.sum_of_support_subset (r • b.repr ω) Finsupp.support_smul _
        (fun i _ ↦ by simp [zero_pow hp.out.ne_zero])).trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_apply, smul_eq_mul]
    rw [hsum]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [mul_pow, mul_assoc, mul_smul]

/-- On a basis element `b i`, `cartierLiftOneForm p b x` sends `b i` to `x i ^ (p - 1) • b i`. -/
@[simp]
theorem cartierLiftOneForm_apply_basis (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B) (i : σ) :
    cartierLiftOneForm p b x (b i) = x i ^ (p - 1) • b i := by
  simp [cartierLiftOneForm, Finsupp.sum_single_index, zero_pow hp.out.ne_zero]

/-- **Local Cartier lifting `ℱ`** on a coordinate chart (Katz, (3.4.1.8)–(3.4.1.9)): the
`p`-semilinear graded ring endomorphism of `ExteriorAlgebra B Ω[B⁄R]` sending `h ↦ h ^ p` and
`b i ↦ x i ^ (p - 1) • b i`. -/
noncomputable def cartierLift (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B) :
    ExteriorAlgebra B Ω[B⁄R] →+* ExteriorAlgebra B Ω[B⁄R] :=
  ExteriorAlgebra.semilinearMap (cartierLiftOneForm p b x)

@[simp]
theorem cartierLift_algebraMap (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B) (h : B) :
    cartierLift p b x (algebraMap B _ h) = algebraMap B _ (h ^ p) := by
  simp [cartierLift, frobenius_def]

@[simp]
theorem cartierLift_ι (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B) (ω : Ω[B⁄R]) :
    cartierLift p b x (ExteriorAlgebra.ι B ω) =
      ExteriorAlgebra.ι B (cartierLiftOneForm p b x ω) :=
  ExteriorAlgebra.semilinearMap_ι _ ω

theorem cartierLift_ι_basis (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B) (i : σ) :
    cartierLift p b x (ExteriorAlgebra.ι B (b i)) =
      x i ^ (p - 1) • ExteriorAlgebra.ι B (b i) := by
  rw [cartierLift_ι, cartierLiftOneForm_apply_basis, LinearMap.map_smul]

@[simp]
theorem cartierLift_smul (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B) (h : B)
    (ω : ExteriorAlgebra B Ω[B⁄R]) :
    cartierLift p b x (h • ω) = h ^ p • cartierLift p b x ω := by
  rw [cartierLift]
  simpa only [frobenius_def] using
    ExteriorAlgebra.semilinearMap_smul (cartierLiftOneForm p b x) h ω

/-- The local Cartier lift preserves every exterior power `⋀[B]^n Ω[B⁄R]`. -/
theorem cartierLift_mem_exteriorPower (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B) {n : ℕ}
    {ω : ExteriorAlgebra B Ω[B⁄R]} (hω : ω ∈ ⋀[B]^n Ω[B⁄R]) :
    cartierLift p b x ω ∈ ⋀[B]^n Ω[B⁄R] :=
  ExteriorAlgebra.semilinearMap_mem_exteriorPower _ hω

/-- On a coordinate chart where `b i = D R B (x i)`, every value of `cartierLift` is closed. -/
theorem cartierLift_mem_cycles (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B)
    (hb : ∀ i, b i = D R B (x i)) (ω : ExteriorAlgebra B Ω[B⁄R]) :
    cartierLift p b x ω ∈ (isDGAlgebra R B).cycles := by
  induction ω using ExteriorAlgebra.induction with
  | algebraMap h =>
    rw [cartierLift_algebraMap]
    exact algebraMap_pow_mem_cycles (R := R) (CharP.cast_eq_zero B p) h
  | ι η =>
    rw [cartierLift_ι, ← b.linearCombination_repr η, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_sum]
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    rw [LinearMap.map_smulₛₗ, frobenius_def, cartierLiftOneForm_apply_basis,
      LinearMap.map_smul, LinearMap.map_smul, hb i, Algebra.smul_def]
    exact Subalgebra.mul_mem _
      (algebraMap_pow_mem_cycles (R := R) (CharP.cast_eq_zero B p) _)
      (pow_smul_ι_D_mem_cycles (R := R) (x i) (p - 1))
  | mul u v hu hv =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ hu hv
  | add u v hu hv =>
    rw [map_add]
    exact Subalgebra.add_mem _ hu hv

/-- Every value of `cartierLift` has zero exterior derivative. -/
@[simp]
theorem extDeriv_cartierLift (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B)
    (hb : ∀ i, b i = D R B (x i)) (ω : ExteriorAlgebra B Ω[B⁄R]) :
    extDeriv R B (cartierLift p b x ω) = 0 :=
  (IsDGAlgebra.mem_cycles _).mp (cartierLift_mem_cycles p b x hb ω)

/-- **The local Cartier lift lifts `C⁻¹`** (Katz, (3.5.0.1)): the cohomology class of
`cartierLift p b x ω` equals `inverseCartier p R B ω`. -/
theorem quotientMk_cartierLift (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B)
    (hb : ∀ i, b i = D R B (x i)) (ω : ExteriorAlgebra B Ω[B⁄R]) :
    Ideal.Quotient.mk (isDGAlgebra R B).boundaries.asIdeal
        ⟨cartierLift p b x ω, cartierLift_mem_cycles p b x hb ω⟩ =
      inverseCartier p R B ω := by
  let f : ExteriorAlgebra B Ω[B⁄R] →+* (isDGAlgebra R B).Cohomology :=
    (Ideal.Quotient.mk (isDGAlgebra R B).boundaries.asIdeal).comp
      ((cartierLift p b x).codRestrict (isDGAlgebra R B).cycles (cartierLift_mem_cycles p b x hb))
  suffices hf : f = inverseCartier p R B from RingHom.congr_fun hf ω
  refine ExteriorAlgebra.ringHom_ext (fun h ↦ ?_) (fun η ↦ ?_)
  · simp only [f, RingHom.comp_apply, inverseCartier_algebraMap]
    exact congrArg _ (Subtype.ext (cartierLift_algebraMap p b x h))
  · rw [← b.linearCombination_repr η, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, Algebra.smul_def, map_mul, map_mul]
    congr 1
    · simp only [f, RingHom.comp_apply, inverseCartier_algebraMap]
      exact congrArg _ (Subtype.ext (cartierLift_algebraMap p b x _))
    · simp only [f, RingHom.comp_apply, hb i, inverseCartier_ι_D]
      refine congrArg _ (Subtype.ext ?_)
      change cartierLift p b x (ExteriorAlgebra.ι B (D R B (x i))) =
        x i ^ (p - 1) • ExteriorAlgebra.ι B (D R B (x i))
      rw [← hb i, cartierLift_ι_basis, hb i]

end TauCeti.KaehlerDeRham
