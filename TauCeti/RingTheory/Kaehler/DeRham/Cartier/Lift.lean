/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.LinearAlgebra.Basis.Semilinear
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

* `TauCeti.KaehlerDeRham.cartierLift_eq_semilinearMap`: `ℱ` is the exterior algebra map induced by
  its restriction to `1`-forms.
* `TauCeti.KaehlerDeRham.cartierLift_algebraMap`, `TauCeti.KaehlerDeRham.cartierLift_ι_basis`,
  `TauCeti.KaehlerDeRham.cartierLift_smul`: action of `ℱ` on scalars, coordinate differentials,
  and scalar multiples.
* `TauCeti.KaehlerDeRham.eq_cartierLift`: the values on scalars and on the basis determine `ℱ`.
* `TauCeti.KaehlerDeRham.cartierLift_mem_exteriorPower`,
  `TauCeti.KaehlerDeRham.cartierLift_iterate_mem_exteriorPower`: `ℱ` and its iterates preserve
  exterior degree.
* `TauCeti.KaehlerDeRham.cartierLift_iterate_algebraMap`,
  `TauCeti.KaehlerDeRham.cartierLift_iterate_smul`,
  `TauCeti.KaehlerDeRham.extDeriv_cartierLift_iterate`: iterated action of `ℱ` on scalars,
  scalar multiples, and closedness of positive iterates.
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
    Ω[B⁄R] →ₛₗ[frobenius B p] Ω[B⁄R] :=
  (b.semilinearMapEquivFun B (frobenius B p)).symm fun i ↦ x i ^ (p - 1) • b i

/-- On a basis element `b i`, `cartierLiftOneForm p b x` sends `b i` to `x i ^ (p - 1) • b i`. -/
@[simp]
theorem cartierLiftOneForm_apply_basis (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B) (i : σ) :
    cartierLiftOneForm p b x (b i) = x i ^ (p - 1) • b i :=
  b.semilinearMapEquivFun_symm_apply_basis B (frobenius B p) _ i

/-- **Local Cartier lifting `ℱ`** on a coordinate chart (Katz, (3.4.1.8)–(3.4.1.9)): the
`p`-semilinear graded ring endomorphism of `ExteriorAlgebra B Ω[B⁄R]` sending `h ↦ h ^ p` and
`b i ↦ x i ^ (p - 1) • b i`. -/
noncomputable def cartierLift (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B) :
    ExteriorAlgebra B Ω[B⁄R] →+* ExteriorAlgebra B Ω[B⁄R] :=
  ExteriorAlgebra.semilinearMap (cartierLiftOneForm p b x)

/-- `cartierLift` is the ring endomorphism induced by the semilinear map `cartierLiftOneForm`. -/
theorem cartierLift_eq_semilinearMap (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B) :
    cartierLift p b x = ExteriorAlgebra.semilinearMap (cartierLiftOneForm p b x) := (rfl)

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

/-- The local Cartier lift is the only ring endomorphism of `ExteriorAlgebra B Ω[B⁄R]` that sends
`h` to `h ^ p` on scalars and `b i` to `x i ^ (p - 1) • b i` on the basis of `1`-forms. -/
theorem eq_cartierLift (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B)
    {f : ExteriorAlgebra B Ω[B⁄R] →+* ExteriorAlgebra B Ω[B⁄R]}
    (hf : ∀ h : B, f (algebraMap B _ h) = algebraMap B _ (h ^ p))
    (hfb : ∀ i, f (ExteriorAlgebra.ι B (b i)) = x i ^ (p - 1) • ExteriorAlgebra.ι B (b i)) :
    f = cartierLift p b x :=
  ExteriorAlgebra.ringHom_ext_of_span_eq_top b.span_eq
    (fun h ↦ by rw [hf, cartierLift_algebraMap]) (fun i ↦ by rw [hfb, cartierLift_ι_basis])

/-- The local Cartier lift preserves every exterior power `⋀[B]^n Ω[B⁄R]`. -/
theorem cartierLift_mem_exteriorPower (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B) {n : ℕ}
    {ω : ExteriorAlgebra B Ω[B⁄R]} (hω : ω ∈ ⋀[B]^n Ω[B⁄R]) :
    cartierLift p b x ω ∈ ⋀[B]^n Ω[B⁄R] :=
  ExteriorAlgebra.semilinearMap_mem_exteriorPower _ hω

/-- On a coordinate chart where `b i = D R B (x i)`, every value of `cartierLift` is closed. -/
theorem cartierLift_mem_cycles (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B)
    (hb : ∀ i, b i = D R B (x i)) (ω : ExteriorAlgebra B Ω[B⁄R]) :
    cartierLift p b x ω ∈ (isDGAlgebra R B).cycles := by
  induction ω using ExteriorAlgebra.induction_of_span_eq_top b.span_eq with
  | algebraMap h =>
    rw [cartierLift_algebraMap]
    exact algebraMap_pow_mem_cycles (R := R) (CharP.cast_eq_zero B p) h
  | ι i =>
    rw [cartierLift_ι_basis, hb i]
    exact pow_smul_ι_D_mem_cycles (R := R) (x i) (p - 1)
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
  have h_scalar (h : B) : f (algebraMap B _ h) = inverseCartier p R B (algebraMap B _ h) := by
    simp only [f, RingHom.comp_apply, inverseCartier_algebraMap]
    exact congrArg _ (Subtype.ext (cartierLift_algebraMap p b x h))
  suffices hf : f = inverseCartier p R B from RingHom.congr_fun hf ω
  refine ExteriorAlgebra.ringHom_ext_of_span_eq_top b.span_eq h_scalar fun i ↦ ?_
  rw [hb i, inverseCartier_ι_D]
  refine congrArg _ (Subtype.ext ?_)
  rw [RingHom.codRestrict_apply]
  simpa only [hb i] using cartierLift_ι_basis p b x i

/-- On scalars, the `m`-fold iterate of `cartierLift` raises to the `p ^ m`-th power. -/
@[simp]
theorem cartierLift_iterate_algebraMap (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B) (m : ℕ) (h : B) :
    (cartierLift p b x)^[m] (algebraMap B _ h) = algebraMap B _ (h ^ (p ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, cartierLift_algebraMap, ← pow_mul, ← pow_succ]

/-- The `m`-fold iterate of `cartierLift` is `p ^ m`-semilinear over `B`. -/
@[simp]
theorem cartierLift_iterate_smul (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B) (m : ℕ) (h : B)
    (ω : ExteriorAlgebra B Ω[B⁄R]) :
    (cartierLift p b x)^[m] (h • ω) = h ^ (p ^ m) • (cartierLift p b x)^[m] ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, cartierLift_smul, ← pow_mul, ← pow_succ]

/-- Every iterate of `cartierLift` preserves every exterior power `⋀[B]^n Ω[B⁄R]`. -/
theorem cartierLift_iterate_mem_exteriorPower (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B)
    (m : ℕ) {n : ℕ} {ω : ExteriorAlgebra B Ω[B⁄R]} (hω : ω ∈ ⋀[B]^n Ω[B⁄R]) :
    (cartierLift p b x)^[m] ω ∈ ⋀[B]^n Ω[B⁄R] := by
  induction m with
  | zero => exact hω
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact cartierLift_mem_exteriorPower p b x ih

/-- Every positive iterate of `cartierLift` has zero exterior derivative. -/
theorem extDeriv_cartierLift_iterate (b : Module.Basis σ B Ω[B⁄R]) (x : σ → B)
    (hb : ∀ i, b i = D R B (x i)) (m : ℕ) (ω : ExteriorAlgebra B Ω[B⁄R]) :
    extDeriv R B ((cartierLift p b x)^[m + 1] ω) = 0 := by
  rw [Function.iterate_succ_apply']
  exact extDeriv_cartierLift p b x hb _

end TauCeti.KaehlerDeRham
