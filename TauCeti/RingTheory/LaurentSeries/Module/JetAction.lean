/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Module.Lattice
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.RingTheory.LaurentSeries.Ramified
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Finite Laurent windows as modules over finite jets

The finite-jet module `latticeQuotient R V a b` keeps the coefficients of a Laurent series in
degrees `a ≤ n < b`. Main already makes it a module over `R⟦X⟧`
(`TauCeti.HahnModule.latticeQuotientPowerSeriesModule`), killed by `Xⁿ` when `b ≤ a + n`. This
file records what that action depends on and how it transforms.

* **Finite jets.** If `b ≤ a + n`, the action factors through `R⟦X⟧ ⧸ (Xⁿ)`: series congruent
  modulo `Xⁿ` act equally, and a series acts as its truncation `trunc n p`. For the windows
  `[-m, 1)`, that is `X⁻ᵐ R⟦X⟧ / X R⟦X⟧`, this is an instance of
  `Module (R⟦X⟧ ⧸ (X ^ (m + 1)))`. The jet must be taken modulo `X ^ (m + 1)`, not `X ^ m`,
  because the window keeps the degree-`0` coefficient.
* **Rescaling.** For a unit `u`, `X ↦ u X` preserves every lattice and induces
  `latticeQuotientRescale u`, which multiplies the coefficient in degree `k` by `uᵏ`. It is
  semilinear for the jet action along `PowerSeries.rescale u`, and multiplicative in `u`.
* **Expansion.** `X ↦ Xᵈ` sends the window `[a, b)` to `[d a, b')` whenever `b' ≤ d b`, inducing
  `latticeQuotientExpand`. It is semilinear along `PowerSeries.expand d`.

## Main results

* `TauCeti.HahnModule.isTorsionBySet_latticeQuotient`,
  `TauCeti.HahnModule.smul_latticeQuotient_eq_of_sub_mem`,
  `TauCeti.HahnModule.trunc_smul_latticeQuotient`: the action depends only on the finite jet.
* `TauCeti.HahnModule.latticeQuotientJetModule`: the windows `[-m, 1)` as modules over
  `R⟦X⟧ ⧸ (X ^ (m + 1))`.
* `TauCeti.HahnModule.latticeQuotientRescale`, `TauCeti.HahnModule.latticeQuotientExpand` and
  their coordinate formulas, semilinearity and composition laws.
-/

public noncomputable section

open PowerSeries HahnSeries
open scoped LaurentSeries PowerSeries

namespace TauCeti.HahnModule

open _root_.HahnModule

section Jet

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- The window `[a, b)` is killed by the ideal `(Xⁿ)` whenever `b ≤ a + n`. -/
theorem isTorsionBySet_latticeQuotient {a b : ℤ} {n : ℕ} (h : b ≤ a + n) :
    Module.IsTorsionBySet R⟦X⟧ (latticeQuotient R V a b) (Ideal.span {(X : R⟦X⟧) ^ n}) := by
  rw [← Ideal.submodule_span_eq, Module.isTorsionBySet_span_singleton_iff]
  intro x
  exact X_pow_smul_latticeQuotient_eq_zero R V a b n h x

variable {R V}

/-- **The action depends only on the finite jet.** Series congruent modulo `Xⁿ` act equally on
the window `[a, b)` when `b ≤ a + n`. -/
theorem smul_latticeQuotient_eq_of_sub_mem {a b : ℤ} {n : ℕ} (h : b ≤ a + n) {p p' : R⟦X⟧}
    (hp : p - p' ∈ Ideal.span {(X : R⟦X⟧) ^ n}) (x : latticeQuotient R V a b) :
    p • x = p' • x := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hp
  have H : (p - p') • x = 0 := by
    rw [hc, mul_comm, mul_smul, X_pow_smul_latticeQuotient_eq_zero R V a b n h, smul_zero]
  rwa [sub_smul, sub_eq_zero] at H

/-- A power series and its truncation below `Xⁿ` differ by a multiple of `Xⁿ`. -/
theorem sub_trunc_mem_span_X_pow (n : ℕ) (p : R⟦X⟧) :
    p - (trunc n p : R⟦X⟧) ∈ Ideal.span {(X : R⟦X⟧) ^ n} := by
  rw [Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro m hm
  simp [Polynomial.coeff_coe, coeff_trunc, hm]

/-- On the window `[a, b)` with `b ≤ a + n`, a power series acts as its truncation below `Xⁿ`. -/
theorem trunc_smul_latticeQuotient {a b : ℤ} {n : ℕ} (h : b ≤ a + n) (p : R⟦X⟧)
    (x : latticeQuotient R V a b) : (trunc n p : R⟦X⟧) • x = p • x :=
  (smul_latticeQuotient_eq_of_sub_mem h (sub_trunc_mem_span_X_pow n p) x).symm

variable (R V) in
/-- **Principal parts as modules over finite jets.** The window `[-m, 1)`, that is
`X⁻ᵐ R⟦X⟧ / X R⟦X⟧` with the degree-`0` coefficient kept, is a module over the jets
`R⟦X⟧ ⧸ (X ^ (m + 1))`. -/
instance latticeQuotientJetModule (m : ℕ) :
    Module (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ (m + 1)}) (latticeQuotient R V (-m) 1) :=
  (isTorsionBySet_latticeQuotient R V (by push_cast; omega)).module

/-- The jet action is computed on any representative power series. -/
@[simp]
theorem jet_smul_latticeQuotient (m : ℕ) (p : R⟦X⟧) (x : latticeQuotient R V (-m) 1) :
    (Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ (m + 1)}) p) • x = p • x :=
  (rfl)

end Jet

section Scalar

variable {R : Type*} [CommRing R]

/-- The power-series action on scalar Laurent series is multiplication. -/
theorem _root_.HahnModule.of_symm_powerSeries_smul (p : R⟦X⟧) (f : HahnModule ℤ R R) :
    (of R).symm (p • f) = (p : R⸨X⸩) * (of R).symm f := by
  rw [_root_.HahnModule.powerSeries_smul, ← of_symm_smul_of_eq_mul, Equiv.apply_symm_apply]

/-! ### Rescaling -/

/-- Rescaling `X ↦ u X` on scalar Laurent series, read in the Hahn module. -/
def _root_.HahnModule.rescaleHahn (u : Rˣ) : HahnModule ℤ R R →ₗ[R] HahnModule ℤ R R where
  toFun f := of R (TauCeti.LaurentSeries.rescale u ((of R).symm f))
  map_add' f g := by simp only [of_symm_add, map_add, of_add]
  map_smul' r f := by
    change of R (TauCeti.LaurentSeries.rescale u (r • (of R).symm f)) = _
    rw [map_smul]
    rfl

theorem _root_.HahnModule.of_symm_rescaleHahn (u : Rˣ) (f : HahnModule ℤ R R) :
    (of R).symm (rescaleHahn u f) = TauCeti.LaurentSeries.rescale u ((of R).symm f) := by
  simp [rescaleHahn]

@[simp]
theorem _root_.HahnModule.rescaleHahn_of (u : Rˣ) (F : R⸨X⸩) :
    rescaleHahn u (of R F) = of R (TauCeti.LaurentSeries.rescale u F) := by
  simp [rescaleHahn]

/-- Rescaling preserves every lattice. -/
theorem _root_.HahnModule.rescaleHahn_mem_lattice (u : Rˣ) {a : ℤ} {f : HahnModule ℤ R R}
    (hf : f ∈ lattice R R a) : rescaleHahn u f ∈ lattice R R a := by
  rw [mem_lattice_iff] at hf ⊢
  intro n hn
  rw [of_symm_rescaleHahn, TauCeti.LaurentSeries.coeff_rescale, hf n hn, mul_zero]

/-- The map induced by rescaling `X ↦ u X` on the window `[a, b)`. -/
def latticeQuotientRescale (u : Rˣ) (a b : ℤ) :
    latticeQuotient R R a b →ₗ[R] latticeQuotient R R a b :=
  Submodule.mapQ _ _ ((rescaleHahn u).restrict fun _ hf ↦ rescaleHahn_mem_lattice u hf)
    fun _ hf ↦ rescaleHahn_mem_lattice u hf

@[simp]
theorem latticeQuotientRescale_mk (u : Rˣ) {a b : ℤ} (f : lattice R R a) :
    latticeQuotientRescale u a b (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨rescaleHahn u f, rescaleHahn_mem_lattice u f.property⟩ :=
  (rfl)

/-- Rescaling multiplies the coefficient in degree `k` by `uᵏ`. -/
theorem latticeQuotientEquiv_rescale (u : Rˣ) {a b : ℤ} (x : latticeQuotient R R a b)
    (k : Finset.Ico a b) :
    latticeQuotientEquiv R R a b (latticeQuotientRescale u a b x) k =
      ((u ^ (k : ℤ) : Rˣ) : R) * latticeQuotientEquiv R R a b x k := by
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
    rw [latticeQuotientRescale_mk, latticeQuotientEquiv_mk, latticeQuotientEquiv_mk,
      of_symm_rescaleHahn, TauCeti.LaurentSeries.coeff_rescale]

/-- **Rescaling is semilinear for the jet action**, along `PowerSeries.rescale u`. -/
theorem latticeQuotientRescale_smul (u : Rˣ) {a b : ℤ} (p : R⟦X⟧)
    (x : latticeQuotient R R a b) :
    latticeQuotientRescale u a b (p • x) =
      PowerSeries.rescale (u : R) p • latticeQuotientRescale u a b x := by
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
    rw [smul_latticeQuotient_mk, latticeQuotientRescale_mk, latticeQuotientRescale_mk,
      smul_latticeQuotient_mk]
    congr 2
    apply (of R).symm.injective
    rw [of_symm_rescaleHahn, of_symm_powerSeries_smul, of_symm_powerSeries_smul,
      of_symm_rescaleHahn, map_mul, TauCeti.LaurentSeries.rescale_coe]

/-- Rescalings compose multiplicatively. -/
theorem latticeQuotientRescale_mul (u v : Rˣ) {a b : ℤ} (x : latticeQuotient R R a b) :
    latticeQuotientRescale (u * v) a b x =
      latticeQuotientRescale u a b (latticeQuotientRescale v a b x) := by
  apply (latticeQuotientEquiv R R a b).injective
  funext k
  rw [latticeQuotientEquiv_rescale, latticeQuotientEquiv_rescale, latticeQuotientEquiv_rescale,
    mul_zpow, Units.val_mul, mul_assoc]

/-! ### Expansion -/

/-- Expansion `X ↦ Xᵈ` on scalar Laurent series, read in the Hahn module. -/
def _root_.HahnModule.expandHahn (d : ℕ+) : HahnModule ℤ R R →ₗ[R] HahnModule ℤ R R where
  toFun f := of R (_root_.LaurentSeries.expand R d ((of R).symm f))
  map_add' f g := by simp only [of_symm_add, map_add, of_add]
  map_smul' r f := by
    change of R (_root_.LaurentSeries.expand R d (r • (of R).symm f)) = _
    rw [← HahnSeries.C_mul_eq_smul, map_mul, HahnSeries.C_apply,
      _root_.LaurentSeries.expand_single, mul_zero, ← HahnSeries.C_apply, HahnSeries.C_mul_eq_smul]
    rfl

theorem _root_.HahnModule.of_symm_expandHahn (d : ℕ+) (f : HahnModule ℤ R R) :
    (of R).symm (expandHahn d f) = _root_.LaurentSeries.expand R d ((of R).symm f) := by
  simp [expandHahn]

@[simp]
theorem _root_.HahnModule.expandHahn_of (d : ℕ+) (F : R⸨X⸩) :
    expandHahn d (of R F) = of R (_root_.LaurentSeries.expand R d F) := by
  simp [expandHahn]

/-- Expansion sends the lattice at `a` into the lattice at `d a`. -/
theorem _root_.HahnModule.expandHahn_mem_lattice (d : ℕ+) {a : ℤ} {f : HahnModule ℤ R R}
    (hf : f ∈ lattice R R a) : expandHahn d f ∈ lattice R R ((d : ℤ) * a) := by
  rw [mem_lattice_iff] at hf ⊢
  intro n hn
  rw [of_symm_expandHahn]
  by_cases hd : (d : ℤ) ∣ n
  · obtain ⟨j, rfl⟩ := hd
    rw [_root_.LaurentSeries.coeff_expand_mul]
    exact hf j (lt_of_mul_lt_mul_left hn (by positivity))
  · exact _root_.LaurentSeries.coeff_expand_of_not_dvd d _ hd

/-- The map induced by expansion `X ↦ Xᵈ` from the window `[a, b)` to the window `[d a, b')`,
for `b' ≤ d b`. -/
def latticeQuotientExpand (d : ℕ+) (a : ℤ) {b b' : ℤ} (hb : b' ≤ (d : ℤ) * b) :
    latticeQuotient R R a b →ₗ[R] latticeQuotient R R ((d : ℤ) * a) b' :=
  Submodule.mapQ _ _ ((expandHahn d).restrict fun _ hf ↦ expandHahn_mem_lattice d hf)
    fun _ hf ↦ lattice_antitone R R hb (expandHahn_mem_lattice d hf)

@[simp]
theorem latticeQuotientExpand_mk (d : ℕ+) {a b b' : ℤ} (hb : b' ≤ (d : ℤ) * b)
    (f : lattice R R a) :
    latticeQuotientExpand d a hb (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨expandHahn d f, expandHahn_mem_lattice d f.property⟩ :=
  (rfl)

/-- Expansion is semilinear for the jet action, along `PowerSeries.expand d`. -/
theorem latticeQuotientExpand_smul (d : ℕ+) {a b b' : ℤ} (hb : b' ≤ (d : ℤ) * b) (p : R⟦X⟧)
    (x : latticeQuotient R R a b) :
    latticeQuotientExpand d a hb (p • x) =
      PowerSeries.expand (d : ℕ) d.ne_zero p • latticeQuotientExpand d a hb x := by
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
    rw [smul_latticeQuotient_mk, latticeQuotientExpand_mk, latticeQuotientExpand_mk,
      smul_latticeQuotient_mk]
    congr 2
    apply (of R).symm.injective
    rw [of_symm_expandHahn, of_symm_powerSeries_smul, of_symm_powerSeries_smul,
      of_symm_expandHahn, map_mul, _root_.LaurentSeries.expand_coe]

/-- Expansion and rescaling commute up to the matching unit: expanding after rescaling by `uᵈ`
is rescaling by `u` after expanding. -/
theorem latticeQuotientExpand_rescale (d : ℕ+) {a b b' : ℤ} (hb : b' ≤ (d : ℤ) * b) (u : Rˣ)
    (x : latticeQuotient R R a b) :
    latticeQuotientExpand d a hb (latticeQuotientRescale (u ^ (d : ℕ)) a b x) =
      latticeQuotientRescale u _ _ (latticeQuotientExpand d a hb x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
    rw [latticeQuotientRescale_mk, latticeQuotientExpand_mk, latticeQuotientExpand_mk,
      latticeQuotientRescale_mk]
    congr 2
    apply (of R).symm.injective
    rw [of_symm_expandHahn, of_symm_rescaleHahn, of_symm_rescaleHahn, of_symm_expandHahn,
      TauCeti.LaurentSeries.rescale_expand]

end Scalar

end TauCeti.HahnModule
