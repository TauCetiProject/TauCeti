/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Module.Rescale
public import TauCeti.RingTheory.LaurentSeries.Ramified
public import TauCeti.RingTheory.PowerSeries.Trunc
public import Mathlib.Algebra.Module.Torsion.Basic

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
  `latticeQuotientRescale V u`, imported from `Module.Rescale`, multiplies the coefficient in
  degree `k` by `uᵏ`. It is semilinear for the jet action along `PowerSeries.rescale u`, and
  multiplicative in `u`.
* **Expansion.** `X ↦ Xᵈ` sends the window `[a, b)` to `[d a, b')` whenever `b' ≤ d b`, inducing
  `latticeQuotientExpand`. It is semilinear along `PowerSeries.expand d`.

## Main results

* `TauCeti.HahnModule.isTorsionBySet_latticeQuotient`,
  `TauCeti.HahnModule.smul_latticeQuotient_eq_of_sub_mem`,
  `TauCeti.HahnModule.trunc_smul_latticeQuotient`: the action depends only on the finite jet.
* `TauCeti.HahnModule.latticeQuotientJetModule`: the windows `[-m, 1)` as modules over
  `R⟦X⟧ ⧸ (X ^ (m + 1))`.
* `TauCeti.HahnModule.latticeQuotientExpand`: expansion and its compatibility with the
  rescaling API imported from `TauCeti.RingTheory.LaurentSeries.Module.Rescale`.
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
  rw [← sub_eq_zero, ← sub_smul]
  exact @isTorsionBySet_latticeQuotient R V _ _ _ a b n h x ⟨p - p', hp⟩

/-- On the window `[a, b)` with `b ≤ a + n`, a power series acts as its truncation below `Xⁿ`. -/
theorem trunc_smul_latticeQuotient {a b : ℤ} {n : ℕ} (h : b ≤ a + n) (p : R⟦X⟧)
    (x : latticeQuotient R V a b) : (trunc n p : R⟦X⟧) • x = p • x :=
  (smul_latticeQuotient_eq_of_sub_mem h
    (Ideal.mem_span_singleton.mpr (PowerSeries.X_pow_dvd_sub_trunc n p)) x).symm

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
    latticeQuotientExpand d a hb (latticeQuotientRescale R (u ^ (d : ℕ)) a b x) =
      latticeQuotientRescale R u _ _ (latticeQuotientExpand d a hb x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
    rw [latticeQuotientRescale_mk, latticeQuotientExpand_mk, latticeQuotientExpand_mk,
      latticeQuotientRescale_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change expandHahn d (_root_.HahnModule.rescale R (u ^ (d : ℕ)) f.val) =
      _root_.HahnModule.rescale R u (expandHahn d f.val)
    obtain ⟨F, hF⟩ := (of R).surjective f.val
    rw [← hF, rescale_of, expandHahn_of, expandHahn_of, rescale_of,
      TauCeti.LaurentSeries.rescale_expand]

end Scalar

end TauCeti.HahnModule
