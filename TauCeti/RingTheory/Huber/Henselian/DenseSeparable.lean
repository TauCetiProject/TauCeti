/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.Topology.Algebra.Field
public import TauCeti.RingTheory.Huber.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Lifts
import TauCeti.RingTheory.Huber.Henselian.Basic
import TauCeti.RingTheory.Huber.RingOfDefinition
import TauCeti.RingTheory.Huber.Subring
import TauCeti.RingTheory.Huber.UnitGroup
import TauCeti.RingTheory.Unramified.Field

/-!
# Dense finite separable extensions in a complete Tate field

Let `L` be a topological field which is a complete Tate ring, for instance the completed residue
field at an analytic point of an adic space, and let `k` be a subfield of `L`. This file studies the
condition that some finite separable extension of `k` inside `L` is dense in `L`, in the form of a
single generator: `k` *has a dense separable generator* if there is `θ ∈ L`, separable over `k`,
such that `L` is the only closed subfield containing `k` and `θ`
(`Subfield.HasDenseSeparableGenerator`).

The condition descends along the two operations by which the residue field changes under an étale
morphism of adic spaces: replacing `k` by a dense subfield, and replacing the image of a ring `B` in
`L` by that of a ring `A` with `A → B` finite étale. The first is Krasner's lemma, in the generality
of a complete Tate field, whose topology need not be given by a rank-one valuation. It is proved
with Newton's method over a ring of definition, after rescaling the root and the polynomial by
powers of a pseudouniformiser.

## Main definitions and results

* `TauCeti.Huber.eventually_mem_subfield_of_isRoot`: Krasner's lemma: closed subfields containing
  a given pseudouniformiser, the coefficients of a polynomial and a point close enough to a simple
  root of it contain the root.
* `TauCeti.Huber.PairOfDefinition.eq_of_isRoot_of_isTopologicallyNilpotent`: local uniqueness of
  simple roots.
* `TauCeti.Huber.exists_mem_aeval_eq_zero_of_mem_nhds`: continuity of simple roots.
* `Subfield.HasDenseSeparableGenerator`: the condition above.
* `Subfield.HasDenseSeparableGenerator.of_le_topologicalClosure`: it passes to dense subfields.
* `Subfield.HasDenseSeparableGenerator.of_finite_formallyUnramified`: it passes to the image of `A`,
  for `A → B` finite and formally unramified, in particular for `A → B` finite étale.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §8.2, Lemma 8.2.17.
-/

public section

open Polynomial Topology Filter Pointwise
open scoped TensorProduct

namespace TauCeti.Huber

section Field

variable {L : Type*} [Field L] [UniformSpace L] [IsUniformAddGroup L] [IsTopologicalDivisionRing L]
  [CompleteSpace L] [T2Space L]

/-- If `k` lies in a ring of definition and `x` is topologically nilpotent, then `1 + k * x ≠ 0`. -/
private theorem PairOfDefinition.one_add_mul_ne_zero [IsHuberRing L] (P : PairOfDefinition L)
    {k x : L} (hk : k ∈ P.ringOfDefinition) (hx : IsTopologicallyNilpotent x) : 1 + k * x ≠ 0 :=
  ((P.isBounded_ringOfDefinition.isPowerBounded_of_mem
    hk).isTopologicallyNilpotent_mul hx).isUnit_one_add_of_isHenselian.ne_zero

/-- If `f` has coefficients in the subring `A₀`, `y, h ∈ A₀`, and `h / f'(y)` is topologically
nilpotent, then `f'(y + h) ≠ 0`. -/
private theorem PairOfDefinition.derivative_eval_add_ne_zero [IsHuberRing L]
    (P : PairOfDefinition L) {f : L[X]} (hf : ∀ i, f.coeff i ∈ P.ringOfDefinition) {y h : L}
    (hy : y ∈ P.ringOfDefinition) (hh : h ∈ P.ringOfDefinition) (hd : f.derivative.eval y ≠ 0)
    (hn : IsTopologicallyNilpotent (h / f.derivative.eval y)) :
    f.derivative.eval (y + h) ≠ 0 := by
  lift y to P.ringOfDefinition using hy
  lift h to P.ringOfDefinition using hh
  obtain ⟨g, -, hg⟩ := exists_map_eq_and_eval_eq (f := P.ringOfDefinition.subtype)
    fun i ↦ ⟨⟨_, hf i⟩, rfl⟩
  obtain ⟨k, hk⟩ := sub_dvd_eval_sub (y + h) y g.derivative
  have hk' := congrArg P.ringOfDefinition.subtype hk
  simp only [add_sub_cancel_left, map_sub, map_mul, ← (hg _).2, map_add,
    Subring.subtype_apply] at hk'
  rw [sub_eq_iff_eq_add.mp hk']
  convert mul_ne_zero hd (P.one_add_mul_ne_zero k.property hn) using 1
  field_simp
  ring

/-- **Local uniqueness of simple roots.** Let `f` be a polynomial with coefficients in a ring of
definition `A₀`, and let `y, z ∈ A₀` be roots of `f`, the root `y` being simple. If
`(z - y) / f'(y)` is topologically nilpotent, then `z = y`. -/
theorem PairOfDefinition.eq_of_isRoot_of_isTopologicallyNilpotent [IsHuberRing L]
    (P : PairOfDefinition L) {f : L[X]} (hf : ∀ i, f.coeff i ∈ P.ringOfDefinition) {y z : L}
    (hy : y ∈ P.ringOfDefinition) (hz : z ∈ P.ringOfDefinition) (hfy : f.IsRoot y)
    (hfz : f.IsRoot z) (hd : f.derivative.eval y ≠ 0)
    (hn : IsTopologicallyNilpotent ((z - y) / f.derivative.eval y)) : z = y := by
  lift y to P.ringOfDefinition using hy
  lift z to P.ringOfDefinition using hz
  obtain ⟨g, -, hg⟩ := exists_map_eq_and_eval_eq (f := P.ringOfDefinition.subtype)
    fun i ↦ ⟨⟨_, hf i⟩, rfl⟩
  obtain ⟨k, hk⟩ := g.binom_expansion y (z - y)
  have hk' := congrArg P.ringOfDefinition.subtype hk
  simp only [add_sub_cancel, map_add, map_sub, map_mul, map_pow, ← (hg _).1, ← (hg _).2,
    Subring.subtype_apply, hfy.eq_zero, hfz.eq_zero, zero_add] at hk'
  by_contra hne
  refine mul_ne_zero (mul_ne_zero hd (P.one_add_mul_ne_zero k.property hn))
    (sub_ne_zero.mpr hne) ?_
  rw [hk']
  field_simp

/-- The polynomial `b * f(c * X)`, whose roots are those of `f` divided by `c`. -/
private noncomputable def rescale (b c : L) (f : L[X]) : L[X] := C b * f.comp (C c * X)

omit [UniformSpace L] [IsUniformAddGroup L] [IsTopologicalDivisionRing L] [CompleteSpace L]
  [T2Space L] in
private theorem eval_rescale (b c y : L) (f : L[X]) :
    (rescale b c f).eval y = b * f.eval (c * y) := by
  simp [rescale, eval_comp]

omit [UniformSpace L] [IsUniformAddGroup L] [IsTopologicalDivisionRing L] [CompleteSpace L]
  [T2Space L] in
private theorem eval_derivative_rescale (b c y : L) (f : L[X]) :
    (rescale b c f).derivative.eval y = b * (c * f.derivative.eval (c * y)) := by
  simp [rescale, derivative_comp, eval_comp]

omit [UniformSpace L] [IsUniformAddGroup L] [IsTopologicalDivisionRing L] [CompleteSpace L]
  [T2Space L] in
private theorem coeff_rescale (b c : L) (f : L[X]) (i : ℕ) :
    (rescale b c f).coeff i = b * (f.coeff i * c ^ i) := by
  simp [rescale, comp_C_mul_X_coeff]

variable [IsTateRing L]

omit [IsUniformAddGroup L] [CompleteSpace L] [T2Space L] [IsTateRing L] in
/-- Rescaling by powers of a pseudouniformiser moves a point and the coefficients of a polynomial
into a given ring of definition. -/
private theorem PairOfDefinition.exists_rescale_coeff_mem (P : PairOfDefinition L) {ϖ : L}
    (hϖ : IsPseudoUniformizer ϖ) (f : L[X]) (θ : L) :
    ∃ m n : ℕ, θ * ϖ ^ n ∈ P.ringOfDefinition ∧
      ∀ i, (rescale (ϖ ^ m) (ϖ ^ n)⁻¹ f).coeff i ∈ P.ringOfDefinition := by
  have h0 := P.isOpen_ringOfDefinition.mem_nhds (zero_mem P.ringOfDefinition)
  obtain ⟨n, hn⟩ :=
    exists_mul_pow_mem_of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent h0 θ
  obtain ⟨m, hm⟩ := ((Finset.eventually_all f.support).mpr fun i _ ↦
    eventually_mul_pow_mem_of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent h0
      (f.coeff i * (ϖ ^ n)⁻¹ ^ i)).exists
  refine ⟨m, n, hn, fun i ↦ ?_⟩
  rw [coeff_rescale, mul_comm]
  by_cases hi : i ∈ f.support
  · exact hm i hi
  · simp [notMem_support_iff.mp hi]

omit [IsUniformAddGroup L] [CompleteSpace L] [T2Space L] [IsTateRing L] in
/-- The size of the Newton correction: if `u → 0` and `v → d ≠ 0`, then `u / v ^ 2` and
`v * (u / v ^ 2)` tend to `0`. -/
private theorem tendsto_div_sq {ι : Type*} {l : Filter ι} {u v : ι → L} {d : L} (hd : d ≠ 0)
    (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 d)) :
    Tendsto (fun i ↦ u i / v i ^ 2) l (𝓝 0) ∧
      Tendsto (fun i ↦ v i * (u i / v i ^ 2)) l (𝓝 0) := by
  have h : Tendsto (fun i ↦ u i / v i ^ 2) l (𝓝 0) := by
    simpa [Pi.div_def] using hu.div (hv.pow 2) (pow_ne_zero 2 hd)
  exact ⟨h, by simpa using hv.mul h⟩

/-- **Newton's method in a closed subfield.** Let `θ` be a simple root of a polynomial `f`, and let
`y` be so close to `θ` that Newton's method starting at `y` converges to `θ`. A closed subfield
which contains a pseudouniformiser, the coefficients of `f`, and `y`, contains `θ`. -/
private theorem PairOfDefinition.mem_subfield_of_isRoot (P : PairOfDefinition L) {f : L[X]}
    (hf : ∀ i, f.coeff i ∈ P.ringOfDefinition) {θ : L} (hθ : θ ∈ P.ringOfDefinition)
    (hfθ : f.IsRoot θ) (hd : f.derivative.eval θ ≠ 0) {ϖ : L} (hϖ : IsPseudoUniformizer ϖ) {y : L}
    (hy : y ∈ P.ringOfDefinition) (hdy : f.derivative.eval y ≠ 0)
    (hcn : IsTopologicallyNilpotent (f.eval y / f.derivative.eval y ^ 2))
    (hcP : f.eval y / f.derivative.eval y ^ 2 ∈ P.ringOfDefinition)
    (h₁ : IsTopologicallyNilpotent ((y - θ) / f.derivative.eval θ))
    (h₂ : IsTopologicallyNilpotent (f.derivative.eval y * (f.eval y / f.derivative.eval y ^ 2) /
      f.derivative.eval θ))
    (h₃ : f.derivative.eval y * (f.eval y / f.derivative.eval y ^ 2) ∈ P.ringOfDefinition)
    {M : Subfield L} (hM : IsClosed (M : Set L)) (hϖM : ϖ ∈ M) (hfM : ∀ i, f.coeff i ∈ M)
    (hyM : y ∈ M) : θ ∈ M := by
  have : CompleteSpace M := hM.completeSpace_coe
  have : IsTopologicalRing M := inferInstanceAs (IsTopologicalRing M.toSubring)
  have : IsUniformAddGroup M := inferInstanceAs (IsUniformAddGroup M.toSubring.toAddSubgroup)
  obtain ⟨Q, hQ'⟩ : ∃ Q : PairOfDefinition M,
      Q.ringOfDefinition = P.ringOfDefinition.comap M.toSubring.subtype :=
    M.toSubring.exists_pairOfDefinition_ringOfDefinition_eq_comap hϖ.isUnit.unit hϖ hϖM
      (by simpa using M.inv_mem hϖM) P
  have hQ (x : M) : x ∈ Q.ringOfDefinition ↔ (x : L) ∈ P.ringOfDefinition := by
    rw [hQ', Subring.mem_comap]
    exact Iff.rfl
  obtain ⟨g, rfl, hg⟩ := exists_map_eq_and_eval_eq (f := M.subtype) fun i ↦ ⟨⟨_, hfM i⟩, rfl⟩
  simp only [Subfield.subtype_apply] at hg
  lift y to M using hyM
  rw [(hg y).1, (hg y).2] at hcn hcP h₂ h₃
  rw [(hg y).2] at hdy
  have hcn' : IsTopologicallyNilpotent (g.eval y / g.derivative.eval y ^ 2) := by
    rw [IsTopologicallyNilpotent, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    simpa [IsTopologicallyNilpotent, Function.comp_def] using hcn
  obtain ⟨s, hs, hroot⟩ := Q.exists_isRoot_add_mul_of_eval_eq_mul (f := g) (y := y)
    (c := g.eval y / g.derivative.eval y ^ 2) (fun i ↦ (hQ _).mpr (by simpa using hf i))
    ((hQ _).mpr hy) ((hQ _).mpr (by simpa using hcP)) hcn'
    (by have : g.derivative.eval y ≠ 0 := fun h ↦ hdy (by simp [h])
        field_simp)
  set z := y + g.derivative.eval y * (g.eval y / g.derivative.eval y ^ 2) * s with hz
  have hz' : (z : L) ∈ P.ringOfDefinition := by
    refine (hQ _).mp (add_mem ((hQ _).mpr hy) (mul_mem ((hQ _).mpr ?_) hs))
    simpa using h₃
  have : (z : L) = θ := by
    refine P.eq_of_isRoot_of_isTopologicallyNilpotent hf hθ hz' hfθ ?_ hd ?_
    · rw [IsRoot, (hg z).1, hroot.eq_zero, ZeroMemClass.coe_zero]
    · convert isTopologicallyNilpotent_add h₁ ((P.isBounded_ringOfDefinition.isPowerBounded_of_mem
        ((hQ _).mp hs)).isTopologicallyNilpotent_mul h₂) using 1
      rw [hz]
      push_cast
      ring
  exact this ▸ z.property

/-- Krasner's lemma for a simple root and a polynomial which are integral over a ring of
definition. -/
private theorem PairOfDefinition.eventually_mem_subfield_of_isRoot (P : PairOfDefinition L)
    {f : L[X]} (hf : ∀ i, f.coeff i ∈ P.ringOfDefinition) {θ : L} (hθ : θ ∈ P.ringOfDefinition)
    (hfθ : f.IsRoot θ) (hd : f.derivative.eval θ ≠ 0) {ϖ : L} (hϖ : IsPseudoUniformizer ϖ) :
    ∀ᶠ y in 𝓝 θ, ∀ M : Subfield L, IsClosed (M : Set L) → ϖ ∈ M → (∀ i, f.coeff i ∈ M) → y ∈ M →
      θ ∈ M := by
  have hev : Tendsto (fun y ↦ f.eval y) (𝓝 θ) (𝓝 0) := by
    simpa [hfθ.eq_zero] using f.continuous.tendsto θ
  have hev' : Tendsto (fun y ↦ f.derivative.eval y) (𝓝 θ) (𝓝 (f.derivative.eval θ)) :=
    f.derivative.continuous.tendsto θ
  obtain ⟨hc, hec⟩ := tendsto_div_sq hd hev hev'
  have hn := (isOpen_setOf_isTopologicallyNilpotent (A := L)).mem_nhds IsTopologicallyNilpotent.zero
  have h0 := P.isOpen_ringOfDefinition.mem_nhds (zero_mem P.ringOfDefinition)
  have h₁ : Tendsto (fun y ↦ (y - θ) / f.derivative.eval θ) (𝓝 θ) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := θ))).div_const
      (f.derivative.eval θ)).tendsto θ
  have h₂ : Tendsto (fun y ↦ f.derivative.eval y * (f.eval y / f.derivative.eval y ^ 2) /
      f.derivative.eval θ) (𝓝 θ) (𝓝 0) := by
    simpa using hec.div_const (f.derivative.eval θ)
  filter_upwards [P.isOpen_ringOfDefinition.mem_nhds hθ, hev'.eventually_ne hd, hc hn, hc h0,
    h₁ hn, h₂ hn, hec h0] with y hy hdy hcn hcP h₁ h₂ h₃ M hM hϖM hfM hyM
  exact P.mem_subfield_of_isRoot hf hθ hfθ hd hϖ hy hdy hcn hcP h₁ h₂ h₃ hM hϖM hfM hyM

/-- **Krasner's lemma for a closed subfield.** Let `θ` be a simple root of a polynomial `f` over a
complete Tate field `L`. Every `y` close enough to `θ` has this property: a closed subfield of `L`
which contains a given pseudouniformiser of `L`, the coefficients of `f`, and `y`, contains `θ`. -/
theorem eventually_mem_subfield_of_isRoot {f : L[X]} {θ : L} (hfθ : f.IsRoot θ)
    (hd : f.derivative.eval θ ≠ 0) {ϖ : L} (hϖ : IsPseudoUniformizer ϖ) :
    ∀ᶠ y in 𝓝 θ, ∀ M : Subfield L, IsClosed (M : Set L) → ϖ ∈ M → (∀ i, f.coeff i ∈ M) → y ∈ M →
      θ ∈ M := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := L)
  obtain ⟨m, n, hθ, hg⟩ := P.exists_rescale_coeff_mem hϖ f θ
  have h0 : ϖ ≠ 0 := hϖ.isUnit.ne_zero
  have hθ' : (ϖ ^ n)⁻¹ * (θ * ϖ ^ n) = θ := by field_simp
  have h := P.eventually_mem_subfield_of_isRoot hg hθ
    (by rw [IsRoot, eval_rescale, hθ', hfθ.eq_zero, mul_zero])
    (by rw [eval_derivative_rescale, hθ']
        exact mul_ne_zero (pow_ne_zero _ h0) (mul_ne_zero (inv_ne_zero (pow_ne_zero _ h0)) hd)) hϖ
  filter_upwards [((continuous_mul_const (ϖ ^ n)).tendsto θ).eventually h]
    with y hy M hM hϖM hfM hyM
  have hnM := pow_mem hϖM n
  refine hθ' ▸ mul_mem (inv_mem hnM) (hy M hM hϖM (fun i ↦ ?_) (mul_mem hyM hnM))
  rw [coeff_rescale]
  exact mul_mem (pow_mem hϖM m) (mul_mem (hfM i) (pow_mem (inv_mem hnM) i))

/-- Continuity of a simple root in the coefficients of the polynomial, when the root and the
coefficients are integral over a ring of definition. -/
private theorem PairOfDefinition.eventually_exists_isRoot (P : PairOfDefinition L) {n : ℕ}
    {p : Fin n → L} (hpP : ∀ i, p i ∈ P.ringOfDefinition) {θ : L} (hθ : θ ∈ P.ringOfDefinition)
    (hfθ : (∑ i : Fin n, C (p i) * X ^ (i : ℕ) : L[X]).IsRoot θ)
    (hd : (∑ i : Fin n, C (p i) * X ^ (i : ℕ) : L[X]).derivative.eval θ ≠ 0)
    {W : Set L} (hW : W ∈ 𝓝 θ) :
    ∀ᶠ q in 𝓝 p, ∃ y ∈ W, (∑ i : Fin n, C (q i) * X ^ (i : ℕ) : L[X]).IsRoot y ∧
      (∑ i : Fin n, C (q i) * X ^ (i : ℕ) : L[X]).derivative.eval y ≠ 0 := by
  let e (q : Fin n → L) : L := ∑ i, q i * θ ^ (i : ℕ)
  let e' (q : Fin n → L) : L := ∑ i, q i * ((i : ℕ) * θ ^ ((i : ℕ) - 1))
  have hG (q : Fin n → L) : (∑ i : Fin n, C (q i) * X ^ (i : ℕ) : L[X]).eval θ = e q := by
    simp [e, eval_finsetSum]
  have hG' (q : Fin n → L) :
      (∑ i : Fin n, C (q i) * X ^ (i : ℕ) : L[X]).derivative.eval θ = e' q := by
    simp [e', eval_finsetSum, derivative_X_pow]
  have he : Tendsto e (𝓝 p) (𝓝 0) := by
    have : Continuous e := by fun_prop
    simpa [← hG, hfθ.eq_zero] using this.tendsto p
  have he' : Tendsto e' (𝓝 p) (𝓝 (e' p)) := by
    have : Continuous e' := by fun_prop
    exact this.tendsto p
  rw [hG'] at hd
  obtain ⟨hc, hec⟩ := tendsto_div_sq hd he he'
  have hW' : (θ + ·) ⁻¹' W ∈ 𝓝 (0 : L) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨V, hV, hVW⟩ := isBounded_iff.mp P.isBounded_ringOfDefinition _ hW'
  have hP0 := P.isOpen_ringOfDefinition.mem_nhds (zero_mem P.ringOfDefinition)
  have hcoef : ∀ᶠ q in 𝓝 p, ∀ i, q i ∈ P.ringOfDefinition := eventually_all.mpr fun i ↦
    (continuous_apply i).continuousAt.eventually_mem (P.isOpen_ringOfDefinition.mem_nhds (hpP i))
  filter_upwards [hcoef, he'.eventually_ne hd, hc.eventually_mem hP0, hc.eventually_mem
    ((isOpen_setOf_isTopologicallyNilpotent (A := L)).mem_nhds IsTopologicallyNilpotent.zero),
    hec.eventually_mem hV, hec.eventually_mem hP0] with q hqP hq0 hqc hqcn hqV hqcP
  set g : L[X] := ∑ i : Fin n, C (q i) * X ^ (i : ℕ) with hg
  have hgP (i : ℕ) : g.coeff i ∈ P.ringOfDefinition := by
    simp only [hg, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    exact sum_mem fun j _ ↦ by split_ifs <;> simp [hqP j]
  obtain ⟨s, hs, hroot⟩ := P.exists_isRoot_add_mul_of_eval_eq_mul hgP hθ hqc hqcn
    (by rw [hG, hG']; field_simp)
  rw [hG'] at hroot
  refine ⟨_, hVW (Set.mul_mem_mul hqV hs), hroot, ?_⟩
  refine P.derivative_eval_add_ne_zero hgP hθ (mul_mem hqcP hs) (by rwa [hG']) ?_
  rw [hG']
  convert (P.isBounded_ringOfDefinition.isPowerBounded_of_mem
    hs).isTopologicallyNilpotent_mul hqcn using 1
  field_simp

/-- **Continuity of a simple root in the coefficients.** If `θ` is a simple root of the polynomial
with coefficients `p`, then for `q` close to `p` the polynomial with coefficients `q` has a simple
root close to `θ`. -/
private theorem eventually_exists_isRoot {n : ℕ} {p : Fin n → L} {θ : L}
    (hfθ : (∑ i : Fin n, C (p i) * X ^ (i : ℕ) : L[X]).IsRoot θ)
    (hd : (∑ i : Fin n, C (p i) * X ^ (i : ℕ) : L[X]).derivative.eval θ ≠ 0)
    {W : Set L} (hW : W ∈ 𝓝 θ) :
    ∀ᶠ q in 𝓝 p, ∃ y ∈ W, (∑ i : Fin n, C (q i) * X ^ (i : ℕ) : L[X]).IsRoot y ∧
      (∑ i : Fin n, C (q i) * X ^ (i : ℕ) : L[X]).derivative.eval y ≠ 0 := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := L)
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := L)
  obtain ⟨m, k, hθ, hg⟩ := P.exists_rescale_coeff_mem hϖ (∑ i : Fin n, C (p i) * X ^ (i : ℕ)) θ
  have h0 : ϖ ≠ 0 := hϖ.isUnit.ne_zero
  have hθ' : (ϖ ^ k)⁻¹ * (θ * ϖ ^ k) = θ := by field_simp
  let T (q : Fin n → L) (i : Fin n) : L := ϖ ^ m * (q i * (ϖ ^ k)⁻¹ ^ (i : ℕ))
  have hT (q : Fin n → L) : (∑ i : Fin n, C (T q i) * X ^ (i : ℕ) : L[X]) =
      rescale (ϖ ^ m) (ϖ ^ k)⁻¹ (∑ i : Fin n, C (q i) * X ^ (i : ℕ)) := by
    simp only [T, rescale, Polynomial.sum_comp, Finset.mul_sum, mul_comp, C_comp, X_pow_comp,
      mul_pow, C_mul, C_pow, mul_assoc]
  have hTp (i : Fin n) : T p i ∈ P.ringOfDefinition := by
    simpa [T, coeff_rescale, finsetSum_coeff, coeff_X_pow, Fin.val_inj] using hg i
  have hTc : Continuous T := by fun_prop
  have h := P.eventually_exists_isRoot hTp hθ
    (by rw [hT, IsRoot, eval_rescale, hθ', hfθ.eq_zero, mul_zero])
    (by rw [hT, eval_derivative_rescale, hθ']
        exact mul_ne_zero (pow_ne_zero _ h0) (mul_ne_zero (inv_ne_zero (pow_ne_zero _ h0)) hd))
    ((continuous_const_mul (ϖ ^ k)⁻¹).continuousAt.preimage_mem_nhds (hθ'.symm ▸ hW))
  filter_upwards [(hTc.tendsto p).eventually h] with q ⟨y, hyW, hy, hy'⟩
  rw [hT, IsRoot, eval_rescale] at hy
  rw [hT, eval_derivative_rescale] at hy'
  exact ⟨_, hyW, (mul_eq_zero_iff_left (pow_ne_zero m h0)).mp hy,
    right_ne_zero_of_mul (right_ne_zero_of_mul hy')⟩

/-- **Continuity of a simple root.** Let `θ` be a simple root of a polynomial `f` over a complete
Tate field `L`, and suppose that the coefficients of `f` lie in the closure of a subfield `k`.
Arbitrarily close to `θ` there is a simple root of a polynomial with coefficients in `k`. -/
theorem exists_mem_aeval_eq_zero_of_mem_nhds {f : L[X]} {θ : L} (hfθ : f.IsRoot θ)
    (hd : f.derivative.eval θ ≠ 0) {k : Subfield L} (hk : ∀ i, f.coeff i ∈ k.topologicalClosure)
    {W : Set L} (hW : W ∈ 𝓝 θ) :
    ∃ g : k[X], ∃ y ∈ W, aeval y g = 0 ∧ aeval y g.derivative ≠ 0 := by
  let p : Fin (f.natDegree + 1) → L := fun i ↦ f.coeff i
  have hp : (∑ i : Fin (f.natDegree + 1), C (p i) * X ^ (i : ℕ) : L[X]) = f := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ C (f.coeff i) * X ^ i) (f.natDegree + 1),
      ← f.as_sum_range_C_mul_X_pow]
  have hpk : p ∈ _root_.closure (Set.univ.pi fun _ : Fin (f.natDegree + 1) ↦ (k : Set L)) := by
    rw [closure_pi_set]
    exact fun i _ ↦ hk i
  obtain ⟨q, hqk, y, hyW, hy, hy'⟩ := ((mem_closure_iff_frequently.mp hpk).and_eventually
    (eventually_exists_isRoot (p := p) (by rwa [hp]) (by rwa [hp]) hW)).exists
  let g : k[X] := ∑ i : Fin (f.natDegree + 1), C ⟨q i, hqk i trivial⟩ * X ^ (i : ℕ)
  have hg : g.map (algebraMap k L) = ∑ i : Fin (f.natDegree + 1), C (q i) * X ^ (i : ℕ) := by
    simp only [g, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
      Algebra.algebraMap_ofSubsemiring_apply]
  refine ⟨g, y, hyW, ?_, ?_⟩
  · rw [← eval_map_algebraMap, hg]; exact hy
  · rwa [← eval_map_algebraMap, ← derivative_map, hg]

/-! ### Subfields with a dense separable generator -/

omit [IsUniformAddGroup L] [CompleteSpace L] [T2Space L] [IsTateRing L] in
/-- A subfield `k` of a topological field `L` *has a dense separable generator* if there is `θ ∈ L`,
separable over `k`, such that no proper closed subfield of `L` contains `k` and `θ`; that is, the
finite separable extension `k(θ)` of `k` is dense in `L`. -/
def _root_.Subfield.HasDenseSeparableGenerator (k : Subfield L) : Prop :=
  ∃ θ : L, IsSeparable k θ ∧
    ∀ M : Subfield L, IsClosed (M : Set L) → k ≤ M → θ ∈ M → M = ⊤

omit [IsUniformAddGroup L] [IsTopologicalDivisionRing L] [CompleteSpace L] [T2Space L]
  [IsTateRing L] in
/-- Unfolding lemma for `Subfield.HasDenseSeparableGenerator`. -/
theorem _root_.Subfield.hasDenseSeparableGenerator_iff {k : Subfield L} :
    k.HasDenseSeparableGenerator ↔ ∃ θ : L, IsSeparable k θ ∧
      ∀ M : Subfield L, IsClosed (M : Set L) → k ≤ M → θ ∈ M → M = ⊤ :=
  (Iff.rfl)

omit [IsUniformAddGroup L] [CompleteSpace L] [T2Space L] [IsTateRing L] in
/-- A dense subfield has a dense separable generator. -/
theorem _root_.Subfield.hasDenseSeparableGenerator_of_topologicalClosure_eq_top {k : Subfield L}
    (hk : k.topologicalClosure = ⊤) : k.HasDenseSeparableGenerator :=
  ⟨0, by simpa using isSeparable_algebraMap (F := k) (K := L) 0, fun _ hM hkM _ ↦
    top_le_iff.mp (hk ▸ k.topologicalClosure_minimal hkM hM)⟩

omit [IsUniformAddGroup L] [IsTopologicalDivisionRing L] [CompleteSpace L] [T2Space L]
  [IsTateRing L] in
/-- A dense separable generator over a finite separable extension of `k` gives one over `k`. -/
theorem _root_.Subfield.HasDenseSeparableGenerator.of_isSeparable {k : Subfield L}
    (F : IntermediateField k L) [FiniteDimensional k F] [Algebra.IsSeparable k F]
    (h : F.toSubfield.HasDenseSeparableGenerator) : k.HasDenseSeparableGenerator := by
  obtain ⟨θ, hθ, h⟩ := h
  have hθ' : IsSeparable F θ := hθ
  have := IntermediateField.adjoin.finiteDimensional hθ'.isIntegral
  have : Algebra.IsSeparable F (IntermediateField.adjoin F {θ}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F L).mpr hθ'
  let E := (IntermediateField.adjoin F {θ}).restrictScalars k
  have : FiniteDimensional k E := FiniteDimensional.trans k F (IntermediateField.adjoin F {θ})
  have : Algebra.IsSeparable k E := Algebra.IsSeparable.trans k F (IntermediateField.adjoin F {θ})
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k E
  have hle {M : Subfield L} (hkM : k ≤ M) (hαM : (α : L) ∈ M) {x : L} (hx : x ∈ E) : x ∈ M := by
    let M' : IntermediateField k L := M.toIntermediateField fun x ↦ hkM x.property
    have h1 : IntermediateField.adjoin k {(α : L)} ≤ M' := by simpa [M'] using hαM
    have h2 : IntermediateField.adjoin k {(α : L)} = E := by
      rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
    exact h1 (h2.symm ▸ hx : x ∈ IntermediateField.adjoin k {(α : L)})
  refine ⟨α, (Algebra.IsSeparable.isSeparable k α).map E.val E.val.injective, fun M hM hkM hαM ↦
    h M hM (fun x hx ↦ hle hkM hαM ?_) (hle hkM hαM ?_)⟩
  · exact (IntermediateField.adjoin F {θ}).algebraMap_mem ⟨x, hx⟩
  · exact IntermediateField.mem_adjoin_simple_self F θ

/-- **Dense separable generators descend to dense subfields.** Let `k` and `k'` be subfields of a
complete Tate field `L`, where `k` contains a pseudouniformiser of `L` and `k'` is contained in the
closure of `k`. If `k'` has a dense separable generator, then so does `k`. -/
theorem _root_.Subfield.HasDenseSeparableGenerator.of_le_topologicalClosure {k k' : Subfield L}
    (hk : k' ≤ k.topologicalClosure) {ϖ : L} (hϖ : IsPseudoUniformizer ϖ) (hϖk : ϖ ∈ k)
    (h : k'.HasDenseSeparableGenerator) : k.HasDenseSeparableGenerator := by
  obtain ⟨θ, hθ, h⟩ := h
  set f : L[X] := (minpoly k' θ).map (algebraMap k' L)
  have hfk (i : ℕ) : f.coeff i ∈ k.topologicalClosure := by
    rw [coeff_map]
    exact hk (Subtype.prop _)
  have hfθ : f.IsRoot θ := by simp [f, IsRoot, eval_map_algebraMap]
  have hfd : f.derivative.eval θ ≠ 0 := by
    simpa [f, derivative_map, eval_map_algebraMap] using
      hθ.aeval_derivative_ne_zero (minpoly.aeval k' θ)
  obtain ⟨g, y, hy, hgy, hgd⟩ := exists_mem_aeval_eq_zero_of_mem_nhds hfθ hfd hfk
    (eventually_mem_subfield_of_isRoot hfθ hfd hϖ)
  have hg0 : g ≠ 0 := by rintro rfl; simp at hgd
  have hyint : IsIntegral k y := (show IsAlgebraic k y from ⟨g, hg0, hgy⟩).isIntegral
  refine ⟨y, (separable_iff_derivative_ne_zero (minpoly.irreducible hyint)).mpr fun h0 ↦ hgd ?_,
    fun M hM hkM hyM ↦ h M hM (hk.trans (k.topologicalClosure_minimal hkM hM)) ?_⟩
  · obtain ⟨r, rfl⟩ := minpoly.dvd k y hgy
    simp [h0]
  · exact hy M hM (hkM hϖk) (fun i ↦ k.topologicalClosure_minimal hkM hM (hfk i)) hyM

omit [IsUniformAddGroup L] [IsTopologicalDivisionRing L] [CompleteSpace L] [T2Space L]
  [IsTateRing L] in
/-- **Dense separable generators descend along finite unramified ring homomorphisms.** Let
`φ : A → B` be a finite and formally unramified ring homomorphism, for instance a finite étale one,
and `ε : B → L` a homomorphism to a topological field. If the subfield of `L` generated by the image
of `B` has a dense separable generator, then so does the subfield generated by the image of `A`. -/
theorem _root_.Subfield.HasDenseSeparableGenerator.of_finite_formallyUnramified {A B : Type*}
    [CommRing A] [CommRing B] {φ : A →+* B} (hφ : φ.Finite)
    (hφ' : φ.FormallyUnramified) (ε : B →+* L)
    (h : (Subfield.closure (Set.range ε)).HasDenseSeparableGenerator) :
    (Subfield.closure (Set.range (ε.comp φ))).HasDenseSeparableGenerator := by
  let := φ.toAlgebra
  have : Module.Finite A B := hφ
  have : Algebra.FormallyUnramified A B := hφ'
  set k := Subfield.closure (Set.range (ε.comp φ))
  let := (ε.comp φ).toAlgebra
  let := ((ε.comp φ).codRestrict k fun a ↦ Subfield.subset_closure ⟨a, rfl⟩).toAlgebra
  have : IsScalarTower A k L := .of_algebraMap_eq fun a ↦ rfl
  let ε' : B →ₐ[A] L := { ε with commutes' := fun a ↦ rfl }
  let q : TensorProduct A k B →ₐ[k] L :=
    Algebra.TensorProduct.lift (Algebra.ofId k L) ε' fun _ _ ↦ Commute.all _ _
  have hfin : Module.Finite k q.range :=
    Module.Finite.of_surjective q.rangeRestrict.toLinearMap q.rangeRestrict_surjective
  let F : IntermediateField k L :=
    q.range.toIntermediateField' (isField_of_isIntegral_of_isField' (Field.toIsField k))
  have : FiniteDimensional k F := hfin
  have : Algebra.IsSeparable k F :=
    AlgHom.isSeparable_of_surjective (E := F) q.rangeRestrict q.rangeRestrict_surjective
  have hF : F.toSubfield = Subfield.closure (Set.range ε) := by
    refine le_antisymm ?_ (Subfield.closure_le.mpr ?_)
    · rintro _ ⟨x, rfl⟩
      induction x with
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
      | tmul c b =>
        have hk : k ≤ Subfield.closure (Set.range ε) :=
          Subfield.closure_mono (Set.range_comp_subset_range φ ε)
        have hq : q (c ⊗ₜ b) = (c : L) * ε b := by
          simp [q, ε', Algebra.ofId_apply, Algebra.algebraMap_ofSubsemiring_apply]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hq]
        exact mul_mem (hk c.property) (Subfield.subset_closure ⟨b, rfl⟩)
    · rintro _ ⟨b, rfl⟩
      exact ⟨1 ⊗ₜ b, by simp [q, ε']⟩
  exact .of_isSeparable F (hF ▸ h)

end Field

end TauCeti.Huber
