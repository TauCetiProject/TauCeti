/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Topology.Algebra.Field
public import TauCeti.RingTheory.Huber.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.Henselian.Newton
import TauCeti.RingTheory.Huber.Henselian.Basic
import TauCeti.RingTheory.Huber.RingOfDefinition
import TauCeti.RingTheory.Huber.UnitGroup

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
with Newton's method over a ring of definition.

## Main definitions and results

* `TauCeti.Huber.PairOfDefinition.exists_isRoot_add_mul_of_eval_eq_mul`: Newton's lemma for a
  polynomial over a ring of definition of a complete Huber ring.
* `Subfield.HasDenseSeparableGenerator`: the condition above.
* `Subfield.HasDenseSeparableGenerator.of_le_topologicalClosure`: it passes to dense subfields.
* `Subfield.HasDenseSeparableGenerator.of_finite_etale`: it passes to the image of `A`, for
  `A → B` finite étale.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §8.2, Lemma 8.2.17.
* TauCetiRoadmap, AdicEtaleGeometry, A1.5, *etale-composition*.
-/

public section

open Polynomial Topology Filter Pointwise
open scoped TensorProduct

namespace TauCeti.Huber

section Newton

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T2Space A]

omit [IsTopologicalRing A] in
/-- **Newton's lemma over a ring of definition.** Let `f` be a polynomial over a complete Hausdorff
Huber ring with coefficients in a ring of definition `A₀`, let `y ∈ A₀`, and suppose
`f(y) = f'(y) ^ 2 * c` with `c ∈ A₀` topologically nilpotent. Then `f` has a root
`y + f'(y) * c * s` with `s ∈ A₀`. -/
theorem PairOfDefinition.exists_isRoot_add_mul_of_eval_eq_mul (P : PairOfDefinition A) {f : A[X]}
    (hf : ∀ i, f.coeff i ∈ P.ringOfDefinition) {y c : A} (hy : y ∈ P.ringOfDefinition)
    (hc : c ∈ P.ringOfDefinition) (hcn : IsTopologicallyNilpotent c)
    (h : f.eval y = f.derivative.eval y ^ 2 * c) :
    ∃ s ∈ P.ringOfDefinition, f.IsRoot (y + f.derivative.eval y * c * s) := by
  obtain ⟨g, rfl⟩ : ∃ g : P.ringOfDefinition[X], g.map P.ringOfDefinition.subtype = f :=
    (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun i ↦ by simpa using hf i)
  have : HenselianRing P.ringOfDefinition (Ideal.span {⟨c, hc⟩}) := P.henselianRing fun x hx ↦ by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact (P.isBounded_ringOfDefinition.isPowerBounded_of_mem
      a.property).isTopologicallyNilpotent_mul hcn
  have key (z : P.ringOfDefinition) (p : P.ringOfDefinition[X]) :
      (p.map P.ringOfDefinition.subtype).eval (z : A) = (p.eval z : P.ringOfDefinition) :=
    eval_map_apply P.ringOfDefinition.subtype z
  obtain ⟨s, -, hs⟩ := HenselianRing.exists_isRoot_add_mul_of_eval_eq_mul (f := g)
    (J := Ideal.span {⟨c, hc⟩}) (a := ⟨y, hy⟩) (c := ⟨c, hc⟩) (Ideal.mem_span_singleton_self _)
    (Subtype.ext (by simpa [derivative_map, ← key] using h))
  refine ⟨s, s.property, ?_⟩
  have := congrArg Subtype.val hs
  rw [← key] at this
  simpa [derivative_map, ← key] using this

end Newton

section Field

variable {L : Type*} [Field L] [UniformSpace L] [IsUniformAddGroup L] [IsTopologicalDivisionRing L]
  [CompleteSpace L] [T2Space L]

/-- If `f` has coefficients in the subring `A₀`, `y, h ∈ A₀`, and `h / f'(y)` is topologically
nilpotent, then `f'(y + h) ≠ 0`. -/
private theorem PairOfDefinition.derivative_eval_add_ne_zero [IsHuberRing L]
    (P : PairOfDefinition L) {f : L[X]} (hf : ∀ i, f.coeff i ∈ P.ringOfDefinition) {y h : L}
    (hy : y ∈ P.ringOfDefinition) (hh : h ∈ P.ringOfDefinition) (hd : f.derivative.eval y ≠ 0)
    (hn : IsTopologicallyNilpotent (h / f.derivative.eval y)) :
    f.derivative.eval (y + h) ≠ 0 := by
  obtain ⟨g, rfl⟩ : ∃ g : P.ringOfDefinition[X], g.map P.ringOfDefinition.subtype = f :=
    (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun i ↦ by simpa using hf i)
  obtain ⟨k, hk⟩ := sub_dvd_eval_sub (⟨y, hy⟩ + ⟨h, hh⟩ : P.ringOfDefinition) ⟨y, hy⟩ g.derivative
  have key (z : P.ringOfDefinition) (p : P.ringOfDefinition[X]) :
      (p.map P.ringOfDefinition.subtype).eval (z : L) = (p.eval z : P.ringOfDefinition) :=
    eval_map_apply P.ringOfDefinition.subtype z
  have hk' := congrArg Subtype.val hk
  simp only [add_sub_cancel_left, AddSubgroupClass.coe_sub, Subring.coe_mul, ← key,
    Subring.coe_add] at hk'
  rw [← derivative_map] at hk'
  set d := (derivative (g.map P.ringOfDefinition.subtype)).eval y
  have h1 := ((P.isBounded_ringOfDefinition.isPowerBounded_of_mem
    k.property).isTopologicallyNilpotent_mul hn).isUnit_one_add_of_isHenselian.ne_zero
  rw [sub_eq_iff_eq_add.mp hk']
  convert mul_ne_zero hd h1 using 1
  field_simp
  ring

/-- **Local uniqueness of simple roots.** -/
private theorem PairOfDefinition.eq_of_isRoot [IsHuberRing L]
    (P : PairOfDefinition L) {f : L[X]} (hf : ∀ i, f.coeff i ∈ P.ringOfDefinition) {y z : L}
    (hy : y ∈ P.ringOfDefinition) (hz : z ∈ P.ringOfDefinition) (hfy : f.IsRoot y)
    (hfz : f.IsRoot z) (hd : f.derivative.eval y ≠ 0)
    (hn : IsTopologicallyNilpotent ((z - y) / f.derivative.eval y)) : z = y := by
  obtain ⟨g, rfl⟩ : ∃ g : P.ringOfDefinition[X], g.map P.ringOfDefinition.subtype = f :=
    (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun i ↦ by simpa using hf i)
  obtain ⟨k, hk⟩ := g.binom_expansion ⟨y, hy⟩ (⟨z, hz⟩ - ⟨y, hy⟩)
  have key (z : P.ringOfDefinition) (p : P.ringOfDefinition[X]) :
      (p.map P.ringOfDefinition.subtype).eval (z : L) = (p.eval z : P.ringOfDefinition) :=
    eval_map_apply P.ringOfDefinition.subtype z
  have hk' := congrArg Subtype.val hk
  rw [add_sub_cancel] at hk'
  simp only [Subring.coe_add, AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_pow,
    ← key] at hk'
  rw [← derivative_map, hfy.eq_zero, hfz.eq_zero, zero_add] at hk'
  set d := (derivative (g.map P.ringOfDefinition.subtype)).eval y
  have h1 := ((P.isBounded_ringOfDefinition.isPowerBounded_of_mem
    k.property).isTopologicallyNilpotent_mul hn).isUnit_one_add_of_isHenselian.ne_zero
  by_contra hne
  refine mul_ne_zero (mul_ne_zero hd h1) (sub_ne_zero.mpr hne) ?_
  rw [hk']
  field_simp

variable [IsTateRing L]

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

omit [IsUniformAddGroup L] [IsTopologicalDivisionRing L] [CompleteSpace L] [T2Space L]
  [IsTateRing L] in
/-- A subfield of `L` which contains a pseudouniformiser of `L` is a Tate ring, with the trace of a
ring of definition of `L` as a ring of definition. -/
private theorem PairOfDefinition.exists_subfield (P : PairOfDefinition L) {ϖ : L}
    (hϖ : IsPseudoUniformizer ϖ) {M : Subfield L} [IsTopologicalRing M] (hϖM : ϖ ∈ M) :
    IsTateRing M ∧ ∃ Q : PairOfDefinition M,
      ∀ x : M, x ∈ Q.ringOfDefinition ↔ (x : L) ∈ P.ringOfDefinition := by
  let B : Subring M := P.ringOfDefinition.comap M.subtype
  have hBo : IsOpen (B : Set M) := P.isOpen_ringOfDefinition.preimage continuous_subtypeVal
  have hBb : IsBounded (B : Set M) :=
    IsBounded.of_image_of_isInducing (f := M.subtype) .subtypeVal
      (P.isBounded_ringOfDefinition.subset (Set.image_preimage_subset _ _))
  have hn : IsTopologicallyNilpotent (⟨ϖ, hϖM⟩ : M) := by
    rw [IsTopologicallyNilpotent, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    simpa [IsTopologicallyNilpotent, Function.comp_def] using hϖ.isTopologicallyNilpotent
  have : IsTateRing M := IsTateRing.of_isOpen_isBounded B hBo hBb (ϖ := ⟨ϖ, hϖM⟩)
    (isPseudoUniformizer_iff.mpr ⟨isUnit_iff_ne_zero.mpr fun h ↦
      hϖ.isUnit.ne_zero (congrArg Subtype.val h), hn⟩)
  obtain ⟨Q, hQ⟩ := exists_pairOfDefinition_ringOfDefinition_eq B hBo hBb
  exact ⟨this, Q, fun x ↦ by rw [hQ, Subring.mem_comap, Subfield.subtype_apply]⟩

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
  obtain ⟨_, Q, hQ⟩ := P.exists_subfield hϖ hϖM
  obtain ⟨g, rfl⟩ : ∃ g : M[X], g.map M.subtype = f :=
    (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun i ↦ by simpa using hfM i)
  have key (z : M) (p : M[X]) : (p.map M.subtype).eval (z : L) = (p.eval z : M) :=
    eval_map_apply M.subtype z
  lift y to M using hyM
  have e₁ : ((g.eval y : M) : L) = (g.map M.subtype).eval (y : L) := (key _ _).symm
  have e₂ : ((g.derivative.eval y : M) : L) = (g.map M.subtype).derivative.eval (y : L) := by
    rw [derivative_map, key]
  rw [← e₁, ← e₂] at hcn hcP h₂ h₃
  rw [← e₂] at hdy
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
    refine P.eq_of_isRoot hf hθ hz' hfθ ?_ hd ?_
    · rw [IsRoot, key, hroot.eq_zero, ZeroMemClass.coe_zero]
    · convert isTopologicallyNilpotent_add h₁ ((P.isBounded_ringOfDefinition.isPowerBounded_of_mem
        ((hQ _).mp hs)).isTopologicallyNilpotent_mul h₂) using 1
      rw [hz]
      push_cast
      ring
  exact this ▸ z.property

/-- **Krasner's lemma for a closed subfield.** Let `θ` be a simple root of a polynomial `f` over a
complete Tate field `L`. Every `y` close enough to `θ` has this property: a closed subfield of `L`
which contains a pseudouniformiser of `L`, the coefficients of `f`, and `y`, contains `θ`. -/
private theorem PairOfDefinition.eventually_mem_subfield (P : PairOfDefinition L) {f : L[X]}
    (hf : ∀ i, f.coeff i ∈ P.ringOfDefinition) {θ : L} (hθ : θ ∈ P.ringOfDefinition)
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

/-- **Continuity of a simple root.** Let `θ` be a simple root of a polynomial `f` over a complete
Tate field `L` whose coefficients lie in the closure of a subfield `k`. Arbitrarily close to `θ`
there is a simple root of a polynomial with coefficients in `k`. -/
private theorem PairOfDefinition.exists_isRoot_mem_nhds (P : PairOfDefinition L) {f : L[X]}
    (hf : ∀ i, f.coeff i ∈ P.ringOfDefinition) {θ : L} (hθ : θ ∈ P.ringOfDefinition)
    (hfθ : f.IsRoot θ) (hd : f.derivative.eval θ ≠ 0) {k : Subfield L}
    (hk : ∀ i, f.coeff i ∈ k.topologicalClosure) {W : Set L} (hW : W ∈ 𝓝 θ) :
    ∃ g : k[X], ∃ y ∈ W, aeval y g = 0 ∧ aeval y g.derivative ≠ 0 := by
  set n := f.natDegree + 1
  let e (q : Fin n → L) : L := ∑ i, q i * θ ^ (i : ℕ)
  let e' (q : Fin n → L) : L := ∑ i, q i * ((i : ℕ) * θ ^ ((i : ℕ) - 1))
  have hG (q : Fin n → L) : (∑ i, C (q i) * X ^ (i : ℕ) : L[X]).eval θ = e q := by
    simp [e, eval_finsetSum]
  have hG' (q : Fin n → L) : (∑ i, C (q i) * X ^ (i : ℕ) : L[X]).derivative.eval θ = e' q := by
    simp [e', eval_finsetSum, derivative_X_pow]
  let p : Fin n → L := fun i ↦ f.coeff i
  have hp : (∑ i, C (p i) * X ^ (i : ℕ) : L[X]) = f := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ C (f.coeff i) * X ^ i) n, ← f.as_sum_range_C_mul_X_pow]
  have he : Tendsto e (𝓝 p) (𝓝 0) := by
    have : Continuous e := by fun_prop
    simpa [← hG, hp, hfθ.eq_zero] using this.tendsto p
  have he' : Tendsto e' (𝓝 p) (𝓝 (f.derivative.eval θ)) := by
    have : Continuous e' := by fun_prop
    simpa only [← hG', hp] using this.tendsto p
  obtain ⟨hc, hec⟩ := tendsto_div_sq hd he he'
  have hW' : (θ + ·) ⁻¹' W ∈ 𝓝 (0 : L) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨V, hV, hVW⟩ := isBounded_iff.mp P.isBounded_ringOfDefinition _ hW'
  have hP0 := P.isOpen_ringOfDefinition.mem_nhds (zero_mem P.ringOfDefinition)
  have hcoef : ∀ᶠ q in 𝓝 p, ∀ i, q i ∈ P.ringOfDefinition := eventually_all.mpr fun i ↦
    (continuous_apply i).continuousAt.eventually_mem (P.isOpen_ringOfDefinition.mem_nhds (hf i))
  have hpk : p ∈ _root_.closure (Set.univ.pi fun _ : Fin n ↦ (k : Set L)) := by
    rw [closure_pi_set]
    exact fun i _ ↦ hk i
  obtain ⟨q, hqk, hqP, hq0, hqc, hqcn, hqV, hqcP⟩ :=
    ((mem_closure_iff_frequently.mp hpk).and_eventually (hcoef.and
      ((he'.eventually_ne hd).and ((hc.eventually_mem hP0).and ((hc.eventually_mem
      ((isOpen_setOf_isTopologicallyNilpotent (A := L)).mem_nhds IsTopologicallyNilpotent.zero)).and
      ((hec.eventually_mem hV).and (hec.eventually_mem hP0))))))).exists
  set g : L[X] := ∑ i, C (q i) * X ^ (i : ℕ) with hg
  have hgP (i : ℕ) : g.coeff i ∈ P.ringOfDefinition := by
    simp only [hg, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    exact sum_mem fun j _ ↦ by split_ifs <;> simp [hqP j]
  obtain ⟨s, hs, hroot⟩ := P.exists_isRoot_add_mul_of_eval_eq_mul hgP hθ hqc hqcn
    (by rw [hG, hG']; field_simp)
  rw [hG'] at hroot
  let g₀ : k[X] := ∑ i : Fin n, C ⟨q i, hqk i trivial⟩ * X ^ (i : ℕ)
  have hg₀ : g₀.map (algebraMap k L) = g := by
    simp [g₀, g, Polynomial.map_sum]; rfl
  refine ⟨g₀, _, hVW (Set.mul_mem_mul hqV hs), ?_, ?_⟩
  · rw [← eval_map_algebraMap, hg₀]; exact hroot
  · rw [← eval_map_algebraMap, ← derivative_map, hg₀]
    refine P.derivative_eval_add_ne_zero hgP hθ (mul_mem hqcP hs) (by rwa [hG']) ?_
    rw [hG']
    convert (P.isBounded_ringOfDefinition.isPowerBounded_of_mem
      hs).isTopologicallyNilpotent_mul hqcn using 1
    field_simp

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

/-- **Dense separable generators descend to dense subfields.** Let `L` be a complete Tate field and
`k ≤ k'` subfields of `L`, with `k` containing a pseudouniformiser of `L` and dense in `k'`. If `k'`
has a dense separable generator, then so does `k`. -/
theorem _root_.Subfield.HasDenseSeparableGenerator.of_le_topologicalClosure {k k' : Subfield L}
    (hk : k' ≤ k.topologicalClosure) {ϖ : L} (hϖ : IsPseudoUniformizer ϖ) (hϖk : ϖ ∈ k)
    (hkk' : k ≤ k') (h : k'.HasDenseSeparableGenerator) : k.HasDenseSeparableGenerator := by
  obtain ⟨θ, hθ, h⟩ := h
  obtain ⟨P₀⟩ := IsHuberRing.nonempty_pairOfDefinition (A := L)
  -- after scaling, `θ` lies in the ring of definition
  obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent
    (P₀.isOpen_ringOfDefinition.mem_nhds (zero_mem _)) θ
  set η := θ * ϖ ^ n
  have hη : IsSeparable k' η :=
    Field.isSeparable_mul hθ
      (isSeparable_algebraMap (F := k') (K := L) ⟨ϖ ^ n, pow_mem (hkk' hϖk) n⟩ :)
  have hηM {M : Subfield L} (hϖM : ϖ ∈ M) (hM : η ∈ M) : θ ∈ M := by
    simpa [η, hϖ.isUnit.ne_zero] using div_mem hM (pow_mem hϖM n)
  -- so do the coefficients of a multiple `f` of the minimal polynomial of `η`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i ∈ (minpoly k' η).support,
      ((minpoly k' η).coeff i : L) * ϖ ^ m ∈ P₀.ringOfDefinition :=
    ((Finset.eventually_all _).mpr fun i _ ↦ eventually_mul_pow_mem_of_isTopologicallyNilpotent
      hϖ.isTopologicallyNilpotent (P₀.isOpen_ringOfDefinition.mem_nhds (zero_mem _)) _).exists
  set f : L[X] := C (ϖ ^ m) * (minpoly k' η).map (algebraMap k' L)
  have hfc (i : ℕ) : f.coeff i = ((minpoly k' η).coeff i : L) * ϖ ^ m := by
    simp only [f]
    rw [coeff_C_mul, coeff_map, mul_comm]
    rfl
  have hfP (i : ℕ) : f.coeff i ∈ P₀.ringOfDefinition := by
    rw [hfc]
    by_cases hi : i ∈ (minpoly k' η).support
    · exact hm i hi
    · simp [notMem_support_iff.mp hi]
  have hfk (i : ℕ) : f.coeff i ∈ k' := hfc i ▸ mul_mem (Subtype.prop _) (pow_mem (hkk' hϖk) m)
  have hfη : f.IsRoot η := by simp [f, IsRoot, eval_map_algebraMap]
  have hfd : f.derivative.eval η ≠ 0 := by
    have := hη.aeval_derivative_ne_zero (minpoly.aeval k' η)
    simpa [f, derivative_map, eval_map_algebraMap, hϖ.isUnit.ne_zero] using this
  obtain ⟨g, y, hy, hgy, hgd⟩ := P₀.exists_isRoot_mem_nhds hfP hn hfη hfd (fun i ↦ hk (hfk i))
    (P₀.eventually_mem_subfield hfP hn hfη hfd hϖ)
  have hg0 : g ≠ 0 := by rintro rfl; simp at hgd
  have hyint : IsIntegral k y := (show IsAlgebraic k y from ⟨g, hg0, hgy⟩).isIntegral
  refine ⟨y, (separable_iff_derivative_ne_zero (minpoly.irreducible hyint)).mpr fun h0 ↦ hgd ?_,
    fun M hM hkM hyM ↦ h M hM (hk.trans (k.topologicalClosure_minimal hkM hM)) ?_⟩
  · obtain ⟨r, rfl⟩ := minpoly.dvd k y hgy
    simp [h0]
  · exact hηM (hkM hϖk) (hy M hM (hkM hϖk)
      (fun i ↦ k.topologicalClosure_minimal hkM hM (hk (hfk i))) hyM)

omit [IsUniformAddGroup L] [IsTopologicalDivisionRing L] [CompleteSpace L] [T2Space L]
  [IsTateRing L] in
/-- **Dense separable generators descend along finite étale ring homomorphisms.** Let `φ : A → B`
be a finite étale ring homomorphism and `ε : B → L` a homomorphism to a topological field. If the
subfield of `L` generated by the image of `B` has a dense separable generator, then so does the
subfield generated by the image of `A`. -/
theorem _root_.Subfield.HasDenseSeparableGenerator.of_finite_etale {A B : Type*} [CommRing A]
    [CommRing B] {φ : A →+* B} (hφ : φ.Finite) (hφ' : φ.Etale) (ε : B →+* L)
    (h : (Subfield.closure (Set.range ε)).HasDenseSeparableGenerator) :
    (Subfield.closure (Set.range (ε.comp φ))).HasDenseSeparableGenerator := by
  let := φ.toAlgebra
  have : Module.Finite A B := hφ
  have : Algebra.Etale A B := hφ'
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
  have : Algebra.FormallyUnramified k F :=
    Algebra.FormallyUnramified.of_surjective q.rangeRestrict q.rangeRestrict_surjective
  have : Algebra.IsSeparable k F := Algebra.FormallyUnramified.isSeparable k F
  have hF : F.toSubfield = Subfield.closure (Set.range ε) := by
    refine le_antisymm ?_ (Subfield.closure_le.mpr ?_)
    · rintro _ ⟨x, rfl⟩
      induction x with
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
      | tmul c b =>
        have hk : k ≤ Subfield.closure (Set.range ε) :=
          Subfield.closure_mono (Set.range_comp_subset_range φ ε)
        exact mul_mem (hk c.property) (Subfield.subset_closure ⟨b, rfl⟩)
    · rintro _ ⟨b, rfl⟩
      exact ⟨1 ⊗ₜ b, by simp [q, ε']⟩
  exact .of_isSeparable F (hF ▸ h)

end Field

end TauCeti.Huber
