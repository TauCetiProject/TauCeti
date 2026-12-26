/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
public import TauCeti.Topology.Algebra.Group.Profinite.Section
import TauCeti.GroupTheory.Index.Exact
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The transgression

Let `N` be a normal subgroup of a topological group `G` and `M` a topological `G`-module. The
**transgression**

```text
tg : H¹(N, M)^{G ⧸ N} → H²(G ⧸ N, M ^ N)
```

is the fourth arrow of the inflation-restriction-transgression five-term sequence

```text
0 → H¹(G ⧸ N, M ^ N) → H¹(G, M) → H¹(N, M)^{G ⧸ N} → H²(G ⧸ N, M ^ N) → H²(G, M).
```

It is defined by lifting a cocycle `c` on `N` whose class is conjugation-invariant to a continuous
cochain `f` on `G`, differentiating, and observing that `d¹ f` descends to a cocycle on `G ⧸ N`
with values in `M ^ N`. This file carries out that construction on the explicit low-degree model
for any topological group in which such lifts exist, proves that the resulting class is
independent of every choice made, and proves exactness of the five-term sequence at the source and
the target of the transgression. It then supplies the lifts when `N` is a closed normal subgroup of
a profinite group `G` and `M` is discrete.

## The lift

A continuous cochain `f : G → M` is a *transgression lift* of `c : N → M`
(`TauCeti.ContCohomology.IsTransgressionLift`) when

```text
f (g * n) = f g + g • c n    and    g • c (g⁻¹ n g) - c n = n • f g - f g
```

for all `g : G` and `n : N`. These two identities are exactly what makes `d¹ f` constant on the
cosets of `N` in each variable and `N`-invariant in value, so it descends to
`TauCeti.ContCohomology.IsTransgressionLift.cocycle`. Lifts form a group under addition, the
coboundary of `m` on `G` lifts the coboundary of `m` on `N`, and a lift of `0` descends to a
continuous cochain on `G ⧸ N`; together these give the independence statement
`TauCeti.ContCohomology.IsTransgressionLift.cocycle_sub_mem_B2`, which says that cohomologous
functions on `N` have lifts whose descended coboundaries differ by an explicit `2`-coboundary.
None of this uses more than a topological group and a topological module.

Existence needs a continuous section `s` of `G → G ⧸ N` and a continuous choice `F` of elements
trivialising the conjugates of `c`; given these, for any topological group, the cochain

```text
g ↦ F (s (g N)) + s (g N) • c ((s (g N))⁻¹ * g)
```

is a lift (`TauCeti.ContCohomology.exists_isTransgressionLift_of_section`). Profiniteness or
discreteness of `G` supplies `s` and `F`. For a profinite group, `TauCeti.exists_continuous_section`
gives `s` for closed `N`, and the continuous choice of `F` is
`TauCeti.ContCohomology.exists_continuous_smul_conj_sub_eq_d0`: on a compact group the conjugate of
`c` by `g` depends on `g` only through a coset of one open subgroup, by uniform local constancy,
and discreteness of `M` makes a choice on those finitely many cosets continuous; the resulting lift,
normalised to vanish at `1`, is `TauCeti.ContCohomology.transgressionLift`. For a discrete group
every section and every choice is continuous
(`TauCeti.ContCohomology.exists_isTransgressionLift_of_discreteTopology`).

## Main definitions

* `TauCeti.ContCohomology.IsTransgressionLift`: the lifting condition, and
  `TauCeti.ContCohomology.IsTransgressionLift.cocycle`: the descended coboundary of a lift.
* `TauCeti.ContCohomology.transgressionOfLifts`: the transgression as an additive map, for any
  topological group in which every cocycle with conjugation-invariant class has a lift.
* `TauCeti.ContCohomology.sectionLift`: the lift `g ↦ F (s (g N)) + s (g N) • c ((s (g N))⁻¹ * g)`
  attached to a section `s` and conjugation primitives `F`
  (`TauCeti.ContCohomology.isTransgressionLift_sectionLift`).
* `TauCeti.ContCohomology.transgressionLift`: the lift attached to a continuous section.
* `TauCeti.ContCohomology.transgressionCochain` and `transgressionCocycle`: the raw transgression
  `2`-cocycle on `G ⧸ N`.
* `TauCeti.ContCohomology.transgression`: the transgression of a profinite group, as an additive
  map.

## Main statements

* `TauCeti.ContCohomology.transgressionCochain_apply`: the raw transgression at `(q, r)` is `d¹`
  of the lift at `(s q, s r)`.
* `TauCeti.ContCohomology.transgressionCochain_sub_mem_B2`: changing the section or the
  representative changes the raw transgression by an explicit `2`-coboundary.
* `TauCeti.ContCohomology.transgression_apply`: the transgression is the class of the raw
  transgression for every section and every representative.
* `TauCeti.ContCohomology.transgression_explicitResConj1`: transgression kills the image of
  restriction.
* `TauCeti.ContCohomology.explicitInfl2_transgression`: inflation kills the image of
  transgression.
* `TauCeti.ContCohomology.transgression_eq_mk_cocycle`: the transgression is the class of the
  descended coboundary of any transgression lift of a representative.
* `TauCeti.ContCohomology.exists_isTransgressionLift_of_section`: a continuous section and a
  continuous choice of conjugation primitives give a lift, for any topological group.
* `TauCeti.ContCohomology.IsTransgressionLift.exists_explicitResConj1_eq` and
  `TauCeti.ContCohomology.exists_isTransgressionLift_of_explicitInfl2_eq_zero`: the two cochain
  arguments behind exactness at `H¹(N, M) ^ (G ⧸ N)` and at `H²(G ⧸ N, M ^ N)`, stated for lifts of
  any topological group.
* `TauCeti.ContCohomology.fiveTerm_exact_H1N_transgressionOfLifts` and
  `TauCeti.ContCohomology.fiveTerm_exact_H2Q_transgressionOfLifts`: exactness of the five-term
  sequence for `transgressionOfLifts`, so for every group in which lifts exist, including discrete
  groups (`TauCeti.ContCohomology.discreteTransgression`).
* `TauCeti.ContCohomology.exists_isTransgressionLift_of_isClosed`: lifts exist for a closed normal
  subgroup of a profinite group.
* `TauCeti.ContCohomology.fiveTerm_exact_H1N` and `TauCeti.ContCohomology.fiveTerm_exact_H2Q`:
  exactness of the five-term sequence at `H¹(N, M) ^ (G ⧸ N)` and at `H²(G ⧸ N, M ^ N)`. Together
  with `TauCeti.ContCohomology.explicitInfl1_injective` and
  `TauCeti.ContCohomology.explicitInfResConj_exact` this is exactness at every node.
* `TauCeti.ContCohomology.transgression_injective_iff` and
  `TauCeti.ContCohomology.transgression_surjective_iff`: the transgression is injective exactly
  when restriction to `N` vanishes, and surjective exactly when inflation to `H²(G, M)` vanishes.
* `TauCeti.ContCohomology.explicitInfl2_injective_of_subsingleton`: inflation into `H²(G, M)` is
  injective when `H¹(N, M)^{G ⧸ N}` vanishes.
* `TauCeti.ContCohomology.natCard_H1_mul_natCard_H2_quotient`: the order count of the five-term
  sequence,
  `|H¹(G, M)| · |H²(G ⧸ N, M ^ N)| = |H¹(G ⧸ N, M ^ N)| · |H¹(N, M)^{G ⧸ N}| · |im infl₂|`, and
  its form `TauCeti.ContCohomology.natCard_H1_mul_natCard_H2_quotient_of_subsingleton` when
  `H²(G, M) = 0`.

## Implementation notes

Profiniteness and closedness of `N` are genuine hypotheses for producing a continuous section in a
non-discrete group: such a section does not exist for an arbitrary topological group (the circle
`ℝ ⧸ ℤ` has none). Total disconnectedness is used only to produce the section. Besides producing
the section, compactness is used only to choose the conjugation primitives `F` continuously
(`TauCeti.ContCohomology.exists_continuous_smul_conj_sub_eq_d0`). Given a continuous section and a
continuous `F`, no compactness is needed
(`TauCeti.ContCohomology.exists_isTransgressionLift_of_section`).

## References

The exactness arguments for the five-term sequence follow the classical cochain proofs in
Neukirch--Schmidt--Wingberg (1.6.7), Ribes--Zalesskii Cor. 7.2.5(a), and Koch Thm. 3.14.

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.6.7).
* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Prop. 2.2.2 and Cor. 7.2.5.
* H. Koch, *Galois Theory of p-Extensions*, Thm. 3.14.
-/

public section

namespace TauCeti.ContCohomology

open _root_.Subgroup (inverseConjugationHom inverseConjugationHom_apply)
open _root_.QuotientGroup (sectionOffset mul_sectionOffset sectionOffset_mul)

universe u v

section Lift

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DistribMulAction G M]
  {N : Subgroup G} [N.Normal]

/-- A **transgression lift** of a function `c : N → M` is a continuous cochain `f : G → M`
satisfying the two identities that make its coboundary descend to `G ⧸ N`:

* `f (g * n) = f g + g • c n`, so `f` extends `c` along right `N`-translation;
* `g • c (g⁻¹ n g) - c n = n • f g - f g`, so `f g` trivialises the difference between `c` and
  its conjugate by `g`.

For a continuous `1`-cocycle `c` on `N` whose class is invariant under conjugation, such lifts
exist when `G` is profinite and `N` is closed (`TauCeti.ContCohomology.transgressionLift`) or when
`G` is discrete, and
the class of the descended coboundary `TauCeti.ContCohomology.IsTransgressionLift.cocycle` is the
transgression of the class of `c`. -/
structure IsTransgressionLift (c : N → M) (f : G → M) : Prop where
  /-- the cochain `f` is continuous -/
  continuous : Continuous f
  /-- `f` extends `c` along right `N`-translation: `f (g * n) = f g + g • c n` -/
  apply_mul : ∀ (g : G) (n : N), f (g * n) = f g + g • c n
  /-- `f g` trivialises the difference between `c` and its conjugate by `g` -/
  smul_conj_sub : ∀ (g : G) (n : N),
    g • c (inverseConjugationHom N g n) - c n = d0 N M (f g) n

namespace IsTransgressionLift

variable {c c' : N → M} {f f' : G → M}

/-- The zero cochain is a transgression lift of the zero function. -/
theorem zero : IsTransgressionLift (0 : N → M) (0 : G → M) where
  continuous := continuous_const
  apply_mul _ _ := by simp
  smul_conj_sub _ _ := by simp [d0_apply]

/-- Transgression lifts add. -/
theorem add [IsTopologicalAddGroup M] (hf : IsTransgressionLift c f)
    (hf' : IsTransgressionLift c' f') :
    IsTransgressionLift (c + c') (f + f') where
  continuous := hf.continuous.add hf'.continuous
  apply_mul g n := by
    simp only [Pi.add_apply, hf.apply_mul, hf'.apply_mul, smul_add]
    abel
  smul_conj_sub g n := by
    simp only [Pi.add_apply, map_add, ← hf.smul_conj_sub, ← hf'.smul_conj_sub, smul_add]
    abel

/-- Transgression lifts subtract. -/
theorem sub [IsTopologicalAddGroup M] (hf : IsTransgressionLift c f)
    (hf' : IsTransgressionLift c' f') :
    IsTransgressionLift (c - c') (f - f') where
  continuous := hf.continuous.sub hf'.continuous
  apply_mul g n := by
    simp only [Pi.sub_apply, hf.apply_mul, hf'.apply_mul, smul_sub]
    abel
  smul_conj_sub g n := by
    simp only [Pi.sub_apply, map_sub, ← hf.smul_conj_sub, ← hf'.smul_conj_sub, smul_sub]
    abel

/-- The coboundary of `m` on `G` is a transgression lift of the coboundary of `m` on `N`. -/
theorem d0 [IsTopologicalAddGroup M] [ContinuousSMul G M] (m : M) :
    IsTransgressionLift (d0 N M m) (d0 G M m) where
  continuous := continuous_d0_apply m
  apply_mul g n := by
    simp only [d0_apply, Subgroup.smul_def, smul_sub, mul_smul]
    abel
  smul_conj_sub g n := by
    simp only [d0_apply, Subgroup.smul_def, smul_sub, inverseConjugationHom_apply, smul_smul]
    have hmul : g * (g⁻¹ * (n : G) * g) = n * g := by group
    rw [hmul, mul_smul]
    abel

/-- A continuous cochain on `G` whose coboundary vanishes on `G × N` and on `N × G` is a
transgression lift of its own restriction to `N`. -/
theorem of_d1_apply_eq_zero (hf : Continuous f)
    (hright : ∀ (g : G) (n : N), d1 G M f (g, n) = 0)
    (hleft : ∀ (n : N) (g : G), d1 G M f (n, g) = 0) :
    IsTransgressionLift (fun n : N => f n) f where
  continuous := hf
  apply_mul g n := by
    have h := hright g n
    rw [d1_apply] at h
    rw [← sub_eq_zero, ← neg_eq_zero, ← h]
    abel
  smul_conj_sub g n := by
    have h₁ := hright g (inverseConjugationHom N g n)
    have h₂ := hleft n g
    have hmul : g * (g⁻¹ * (n : G) * g) = n * g := by group
    rw [d1_apply, inverseConjugationHom_apply, hmul] at h₁
    rw [d1_apply] at h₂
    rw [inverseConjugationHom_apply, d0_apply, Subgroup.smul_def, ← sub_eq_zero,
      ← sub_eq_zero.2 (h₁.trans h₂.symm)]
    abel

/-- A continuous `1`-cocycle on `G` is a transgression lift of its restriction to `N`. -/
theorem of_mem_Z1 [IsTopologicalAddGroup M] {c : G → M} (hc : c ∈ Z1 G M) :
    IsTransgressionLift (fun n : N => c n) c where
  continuous := (mem_Z1_iff.1 hc).1
  apply_mul g n := by
    rw [(mem_Z1_iff.1 hc).2 g n]
    abel
  smul_conj_sub g n := by
    simpa only [inverseConjugationHom_apply] using
      smul_inverseConjugation_apply_sub_eq_d0 G M N ⟨c, hc⟩ g n

/-- The value of a transgression lift at `1` is fixed by `N`. -/
theorem smul_apply_one (hf : IsTransgressionLift c f) (n : N) : n • f 1 = f 1 := by
  have h := hf.smul_conj_sub 1 n
  simp only [one_smul, d0_apply] at h
  have hn : inverseConjugationHom N 1 n = n := by ext; simp
  rw [hn, sub_self] at h
  exact (sub_eq_zero.1 h.symm)

/-- On `N`, a transgression lift is the lifted function up to the constant `f 1`. -/
theorem apply_coe (hf : IsTransgressionLift c f) (n : N) : f n = f 1 + c n := by
  simpa using hf.apply_mul 1 n

/-- The function on `N` admitting a transgression lift is a continuous `1`-cocycle. -/
theorem mem_Z1 [IsTopologicalAddGroup M] (hf : IsTransgressionLift c f) : c ∈ Z1 N M := by
  refine mem_Z1_iff.2 ⟨?_, fun n n' => ?_⟩
  · have hc : c = fun n : N => f n - f 1 := funext fun n => by
      rw [hf.apply_coe]
      abel
    rw [hc]
    exact (hf.continuous.comp continuous_subtypeVal).sub continuous_const
  · calc
      c (n * n') = f (n * n') - f 1 := by
        have h := hf.apply_coe (n * n')
        rw [Subgroup.coe_mul] at h
        rw [h]
        abel
      _ = (f n + (n : G) • c n') - f 1 := by rw [hf.apply_mul]
      _ = n • c n' + c n := by rw [hf.apply_coe, Subgroup.smul_def]; abel

/-- Subtracting its value at `1` from a transgression lift gives a transgression lift of the same
function that vanishes at `1`. -/
theorem sub_apply_one [IsTopologicalAddGroup M] (hf : IsTransgressionLift c f) :
    IsTransgressionLift c fun g => f g - f 1 where
  continuous := hf.continuous.sub continuous_const
  apply_mul g n := by
    rw [hf.apply_mul]
    abel
  smul_conj_sub g n := by
    rw [hf.smul_conj_sub, d0_apply, d0_apply, smul_sub, hf.smul_apply_one n]
    abel

/-- A transgression lift of the zero function is constant on the cosets of `N`. -/
theorem apply_mul_of_zero (hf : IsTransgressionLift (0 : N → M) f) (g : G) (n : N) :
    f (g * n) = f g := by
  simpa using hf.apply_mul g n

/-- A transgression lift of the zero function takes values fixed by `N`. -/
theorem smul_apply_of_zero (hf : IsTransgressionLift (0 : N → M) f) (n : N) (g : G) :
    n • f g = f g := by
  have h := hf.smul_conj_sub g n
  simp only [Pi.zero_apply, smul_zero, sub_self, d0_apply] at h
  exact (sub_eq_zero.1 h.symm)

/-- The coboundary of a transgression lift is unchanged by right `N`-translation of its second
argument. -/
theorem d1_apply_mul_right (hf : IsTransgressionLift c f) (g h : G) (n : N) :
    d1 G M f (g, h * n) = d1 G M f (g, h) := by
  simp only [d1_apply, ← mul_assoc, hf.apply_mul, smul_add, smul_smul]
  abel

/-- The coboundary of a transgression lift is unchanged by right `N`-translation of its first
argument. -/
theorem d1_apply_mul_left (hf : IsTransgressionLift c f) (g h : G) (n : N) :
    d1 G M f (g * n, h) = d1 G M f (g, h) := by
  have hmul : g * n * h = g * h * (inverseConjugationHom N h n : G) := by
    simp [mul_assoc]
  have hconj := hf.smul_conj_sub h n
  rw [d0_apply, Subgroup.smul_def] at hconj
  have hn : (n : G) • f h = f h + h • c (inverseConjugationHom N h n) - c n := by
    rw [add_sub_assoc, hconj]
    abel
  rw [d1_apply, d1_apply, hmul, hf.apply_mul, hf.apply_mul, mul_smul, hn, mul_smul]
  simp only [smul_add, smul_sub]
  abel

/-- The coboundary of a transgression lift is constant, equal to `f 1`, on `N × G`. -/
theorem d1_apply_coe_left (hf : IsTransgressionLift c f) (n : N) (g : G) :
    d1 G M f (n, g) = f 1 := by
  have hmul : (n : G) * g = g * (inverseConjugationHom N g n : G) := by
    simp [← mul_assoc]
  have hconj := hf.smul_conj_sub g n
  rw [d0_apply, Subgroup.smul_def] at hconj
  have hsmul : g • c (inverseConjugationHom N g n) = c n + ((n : G) • f g - f g) := by
    rw [← hconj]
    abel
  rw [d1_apply, hmul, hf.apply_mul, hf.apply_coe, hsmul]
  abel

/-- The coboundary of a transgression lift at `(g, n)`, with `n : N`, is `g • f 1`. -/
theorem d1_apply_coe_right (hf : IsTransgressionLift c f) (g : G) (n : N) :
    d1 G M f (g, n) = g • f 1 := by
  rw [d1_apply, hf.apply_mul, hf.apply_coe, smul_add]
  abel

/-- The coboundary of a transgression lift takes values fixed by `N`. -/
theorem smul_d1_apply (hf : IsTransgressionLift c f) (n : N) (g h : G) :
    n • d1 G M f (g, h) = d1 G M f (g, h) := by
  have h2 := congrFun (d2_comp_d1_apply (G := G) (M := M) f) ((n : G), g, h)
  have hmul : (n : G) * g = g * (inverseConjugationHom N g n : G) := by
    simp [← mul_assoc]
  rw [d2_apply, hmul, hf.d1_apply_mul_left, hf.d1_apply_coe_left, hf.d1_apply_coe_left,
    Pi.zero_apply] at h2
  rw [Subgroup.smul_def, ← sub_eq_zero, ← h2]
  abel

end IsTransgressionLift

end Lift

section Cocycle

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {N : Subgroup G} [N.Normal] {c c' : N → M} {f f' : G → M}

namespace IsTransgressionLift

/-- The coboundary of a transgression lift is a continuous `2`-cocycle on `G`. -/
theorem d1_mem_Z2 (hf : IsTransgressionLift c f) : d1 G M f ∈ Z2 G M :=
  B2_le_Z2 G M (mem_B2_iff.2 ⟨f, hf.continuous, rfl⟩)

/-- The **descended coboundary** of a transgression lift `f`: the continuous `2`-cocycle on
`G ⧸ N` with values in `M ^ N` whose value at `(g N, h N)` is `d¹ f (g, h)`. -/
def cocycle (hf : IsTransgressionLift c f) : Z2 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  descendZ2 ⟨d1 G M f, hf.d1_mem_Z2⟩
    (fun g h n n' => by
      simp only [hf.d1_apply_mul_right, hf.d1_apply_mul_left])
    (fun n g h => hf.smul_d1_apply n g h)

/-- The descended coboundary evaluates on quotient representatives as the coboundary of the
lift. -/
@[simp]
theorem coe_cocycle_apply_mk (hf : IsTransgressionLift c f) (g h : G) :
    ((hf.cocycle : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N M) (g, h) : M) =
      d1 G M f (g, h) :=
  coe_descendZ2_apply_mk _ _ _ g h

/-- The descended coboundary is additive in the lift. -/
theorem cocycle_add (hf : IsTransgressionLift c f) (hf' : IsTransgressionLift c' f') :
    (hf.add hf').cocycle = hf.cocycle + hf'.cocycle := by
  refine Subtype.ext (funext fun p => ?_)
  obtain ⟨q, r⟩ := p
  induction q using QuotientGroup.induction_on with | H g => ?_
  induction r using QuotientGroup.induction_on with | H k => ?_
  refine Subtype.ext ?_
  simp only [AddSubgroup.coe_add, Pi.add_apply, coe_cocycle_apply_mk, map_add]

/-- A lift whose coboundary vanishes descends to the zero cocycle. -/
theorem cocycle_eq_zero (hf : IsTransgressionLift c f) (h : d1 G M f = 0) : hf.cocycle = 0 := by
  refine Subtype.ext (funext fun p => ?_)
  obtain ⟨q, r⟩ := p
  induction q using QuotientGroup.induction_on with | H g => ?_
  induction r using QuotientGroup.induction_on with | H k => ?_
  refine Subtype.ext ?_
  rw [coe_cocycle_apply_mk, h]
  simp

/-- **Independence of the lift.** If `c` and `c'` differ by a `1`-coboundary on `N`, the
descended coboundaries of any of their transgression lifts differ by a `2`-coboundary on
`G ⧸ N`. The primitive is the difference of the two lifts, corrected by the coboundary on `G` of
the element trivialising `c - c'`; it is constant on the cosets of `N` and `N`-invariant, so it
descends to `G ⧸ N`. -/
theorem cocycle_sub_mem_B2 (hf : IsTransgressionLift c f) (hf' : IsTransgressionLift c' f')
    (hcc' : c - c' ∈ B1 N M) :
    (hf.cocycle : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N M) - hf'.cocycle ∈
      B2 (G ⧸ N) (FixedPoints.addSubgroup N M) := by
  obtain ⟨m, hm⟩ := mem_B1_iff.1 hcc'
  have hc : c - c' - ContCohomology.d0 N M m = 0 :=
    funext fun n => by simp [d0_apply, ← hm n]
  set e : G → M := f - f' - ContCohomology.d0 G M m with he_def
  have he : IsTransgressionLift (0 : N → M) e := hc ▸ (hf.sub hf').sub (d0 m)
  have hmem : ∀ g : G, e g ∈ FixedPoints.addSubgroup N M := fun g =>
    (FixedPoints.mem_addSubgroup N M _).2 fun n => he.smul_apply_of_zero n g
  have hrel : ∀ a b : G, QuotientGroup.leftRel N a b →
      (⟨e a, hmem a⟩ : FixedPoints.addSubgroup N M) = ⟨e b, hmem b⟩ := fun a b hab =>
    Subtype.ext <| by
      simpa using (he.apply_mul_of_zero a ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 hab⟩).symm
  have hd1 : d1 G M f - d1 G M f' = d1 G M e := by
    rw [he_def, map_sub, map_sub, d1_comp_d0_apply, sub_zero]
  refine mem_B2_iff.2 ⟨fun q => Quotient.liftOn' q (fun g => ⟨e g, hmem g⟩) hrel,
    (he.continuous.subtype_mk hmem).quotient_liftOn' hrel, funext fun p => ?_⟩
  obtain ⟨q, r⟩ := p
  induction q using QuotientGroup.induction_on with | H g => ?_
  induction r using QuotientGroup.induction_on with | H k => ?_
  refine Subtype.ext ?_
  rw [Pi.sub_apply, AddSubgroup.coe_sub, coe_cocycle_apply_mk, coe_cocycle_apply_mk,
    ← Pi.sub_apply (d1 G M f), hd1, d1_apply, d1_apply, ← QuotientGroup.mk_mul]
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, coe_quotient_smul_fixedPoints_addSubgroup,
    coe_smul_fixedPoints_addSubgroup, Quotient.liftOn'_mk'']

/-- A continuous `1`-cocycle on `N` admitting a transgression lift has conjugation-invariant
class: the value of the lift at `g` trivialises the difference between the cocycle and its
conjugate by `g`. -/
theorem mk_mem_H1ConjInvariants {c : Z1 N M} (hf : IsTransgressionLift (c : N → M) f) :
    (c : H1 N M) ∈ H1ConjInvariants G M N := by
  refine (mem_H1ConjInvariants_iff G M N).2 fun g => ?_
  rw [explicitConj1_apply_eq_smul, smul_mk, H1pi_eq_iff, mem_B1_iff]
  refine ⟨f g, fun n => ?_⟩
  rw [Pi.sub_apply, cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply, hf.smul_conj_sub g n,
    d0_apply]

variable [hquot : ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]

omit hquot in
/-- If `c` and `c'` differ by a `1`-coboundary on `N`, any of their transgression lifts have
the same class in `H²(G ⧸ N, M ^ N)`. -/
theorem mk_cocycle_eq
    (hf : IsTransgressionLift c f) (hf' : IsTransgressionLift c' f')
    (hcc' : c - c' ∈ B1 N M) :
    (hf.cocycle : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) = hf'.cocycle :=
  H2pi_eq_iff.2 (cocycle_sub_mem_B2 hf hf' hcc')

/-- Inflation kills the class of a descended coboundary: its inflation is the class of the
coboundary of a continuous cochain on `G`. -/
theorem explicitInfl2_mk_cocycle (hf : IsTransgressionLift c f) :
    explicitInfl2 G M N (hf.cocycle : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) = 0 := by
  rw [cocycle, explicitInfl2_descendZ2, H2pi_eq_zero_iff]
  exact mem_B2_iff.2 ⟨f, hf.continuous, rfl⟩

end IsTransgressionLift

end Cocycle

section Existence

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]

/-- **A continuous choice of conjugation primitives.** Let `N` be a compact normal subgroup of a
compact group and `c : N → M` a continuous function to a discrete module such that, for each `g`,
the difference between the conjugate `n ↦ g • c (g⁻¹ n g)` and `c` is the coboundary of some
element. Then those elements can be chosen to depend continuously on `g`.

The conjugate depends on `g` only through a coset of a single open subgroup, by uniform local
constancy of `(n, g) ↦ g • c (g⁻¹ n g)` on the compact group `N × G`; a choice made on the
finitely many cosets is continuous. -/
theorem exists_continuous_smul_conj_sub_eq_d0 (hN : IsCompact (N : Set G)) {c : N → M}
    (hc : Continuous c)
    (h : ∀ g : G, ∃ m : M, ∀ n : N,
      g • c (inverseConjugationHom N g n) - c n = ContCohomology.d0 N M m n) :
    ∃ F : G → M, Continuous F ∧ ∀ (g : G) (n : N),
      g • c (inverseConjugationHom N g n) - c n = ContCohomology.d0 N M (F g) n := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN
  let ψ : N × G → M := fun p => p.2 • c (inverseConjugationHom N p.2 p.1)
  have hconj : Continuous fun p : N × G => inverseConjugationHom N p.2 p.1 :=
    continuous_induced_rng.2 <| by
      simp only [Function.comp_def, inverseConjugationHom_apply]
      fun_prop
  have hloc : IsLocallyConstant ψ :=
    (IsLocallyConstant.iff_continuous ψ).2 (continuous_snd.smul (hc.comp hconj))
  let V : Subgroup G := (rightTranslationStabilizer ψ).comap (MonoidHom.inr N G)
  have hV : IsOpen (V : Set G) :=
    (isOpen_rightTranslationStabilizer hloc).preimage (continuous_const.prodMk continuous_id)
  have hψV : ∀ (x : G) (v : V) (n : N), ψ (n, x * v) = ψ (n, x) := fun x v n => by
    simpa using (mem_rightTranslationStabilizer.1 (Subgroup.mem_comap.1 v.property)) (n, x)
  have : DiscreteTopology (G ⧸ V) := QuotientGroup.discreteTopology hV
  choose m hm using h
  refine ⟨fun g => m (g : G ⧸ V).out,
    (continuous_of_discreteTopology (f := fun q : G ⧸ V => m q.out)).comp
      QuotientGroup.continuous_mk, fun g n => ?_⟩
  have hx : (g : G ⧸ V).out⁻¹ * g ∈ V := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hψ := hψV (g : G ⧸ V).out ⟨_, hx⟩ n
  simp only [mul_inv_cancel_left] at hψ
  beta_reduce
  rw [← hm _ n]
  exact congrArg (· - c n) hψ

end Existence

section SectionLift

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]

omit [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul G M] in
/-- If the conjugate of `c` by `t` differs from `c` by the coboundary of `A`, then the conjugate
by `t * k`, for `k ∈ N`, differs from `c` by the coboundary of `A + t • c k`. -/
private theorem smul_conj_sub_mul {c : N → M} (hc : groupCohomology.IsCocycle₁ c) {t : G}
    {A : M} (hA : ∀ n : N, t • c (inverseConjugationHom N t n) - c n = d0 N M A n) (k n : N) :
    (t * k) • c (inverseConjugationHom N (t * k) n) - c n = d0 N M (A + t • c k) n := by
  have hconj : inverseConjugationHom N (t * k) n = k⁻¹ * inverseConjugationHom N t n * k :=
    Subtype.ext (by simp [mul_assoc])
  have hA' := hA n
  rw [d0_apply, Subgroup.smul_def] at hA'
  have hk : t • ((inverseConjugationHom N t n) • c k) = (n : G) • t • c k := by
    rw [Subgroup.smul_def, smul_smul, smul_smul, inverseConjugationHom_apply]
    congr 1
    group
  have hsmul : t • c (inverseConjugationHom N t n) = c n + ((n : G) • A - A) := by
    rw [← hA']
    abel
  rw [hconj, mul_smul, ← Subgroup.smul_def,
    groupCohomology.smul_apply_inv_mul_mul_of_isCocycle₁ hc, smul_add, smul_sub, hk, hsmul,
    d0_apply, Subgroup.smul_def, smul_add]
  abel

variable (s : G ⧸ N → G) (hs : ∀ q, (s q : G ⧸ N) = q)

/-- The unnormalised lift attached to a section `s` and conjugation primitives `F`:
`g ↦ F (s (g N)) + s (g N) • c ((s (g N))⁻¹ * g)`. -/
def sectionLift (F : G → M) (c : N → M) (g : G) : M :=
  F (s g) + s g • c (sectionOffset s hs g)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul G M] [N.Normal] in
@[simp]
theorem sectionLift_apply (F : G → M) (c : N → M) (g : G) :
    sectionLift s hs F c g = F (s g) + s g • c (sectionOffset s hs g) :=
  (rfl)

/-- **The lift through a section.** Given a continuous section `s` of `G → G ⧸ N`, a continuous
`1`-cocycle `c` on `N`, and a continuous choice `F` of elements trivialising the differences
between `c` and its conjugates, `sectionLift s hs F c` is a transgression lift of `c`. -/
theorem isTransgressionLift_sectionLift (hs_cont : Continuous s) {c : N → M}
    (hc : c ∈ Z1 N M) {F : G → M} (hF : Continuous F)
    (hFc : ∀ (g : G) (n : N), g • c (inverseConjugationHom N g n) - c n = d0 N M (F g) n) :
    IsTransgressionLift c (sectionLift s hs F c) where
  continuous := by
    have hsq : Continuous fun g : G => s g := hs_cont.comp QuotientGroup.continuous_mk
    have hoff : Continuous (sectionOffset s hs) :=
      continuous_induced_rng.2 <| (hsq.inv.mul continuous_id).congr fun g =>
        (QuotientGroup.coe_sectionOffset s hs g).symm
    exact (hF.comp hsq).add (hsq.smul ((mem_Z1_iff.1 hc).1.comp hoff))
  apply_mul g n := by
    simp only [sectionLift, sectionOffset_mul, QuotientGroup.mk_mul_of_mem g n.property,
      (mem_Z1_iff.1 hc).2 (sectionOffset s hs g) n, smul_add, Subgroup.smul_def, smul_smul,
      mul_sectionOffset]
    abel
  smul_conj_sub g n := by
    have h := smul_conj_sub_mul (mem_Z1_iff.1 hc).2 (hFc (s g)) (sectionOffset s hs g) n
    rwa [mul_sectionOffset] at h

include hs in
/-- **Lifts through a continuous section.** Given a continuous section `s` of `G → G ⧸ N`, a
continuous `1`-cocycle `c` on `N`, and a continuous choice `F` of elements trivialising the
differences between `c` and its conjugates, `c` has a transgression lift, namely
`g ↦ F (s (g N)) + s (g N) • c ((s (g N))⁻¹ * g)`. No compactness is needed: for a discrete
group every section and every choice is continuous. -/
theorem exists_isTransgressionLift_of_section (hs_cont : Continuous s) {c : N → M}
    (hc : c ∈ Z1 N M) {F : G → M} (hF : Continuous F)
    (hFc : ∀ (g : G) (n : N), g • c (inverseConjugationHom N g n) - c n = d0 N M (F g) n) :
    ∃ f : G → M, IsTransgressionLift c f :=
  ⟨_, isTransgressionLift_sectionLift s hs hs_cont hc hF hFc⟩

end SectionLift

section LiftCriteria

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]
  [hquot : ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]

omit hquot in
/-- **Vanishing descended coboundary gives a restriction.** If the descended coboundary of a
transgression lift of a `1`-cocycle `c` on `N` has zero class in `H²(G ⧸ N, M ^ N)`, then the class
of `c` is the restriction of a class in `H¹(G, M)`. -/
theorem IsTransgressionLift.exists_explicitResConj1_eq {c : Z1 N M} {f : G → M}
    (hf : IsTransgressionLift (c : N → M) f)
    (h : (hf.cocycle : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) = 0) :
    ∃ x : H1 G M, ((explicitResConj1 G M N x : H1ConjInvariants G M N) : H1 N M) = c := by
  -- If the descended coboundary is the coboundary of `e` on `G ⧸ N`, the lift, normalised to
  -- vanish at `1`, minus the inflation of `e` is a continuous `1`-cocycle on `G` restricting
  -- to `c`.
  have hf₀ := hf.sub_apply_one
  set f₀ : G → M := fun g => f g - f 1 with hf₀_def
  rw [← IsTransgressionLift.mk_cocycle_eq hf₀ hf (by rw [sub_self]; exact zero_mem _),
    H2pi_eq_zero_iff, mem_B2_iff] at h
  obtain ⟨e, he_cont, he⟩ := h
  -- The coboundary of `e` at `(g N, h N)`, read in `M`, is the coboundary of `f₀` at `(g, h)`.
  have hde : ∀ g h : G, g • (e h : M) - e (g * h : G) + e g = d1 G M f₀ (g, h) := fun g h => by
    have := congrArg (fun w => (w ((g : G ⧸ N), (h : G ⧸ N)) : M)) he
    simpa only [d1_apply, AddSubgroup.coe_add, AddSubgroup.coe_sub,
      coe_quotient_smul_fixedPoints_addSubgroup, coe_smul_fixedPoints_addSubgroup,
      ← QuotientGroup.mk_mul, IsTransgressionLift.coe_cocycle_apply_mk] using this
  have he₁ : (e 1 : M) = 0 := by
    have := hde 1 1
    simp only [d1_apply, one_smul, mul_one, sub_self, zero_add, QuotientGroup.mk_one] at this
    rw [this]
    exact sub_self _
  let z : G → M := fun g => f₀ g - e g
  have hz : z ∈ Z1 G M := by
    refine mem_Z1_iff.2 ⟨hf₀.continuous.sub
      (continuous_subtypeVal.comp (he_cont.comp QuotientGroup.continuous_mk)), fun g h => ?_⟩
    have := hde g h
    rw [d1_apply, QuotientGroup.mk_mul] at this
    simp only [z, QuotientGroup.mk_mul, smul_sub]
    rw [← sub_eq_zero, ← sub_eq_zero.2 this]
    abel
  refine ⟨(⟨z, hz⟩ : Z1 G M), ?_⟩
  rw [coe_explicitResConj1, explicitRes1_mk]
  congr 1
  ext n
  simp only [cocyclesMap1_apply, ContinuousMonoidHom.subgroupSubtype_apply,
    AddMonoidHom.id_apply, z, (QuotientGroup.eq_one_iff (n : G)).2 n.property, he₁, sub_zero,
    f₀, hf.apply_coe n]
  abel

/-- **A class inflating to zero comes from a transgression lift.** If the inflation to
`H²(G, M)` of a `2`-cocycle `z` on `G ⧸ N` vanishes, then some `1`-cocycle on `N` has a
transgression lift whose descended coboundary has the class of `z`. -/
theorem exists_isTransgressionLift_of_explicitInfl2_eq_zero
    (z : Z2 (G ⧸ N) (FixedPoints.addSubgroup N M))
    (hz : explicitInfl2 G M N (z : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) = 0) :
    ∃ (c : Z1 N M) (f : G → M) (hf : IsTransgressionLift (c : N → M) f),
      (hf.cocycle : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) = z := by
  -- If the inflation of `z` is the coboundary of `f` on `G`, then `f`, shifted by the constant
  -- `z (1, 1)`, has coboundary vanishing on `G × N` and `N × G`, so it is a transgression lift of
  -- its restriction to `N`.
  rw [explicitInfl2_mk, H2pi_eq_zero_iff, mem_B2_iff'] at hz
  obtain ⟨f, hf_cont, hf⟩ := hz
  set a : FixedPoints.addSubgroup N M :=
    (z : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N M) (1, 1) with ha
  let f₀ : G → M := fun g => f g - a
  -- The coboundary of `f₀` is the inflation of `z` shifted by the coboundary of the constant `a`.
  have hd1 : ∀ g h : G, d1 G M f₀ (g, h) =
      ((z : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N M) (g, h) : M) - g • (a : M) :=
    fun g h => by
      have := hf g h
      simp only [cocyclesMap2_apply, QuotientTopGroup.mk_apply,
        AddSubgroup.coe_subtype] at this
      rw [← this, d1_apply]
      simp only [f₀, smul_sub]
      abel
  have hmk : ∀ n : N, ((n : G) : G ⧸ N) = 1 := fun n => (QuotientGroup.eq_one_iff
      (n : G)).2 n.property
  have hlift : IsTransgressionLift (fun n : N => f₀ n) f₀ :=
    IsTransgressionLift.of_d1_apply_eq_zero (hf_cont.sub continuous_const)
      (fun g n => by
        rw [hd1, hmk, map_one_snd_of_mem_Z2 z.property, ← ha,
            coe_quotient_smul_fixedPoints_addSubgroup,
          coe_smul_fixedPoints_addSubgroup, sub_self])
      (fun n g => by
        rw [hd1, hmk, map_one_fst_of_mem_Z2 z.property, ← ha,
          ← Subgroup.smul_def, (FixedPoints.mem_addSubgroup N M _).1 a.property n, sub_self])
  refine ⟨⟨_, hlift.mem_Z1⟩, f₀, hlift, ?_⟩
  rw [H2pi_eq_iff, mem_B2_iff']
  refine ⟨fun _ => -a, continuous_const, fun q r => ?_⟩
  induction q using QuotientGroup.induction_on with | H g => ?_
  induction r using QuotientGroup.induction_on with | H h => ?_
  refine Subtype.ext ?_
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_neg, Pi.sub_apply,
    coe_quotient_smul_fixedPoints_addSubgroup, coe_smul_fixedPoints_addSubgroup,
    IsTransgressionLift.coe_cocycle_apply_mk, hd1, smul_neg]
  abel

end LiftCriteria

section TransgressionOfLifts

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]
  [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
  (hlift : ∀ c : Z1 N M, (c : H1 N M) ∈ H1ConjInvariants G M N →
    ∃ f : G → M, IsTransgressionLift (c : N → M) f)

/-- The class of the descended coboundary of a chosen lift of a chosen representative. -/
private noncomputable def transgressionOfLiftsAux (y : H1ConjInvariants G M N) :
    H2 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  let hc : ((QuotientAddGroup.mk_surjective (y : H1 N M)).choose : H1 N M) ∈
      H1ConjInvariants G M N := by
    rw [(QuotientAddGroup.mk_surjective (y : H1 N M)).choose_spec]
    exact y.property
  ((hlift _ hc).choose_spec.cocycle : H2 (G ⧸ N) (FixedPoints.addSubgroup N M))

/-- The auxiliary class is that of any lift of any representative. -/
private theorem transgressionOfLiftsAux_eq (y : H1ConjInvariants G M N) (c : Z1 N M)
    (hc : (c : H1 N M) = y) {f : G → M} (hf : IsTransgressionLift (c : N → M) f) :
    transgressionOfLiftsAux G M N hlift y =
      (hf.cocycle : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :=
  IsTransgressionLift.mk_cocycle_eq _ hf <| H1pi_eq_iff.1 <|
    (QuotientAddGroup.mk_surjective (y : H1 N M)).choose_spec.trans hc.symm

/-- **The transgression attached to a supply of lifts.** Given that every `1`-cocycle on `N` with
conjugation-invariant class has a transgression lift, this is the transgression
`tg : H¹(N, M)^{G ⧸ N} → H²(G ⧸ N, M ^ N)`, sending a class to the class of the descended
coboundary of a lift of a representative. The class depends neither on the lift nor on the
representative (`transgressionOfLifts_eq_mk_cocycle`). Lifts exist when `G` is profinite and `N`
closed (`TauCeti.ContCohomology.transgression`) and when `G` is discrete
(`TauCeti.ContCohomology.discreteTransgression`). -/
noncomputable def transgressionOfLifts :
    H1ConjInvariants G M N →+ H2 (G ⧸ N) (FixedPoints.addSubgroup N M) where
  toFun := transgressionOfLiftsAux G M N hlift
  map_zero' := by
    rw [transgressionOfLiftsAux_eq G M N hlift 0 0 rfl IsTransgressionLift.zero,
      IsTransgressionLift.cocycle_eq_zero _ (map_zero _), QuotientAddGroup.mk_zero]
  map_add' x y := by
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (x : H1 N M)
    obtain ⟨c', hc'⟩ := QuotientAddGroup.mk_surjective (y : H1 N M)
    obtain ⟨f, hf⟩ := hlift c (hc ▸ x.property)
    obtain ⟨f', hf'⟩ := hlift c' (hc' ▸ y.property)
    rw [transgressionOfLiftsAux_eq G M N hlift x c hc hf,
      transgressionOfLiftsAux_eq G M N hlift y c' hc' hf',
      transgressionOfLiftsAux_eq G M N hlift (x + y) (c + c')
        (by rw [QuotientAddGroup.mk_add, hc, hc', AddSubgroup.coe_add]) (hf.add hf'),
      IsTransgressionLift.cocycle_add, QuotientAddGroup.mk_add]

/-- **The transgression through an arbitrary lift.** The transgression of a class is the class of
the descended coboundary of any transgression lift of any representative cocycle. -/
theorem transgressionOfLifts_eq_mk_cocycle (y : H1ConjInvariants G M N) (c : Z1 N M)
    (hc : (c : H1 N M) = y) {f : G → M} (hf : IsTransgressionLift (c : N → M) f) :
    transgressionOfLifts G M N hlift y =
      (hf.cocycle : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :=
  transgressionOfLiftsAux_eq G M N hlift y c hc hf

/-- **Transgression kills restriction.** The transgression of the restriction of a class in
`H¹(G, M)` vanishes. -/
theorem transgressionOfLifts_explicitResConj1 (x : H1 G M) :
    transgressionOfLifts G M N hlift (explicitResConj1 G M N x) = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    set c' := cocyclesMap1 G M N M (ContinuousMonoidHom.subgroupSubtype N) (AddMonoidHom.id M)
      continuous_id (ContinuousMonoidHom.id_subgroupSubtype_smul M N) c
    have hc' : (c' : H1 N M) = explicitResConj1 G M N (c : H1 G M) :=
      (explicitRes1_mk G M N c).symm.trans (coe_explicitResConj1 G M N _).symm
    obtain ⟨f, hf⟩ := hlift c' (hc' ▸ (explicitResConj1 G M N (c : H1 G M)).property)
    -- A cocycle on `G` is a transgression lift of its restriction, with zero coboundary.
    rw [transgressionOfLifts_eq_mk_cocycle G M N hlift _ c' hc' hf,
      IsTransgressionLift.mk_cocycle_eq _ (IsTransgressionLift.of_mem_Z1 (N := N) c.property) ?_,
      IsTransgressionLift.cocycle_eq_zero _ (d1_apply_eq_zero_iff.2 (mem_Z1_iff.1 c.property).2),
      QuotientAddGroup.mk_zero]
    have hc'' : (c' : N → M) = fun n : N => (c : G → M) n := funext fun n => by simp [c']
    rw [hc'', sub_self]
    exact zero_mem _

/-- **Inflation kills transgression.** The inflation to `H²(G, M)` of a transgressed class
vanishes. -/
theorem explicitInfl2_transgressionOfLifts (y : H1ConjInvariants G M N) :
    explicitInfl2 G M N (transgressionOfLifts G M N hlift y) = 0 := by
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (y : H1 N M)
  obtain ⟨f, hf⟩ := hlift c (hc ▸ y.property)
  rw [transgressionOfLifts_eq_mk_cocycle G M N hlift y c hc hf]
  exact IsTransgressionLift.explicitInfl2_mk_cocycle _

/-- **Exactness of the five-term sequence at `H¹(N, M) ^ (G ⧸ N)`.** A conjugation-invariant
class in `H¹(N, M)` has vanishing transgression exactly when it is the restriction of a class in
`H¹(G, M)`. -/
theorem fiveTerm_exact_H1N_transgressionOfLifts :
    (explicitResConj1 G M N).range = (transgressionOfLifts G M N hlift).ker := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, rfl⟩
    exact transgressionOfLifts_explicitResConj1 G M N hlift x
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (y : H1 N M)
  obtain ⟨f, hf⟩ := hlift c (hc ▸ y.property)
  rw [AddMonoidHom.mem_ker, transgressionOfLifts_eq_mk_cocycle G M N hlift y c hc hf] at hy
  obtain ⟨x, hx⟩ := hf.exists_explicitResConj1_eq hy
  exact ⟨x, Subtype.ext (hx.trans hc)⟩

/-- **Exactness of the five-term sequence at `H²(G ⧸ N, M ^ N)`.** A class in `H²(G ⧸ N, M ^ N)`
inflates to zero in `H²(G, M)` exactly when it is a transgression. -/
theorem fiveTerm_exact_H2Q_transgressionOfLifts :
    (transgressionOfLifts G M N hlift).range = (explicitInfl2 G M N).ker := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, rfl⟩
    exact explicitInfl2_transgressionOfLifts G M N hlift y
  induction x using QuotientAddGroup.induction_on with | _ z => ?_
  obtain ⟨c, f, hf, hz⟩ := exists_isTransgressionLift_of_explicitInfl2_eq_zero z hx
  exact ⟨⟨(c : H1 N M), hf.mk_mem_H1ConjInvariants⟩,
    (transgressionOfLifts_eq_mk_cocycle G M N hlift _ c rfl hf).trans hz⟩

end TransgressionOfLifts

section Transgression

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]
  (N : Subgroup G) [N.Normal]

/-- The chosen continuous conjugation primitives for a cocycle with invariant class. -/
private noncomputable def conjPrimitive (hN : IsCompact (N : Set G)) (c : Z1 N M)
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) : G → M :=
  (exists_continuous_smul_conj_sub_eq_d0 hN (mem_Z1_iff.1 c.property).1
    (exists_smul_conj_sub_eq_d0_of_mem_H1ConjInvariants hc)).choose

private theorem conjPrimitive_spec (hN : IsCompact (N : Set G)) (c : Z1 N M)
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) :
    Continuous (conjPrimitive G M N hN c hc) ∧ ∀ (g : G) (n : N),
      g • (c : N → M) (inverseConjugationHom N g n) - (c : N → M) n =
        d0 N M (conjPrimitive G M N hN c hc g) n :=
  (exists_continuous_smul_conj_sub_eq_d0 hN (mem_Z1_iff.1 c.property).1
    (exists_smul_conj_sub_eq_d0_of_mem_H1ConjInvariants hc)).choose_spec

private theorem isTransgressionLift_sectionLift_conjPrimitive (hN : IsCompact (N : Set G))
    (s : G ⧸ N → G) (hs_cont : Continuous s) (hs : ∀ q, (s q : G ⧸ N) = q) (c : Z1 N M)
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) :
    IsTransgressionLift (c : N → M) (sectionLift s hs (conjPrimitive G M N hN c hc) c) :=
  isTransgressionLift_sectionLift s hs hs_cont c.property (conjPrimitive_spec G M N hN c hc).1
    (conjPrimitive_spec G M N hN c hc).2

/-- **The section-dependent lift used by transgression.** Given a compact normal subgroup `N`, a
continuous section `s` of `G → G ⧸ N`, and a continuous `1`-cocycle `c` on `N` whose class is
conjugation-invariant, this is a continuous `1`-cochain on `G` extending `c`
(`transgressionLift_apply_coe`) and satisfying
the identities of `TauCeti.ContCohomology.IsTransgressionLift`, so that its coboundary descends
to `G ⧸ N`. It is `g ↦ F (s (g N)) + s (g N) • c ((s (g N))⁻¹ * g)`, normalised to vanish at
`1`, where `F` is a continuous choice of elements trivialising the conjugates of `c`. -/
noncomputable def transgressionLift (hN : IsCompact (N : Set G)) (s : G ⧸ N → G)
    (hs_cont : Continuous s) (hs : ∀ q, (s q : G ⧸ N) = q) (c : Z1 N M)
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) : C1 G M :=
  ⟨_, mem_C1_iff.2 (isTransgressionLift_sectionLift_conjPrimitive G M N hN s hs_cont hs c
    hc).sub_apply_one.continuous⟩

/-- The section-dependent lift is a transgression lift of `c`. -/
theorem isTransgressionLift_transgressionLift (hN : IsCompact (N : Set G)) (s : G ⧸ N → G)
    (hs_cont : Continuous s) (hs : ∀ q, (s q : G ⧸ N) = q) (c : Z1 N M)
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) :
    IsTransgressionLift (c : N → M) (transgressionLift G M N hN s hs_cont hs c hc) :=
  (isTransgressionLift_sectionLift_conjPrimitive G M N hN s hs_cont hs c hc).sub_apply_one

/-- The section-dependent lift vanishes at `1`. -/
@[simp]
theorem transgressionLift_apply_one (hN : IsCompact (N : Set G)) (s : G ⧸ N → G)
    (hs_cont : Continuous s) (hs : ∀ q, (s q : G ⧸ N) = q) (c : Z1 N M)
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) :
    (transgressionLift G M N hN s hs_cont hs c hc : G → M) 1 = 0 :=
  sub_self _

/-- The section-dependent lift extends `c`. -/
@[simp]
theorem transgressionLift_apply_coe (hN : IsCompact (N : Set G)) (s : G ⧸ N → G)
    (hs_cont : Continuous s) (hs : ∀ q, (s q : G ⧸ N) = q) (c : Z1 N M)
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) (n : N) :
    (transgressionLift G M N hN s hs_cont hs c hc : G → M) n = (c : N → M) n := by
  rw [(isTransgressionLift_transgressionLift G M N hN s hs_cont hs c hc).apply_coe,
    transgressionLift_apply_one, zero_add]

/-- **The raw transgression `2`-cochain**, obtained by differentiating `transgressionLift` and
descending to `G ⧸ N`, with values in `M ^ N`. -/
noncomputable def transgressionCochain (hN : IsCompact (N : Set G)) (s : G ⧸ N → G)
    (hs_cont : Continuous s) (hs : ∀ q, (s q : G ⧸ N) = q) (c : Z1 N M)
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) :
    C2 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  ⟨_, Z2_le_C2 _ _ (isTransgressionLift_transgressionLift G M N hN s hs_cont hs c
      hc).cocycle.property⟩

/-- **The lift-and-differentiate formula.** After the inclusion `M ^ N ↪ M`, the raw
transgression at `(q, r)` is `d¹` of the lift at the chosen representatives `(s q, s r)`. -/
theorem transgressionCochain_apply (hN : IsCompact (N : Set G)) (s : G ⧸ N → G)
    (hs_cont : Continuous s) (hs : ∀ q, (s q : G ⧸ N) = q) (c : Z1 N M)
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) (q r : G ⧸ N) :
    (((transgressionCochain G M N hN s hs_cont hs c hc : (G ⧸ N) × (G ⧸ N) →
        FixedPoints.addSubgroup N M) (q, r)) : M) =
      d1 G M (transgressionLift G M N hN s hs_cont hs c hc) (s q, s r) := by
  conv_lhs => rw [← hs q, ← hs r]
  exact IsTransgressionLift.coe_cocycle_apply_mk _ (s q) (s r)

/-- The raw transgression is a continuous `2`-cocycle. -/
theorem transgressionCochain_isCocycle (hN : IsCompact (N : Set G)) (s : G ⧸ N → G)
    (hs_cont : Continuous s) (hs : ∀ q, (s q : G ⧸ N) = q) (c : Z1 N M)
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) :
    (transgressionCochain G M N hN s hs_cont hs c hc : (G ⧸ N) × (G ⧸ N) →
      FixedPoints.addSubgroup N M) ∈ Z2 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  (isTransgressionLift_transgressionLift G M N hN s hs_cont hs c hc).cocycle.property

/-- The raw transgression bundled as a continuous `2`-cocycle. -/
noncomputable def transgressionCocycle (hN : IsCompact (N : Set G)) (s : G ⧸ N → G)
    (hs_cont : Continuous s) (hs : ∀ q, (s q : G ⧸ N) = q) (c : Z1 N M)
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) :
    Z2 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  ⟨_, transgressionCochain_isCocycle G M N hN s hs_cont hs c hc⟩

/-- **Change of section and of representative is an explicit coboundary.** The raw
transgressions for two continuous sections and two cohomologous representatives differ by a
continuous `2`-coboundary on `G ⧸ N`. -/
theorem transgressionCochain_sub_mem_B2 (hN : IsCompact (N : Set G)) (s s' : G ⧸ N → G)
    (hs_cont : Continuous s) (hs'_cont : Continuous s') (hs : ∀ q, (s q : G ⧸ N) = q)
    (hs' : ∀ q, (s' q : G ⧸ N) = q) (c c' : Z1 N M)
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) (hc' : (c' : H1 N M) ∈ H1ConjInvariants G M N)
    (hcc' : (c : H1 N M) = c') :
    (transgressionCochain G M N hN s hs_cont hs c hc : (G ⧸ N) × (G ⧸ N) →
        FixedPoints.addSubgroup N M) -
      transgressionCochain G M N hN s' hs'_cont hs' c' hc' ∈
      B2 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  IsTransgressionLift.cocycle_sub_mem_B2 _ _ (H1pi_eq_iff.1 hcc')

variable [TotallyDisconnectedSpace G]

/-- **Transgression lifts exist for a profinite group.** A `1`-cocycle on a closed normal subgroup
of a profinite group, with values in a discrete module, whose class is conjugation-invariant has a
transgression lift. -/
theorem exists_isTransgressionLift_of_isClosed (hN : IsClosed (N : Set G)) {c : Z1 N M}
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) :
    ∃ f : G → M, IsTransgressionLift (c : N → M) f :=
  let hs := exists_continuous_section N hN
  ⟨_, isTransgressionLift_transgressionLift G M N hN.isCompact _ hs.choose_spec.1
    hs.choose_spec.2.1 c hc⟩

variable [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]

/-- **The transgression** `tg : H¹(N, M)^{G ⧸ N} → H²(G ⧸ N, M ^ N)` for a closed normal
subgroup `N` of a profinite group `G` and a discrete module `M`: lift a representative cocycle
through a continuous section of `G → G ⧸ N`, differentiate, and descend to `G ⧸ N`. The class
depends neither on the section nor on the representative (`transgression_apply`). -/
noncomputable def transgression (hN : IsClosed (N : Set G)) :
    H1ConjInvariants G M N →+ H2 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  transgressionOfLifts G M N fun _ => exists_isTransgressionLift_of_isClosed G M N hN

/-- The transgression of a profinite group is `transgressionOfLifts` for the lifts of
`exists_isTransgressionLift_of_isClosed`. -/
theorem transgression_def (hN : IsClosed (N : Set G)) :
    transgression G M N hN =
      transgressionOfLifts G M N fun _ => exists_isTransgressionLift_of_isClosed G M N hN :=
  (rfl)

/-- **The transgression through an arbitrary lift.** The transgression of the class of `c` is the
class of the descended coboundary of *any* transgression lift of `c`, not only of the
section-dependent `transgressionLift`. -/
theorem transgression_eq_mk_cocycle (hN : IsClosed (N : Set G)) (y : H1ConjInvariants G M N)
    (c : Z1 N M) (hc : (c : H1 N M) = y) {f : G → M} (hf : IsTransgressionLift (c : N → M) f) :
    transgression G M N hN y = (hf.cocycle : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :=
  transgressionOfLifts_eq_mk_cocycle G M N _ y c hc hf

/-- **The transgression is the class of the raw cochain,** for every continuous section and every
representative cocycle. -/
theorem transgression_apply (hN : IsClosed (N : Set G)) (s : G ⧸ N → G)
    (hs_cont : Continuous s) (hs : ∀ q, (s q : G ⧸ N) = q) (y : H1ConjInvariants G M N)
    (c : Z1 N M) (hc : (c : H1 N M) = y) :
    transgression G M N hN y =
      (transgressionCocycle G M N hN.isCompact s hs_cont hs c (hc ▸ y.property) :
        H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :=
  transgression_eq_mk_cocycle G M N hN y c hc
    (isTransgressionLift_transgressionLift G M N hN.isCompact s hs_cont hs c (hc ▸ y.property))

/-- **Transgression kills restriction.** The transgression of the restriction of a class in
`H¹(G, M)` vanishes. -/
theorem transgression_explicitResConj1 (hN : IsClosed (N : Set G)) (x : H1 G M) :
    transgression G M N hN (explicitResConj1 G M N x) = 0 :=
  transgressionOfLifts_explicitResConj1 G M N _ x

/-- **Inflation kills transgression.** The inflation to `H²(G, M)` of a transgressed class
vanishes. -/
theorem explicitInfl2_transgression (hN : IsClosed (N : Set G)) (y : H1ConjInvariants G M N) :
    explicitInfl2 G M N (transgression G M N hN y) = 0 :=
  explicitInfl2_transgressionOfLifts G M N _ y

/-- **Exactness of the five-term sequence at `H¹(N, M) ^ (G ⧸ N)`.** A conjugation-invariant
class in `H¹(N, M)` has vanishing transgression exactly when it is the restriction of a class in
`H¹(G, M)`. -/
theorem fiveTerm_exact_H1N (hN : IsClosed (N : Set G)) :
    (explicitResConj1 G M N).range = (transgression G M N hN).ker :=
  fiveTerm_exact_H1N_transgressionOfLifts G M N _

/-- **Exactness of the five-term sequence at `H²(G ⧸ N, M ^ N)`.** A class in `H²(G ⧸ N, M ^ N)`
inflates to zero in `H²(G, M)` exactly when it is a transgression. -/
theorem fiveTerm_exact_H2Q (hN : IsClosed (N : Set G)) :
    (transgression G M N hN).range = (explicitInfl2 G M N).ker :=
  fiveTerm_exact_H2Q_transgressionOfLifts G M N _

/-- **Injectivity of the transgression.** By exactness of the five-term sequence at
`H¹(N, M) ^ (G ⧸ N)`, the transgression is injective exactly when restriction
`H¹(G, M) → H¹(N, M) ^ (G ⧸ N)` is zero. -/
theorem transgression_injective_iff (hN : IsClosed (N : Set G)) :
    Function.Injective (transgression G M N hN) ↔ explicitResConj1 G M N = 0 := by
  rw [← AddMonoidHom.ker_eq_bot_iff, ← fiveTerm_exact_H1N, AddMonoidHom.range_eq_bot_iff]

/-- **Surjectivity of the transgression.** By exactness of the five-term sequence at
`H²(G ⧸ N, M ^ N)`, the transgression is surjective exactly when inflation
`H²(G ⧸ N, M ^ N) → H²(G, M)` is zero, for instance when `H²(G, M)` vanishes. -/
theorem transgression_surjective_iff (hN : IsClosed (N : Set G)) :
    Function.Surjective (transgression G M N hN) ↔ explicitInfl2 G M N = 0 := by
  rw [← AddMonoidHom.range_eq_top, fiveTerm_exact_H2Q, AddMonoidHom.ker_eq_top_iff]

/-- **Injectivity of inflation in degree two.** When `H¹(N, M)^{G ⧸ N}` vanishes, for instance when
`H¹(N, M)` does, the transgression is zero, so by exactness of the five-term sequence at
`H²(G ⧸ N, M ^ N)` inflation `H²(G ⧸ N, M ^ N) → H²(G, M)` is injective. -/
theorem explicitInfl2_injective_of_subsingleton (hN : IsClosed (N : Set G))
    [Subsingleton (H1ConjInvariants G M N)] :
    Function.Injective (explicitInfl2 G M N) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, ← fiveTerm_exact_H2Q G M N hN, AddMonoidHom.range_eq_bot_iff]
  exact AddMonoidHom.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, zero_apply]

/-- **The order count of the five-term sequence.** The sequence

```text
0 → H¹(G ⧸ N, M ^ N) → H¹(G, M) → H¹(N, M)^{G ⧸ N} → H²(G ⧸ N, M ^ N) → H²(G, M)
```

is exact through `H²(G ⧸ N, M ^ N)`; its last map, inflation into `H²(G, M)`, need not be
surjective, so the count ends in the image of inflation rather than in `H²(G, M)`: the
multiplicative identity `|H¹(G, M)| · |H²(G ⧸ N, M ^ N)| =
|H¹(G ⧸ N, M ^ N)| · |H¹(N, M)^{G ⧸ N}| · |im (H²(G ⧸ N, M ^ N) → H²(G, M))|` of natural-number
cardinalities, with `Nat.card` of an infinite group read as `0`. It is the six-term alternating
identity `AddMonoidHom.card_mul_card_mul_card_of_exact` for the sequence ending in the range of
inflation. -/
theorem natCard_H1_mul_natCard_H2_quotient (hN : IsClosed (N : Set G)) :
    Nat.card (H1 G M) * Nat.card (H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) =
      Nat.card (H1 (G ⧸ N) (FixedPoints.addSubgroup N M)) * Nat.card (H1ConjInvariants G M N) *
        Nat.card (explicitInfl2 G M N).range := by
  have h := AddMonoidHom.card_mul_card_mul_card_of_exact (explicitInfl1 G M N)
    (explicitResConj1 G M N) (transgression G M N hN) (explicitInfl2 G M N).rangeRestrict
    (0 : (explicitInfl2 G M N).range →+ Unit) (explicitInfl1_injective G M N)
    (explicitInfResConj_exact G M N) (fiveTerm_exact_H1N G M N hN)
    (by rw [AddMonoidHom.ker_rangeRestrict]; exact fiveTerm_exact_H2Q G M N hN)
    (by rw [AddMonoidHom.range_eq_top.2 (AddMonoidHom.rangeRestrict_surjective _), eq_comm,
      AddMonoidHom.ker_eq_top_iff])
    fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  have h1 : Nat.card Unit = 1 := Nat.card_unique
  rw [h1, mul_one] at h
  exact h.symm

/-- **The order count of the five-term sequence when `H²(G, M) = 0`:**
`|H¹(G, M)| · |H²(G ⧸ N, M ^ N)| = |H¹(G ⧸ N, M ^ N)| · |H¹(N, M)^{G ⧸ N}|`. -/
theorem natCard_H1_mul_natCard_H2_quotient_of_subsingleton (hN : IsClosed (N : Set G))
    [Subsingleton (H2 G M)] :
    Nat.card (H1 G M) * Nat.card (H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) =
      Nat.card (H1 (G ⧸ N) (FixedPoints.addSubgroup N M)) * Nat.card (H1ConjInvariants G M N) := by
  have h1 : Nat.card (explicitInfl2 G M N).range = 1 := Nat.card_unique
  rw [natCard_H1_mul_natCard_H2_quotient G M N hN, h1, mul_one]

end Transgression

end TauCeti.ContCohomology
