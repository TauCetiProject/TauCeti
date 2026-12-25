/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.OffDiagonal
public import TauCeti.Combinatorics.SimpleGraph.Cohomology.Map
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Rooting
public import TauCeti.RepresentationTheory.KLR.Parameters.Homogeneous
public import TauCeti.RepresentationTheory.KLR.Parameters.Rescale

import TauCeti.Algebra.Group.PowMonoidHom

/-!
# Rescaling classes of quiver Hecke parameters

The leading ratio `t i j / t j i` of a parameter family is changed by rescaling with dot scales
`μ` and crossing scales `κ` by the factor `μ j ^ (-a j i) / μ i ^ (-a i j)`; the crossing scales
cancel. For families with no lower coefficients this is the only invariant: two such families are
rescalings of one another exactly when their leading ratios differ by such factors for a single
choice of `μ`.

For a simply laced Cartan datum the factor is `μ j / μ i` on every edge of the Dynkin diagram, so
the leading ratios form a `1`-cochain of the diagram with coefficients in `kˣ` whose class in the
first cohomology `H¹(Γ, kˣ)` is a rescaling invariant. Homogeneous parameters of a simply laced
datum have no lower coefficients, so two homogeneous families are rescalings of one another exactly
when their leading ratios have the same class, that is, the same holonomy
`∏ t (i m) (i (m+1)) / t (i (m+1)) (i m)` along every closed walk of the Dynkin diagram. When the
diagram is a forest, all homogeneous families are rescalings of one another.

With multiple edges the factor on an edge is `μ j ^ (-a j i) / μ i ^ (-a i j)`, and the forest
argument still works when the diagram can be rooted so that every child `j` of `i` has
`a j i = -1` (`TauCeti.IsRooting`): the equations are then solved for `μ j` one child at a time.
Every finite-type diagram can be rooted this way (`TauCeti.IsFiniteType.exists_isRooting`), and a
rooting leaves homogeneous families no lower coefficients, so in finite type all homogeneous
families are rescalings of one another, over any commutative ring.

On a single edge the dot scale factors `μ j ^ (-a j i) / μ i ^ (-a i j)` are exactly the `g`-th
powers of units, `g = gcd(-a i j, -a j i)`, by Bézout's identity. So for two colours, families
without lower coefficients are rescalings of one another exactly when their leading ratios differ by
a `g`-th power. Lower coefficients carry further invariants: suitable monomials in `s i j ^ (p q)`,
`t i j` and `t j i`, such as `(s i j ^ (1 1)) ^ 2 / (t i j t j i)` for `A₁^(1)`, are unchanged by
rescaling.

A rescaling of the parameters corresponds to rescaling the dots and crossings of the quiver Hecke
algebra, so these are the parameter families whose algebras are identified by such a change of
generators. Everything holds over an arbitrary commutative ring.

## Main definitions

* `TauCeti.KLR.Parameters.leadingRatio`: the ratio `t i j / t j i` of the two leading units.
* `TauCeti.KLR.Parameters.ratioCochain`: the leading ratios as a `1`-cochain of the Dynkin diagram.
* `TauCeti.KLR.Parameters.ratioClass`: its first cohomology class.

## Main results

* `TauCeti.KLR.Parameters.leadingRatio_rescale`: the change of leading ratios under rescaling.
* `TauCeti.KLR.Parameters.ratioClass_map`: the class of the leading ratios under change of
  coefficient ring.
* `TauCeti.KLR.Parameters.exists_rescale_ofUnits_eq_iff`: families without lower coefficients are
  rescalings of one another exactly when their leading ratios differ by dot scale factors.
* `TauCeti.KLR.Parameters.ratioClass_rescale`: for a simply laced datum, rescaling preserves the
  class of the leading ratios.
* `TauCeti.KLR.Parameters.exists_rescale_eq_iff_ratioClass_eq`: for a simply laced datum, two
  homogeneous families are rescalings of one another exactly when their leading ratios have the
  same class.
* `TauCeti.KLR.Parameters.exists_rescale_eq_iff_forall_holonomy`: the same condition, as equality
  of holonomies along closed walks of the Dynkin diagram.
* `TauCeti.KLR.Parameters.exists_rescale_eq_of_isAcyclic`: on a simply laced forest, any two
  homogeneous families are rescalings of one another.
* `TauCeti.KLR.Parameters.exists_rescale_ofUnits_eq_of_isRooting` and
  `TauCeti.KLR.Parameters.exists_rescale_eq_of_isRooting`: the same on a diagram rooted with every
  child joined simply to its parent, multiple edges allowed.
* `TauCeti.KLR.Parameters.exists_rescale_eq_of_isFiniteType`: **in finite type, any two homogeneous
  families are rescalings of one another.**
* `TauCeti.KLR.Parameters.exists_pow_div_pow_eq_iff`: the dot scale factors on an edge are the
  `gcd(-a i j, -a j i)`-th powers of units.
* `TauCeti.KLR.Parameters.exists_rescale_ofUnits_eq_iff_of_forall_eq_or_eq`: for two colours,
  families without lower coefficients are rescalings of one another exactly when their leading
  ratios differ by such a power.
* `TauCeti.KLR.Parameters.rescale_s_pow_mul_inv`: rescaling invariants from lower coefficients.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups II*,
  final section, for the independence of the algebra from the choice of parameters on a simply
  laced forest, by solving for the rescaling along the forest.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for the parameters.
-/

public section

namespace TauCeti.KLR.Parameters

open SimpleGraph

variable {I k : Type*} [CommRing k] {A : SymmetrizableDatum I}

/-! ### Leading ratios -/

/-- The ratio `t i j / t j i` of the leading units of the parameter polynomial of two distinct
colours. -/
def leadingRatio (P : Parameters A k) (i j : I) (h : i ≠ j) : kˣ :=
  P.t i j h / P.t j i h.symm

theorem leadingRatio_def (P : Parameters A k) (i j : I) (h : i ≠ j) :
    P.leadingRatio i j h = P.t i j h / P.t j i h.symm := (rfl)

/-- Exchanging the colours inverts the leading ratio. This is not a `simp` lemma: its left side
matches every leading ratio, with the colours exchanged, so it would loop. -/
theorem leadingRatio_symm (P : Parameters A k) {i j : I} (h : i ≠ j) :
    P.leadingRatio j i h.symm = (P.leadingRatio i j h)⁻¹ := by
  simp [leadingRatio_def]

/-- The leading ratio of disconnected colours is trivial, as they share their leading unit. -/
theorem leadingRatio_of_cartan_eq_zero (P : Parameters A k) {i j : I} (h : i ≠ j)
    (hz : A.cartan i j = 0) : P.leadingRatio i j h = 1 := by
  rw [leadingRatio_def, P.t_symm i j h hz, div_self']

/-- On disconnected colours both leading ratios are trivial and both dot scale factors are `1`, so
the rescaling equation of leading ratios holds for every choice of dot scales. -/
private theorem leadingRatio_eq_mul_of_cartan_eq_zero (P P' : Parameters A k) (μ : I → kˣ)
    {i j : I} (h : i ≠ j) (hz : A.cartan i j = 0) :
    P'.leadingRatio i j h =
      P.leadingRatio i j h * (μ j ^ edgeDegree A j i / μ i ^ edgeDegree A i j) := by
  rw [leadingRatio_of_cartan_eq_zero _ h hz, leadingRatio_of_cartan_eq_zero _ h hz,
    (edgeDegree_eq_zero_iff A h).mpr hz,
    (edgeDegree_eq_zero_iff A (Ne.symm h)).mpr ((A.isGeneralizedCartan.zero_comm i j).mp hz)]
  simp

/-- Change of coefficient ring maps the leading ratios. -/
@[simp]
theorem leadingRatio_map {k' : Type*} [CommRing k'] (P : Parameters A k) (f : k →+* k')
    {i j : I} (h : i ≠ j) :
    (P.map f).leadingRatio i j h = Units.map f.toMonoidHom (P.leadingRatio i j h) := by
  simp [leadingRatio_def]

/-- **Rescaling changes the leading ratios by dot scale factors**; the crossing scales cancel. -/
@[simp]
theorem leadingRatio_rescale (P : Parameters A k) (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)
    {i j : I} (h : i ≠ j) :
    (P.rescale μ κ).leadingRatio i j h =
      P.leadingRatio i j h * (μ j ^ edgeDegree A j i / μ i ^ edgeDegree A i j) := by
  simp only [leadingRatio_def, rescale_t, inv_pow]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_inv]
  abel

/-- Symmetric scaling preserves leading ratios: the common scale factor cancels. -/
@[simp]
theorem leadingRatio_scale (P : Parameters A k) (c : Sym2 I → kˣ)
    {i j : I} (h : i ≠ j) :
    (P.scale c).leadingRatio i j h = P.leadingRatio i j h := by
  simp [leadingRatio_def, Sym2.eq_swap]

/-- Brundan's primed parameters have the same leading ratios as the original family. -/
@[simp]
theorem leadingRatio_primed (P : Parameters A k) {i j : I} (h : i ≠ j) :
    P.primed.leadingRatio i j h = P.leadingRatio i j h := by
  simp [leadingRatio_def, div_eq_mul_inv, mul_comm]

/-! ### Families without lower coefficients -/

/-- **Families without lower coefficients are rescalings of one another exactly when their leading
ratios differ by dot scale factors** `μ j ^ (-a j i) / μ i ^ (-a i j)`, for one choice of dot
scales `μ`. -/
theorem exists_rescale_ofUnits_eq_iff (t t' : ∀ i j : I, i ≠ j → kˣ) (ht ht') :
    (∃ μ κ, (ofUnits t ht : Parameters A k).rescale μ κ = ofUnits t' ht') ↔
      ∃ μ : I → kˣ, ∀ i j (h : i ≠ j), (ofUnits t' ht' : Parameters A k).leadingRatio i j h =
        (ofUnits t ht : Parameters A k).leadingRatio i j h *
          (μ j ^ edgeDegree A j i / μ i ^ edgeDegree A i j) := by
  constructor
  · rintro ⟨μ, κ, hμκ⟩
    exact ⟨μ, fun i j h ↦ by rw [← hμκ, leadingRatio_rescale]⟩
  · rintro ⟨μ, hμ⟩
    obtain ⟨κ, hκ⟩ := exists_mul_swap_eq_of_symm
      (fun i j h ↦ t' i j h * μ i ^ edgeDegree A i j / t i j h) fun i j h ↦ by
        have hij := hμ i j h
        simp only [leadingRatio_def, ofUnits_t] at hij
        rw [← div_eq_one]
        calc t' i j h * μ i ^ edgeDegree A i j / t i j h /
              (t' j i h.symm * μ j ^ edgeDegree A j i / t j i h.symm)
            = t' i j h / t' j i h.symm / (t i j h / t j i h.symm *
                (μ j ^ edgeDegree A j i / μ i ^ edgeDegree A i j)) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_div]
              abel
          _ = 1 := by rw [hij, div_self']
    refine ⟨μ, κ, Parameters.ext (funext fun i ↦ funext fun j ↦ funext fun h ↦ ?_) ?_⟩
    · simp only [rescale_t, ofUnits_t, hκ i j h, inv_pow]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_inv]
      abel
    · funext i j h p q
      simp

/-! ### The class of the leading ratios -/

/-- The leading ratios as a `1`-cochain of the Dynkin diagram with coefficients in `kˣ`: its value
on the dart from `i` to `j` is `t i j / t j i`. -/
def ratioCochain (P : Parameters A k) : (diagramGraph A.cartan).oneCochains kˣ :=
  ⟨fun d ↦ P.leadingRatio d.fst d.snd d.adj.ne,
    mem_oneCochains_iff.mpr fun d ↦ P.leadingRatio_symm d.adj.ne⟩

@[simp]
theorem ratioCochain_apply (P : Parameters A k) (d : (diagramGraph A.cartan).Dart) :
    (P.ratioCochain : (diagramGraph A.cartan).Dart → kˣ) d =
      P.leadingRatio d.fst d.snd d.adj.ne := (rfl)

/-- The class of the leading ratios in the first cohomology `H¹(Γ, kˣ)` of the Dynkin diagram. -/
def ratioClass (P : Parameters A k) : (diagramGraph A.cartan).FirstCohomology kˣ :=
  FirstCohomology.mk _ _ P.ratioCochain

theorem ratioClass_def (P : Parameters A k) :
    P.ratioClass = FirstCohomology.mk _ _ P.ratioCochain := (rfl)

/-- Symmetric scaling preserves the cohomology class of the leading ratios. -/
@[simp]
theorem ratioClass_scale (P : Parameters A k) (c : Sym2 I → kˣ) :
    (P.scale c).ratioClass = P.ratioClass := by
  rw [ratioClass_def, ratioClass_def]
  congr 1
  exact Subtype.ext (funext fun d ↦ by simp only [ratioCochain_apply, leadingRatio_scale])

/-- Brundan's primed parameters have the same cohomology class of leading ratios. -/
@[simp]
theorem ratioClass_primed (P : Parameters A k) : P.primed.ratioClass = P.ratioClass := by
  rw [ratioClass_def, ratioClass_def]
  congr 1
  exact Subtype.ext (funext fun d ↦ by simp only [ratioCochain_apply, leadingRatio_primed])

/-- Change of coefficient ring maps the class of the leading ratios along the induced map of unit
groups. -/
@[simp]
theorem ratioClass_map {k' : Type*} [CommRing k'] (P : Parameters A k) (f : k →+* k') :
    (P.map f).ratioClass =
      (diagramGraph A.cartan).firstCohomologyMap (Units.map f.toMonoidHom) P.ratioClass := by
  rw [ratioClass_def, ratioClass_def, firstCohomologyMap_mk]
  congr 1
  exact Subtype.ext (funext fun d ↦ by
    simp only [ratioCochain_apply, oneCochainsMap_apply, leadingRatio_map])

/-- **For a simply laced datum, rescaling multiplies the leading ratios by the coboundary of the dot
scales.** -/
theorem ratioCochain_rescale (hA : A.cartan.IsSimplyLaced) (P : Parameters A k) (μ : I → kˣ)
    (κ : ∀ i j : I, i ≠ j → kˣ) :
    (P.rescale μ κ).ratioCochain =
      P.ratioCochain * (diagramGraph A.cartan).coboundary kˣ μ := by
  refine Subtype.ext (funext fun d ↦ ?_)
  have hd := diagramGraph_adj.mp d.adj
  simp only [ratioCochain_apply, leadingRatio_rescale, Subgroup.coe_mul, Pi.mul_apply,
    coboundary_apply, edgeDegree_eq_one A hA hd.1 hd.2.1, edgeDegree_eq_one A hA hd.1.symm hd.2.2,
    pow_one]

/-- **For a simply laced datum, rescaling preserves the class of the leading ratios.** -/
@[simp]
theorem ratioClass_rescale (hA : A.cartan.IsSimplyLaced) (P : Parameters A k) (μ : I → kˣ)
    (κ : ∀ i j : I, i ≠ j → kˣ) : (P.rescale μ κ).ratioClass = P.ratioClass := by
  rw [ratioClass_def, ratioCochain_rescale hA, map_mul, FirstCohomology.mk_coboundary, mul_one,
    ratioClass_def]

/-- **For a simply laced datum, families without lower coefficients are rescalings of one another
exactly when their leading ratios have the same class.** -/
theorem exists_rescale_ofUnits_eq_iff_ratioClass_eq (hA : A.cartan.IsSimplyLaced)
    (t t' : ∀ i j : I, i ≠ j → kˣ) (ht ht') :
    (∃ μ κ, (ofUnits t ht : Parameters A k).rescale μ κ = ofUnits t' ht') ↔
      (ofUnits t ht : Parameters A k).ratioClass = (ofUnits t' ht').ratioClass := by
  constructor
  · rintro ⟨μ, κ, hμκ⟩
    rw [← hμκ, ratioClass_rescale hA]
  · intro hclass
    obtain ⟨φ, hφ⟩ := FirstCohomology.mk_eq_mk_iff.mp hclass
    refine (exists_rescale_ofUnits_eq_iff t t' ht ht').mpr ⟨φ, fun i j h ↦ ?_⟩
    by_cases hz : A.cartan i j = 0
    · exact leadingRatio_eq_mul_of_cartan_eq_zero _ _ φ h hz
    · have hadj : (diagramGraph A.cartan).Adj i j :=
        diagramGraph_adj.mpr ⟨h, hz, fun hz' ↦ hz ((A.isGeneralizedCartan.zero_comm i j).mpr hz')⟩
      have := congrFun (congrArg Subtype.val hφ) ⟨(i, j), hadj⟩
      simpa [edgeDegree_eq_one A hA h hz,
        edgeDegree_eq_one A hA (Ne.symm h) fun hz' ↦
          hz ((A.isGeneralizedCartan.zero_comm i j).mpr hz')] using this

/-- **For a simply laced datum, two homogeneous families are rescalings of one another exactly
when their leading ratios have the same class** in the first cohomology of the Dynkin diagram. -/
theorem exists_rescale_eq_iff_ratioClass_eq (hA : A.cartan.IsSimplyLaced)
    {P P' : Parameters A k} (hP : P.IsHomogeneous) (hP' : P'.IsHomogeneous) :
    (∃ μ κ, P.rescale μ κ = P') ↔ P.ratioClass = P'.ratioClass := by
  rw [hP.eq_ofUnits_of_isSimplyLaced hA, hP'.eq_ofUnits_of_isSimplyLaced hA]
  exact exists_rescale_ofUnits_eq_iff_ratioClass_eq hA _ _ _ _

/-- **For a simply laced datum, two homogeneous families are rescalings of one another exactly
when their leading ratios have the same holonomy along every closed walk of the Dynkin diagram**,
the holonomy along `i₀, i₁, …, i_L = i₀` being `∏ t (i m) (i (m+1)) / t (i (m+1)) (i m)`. -/
theorem exists_rescale_eq_iff_forall_holonomy (hA : A.cartan.IsSimplyLaced)
    {P P' : Parameters A k} (hP : P.IsHomogeneous) (hP' : P'.IsHomogeneous) :
    (∃ μ κ, P.rescale μ κ = P') ↔ ∀ ⦃u : I⦄ (p : (diagramGraph A.cartan).Walk u u),
      p.holonomy P.ratioCochain = p.holonomy P'.ratioCochain := by
  rw [exists_rescale_eq_iff_ratioClass_eq hA hP hP', ratioClass_def, ratioClass_def,
    FirstCohomology.mk_eq_mk_iff_forall_holonomy]

/-! ### Rooted forests with multiple edges -/

open Classical in
/-- The dot scales solving the rescaling equations `μ j = c i j * μ i ^ (-a i j)` from the roots
of a height function outwards: a vertex without neighbour of smaller height gets `1`, and any
other vertex is solved from a chosen such neighbour. -/
private noncomputable def rootedScale (A : SymmetrizableDatum I) (height : I → ℕ)
    (c : I → I → kˣ) (j : I) : kˣ :=
  if hj : ∃ i, (diagramGraph A.cartan).Adj i j ∧ height i < height j then
    c hj.choose j * rootedScale A height c hj.choose ^ edgeDegree A hj.choose j
  else 1
termination_by height j
decreasing_by exact hj.choose_spec.2

/-- Along an edge from a parent `i` to its child `j`, the solved dot scales satisfy the rescaling
equation `μ j = c i j * μ i ^ (-a i j)`. -/
private theorem rootedScale_of_adj {height : I → ℕ} (hroot : IsRooting A.cartan height)
    (c : I → I → kˣ) {i j : I} (hadj : (diagramGraph A.cartan).Adj i j)
    (hlt : height i < height j) :
    rootedScale A height c j = c i j * rootedScale A height c i ^ edgeDegree A i j := by
  have hex : ∃ i, (diagramGraph A.cartan).Adj i j ∧ height i < height j := ⟨i, hadj, hlt⟩
  rw [rootedScale, dite_eq_left hex,
    hroot.eq_of_adj_of_lt hex.choose_spec.1 hadj hex.choose_spec.2 hlt]

/-- **Families without lower coefficients are rescalings of one another when the Dynkin diagram is
rooted with every child joined simply to its parent**, `a j i = -1` for a child `j` of `i`: the dot
scales are solved from the roots outwards, one child at a time. Multiple edges are allowed. -/
theorem exists_rescale_ofUnits_eq_of_isRooting {height : I → ℕ}
    (hroot : IsRooting A.cartan height)
    (t t' : ∀ i j : I, i ≠ j → kˣ) (ht ht') :
    ∃ μ κ, (ofUnits t ht : Parameters A k).rescale μ κ = ofUnits t' ht' := by
  classical
  set P : Parameters A k := ofUnits t ht
  set P' : Parameters A k := ofUnits t' ht'
  let c : I → I → kˣ := fun i j ↦
    if h : i = j then 1 else P'.leadingRatio i j h / P.leadingRatio i j h
  let μ := rootedScale A height c
  -- The rescaling equation along an edge, oriented from parent to child.
  have hedge : ∀ i j (h : i ≠ j), (diagramGraph A.cartan).Adj i j → height i < height j →
      P'.leadingRatio i j h =
        P.leadingRatio i j h * (μ j ^ edgeDegree A j i / μ i ^ edgeDegree A i j) := by
    intro i j h hadj hlt
    have hji : edgeDegree A j i = 1 := by
      have := natCast_edgeDegree A (Ne.symm h)
      rw [hroot.apply_eq_neg_one hadj hlt] at this
      omega
    simp only [μ]
    rw [hji, pow_one, rootedScale_of_adj hroot c hadj hlt, mul_div_cancel_right]
    simp only [c, dite_eq_right h]
    rw [mul_div_cancel]
  refine (exists_rescale_ofUnits_eq_iff t t' ht ht').mpr ⟨μ, fun i j h ↦ ?_⟩
  by_cases hz : A.cartan i j = 0
  · exact leadingRatio_eq_mul_of_cartan_eq_zero _ _ μ h hz
  have hadj : (diagramGraph A.cartan).Adj i j :=
    diagramGraph_adj.mpr ⟨h, hz, fun hz' ↦ hz ((A.isGeneralizedCartan.zero_comm i j).mpr hz')⟩
  rcases lt_or_gt_of_ne (hroot.ne_of_adj hadj) with hlt | hlt
  · exact hedge i j h hadj hlt
  · have := hedge j i (Ne.symm h) hadj.symm hlt
    rw [P'.leadingRatio_symm h, P.leadingRatio_symm h] at this
    rw [← inv_inj, this, mul_inv, inv_div]

/-- **Two homogeneous families are rescalings of one another when the Dynkin diagram is rooted with
every child joined simply to its parent.** Such a rooting leaves no room for lower coefficients of
the leading weight, so both families are determined by their leading units. -/
theorem exists_rescale_eq_of_isRooting {height : I → ℕ} (hroot : IsRooting A.cartan height)
    {P P' : Parameters A k} (hP : P.IsHomogeneous) (hP' : P'.IsHomogeneous) :
    ∃ μ κ, P.rescale μ κ = P' := by
  have hA : ∀ i j : I, i ≠ j → -1 ≤ A.cartan i j ∨ -1 ≤ A.cartan j i :=
    fun _ _ h ↦ hroot.neg_one_le_or_neg_one_le h
  rw [hP.eq_ofUnits hA, hP'.eq_ofUnits hA]
  exact exists_rescale_ofUnits_eq_of_isRooting hroot _ _ _ _

/-- **If a simply laced Dynkin diagram is a forest, any two homogeneous families are rescalings of
one another.** -/
theorem exists_rescale_eq_of_isAcyclic (hA : A.cartan.IsSimplyLaced)
    (hG : (diagramGraph A.cartan).IsAcyclic) {P P' : Parameters A k} (hP : P.IsHomogeneous)
    (hP' : P'.IsHomogeneous) : ∃ μ κ, P.rescale μ κ = P' :=
  (exists_rescale_eq_iff_ratioClass_eq hA hP hP').mpr
    ((hG.subsingleton_firstCohomology (A := kˣ)).elim _ _)

/-- **In finite type, any two homogeneous families are rescalings of one another**: the Dynkin
diagram can be rooted with every child joined simply to its parent
(`TauCeti.IsFiniteType.exists_isRooting`), multiple edges included. -/
theorem exists_rescale_eq_of_isFiniteType (hF : IsFiniteType A.cartan) {P P' : Parameters A k}
    (hP : P.IsHomogeneous) (hP' : P'.IsHomogeneous) : ∃ μ κ, P.rescale μ κ = P' :=
  have ⟨_, hroot⟩ := hF.exists_isRooting
  exists_rescale_eq_of_isRooting hroot hP hP'

/-! ### A single edge -/

/-- **The dot scale factors on an edge are exactly the `g`-th powers of units**, for
`g = gcd(-a i j, -a j i)`: by Bézout's identity every factor `μ j ^ (-a j i) / μ i ^ (-a i j)` is a
`g`-th power, and every `g`-th power is such a factor. For `i = j` both sides say `u = 1`. -/
theorem exists_pow_div_pow_eq_iff (i j : I) (u : kˣ) :
    (∃ μ : I → kˣ, μ j ^ edgeDegree A j i / μ i ^ edgeDegree A i j = u) ↔
      u ∈ (powMonoidHom ((edgeDegree A i j).gcd (edgeDegree A j i)) : kˣ →* kˣ).range := by
  rw [← TauCeti.range_powMonoidHom_sup_range_powMonoidHom, sup_comm, Subgroup.mem_sup]
  constructor
  · rintro ⟨μ, rfl⟩
    exact ⟨_, ⟨μ j, rfl⟩, _, ⟨(μ i)⁻¹, rfl⟩, by simp [div_eq_mul_inv]⟩
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    classical
    by_cases h : i = j
    · subst h
      exact ⟨1, by simp [edgeDegree_def]⟩
    · exact ⟨fun l ↦ if l = j then x else y⁻¹, by simp [h, div_eq_mul_inv]⟩

/-- **Rescaling moves the leading ratio of a pair of colours by a `g`-th power of a unit**, for
`g = gcd(-a i j, -a j i)`, whatever the lower coefficients. -/
theorem leadingRatio_rescale_div_mem (P : Parameters A k) (μ : I → kˣ)
    (κ : ∀ i j : I, i ≠ j → kˣ) {i j : I} (h : i ≠ j) :
    (P.rescale μ κ).leadingRatio i j h / P.leadingRatio i j h ∈
      (powMonoidHom ((edgeDegree A i j).gcd (edgeDegree A j i)) : kˣ →* kˣ).range := by
  rw [leadingRatio_rescale, mul_div_cancel_left]
  exact (exists_pow_div_pow_eq_iff i j _).mp ⟨μ, rfl⟩

/-- **For two colours, families without lower coefficients are rescalings of one another exactly
when their leading ratios differ by a `g`-th power of a unit**, `g = gcd(-a i j, -a j i)`. For
`(a i j, a j i) = (-2, -3)` every unit is such a power; for `a i j = a j i = -2` only the squares
are, a proper subgroup of `ℚˣ` but not of `ℂˣ`. -/
theorem exists_rescale_ofUnits_eq_iff_of_forall_eq_or_eq {i j : I} (h : i ≠ j)
    (hI : ∀ l, l = i ∨ l = j) (t t' : ∀ i j : I, i ≠ j → kˣ) (ht ht') :
    (∃ μ κ, (ofUnits t ht : Parameters A k).rescale μ κ = ofUnits t' ht') ↔
      (ofUnits t' ht' : Parameters A k).leadingRatio i j h /
          (ofUnits t ht : Parameters A k).leadingRatio i j h ∈
        (powMonoidHom ((edgeDegree A i j).gcd (edgeDegree A j i)) : kˣ →* kˣ).range := by
  set P : Parameters A k := ofUnits t ht
  set P' : Parameters A k := ofUnits t' ht'
  refine ⟨fun ⟨μ, κ, hμκ⟩ ↦ by rw [← hμκ]; exact leadingRatio_rescale_div_mem P μ κ h,
    fun hu ↦ ?_⟩
  obtain ⟨μ, hμ⟩ := (exists_pow_div_pow_eq_iff i j _).mpr hu
  have hij : P'.leadingRatio i j h =
      P.leadingRatio i j h * (μ j ^ edgeDegree A j i / μ i ^ edgeDegree A i j) := by
    rw [hμ, mul_div_cancel]
  refine (exists_rescale_ofUnits_eq_iff t t' ht ht').mpr ⟨μ, fun a b hab ↦ ?_⟩
  -- With two colours, every ordered pair of distinct colours is `(i, j)` or `(j, i)`.
  rcases hI a with rfl | rfl <;> rcases hI b with rfl | rfl
  · exact absurd rfl hab
  · exact hij
  · rw [P'.leadingRatio_symm h, P.leadingRatio_symm h, hij, mul_inv, inv_div]
  · exact absurd rfl hab

/-- **Lower coefficients give further rescaling invariants.** For natural numbers `m = m₁ + m₂`
with `m p = m₁ (-a i j)` and `m q = m₂ (-a j i)`, the element
`(s i j ^ (p q)) ^ m / (t i j ^ m₁ t j i ^ m₂)` is unchanged by rescaling. For a homogeneous
coefficient (`p dᵢ + q dⱼ = -dᵢ a i j`) one may take `m = (-a i j)(-a j i)`, `m₁ = p (-a j i)` and
`m₂ = q (-a i j)`. For `A₁^(1)`, with `a i j = a j i = -2` and `p = q = 1`, the exponents `m = 2`,
`m₁ = m₂ = 1` give the invariant `(s i j ^ (1 1)) ^ 2 / (t i j t j i)`. -/
theorem rescale_s_pow_mul_inv (P : Parameters A k) (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)
    {i j : I} (h : i ≠ j) (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i))
    {m m₁ m₂ : ℕ} (hm : m = m₁ + m₂) (hp : m * p = m₁ * edgeDegree A i j)
    (hq : m * q = m₂ * edgeDegree A j i) :
    (P.rescale μ κ).s i j h p q ^ m *
        (((P.rescale μ κ).t i j h ^ m₁ * (P.rescale μ κ).t j i h.symm ^ m₂)⁻¹ : kˣ) =
      P.s i j h p q ^ m * ((P.t i j h ^ m₁ * P.t j i h.symm ^ m₂)⁻¹ : kˣ) := by
  -- Both the numerator and the denominator are multiplied by the same unit `U`.
  subst hm
  set U : kˣ := (κ i j h * κ j i h.symm) ^ (m₁ + m₂) * (μ i)⁻¹ ^ (m₁ * edgeDegree A i j) *
    (μ j)⁻¹ ^ (m₂ * edgeDegree A j i)
  have hs : (P.rescale μ κ).s i j h p q ^ (m₁ + m₂) = U * P.s i j h p q ^ (m₁ + m₂) := by
    simp only [rescale_s, U, Units.val_mul, Units.val_pow_eq_pow_val, ← hp, ← hq]
    ring
  have ht : (P.rescale μ κ).t i j h ^ m₁ * (P.rescale μ κ).t j i h.symm ^ m₂ =
      U * (P.t i j h ^ m₁ * P.t j i h.symm ^ m₂) := by
    ext
    simp only [rescale_t, U, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  clear_value U
  rw [hs, ht, mul_inv_rev, Units.val_mul]
  calc
    _ = (P.s i j h p q ^ (m₁ + m₂) *
        ((P.t i j h ^ m₁ * P.t j i h.symm ^ m₂)⁻¹ : kˣ)) * (U * ↑U⁻¹) := by ring
    _ = _ := by rw [U.mul_inv, mul_one]

end TauCeti.KLR.Parameters
