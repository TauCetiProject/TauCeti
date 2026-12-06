/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Cohomology.Map
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
public import TauCeti.RepresentationTheory.KLR.Parameters.Homogeneous
public import TauCeti.RepresentationTheory.KLR.Parameters.Rescale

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
diagram is a forest, as in finite type, all homogeneous families are rescalings of one another.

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
* `TauCeti.KLR.Parameters.IsHomogeneous.eq_ofUnits`: when each pair of colours has a Cartan entry
  at least `-1`, as in finite type, homogeneous families have no lower coefficients.
* `TauCeti.KLR.Parameters.ratioClass_rescale`: for a simply laced datum, rescaling preserves the
  class of the leading ratios.
* `TauCeti.KLR.Parameters.exists_rescale_eq_iff_ratioClass_eq`: for a simply laced datum, two
  homogeneous families are rescalings of one another exactly when their leading ratios have the
  same class.
* `TauCeti.KLR.Parameters.exists_rescale_eq_iff_forall_holonomy`: the same condition, as equality
  of holonomies along closed walks of the Dynkin diagram.
* `TauCeti.KLR.Parameters.exists_rescale_eq_of_isAcyclic` and
  `TauCeti.KLR.Parameters.exists_rescale_eq_of_isFiniteType`: on a forest, in particular in simply
  laced finite type, any two homogeneous families are rescalings of one another.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups II*,
  final section, for the independence of the algebra from the choice of parameters on a simply
  laced forest.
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

/-! ### Families without lower coefficients -/

/-- Crossing scales with a prescribed symmetric product on every pair of distinct colours. -/
private theorem exists_mul_eq (c : ∀ i j : I, i ≠ j → kˣ)
    (hc : ∀ i j (h : i ≠ j), c i j h = c j i h.symm) :
    ∃ κ : ∀ i j : I, i ≠ j → kˣ, ∀ i j (h : i ≠ j), κ i j h * κ j i h.symm = c i j h := by
  classical
  refine ⟨fun i j h ↦ if WellOrderingRel i j then c i j h else 1, fun i j h ↦ ?_⟩
  rcases trichotomous_of WellOrderingRel i j with hij | hij | hij
  · simp [hij, asymm hij]
  · exact absurd hij h
  · simp [hij, asymm hij, hc j i h.symm]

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
    obtain ⟨κ, hκ⟩ := exists_mul_eq (fun i j h ↦ t' i j h * μ i ^ edgeDegree A i j / t i j h)
      fun i j h ↦ by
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

/-! ### Homogeneous families without lower coefficients -/

/-- **Homogeneous families have no lower coefficients when each pair of distinct colours has a
Cartan entry at least `-1`**, as in finite type: a lower monomial then involves only one of the
two variables, below its leading exponent, so its weight is smaller than the leading weight. -/
theorem IsHomogeneous.eq_ofUnits
    (hA : ∀ i j : I, i ≠ j → -1 ≤ A.cartan i j ∨ -1 ≤ A.cartan j i)
    {P : Parameters A k} (hP : P.IsHomogeneous) : P = ofUnits P.t P.t_symm := by
  refine Parameters.ext (funext fun i ↦ funext fun j ↦ funext fun h ↦ (ofUnits_t _ _ i j h).symm)
    (funext fun i ↦ funext fun j ↦ funext fun h ↦ funext fun p ↦ funext fun q ↦ ?_)
  rw [ofUnits_s]
  refine hP.s_eq_zero i j h p q ?_
  have hdi := A.symmetrizer_pos i
  have hdj := A.symmetrizer_pos j
  have hsym := symmetrizer_mul_edgeDegree A i j
  have hp := p.isLt
  have hq := q.isLt
  rcases hA i j h with hij | hji
  · -- The first leading exponent is at most one, so the lower monomial is a power of `v`.
    have he : edgeDegree A i j ≤ 1 := by have := natCast_edgeDegree A h; omega
    have hp0 : (p : ℕ) = 0 := by omega
    rw [hp0, zero_mul, zero_add, hsym, mul_comm (q : ℕ)]
    exact (Nat.mul_lt_mul_of_pos_left hq hdj).ne
  · -- The second leading exponent is at most one, so the lower monomial is a power of `u`.
    have he : edgeDegree A j i ≤ 1 := by have := natCast_edgeDegree A (Ne.symm h); omega
    have hq0 : (q : ℕ) = 0 := by omega
    rw [hq0, zero_mul, add_zero, mul_comm]
    exact (Nat.mul_lt_mul_of_pos_left hp hdi).ne

/-- For a simply laced datum, homogeneous families have no lower coefficients. -/
theorem IsHomogeneous.eq_ofUnits_of_isSimplyLaced (hA : A.cartan.IsSimplyLaced)
    {P : Parameters A k} (hP : P.IsHomogeneous) : P = ofUnits P.t P.t_symm :=
  hP.eq_ofUnits fun i j h ↦ Or.inl (by rcases hA h with hz | hz <;> omega)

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

/-- On an edge of a simply laced Dynkin diagram both leading exponents are one. -/
private theorem edgeDegree_eq_one (hA : A.cartan.IsSimplyLaced) {i j : I}
    (h : (diagramGraph A.cartan).Adj i j) : edgeDegree A i j = 1 := by
  rw [diagramGraph_adj] at h
  have := natCast_edgeDegree A h.1
  rcases hA h.1 with hz | hz
  · exact absurd hz h.2.1
  · omega

/-- **For a simply laced datum, rescaling multiplies the leading ratios by the coboundary of the dot
scales.** -/
theorem ratioCochain_rescale (hA : A.cartan.IsSimplyLaced) (P : Parameters A k) (μ : I → kˣ)
    (κ : ∀ i j : I, i ≠ j → kˣ) :
    (P.rescale μ κ).ratioCochain =
      P.ratioCochain * (diagramGraph A.cartan).coboundary kˣ μ := by
  refine Subtype.ext (funext fun d ↦ ?_)
  simp only [ratioCochain_apply, leadingRatio_rescale, Subgroup.coe_mul, Pi.mul_apply,
    coboundary_apply, edgeDegree_eq_one hA d.adj, edgeDegree_eq_one hA d.adj.symm, pow_one]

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
    · rw [leadingRatio_of_cartan_eq_zero _ h hz, leadingRatio_of_cartan_eq_zero _ h hz,
        (edgeDegree_eq_zero_iff A h).mpr hz,
        (edgeDegree_eq_zero_iff A (Ne.symm h)).mpr ((A.zero_comm i j).mp hz)]
      simp
    · have hadj : (diagramGraph A.cartan).Adj i j :=
        diagramGraph_adj.mpr ⟨h, hz, fun hz' ↦ hz ((A.zero_comm i j).mpr hz')⟩
      have := congrFun (congrArg Subtype.val hφ) ⟨(i, j), hadj⟩
      simpa [edgeDegree_eq_one hA hadj, edgeDegree_eq_one hA hadj.symm] using this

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

/-- **If a simply laced Dynkin diagram is a forest, any two homogeneous families are rescalings of
one another.** -/
theorem exists_rescale_eq_of_isAcyclic (hA : A.cartan.IsSimplyLaced)
    (hG : (diagramGraph A.cartan).IsAcyclic) {P P' : Parameters A k} (hP : P.IsHomogeneous)
    (hP' : P'.IsHomogeneous) : ∃ μ κ, P.rescale μ κ = P' :=
  (exists_rescale_eq_iff_ratioClass_eq hA hP hP').mpr
    ((hG.subsingleton_firstCohomology (A := kˣ)).elim _ _)

/-- **In simply laced finite type, any two homogeneous families are rescalings of one another**,
the Dynkin diagram being a forest. -/
theorem exists_rescale_eq_of_isFiniteType (hA : A.cartan.IsSimplyLaced)
    (hF : IsFiniteType A.cartan) {P P' : Parameters A k} (hP : P.IsHomogeneous)
    (hP' : P'.IsHomogeneous) : ∃ μ κ, P.rescale μ κ = P' :=
  exists_rescale_eq_of_isAcyclic hA hF.isAcyclic_diagramGraph hP hP'

end TauCeti.KLR.Parameters
