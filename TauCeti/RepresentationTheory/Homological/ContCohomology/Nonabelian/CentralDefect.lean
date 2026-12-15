/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.Topology.Algebra.Group.Exact

/-!
# The defect of a lift and the central obstruction in continuous `H²`

Let a monoid `G` (in practice a group) act on a group `B` by automorphisms. The **defect** of an
arbitrary function `b : G → B` is the `2`-cochain

`D_b (g, h) = b g * g • b h * (b (g * h))⁻¹`,

which measures the failure of `b` to be a `1`-cocycle: `D_b = 1` exactly when
`b (g * h) = b g * g • b h` for all `g, h` (`TauCeti.NonabelianH1.defect_eq_one_iff`). If
`q : B → C` is an equivariant homomorphism, then `q ∘ D_b = D_{q ∘ b}`, so the defect of a lift of
a cocycle of `C` lies in the kernel of `q`.

This is the cochain behind the obstruction to lifting a cocycle through a central extension. Let
`i : Multiplicative M →* B` be an injective equivariant homomorphism with central image, `M` an
additive `G`-module. When the defect of `b` takes values in the image of `i`, with
`i (ofAdd (f p)) = D_b p`, then

* `f` satisfies the additive `2`-cocycle identity, and is a continuous `2`-cocycle,
  `f ∈ ContCohomology.Z2 G M`, when it is continuous
  (`TauCeti.NonabelianH1.isCocycle₂_of_forall_eq_defect`,
  `TauCeti.NonabelianH1.mem_Z2_of_forall_eq_defect`);
* multiplying the lift by a central cochain, `b' g = i (ofAdd (a g)) * b g`, adds the positive
  differential `ContCohomology.d1 G M a` to `f`
  (`TauCeti.NonabelianH1.defect_central_mul`), so for continuous `a` the class of `f` in the
  continuous cohomology group `ContCohomology.H2 G M` does not change
  (`TauCeti.NonabelianH1.H2pi_eq_of_forall_eq_defect_central_mul`);
* the class of `f` vanishes exactly when some continuous central correction of `b` is a cocycle
  (`TauCeti.NonabelianH1.H2pi_eq_zero_iff_exists_central_mul_isCocycle`).

If moreover `i` is a topological embedding onto the kernel of a homomorphism `q : B →* C` and `b`
is a continuous lift of `c : G → C`, then every continuous lift of `c` differs from `b` by a
continuous central cochain (`Function.MulExact.exists_continuous_eq_mul`), and
the class of `f` vanishes exactly when `c` lifts to a continuous `1`-cocycle of `B`
(`TauCeti.NonabelianH1.H2pi_eq_zero_iff_exists_cocycle_lift`). This is the obstruction to lifting
a continuous nonabelian cocycle through a central extension `1 → M → B → C → 1`, the step that
runs the induction along a central series of a unipotent group.

The sign is the positive one: for `B = Multiplicative M` the defect is the differential
`ContCohomology.d1` itself (`TauCeti.NonabelianH1.toAdd_defect_ofAdd`). The boundary displayed by
Kim, `c (g * h) * (g • c h)⁻¹ * (c g)⁻¹`, is the inverse of the defect; it gives the negative
class and the same zero locus.

## Main definitions

* `TauCeti.NonabelianH1.defect`: the defect `b g * g • b h * (b (g * h))⁻¹` of a function
  `b : G → B`.

## Main results

* `TauCeti.NonabelianH1.defect_eq_one_iff`: the defect vanishes exactly for cocycles.
* `TauCeti.NonabelianH1.defect_mul_defect`: the multiplicative `2`-cocycle identity of the defect,
  when the relevant values commute.
* `TauCeti.NonabelianH1.mem_Z2_of_forall_eq_defect`: a continuous central defect is a continuous
  `2`-cocycle.
* `TauCeti.NonabelianH1.H2pi_eq_of_forall_eq_defect_central_mul`: the class of the defect does not
  depend on the continuous lift.
* `TauCeti.NonabelianH1.H2pi_eq_zero_iff_exists_cocycle_lift`: the class of the defect vanishes
  exactly when the cocycle lifts.

## References

* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*,
  Invent. Math. **161** (2005), §1 (the obstruction cochains, and the proof of Proposition 2).
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.7.
-/

public section

open Multiplicative Topology

namespace TauCeti.NonabelianH1

section Defect

variable {G B : Type*} [Monoid G] [Group B] [MulDistribMulAction G B]

/-- The **defect** of a function `b : G → B` into a `G`-group: the `2`-cochain
`(g, h) ↦ b g * g • b h * (b (g * h))⁻¹`. It is identically `1` exactly when `b` is a
`1`-cocycle (`TauCeti.NonabelianH1.defect_eq_one_iff`). -/
def defect (b : G → B) (p : G × G) : B :=
  b p.1 * p.1 • b p.2 * (b (p.1 * p.2))⁻¹

@[simp]
theorem defect_apply (b : G → B) (g h : G) :
    defect b (g, h) = b g * g • b h * (b (g * h))⁻¹ :=
  (rfl)

/-- The defect of `b` at `(g, h)` corrects `b (g * h)` to `b g * g • b h`. -/
theorem defect_mul_apply_mul (b : G → B) (g h : G) :
    defect b (g, h) * b (g * h) = b g * g • b h := by
  simp

/-- The defect of `b` vanishes exactly when `b` satisfies the `1`-cocycle identity. -/
theorem defect_eq_one_iff {b : G → B} :
    defect b = 1 ↔ ∀ g h : G, b (g * h) = b g * g • b h := by
  simp [funext_iff, mul_inv_eq_one, eq_comm]

/-- The defect of a cocycle vanishes. -/
@[simp]
theorem Cocycle.defect_eq_one {G : Type*} [Group G] [TopologicalSpace G] [MulDistribMulAction G B]
    [TopologicalSpace B] (c : Cocycle G B) :
    defect c = 1 :=
  defect_eq_one_iff.2 c.apply_mul

/-- The defect is not normalized: at `(1, 1)` it is the value `b 1`. -/
theorem defect_one_one (b : G → B) : defect b (1, 1) = b 1 := by
  simp

/-- Twisting `b` by `u`, as in `TauCeti.NonabelianH1.Cocycle.twist`, conjugates its defect
by `u`. -/
theorem defect_twist (b : G → B) (u : B) (p : G × G) :
    defect (fun g ↦ u⁻¹ * b g * g • u) p = u⁻¹ * defect b p * u := by
  obtain ⟨g, h⟩ := p
  simp only [defect_apply, smul_mul', smul_inv', mul_smul]
  group

/-- Twisting `b` by an element `u` commuting with its defect at `p` leaves that value of the
defect unchanged. -/
theorem defect_twist_of_commute {b : G → B} {u : B} {p : G × G} (h : Commute (defect b p) u) :
    defect (fun g ↦ u⁻¹ * b g * g • u) p = defect b p := by
  rw [defect_twist, mul_assoc, h.eq, inv_mul_cancel_left]

/-- An equivariant homomorphism carries the defect of `b` to the defect of its composite with
`b`. -/
theorem map_defect {C : Type*} [Group C] [MulDistribMulAction G C] (q : B →* C)
    (hq : ∀ (g : G) (x : B), q (g • x) = g • q x) (b : G → B) (p : G × G) :
    q (defect b p) = defect (q ∘ b) p := by
  simp [defect, hq]

/-- If the composite of `b` with an equivariant homomorphism `q` is a cocycle, the defect of `b`
lies in the kernel of `q`. -/
theorem map_defect_eq_one {C : Type*} [Group C] [MulDistribMulAction G C] (q : B →* C)
    (hq : ∀ (g : G) (x : B), q (g • x) = g • q x) {b : G → B}
    (hb : ∀ g h : G, q (b (g * h)) = q (b g) * g • q (b h)) (p : G × G) :
    q (defect b p) = 1 := by
  rw [map_defect q hq, defect_eq_one_iff.2 hb, Pi.one_apply]

/-- **The multiplicative `2`-cocycle identity of the defect**: when `b g` commutes with
`g • defect b (h, k)`, then `D(g, h) * D(g * h, k) = g • D(h, k) * D(g, h * k)`. Both sides
measure the two ways of collapsing `b g * g • b h * (g * h) • b k` to `b (g * h * k)`. -/
theorem defect_mul_defect (b : G → B) (g h k : G) (hcomm : Commute (b g) (g • defect b (h, k))) :
    defect b (g, h) * defect b (g * h, k) = g • defect b (h, k) * defect b (g, h * k) := by
  refine mul_right_cancel (b := b (g * h * k)) ?_
  calc defect b (g, h) * defect b (g * h, k) * b (g * h * k)
      = defect b (g, h) * b (g * h) * (g * h) • b k := by
        rw [mul_assoc, defect_mul_apply_mul, mul_assoc]
    _ = b g * g • (defect b (h, k) * b (h * k)) := by
        rw [defect_mul_apply_mul, defect_mul_apply_mul, smul_mul', mul_smul, mul_assoc]
    _ = g • defect b (h, k) * defect b (g, h * k) * b (g * h * k) := by
        rw [smul_mul', ← mul_assoc, hcomm.eq, mul_assoc, mul_assoc, mul_assoc g h k,
          ← defect_mul_apply_mul b g (h * k)]

section Topology

variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace B] [IsTopologicalGroup B]
  [ContinuousSMul G B]

/-- The defect of a continuous function is continuous. -/
theorem continuous_defect {b : G → B} (hb : Continuous b) : Continuous (defect b) := by
  unfold defect
  fun_prop

end Topology

/-- For a function with values in an additive `G`-module, read multiplicatively, the defect is
the positive differential `ContCohomology.d1`. -/
theorem toAdd_defect_ofAdd {M : Type*} [AddCommGroup M] [DistribMulAction G M] (a : G → M)
    (p : G × G) : (defect (fun g ↦ ofAdd (a g)) p).toAdd = ContCohomology.d1 G M a p := by
  obtain ⟨g, h⟩ := p
  simp only [defect_apply, toAdd_mul, toAdd_smul, toAdd_inv, toAdd_ofAdd,
    ContCohomology.d1_apply]
  abel

end Defect

section Central

/-! A central equivariant copy `i : Multiplicative M →* B` of an additive `G`-module. -/

variable {G B M : Type*} [Monoid G] [Group B] [MulDistribMulAction G B] [AddCommGroup M]
  [DistribMulAction G M] {i : Multiplicative M →* B}

/-- **A central correction of the lift adds the positive differential to its defect**:
multiplying `b` by the central cochain `g ↦ i (ofAdd (a g))` multiplies its defect by the image of
`d¹ a (g, h) = g • a h - a (g * h) + a g`. -/
theorem defect_central_mul (hequiv : ∀ (g : G) (m : Multiplicative M), i (g • m) = g • i m)
    (hcent : i.range ≤ Subgroup.center B) (a : G → M) (b : G → B) (p : G × G) :
    defect (fun g ↦ i (ofAdd (a g)) * b g) p =
      i (ofAdd (ContCohomology.d1 G M a p)) * defect b p := by
  obtain ⟨g, h⟩ := p
  have hcomm (m : Multiplicative M) (x : B) : Commute (i m) x :=
    (hcent (MonoidHom.mem_range.2 ⟨m, rfl⟩)).comm x
  have hxv : Commute (b g) (g • i (ofAdd (a h))) := by
    rw [← hequiv]
    exact (hcomm _ _).symm
  have huv : Commute (i (ofAdd (a g))) (g • i (ofAdd (a h))) := by
    rw [← hequiv]
    exact (hcomm _ _).symm
  simp only [defect_apply, ContCohomology.d1_apply, ofAdd_add, ofAdd_sub,
    Multiplicative.ofAdd_smul, map_mul, map_inv, hequiv, div_eq_mul_inv, smul_mul', mul_inv_rev]
  simp only [mul_assoc, hxv.left_comm, huv.left_comm,
    (hcomm _ _).inv_left.left_comm, (hcomm _ _).inv_left.eq]

/-- **A central defect satisfies the additive `2`-cocycle identity**: if `i` is injective,
equivariant and central and `i (ofAdd (f p))` is the defect of `b` at every `p`, then `f` is an
inhomogeneous `2`-cocycle. -/
theorem isCocycle₂_of_forall_eq_defect (hinj : Function.Injective i)
    (hequiv : ∀ (g : G) (m : Multiplicative M), i (g • m) = g • i m)
    (hcent : i.range ≤ Subgroup.center B) {b : G → B} {f : G × G → M}
    (hf : ∀ p, i (ofAdd (f p)) = defect b p) : groupCohomology.IsCocycle₂ f := by
  intro g h k
  apply ofAdd.injective
  apply hinj
  have hcomm : Commute (b g) (g • defect b (h, k)) := by
    rw [← hf, ← hequiv]
    exact ((hcent (MonoidHom.mem_range.2 ⟨_, rfl⟩)).comm (b g)).symm
  simp only [ofAdd_add, map_mul, hf, Multiplicative.ofAdd_smul, hequiv]
  rw [← defect_mul_defect b g h k hcomm, ← hf, ← hf]
  exact ((hcent (MonoidHom.mem_range.2 ⟨_, rfl⟩)).comm _).eq

/-- The additive defect of a central correction is characterized by adding the positive
differential. -/
theorem eq_add_d1_iff_forall_eq_defect_central_mul (hinj : Function.Injective i)
    (hequiv : ∀ (g : G) (m : Multiplicative M), i (g • m) = g • i m)
    (hcent : i.range ≤ Subgroup.center B) {a : G → M} {b : G → B} {f f' : G × G → M}
    (hf : ∀ p, i (ofAdd (f p)) = defect b p) :
    f' = f + ContCohomology.d1 G M a ↔
      ∀ p, i (ofAdd (f' p)) = defect (fun g ↦ i (ofAdd (a g)) * b g) p := by
  simp only [defect_central_mul hequiv hcent, ← hf, ← map_mul, ← ofAdd_add,
    hinj.eq_iff, ofAdd.injective.eq_iff, funext_iff, Pi.add_apply, add_comm]

variable [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalAddGroup M]

/-- **A continuous central defect is a continuous `2`-cocycle**: the defect of `b`, read in `M`
through an injective equivariant central homomorphism, lies in `ContCohomology.Z2 G M` when it is
continuous. -/
theorem mem_Z2_of_forall_eq_defect (hinj : Function.Injective i)
    (hequiv : ∀ (g : G) (m : Multiplicative M), i (g • m) = g • i m)
    (hcent : i.range ≤ Subgroup.center B) {b : G → B} {f : G × G → M} (hfc : Continuous f)
    (hf : ∀ p, i (ofAdd (f p)) = defect b p) : f ∈ ContCohomology.Z2 G M :=
  ContCohomology.mem_Z2_iff.2 ⟨hfc, isCocycle₂_of_forall_eq_defect hinj hequiv hcent hf⟩

omit [DistribMulAction G M] [IsTopologicalAddGroup M] in
/-- The `M`-valued defect of a continuous lift is continuous when `i` is a topological
embedding. -/
theorem continuous_of_forall_eq_defect [ContinuousMul G] [TopologicalSpace B]
    [IsTopologicalGroup B] [ContinuousSMul G B] (hi : IsEmbedding i) {b : G → B}
    (hb : Continuous b) {f : G × G → M} (hf : ∀ p, i (ofAdd (f p)) = defect b p) :
    Continuous f := by
  have : Continuous (fun p ↦ i (ofAdd (f p))) := by
    simpa only [hf] using continuous_defect hb
  exact continuous_toAdd.comp (hi.continuous_iff.2 this)

variable [ContinuousMul G] [ContinuousSMul G M]

omit [ContinuousMul G] [ContinuousSMul G M] in
/-- **The class of a central defect does not depend on the continuous lift**: if `f` and `f'`
are the defects of `b` and of its central correction `g ↦ i (ofAdd (a g)) * b g` by a continuous
`a`, then they have the same class in continuous `H²`. -/
theorem H2pi_eq_of_forall_eq_defect_central_mul (hinj : Function.Injective i)
    (hequiv : ∀ (g : G) (m : Multiplicative M), i (g • m) = g • i m)
    (hcent : i.range ≤ Subgroup.center B) {a : G → M} (ha : Continuous a) {b : G → B}
    {f f' : ContCohomology.Z2 G M} (hf : ∀ p, i (ofAdd ((f : G × G → M) p)) = defect b p)
    (hf' : ∀ p, i (ofAdd ((f' : G × G → M) p)) = defect (fun g ↦ i (ofAdd (a g)) * b g) p) :
    (f : ContCohomology.H2 G M) = f' := by
  have heq := (eq_add_d1_iff_forall_eq_defect_central_mul hinj hequiv hcent hf).2 hf'
  rw [ContCohomology.H2pi_eq_iff, heq, sub_add_cancel_left, ContCohomology.mem_B2_iff]
  exact ⟨-a, ha.neg, map_neg _ _⟩

omit [ContinuousMul G] [ContinuousSMul G M] in
/-- **Continuous lift exactness**: the class of a central defect vanishes exactly when a
continuous central correction `g ↦ i (ofAdd (a g)) * b g` of the lift is a cocycle. -/
theorem H2pi_eq_zero_iff_exists_central_mul_isCocycle (hinj : Function.Injective i)
    (hequiv : ∀ (g : G) (m : Multiplicative M), i (g • m) = g • i m)
    (hcent : i.range ≤ Subgroup.center B) {b : G → B} {f : ContCohomology.Z2 G M}
    (hf : ∀ p, i (ofAdd ((f : G × G → M) p)) = defect b p) :
    (f : ContCohomology.H2 G M) = 0 ↔
      ∃ a : G → M, Continuous a ∧ ∀ g h : G, i (ofAdd (a (g * h))) * b (g * h) =
        i (ofAdd (a g)) * b g * g • (i (ofAdd (a h)) * b h) := by
  have key (a : G → M) :
      defect (fun g ↦ i (ofAdd (a g)) * b g) = 1 ↔ ContCohomology.d1 G M (-a) = f := by
    rw [funext_iff]
    simpa only [Pi.one_apply, Pi.zero_apply, ofAdd_zero, _root_.map_one, map_neg,
      neg_eq_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm, eq_comm] using
      (eq_add_d1_iff_forall_eq_defect_central_mul hinj hequiv hcent hf (a := a) (f' := 0)).symm
  rw [ContCohomology.H2pi_eq_zero_iff, ContCohomology.mem_B2_iff]
  constructor
  · rintro ⟨t, ht, htf⟩
    exact ⟨-t, ht.neg, defect_eq_one_iff.1 ((key _).2 (by rw [neg_neg, htf]))⟩
  · rintro ⟨a, ha, hcoc⟩
    exact ⟨-a, ha.neg, (key a).1 (defect_eq_one_iff.2 hcoc)⟩

end Central

section CocycleLift

variable {G B M C : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [Group B]
  [TopologicalSpace B] [IsTopologicalGroup B] [MulDistribMulAction G B] [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M]
  [MulOneClass C] {i : Multiplicative M →* B} {q : B →* C}

omit [ContinuousMul G] [ContinuousSMul G M] in
/-- **The central obstruction to lifting a cocycle**: let `i` be an equivariant topological
embedding of `M` onto the kernel of `q : B →* C` with central image, and `b` a continuous lift of
`c : G → C`. If `f` is the defect of `b`, read in `M`, then the class of `f` in continuous `H²`
vanishes exactly when `c` lifts to a continuous `1`-cocycle of `B`. -/
theorem H2pi_eq_zero_iff_exists_cocycle_lift (hi : IsEmbedding i)
    (hexact : Function.MulExact i q)
    (hequiv : ∀ (g : G) (m : Multiplicative M), i (g • m) = g • i m)
    (hcent : i.range ≤ Subgroup.center B) {c : G → C} {b : G → B} (hb : Continuous b)
    (hbc : ∀ g, q (b g) = c g) {f : ContCohomology.Z2 G M}
    (hf : ∀ p, i (ofAdd ((f : G × G → M) p)) = defect b p) :
    (f : ContCohomology.H2 G M) = 0 ↔ ∃ c' : Cocycle G B, ∀ g, q (c' g) = c g := by
  rw [H2pi_eq_zero_iff_exists_central_mul_isCocycle hi.injective hequiv hcent hf]
  constructor
  · rintro ⟨a, ha, hcoc⟩
    refine ⟨⟨fun g ↦ i (ofAdd (a g)) * b g, ?_, hcoc⟩, fun g ↦ ?_⟩
    · exact (hi.continuous.comp (continuous_ofAdd.comp ha)).mul hb
    · simp [hexact.apply_apply_eq_one, hbc]
  · rintro ⟨c', hc'⟩
    obtain ⟨m, hm, hc'm⟩ := hexact.exists_continuous_eq_mul hi hb c'.continuous
      fun g ↦ by rw [hc', hbc]
    refine ⟨fun g ↦ (m g).toAdd, continuous_toAdd.comp hm, fun g h ↦ ?_⟩
    simpa only [ofAdd_toAdd, ← hc'm] using c'.apply_mul g h

end CocycleLift

end TauCeti.NonabelianH1
