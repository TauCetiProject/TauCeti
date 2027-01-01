/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Central.Defect
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.ExactSequence

/-!
# The obstruction map `H¹(G, C) → H²(G, M)` of a central extension

Let `1 → M → B → C → 1` be a short exact sequence of topological `G`-groups
(`TauCeti.NonabelianH1.IsGroupExtension`), where `M` is an additive `G`-module, embedded in `B`
through `i : Multiplicative M →ₜ* B` with central image. Suppose that every continuous cocycle of
`C` has a continuous lift to `B`, as happens when the projection `p : B →ₜ* C` has a continuous
set-theoretic section
(`TauCeti.NonabelianH1.Cocycle.exists_continuous_lift_of_rightInverse`).
The **obstruction map**

`δ : H¹(G, C) → H²(G, M)`

(`TauCeti.NonabelianH1.IsGroupExtension.obstruction`) sends the class of a cocycle `c` to the class
in continuous `H²` of the defect `(g, h) ↦ b g * g • b h * (b (g * h))⁻¹` of a continuous lift `b`
of `c`, read in `M`. The class depends neither on the representative `c` nor on the lift `b`
(`TauCeti.NonabelianH1.IsGroupExtension.obstruction_mk_eq`): two lifts of one cocycle differ by a
continuous central cochain, which changes the defect by a coboundary, and gauging `c` by an element
of `C` is matched by conjugating the lift by a preimage in `B`, which leaves the central defect
unchanged. In particular, when `p` has continuous sections `s`, the class of the defect of `s ∘ c`
does not depend on `s`.

The map `δ` sends the base point to `0`, and its zero fibre is exactly the image of
`H¹(G, B) → H¹(G, C)` (`TauCeti.NonabelianH1.IsGroupExtension.obstruction_eq_zero_iff`): this is
the continuation of the exact sequence of pointed sets of
`TauCeti/RepresentationTheory/Homological/ContCohomology/Nonabelian/ExactSequence.lean` one step
to the right. It is natural for morphisms of central extensions along compatible pairs
(`TauCeti.NonabelianH1.IsGroupExtension.obstruction_map`).

The sign is the positive one, matching `ContCohomology.d1`. The boundary used by Kim,
`b (g * h) * (g • b h)⁻¹ * (b g)⁻¹`, is the inverse of the defect, and has class `-δ`
(`TauCeti.NonabelianH1.IsGroupExtension.obstruction_mk_eq_neg`); its zero locus is the same.

## Main definitions

* `TauCeti.NonabelianH1.IsGroupExtension.obstruction`: the obstruction map
  `H¹(G, C) → H²(G, M)` of a central extension.

## Main results

* `TauCeti.NonabelianH1.IsGroupExtension.exists_Z2_eq_defect`: the defect of a continuous lift
  of a cocycle, read in `M`, is a continuous `2`-cocycle.
* `TauCeti.NonabelianH1.IsGroupExtension.obstruction_mk_eq`: `δ` of a class is the class of the
  defect of any continuous lift of any representative.
* `TauCeti.NonabelianH1.IsGroupExtension.obstruction_eq_zero_iff`: a class lies in the zero fibre
  of `δ` exactly when it comes from `H¹(G, B)`.
* `TauCeti.NonabelianH1.IsGroupExtension.obstruction_mk_eq_obstruction_mk_iff`: two classes have
  the same obstruction exactly when their cocycles have continuous lifts with the same defect.
* `TauCeti.NonabelianH1.IsGroupExtension.obstruction_mk_eq_neg`: Kim's sign convention gives
  `-δ`.
* `TauCeti.NonabelianH1.IsGroupExtension.map_surjective_of_subsingleton_H2`: if `H²(G, M)`
  vanishes and every continuous cocycle with values in `C` has a continuous lift to a cochain with
  values in `B`, then `H¹(G, B) → H¹(G, C)` is surjective.
* `TauCeti.NonabelianH1.IsGroupExtension.obstruction_map`: naturality of `δ`.

## References

* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*,
  Invent. Math. **161** (2005), §1 (the boundary map and the proof of Proposition 2).
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.7.
-/

public section

open Multiplicative Topology

namespace TauCeti.NonabelianH1

variable {G B C M : Type*} [Group G] [TopologicalSpace G]
  [Group B] [TopologicalSpace B] [MulDistribMulAction G B]
  [Group C] [TopologicalSpace C] [MulDistribMulAction G C]
  [AddCommGroup M] [TopologicalSpace M] [DistribMulAction G M]
  {i : Multiplicative M →ₜ* B} {p : B →ₜ* C}

omit [MulDistribMulAction G B] in
/-- A continuous set-theoretic section `s` of `p` lifts every continuous cocycle `c` of `C` to the
continuous function `s ∘ c`. -/
theorem Cocycle.exists_continuous_lift_of_rightInverse {s : C → B}
    (hs : Continuous s) (hps : Function.RightInverse s p) (c : Cocycle G C) :
    ∃ b : G → B, Continuous b ∧ ∀ g, p (b g) = c g :=
  ⟨s ∘ c, hs.comp c.continuous, fun g ↦ hps (c g)⟩

namespace IsGroupExtension

omit [MulDistribMulAction G B] in
/-- The continuous lift of `c` chosen by `hlift`. -/
private noncomputable def chosenLift
    (hlift : ∀ c : Cocycle G C, ∃ b : G → B, Continuous b ∧ ∀ g, p (b g) = c g)
    (c : Cocycle G C) : G → B :=
  (hlift c).choose

omit [MulDistribMulAction G B] in
private theorem continuous_chosenLift
    (hlift : ∀ c : Cocycle G C, ∃ b : G → B, Continuous b ∧ ∀ g, p (b g) = c g)
    (c : Cocycle G C) : Continuous (chosenLift hlift c) :=
  (hlift c).choose_spec.1

omit [MulDistribMulAction G B] in
private theorem map_chosenLift
    (hlift : ∀ c : Cocycle G C, ∃ b : G → B, Continuous b ∧ ∀ g, p (b g) = c g)
    (c : Cocycle G C) (g : G) : p (chosenLift hlift c g) = c g :=
  (hlift c).choose_spec.2 g

variable [ContinuousMul G] [IsTopologicalGroup B] [ContinuousSMul G B] [IsTopologicalAddGroup M]
  [ContinuousSMul G M] (hE : IsGroupExtension G i p)
  (hcent : i.toMonoidHom.range ≤ Subgroup.center B)

include hE hcent

omit [ContinuousSMul G M] in
/-- The defect of a continuous lift of a cocycle of `C` is, read in `M`, a continuous
`2`-cocycle. -/
theorem exists_Z2_eq_defect {c : Cocycle G C} {b : G → B} (hb : Continuous b)
    (hbc : ∀ g, p (b g) = c g) :
    ∃ f : ContCohomology.Z2 G M, ∀ x, i (ofAdd ((f : G × G → M) x)) = defect b x := by
  have hmem (x : G × G) : defect b x ∈ Set.range i :=
    (hE.mulExact _).1 <| map_defect_eq_one (p : B →* C) hE.map_smul_right
      (fun g h ↦ by simp [hbc, c.apply_mul]) x
  choose m hm using hmem
  have hf (x : G × G) : i (ofAdd (m x).toAdd) = defect b x := by rw [ofAdd_toAdd, hm]
  exact ⟨⟨fun x ↦ (m x).toAdd, mem_Z2_of_forall_eq_defect (i := i.toMonoidHom)
    hE.isEmbedding.injective hE.map_smul_left hcent
    (continuous_of_forall_eq_defect (i := i.toMonoidHom) hE.isEmbedding hb hf) hf⟩, hf⟩

omit [ContinuousMul G] [ContinuousSMul G M] in
/-- The class of the defect of a continuous lift depends only on the class of the cocycle it
lifts: lifts `b`, `b'` of cohomologous cocycles `c ≈ c'` have defects with the same class. -/
private theorem H2pi_eq_of_equiv {c c' : Cocycle G C} (hcc' : c ≈ c') {b b' : G → B}
    (hb : Continuous b) (hb' : Continuous b') (hbc : ∀ g, p (b g) = c g)
    (hbc' : ∀ g, p (b' g) = c' g) {f f' : ContCohomology.Z2 G M}
    (hf : ∀ x, i (ofAdd ((f : G × G → M) x)) = defect b x)
    (hf' : ∀ x, i (ofAdd ((f' : G × G → M) x)) = defect b' x) :
    (f : ContCohomology.H2 G M) = f' := by
  obtain ⟨a, ha⟩ := hcc'
  obtain ⟨u, rfl⟩ := hE.surjective a
  -- Twisting `b` by the preimage `u` lifts `c'`, and leaves the central defect unchanged.
  have hcomm (x : G × G) : Commute (defect b x) u := by
    rw [← hf]
    exact commute_of_range_le_center i hcent _ u
  have htw (x : G × G) : i (ofAdd ((f : G × G → M) x)) =
      defect (fun g ↦ u⁻¹ * b g * g • u) x := by
    rw [defect_twist_of_commute (hcomm x), hf]
  -- The lift `b'` of `c'` is a continuous central correction of the twisted lift.
  obtain ⟨m, hm, hbm⟩ := hE.mulExact.exists_continuous_eq_mul hE.isEmbedding
    (b := fun g ↦ u⁻¹ * b g * g • u)
    ((continuous_const.mul hb).mul (continuous_id.smul continuous_const)) hb'
    fun g ↦ by simp [hbc, hbc', ha, hE.map_smul_right]
  refine H2pi_eq_of_forall_eq_defect_central_mul (i := i.toMonoidHom) (a := fun g ↦ (m g).toAdd)
    hE.isEmbedding.injective hE.map_smul_left hcent (continuous_toAdd.comp hm) htw fun x ↦ ?_
  exact (hf' x).trans (congrArg (defect · x) (funext fun g ↦ by rw [hbm, ofAdd_toAdd]))

variable (hlift : ∀ c : Cocycle G C, ∃ b : G → B, Continuous b ∧ ∀ g, p (b g) = c g)

omit [ContinuousSMul G M] in
/-- The `2`-cocycle reading in `M` the defect of the lift of `c` chosen by `hlift`. -/
private noncomputable def chosenZ2 (c : Cocycle G C) : ContCohomology.Z2 G M :=
  (hE.exists_Z2_eq_defect hcent (continuous_chosenLift hlift c) (map_chosenLift hlift c)).choose

omit [ContinuousSMul G M] in
private theorem chosenZ2_spec (c : Cocycle G C) (x : G × G) :
    i (ofAdd ((hE.chosenZ2 hcent hlift c : G × G → M) x)) = defect (chosenLift hlift c) x :=
  (hE.exists_Z2_eq_defect hcent (continuous_chosenLift hlift c)
    (map_chosenLift hlift c)).choose_spec x

/-- The **obstruction map** `δ : H¹(G, C) → H²(G, M)` of a central extension
`1 → M → B → C → 1` in which every continuous cocycle of `C` has a continuous lift to `B`: the
class of a cocycle `c` goes to the class in continuous `H²` of the defect
`(g, h) ↦ b g * g • b h * (b (g * h))⁻¹` of a continuous lift `b` of `c`, read in `M`
(`TauCeti.NonabelianH1.IsGroupExtension.obstruction_mk_eq`). -/
noncomputable def obstruction : NonabelianH1 G C → ContCohomology.H2 G M :=
  lift (fun c ↦ (hE.chosenZ2 hcent hlift c : ContCohomology.H2 G M)) fun c c' hcc' ↦
    hE.H2pi_eq_of_equiv hcent hcc' (continuous_chosenLift hlift c) (continuous_chosenLift hlift c')
      (map_chosenLift hlift c) (map_chosenLift hlift c') (hE.chosenZ2_spec hcent hlift c)
      (hE.chosenZ2_spec hcent hlift c')

/-- **The obstruction map on a class**: if `b` is a continuous lift of a cocycle `c` and `f`
reads its defect in `M`, then `δ` sends the class of `c` to the class of `f`. In particular the
value does not depend on the lift, nor on the section when lifts are given by a continuous
section. -/
theorem obstruction_mk_eq {c : Cocycle G C} {b : G → B} (hb : Continuous b)
    (hbc : ∀ g, p (b g) = c g) {f : ContCohomology.Z2 G M}
    (hf : ∀ x, i (ofAdd ((f : G × G → M) x)) = defect b x) :
    hE.obstruction hcent hlift (NonabelianH1.mk c) = f :=
  (lift_mk _ _ c).trans <| hE.H2pi_eq_of_equiv hcent (Setoid.refl c)
    (continuous_chosenLift hlift c) hb (map_chosenLift hlift c) hbc
    (hE.chosenZ2_spec hcent hlift c) hf

/-- **The opposite sign convention**: if `f` reads in `M` the inverse
`b (g * h) * (g • b h)⁻¹ * (b g)⁻¹` of the defect of a continuous lift `b` of `c`, as in Kim's
boundary formula, then `δ` sends the class of `c` to minus the class of `f`. -/
theorem obstruction_mk_eq_neg {c : Cocycle G C} {b : G → B} (hb : Continuous b)
    (hbc : ∀ g, p (b g) = c g) {f : ContCohomology.Z2 G M}
    (hf : ∀ g h, i (ofAdd ((f : G × G → M) (g, h))) = b (g * h) * (g • b h)⁻¹ * (b g)⁻¹) :
    hE.obstruction hcent hlift (NonabelianH1.mk c) = -(f : ContCohomology.H2 G M) := by
  rw [← QuotientAddGroup.mk_neg]
  refine hE.obstruction_mk_eq hcent hlift hb hbc fun ⟨g, h⟩ ↦ ?_
  simp [hf, mul_assoc]

/-- The obstruction map sends the base point to `0`. -/
@[simp]
theorem obstruction_one : hE.obstruction hcent hlift 1 = 0 := by
  rw [one_def, ← QuotientAddGroup.mk_zero]
  exact hE.obstruction_mk_eq hcent hlift continuous_const (fun _ ↦ _root_.map_one p)
    fun ⟨g, h⟩ ↦ by simp

/-- **Exactness at `H¹(G, C)`**: a class has obstruction `0` exactly when it comes from
`H¹(G, B)`. -/
theorem obstruction_eq_zero_iff {x : NonabelianH1 G C} :
    hE.obstruction hcent hlift x = 0 ↔
      x ∈ Set.range (map (ContinuousMonoidHom.id G) p hE.compatible_right) := by
  induction x using induction_on with | mk c =>
  obtain ⟨b, hb, hbc⟩ := hlift c
  obtain ⟨f, hf⟩ := hE.exists_Z2_eq_defect hcent hb hbc
  rw [hE.obstruction_mk_eq hcent hlift hb hbc hf,
    H2pi_eq_zero_iff_exists_cocycle_lift (i := i.toMonoidHom) (q := p.toMonoidHom)
      hE.isEmbedding hE.mulExact hE.map_smul_left hcent hb hbc hf]
  constructor
  · rintro ⟨c', hc'⟩
    refine ⟨NonabelianH1.mk c', ?_⟩
    rw [map_mk]
    exact congrArg _ (Cocycle.ext fun g ↦ by simpa using hc' g)
  · rintro ⟨y, hy⟩
    induction y using induction_on with | mk c' =>
    -- A gauge element of `C` relating the two cocycles lifts to `B`; twist `c'` by the lift.
    obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 ((map_mk _ _ _ c').symm.trans hy)
    obtain ⟨u, rfl⟩ := hE.surjective a
    exact ⟨c'.twist u, fun g ↦ by simp [ha, hE.map_smul_right]⟩

/-- **The fibres of the obstruction map**: let `b` be a continuous lift of `c`. The classes of `c`
and `c'` have the same obstruction exactly when `c'` has a continuous lift with the same defect as
`b`. -/
theorem obstruction_mk_eq_obstruction_mk_iff {c c' : Cocycle G C} {b : G → B} (hb : Continuous b)
    (hbc : ∀ g, p (b g) = c g) :
    hE.obstruction hcent hlift (NonabelianH1.mk c) =
        hE.obstruction hcent hlift (NonabelianH1.mk c') ↔
      ∃ b' : G → B, Continuous b' ∧ (∀ g, p (b' g) = c' g) ∧ defect b' = defect b := by
  obtain ⟨f, hf⟩ := hE.exists_Z2_eq_defect hcent hb hbc
  rw [hE.obstruction_mk_eq hcent hlift hb hbc hf]
  constructor
  · intro h
    obtain ⟨b₀, hb₀, hbc₀⟩ := hlift c'
    obtain ⟨f₀, hf₀⟩ := hE.exists_Z2_eq_defect hcent hb₀ hbc₀
    rw [hE.obstruction_mk_eq hcent hlift hb₀ hbc₀ hf₀, ContCohomology.H2pi_eq_iff,
      ContCohomology.mem_B2_iff] at h
    obtain ⟨a, ha, had⟩ := h
    -- Correct the lift `b₀` of `c'` by the central cochain `a`.
    have hfa := (eq_add_d1_iff_forall_eq_defect_central_mul (i := i.toMonoidHom)
      hE.isEmbedding.injective hE.map_smul_left hcent hf₀).1 (eq_add_of_sub_eq' had.symm)
    exact ⟨fun g ↦ i (ofAdd (a g)) * b₀ g,
      (i.continuous.comp (continuous_ofAdd.comp ha)).mul hb₀,
      fun g ↦ by rw [map_mul, hE.mulExact.apply_apply_eq_one, one_mul, hbc₀],
      funext fun x ↦ (hfa x).symm.trans (hf x)⟩
  · rintro ⟨b', hb', hbc', hd⟩
    exact (hE.obstruction_mk_eq hcent hlift hb' hbc' fun x ↦ by rw [hf, hd]).symm

/-- The composite `H¹(G, B) → H¹(G, C) → H²(G, M)` is zero. -/
@[simp]
theorem obstruction_map_eq_zero (y : NonabelianH1 G B) :
    hE.obstruction hcent hlift (map (ContinuousMonoidHom.id G) p hE.compatible_right y) = 0 :=
  (hE.obstruction_eq_zero_iff hcent hlift).2 ⟨y, rfl⟩

include hlift in
/-- **Lifting classes through a central extension**: if `H²(G, M)` vanishes and every
continuous cocycle with values in `C` has a continuous lift to a cochain with values in `B`, then
every class of `H¹(G, C)` comes from `H¹(G, B)`. -/
theorem map_surjective_of_subsingleton_H2 [Subsingleton (ContCohomology.H2 G M)] :
    Function.Surjective (map (ContinuousMonoidHom.id G) p hE.compatible_right) :=
  fun _ ↦ (hE.obstruction_eq_zero_iff hcent hlift).1 (Subsingleton.elim _ _)

/-- **Naturality of the obstruction map**: let a compatible pair `ψ : G' →ₜ* G`, together with
continuous maps `α : B → B'`, `β : C → C'` and `μ : M → M'`, form a morphism from the central
extension `1 → M → B → C → 1` to `1 → M' → B' → C' → 1` of `G'`-groups. Then the obstruction map
of the target, applied to the image of a class under `β`, is the image under `μ` of its
obstruction. -/
theorem obstruction_map {G' B' C' M' : Type*} [Group G'] [TopologicalSpace G'] [ContinuousMul G']
    [Group B'] [TopologicalSpace B'] [IsTopologicalGroup B'] [MulDistribMulAction G' B']
    [ContinuousSMul G' B'] [Group C'] [TopologicalSpace C'] [MulDistribMulAction G' C']
    [AddCommGroup M'] [TopologicalSpace M'] [IsTopologicalAddGroup M'] [DistribMulAction G' M']
    [ContinuousSMul G' M'] {i' : Multiplicative M' →ₜ* B'} {p' : B' →ₜ* C'}
    (hE' : IsGroupExtension G' i' p') (hcent' : i'.toMonoidHom.range ≤ Subgroup.center B')
    (hlift' : ∀ c : Cocycle G' C', ∃ b : G' → B', Continuous b ∧ ∀ g, p' (b g) = c g)
    (ψ : G' →ₜ* G) (α : B →ₜ* B') (β : C →ₜ* C') (μ : M →+ M') (hμ : Continuous μ)
    (hα : ∀ (g : G') (b : B), α (ψ g • b) = g • α b)
    (hβ : ∀ (g : G') (c : C), β (ψ g • c) = g • β c)
    (hμequiv : ∀ (g : G') (m : M), μ (ψ g • m) = g • μ m)
    (hαi : ∀ m : M, α (i (ofAdd m)) = i' (ofAdd (μ m))) (hβp : ∀ b : B, β (p b) = p' (α b))
    (x : NonabelianH1 G C) :
    hE'.obstruction hcent' hlift' (map ψ β hβ x) =
      ContCohomology.explicitMap2 G M G' M' ψ μ hμ hμequiv (hE.obstruction hcent hlift x) := by
  induction x using induction_on with | mk c =>
  obtain ⟨b, hb, hbc⟩ := hlift c
  obtain ⟨f, hf⟩ := hE.exists_Z2_eq_defect hcent hb hbc
  rw [hE.obstruction_mk_eq hcent hlift hb hbc hf, ContCohomology.explicitMap2_mk, map_mk]
  refine hE'.obstruction_mk_eq hcent' hlift' (b := fun g ↦ α (b (ψ g))) (by fun_prop)
    (fun g ↦ by rw [Cocycle.map_apply, ← hbc, hβp]) fun ⟨g, h⟩ ↦ ?_
  simp only [ContCohomology.cocyclesMap2_apply, ← hαi, hf, defect_apply, map_mul, map_inv, ← hα]

end IsGroupExtension

end TauCeti.NonabelianH1
