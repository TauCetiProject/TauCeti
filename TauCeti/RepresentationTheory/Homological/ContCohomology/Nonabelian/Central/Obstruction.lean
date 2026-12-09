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
# The central obstruction on nonabelian cohomology

For a central extension of topological `G`-groups with additive kernel `M`, a continuous lift
of a quotient cocycle has a positive defect in `Z²(G, M)`. Its class is independent of the
continuous lift. A gauge change in the quotient can be lifted to a gauge change upstairs,
where it conjugates the defect. Centrality makes this conjugation trivial.

A continuous section of the projection thus defines a boundary from the pointed set of
nonabelian `H¹` classes to continuous `H²(G, M)`. The boundary is natural in the extension,
and its zero fibre consists of the classes lifted from the middle group. The sign is that of
the positive defect in `TauCeti.NonabelianH1.defect`, so it is opposite to the boundary
cochain displayed in Kim's convention.

## References

* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*,
  Invent. Math. **161** (2005), §1 and Proposition 2.
-/

public section

open Multiplicative

namespace TauCeti.NonabelianH1

section Gauge

variable {G B : Type*} [Monoid G] [Group B] [MulDistribMulAction G B]

/-- Gauge translation of a cochain conjugates its defect by the same gauge element. -/
private theorem defect_gauge (b : G → B) (a : B) (g h : G) :
    defect (fun k ↦ a⁻¹ * b k * k • a) (g, h) = a⁻¹ * defect b (g, h) * a := by
  simp only [defect_apply, smul_mul', smul_inv', ← mul_smul, mul_inv_rev]
  group

end Gauge

namespace IsGroupExtension

variable {G M B C : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [MulDistribMulAction G B]
  [ContinuousSMul G B]
  [Group C] [TopologicalSpace C] [MulDistribMulAction G C]
  {i : Multiplicative M →ₜ* B} {q : B →ₜ* C} (hE : IsGroupExtension G i q)
  (hcent : (i : Multiplicative M →* B).range ≤ Subgroup.center B)

section LiftDefect

variable [ContinuousMul G]
  {c : Cocycle G C} {b b' : C(G, B)}

include hE hcent in
private theorem exists_liftDefect (hb : ∀ g, q (b g) = c g) :
    ∃ f : ContCohomology.Z2 G M, ∀ p, i (ofAdd ((f : G × G → M) p)) = defect b p := by
  have hmem (p : G × G) : ∃ m : M, i (ofAdd m) = defect b p := by
    have hq (g : G) : (q : B →* C) (b g) = c g := hb g
    have hp := map_defect_eq_one (q : B →* C) hE.map_smul_right
      (b := b) (by
        intro g h
        simpa only [hq] using c.apply_mul g h) p
    obtain ⟨m, hm⟩ := (hE.mulExact (defect b p)).1 hp
    exact ⟨m.toAdd, hm⟩
  choose d hd using hmem
  exact ⟨⟨d, mem_Z2_of_forall_eq_defect hE.isEmbedding.injective hE.map_smul_left hcent
    (continuous_of_forall_eq_defect hE.isEmbedding b.continuous hd) hd⟩, hd⟩

/-- The positive defect of a continuous lift, read as a continuous additive two-cocycle in the
central kernel. -/
noncomputable def liftDefect (hb : ∀ g, q (b g) = c g) : ContCohomology.Z2 G M :=
  (hE.exists_liftDefect hcent hb).choose

/-- Under the kernel embedding the lifted two-cocycle evaluates to the positive defect. -/
@[simp]
theorem apply_liftDefect (hb : ∀ g, q (b g) = c g) (p : G × G) :
    i (ofAdd ((hE.liftDefect hcent hb : G × G → M) p)) = defect b p :=
  (hE.exists_liftDefect hcent hb).choose_spec p

variable [ContinuousSMul G M]

omit [ContinuousSMul G M] in
/-- The class of the lifted defect in continuous `H²` depends only on the quotient cocycle. -/
theorem liftDefect_class_eq (hb : ∀ g, q (b g) = c g) (hb' : ∀ g, q (b' g) = c g) :
    (hE.liftDefect hcent hb : ContCohomology.H2 G M) = hE.liftDefect hcent hb' := by
  obtain ⟨m, hm, hmul⟩ := hE.mulExact.exists_continuous_eq_mul hE.isEmbedding
    b.continuous b'.continuous fun g ↦ (hb' g).trans (hb g).symm
  have hfun : (fun g ↦ i.toMonoidHom (ofAdd ((toAdd ∘ m) g)) * b g) = ⇑b' := by
    funext g
    simpa only [Function.comp_apply, ofAdd_toAdd] using (hmul g).symm
  apply H2pi_eq_of_forall_eq_defect_central_mul hE.isEmbedding.injective hE.map_smul_left hcent
    (continuous_toAdd.comp hm) (hE.apply_liftDefect hcent hb)
  intro p
  rw [hfun]
  exact hE.apply_liftDefect hcent hb' p

/-- A change of gauge in the quotient preserves the class of the lifted defect. -/
theorem liftDefect_class_eq_of_equiv {c' : Cocycle G C} (h : c ≈ c')
    (hb : ∀ g, q (b g) = c g) (hb' : ∀ g, q (b' g) = c' g) :
    (hE.liftDefect hcent hb : ContCohomology.H2 G M) = hE.liftDefect hcent hb' := by
  obtain ⟨a, ha⟩ := Cocycle.equiv_iff.1 h
  obtain ⟨u, hu⟩ := hE.surjective a
  let bGauge : C(G, B) := ⟨fun g ↦ u⁻¹ * b g * g • u, by fun_prop⟩
  have hGauge (g : G) : q (bGauge g) = c' g := by
    dsimp [bGauge]
    simp only [map_mul, map_inv, hE.map_smul_right, hu, hb, ha]
  rw [← hE.liftDefect_class_eq hcent hGauge hb']
  refine congrArg (ContCohomology.H2pi G M) (Subtype.ext (funext fun p ↦ ?_))
  apply ofAdd.injective
  apply hE.isEmbedding.injective
  rw [hE.apply_liftDefect hcent hb, hE.apply_liftDefect hcent hGauge]
  obtain ⟨g, k⟩ := p
  have hcomm : Commute (defect b (g, k)) u := by
    rw [← hE.apply_liftDefect hcent hb]
    exact (hcent ⟨_, rfl⟩).comm u
  -- Unfold the chosen continuous gauge to apply the cochain conjugation formula.
  change defect b (g, k) = defect (fun x ↦ u⁻¹ * b x * x • u) (g, k)
  rw [defect_gauge, mul_assoc, hcomm.eq, inv_mul_cancel_left]

end LiftDefect

section Obstruction

variable [ContinuousMul G] [ContinuousSMul G M] (s : C(C, B)) (hs : Function.RightInverse s q)

/-- The boundary from nonabelian `H¹` to continuous `H²` of a central extension, computed
with a continuous section of the projection. -/
noncomputable def centralObstruction : NonabelianH1 G C → ContCohomology.H2 G M :=
  NonabelianH1.lift
    (fun c ↦ hE.liftDefect hcent (b := s.comp ⟨c, c.continuous⟩) fun g ↦ hs (c g))
    fun _ _ h ↦ hE.liftDefect_class_eq_of_equiv hcent h _ _

/-- On a cocycle representative the obstruction is the class of the defect of any continuous
lift. -/
theorem centralObstruction_mk (c : Cocycle G C) {b : C(G, B)} (hb : ∀ g, q (b g) = c g) :
    hE.centralObstruction hcent s hs (NonabelianH1.mk c) = hE.liftDefect hcent hb := by
  unfold centralObstruction
  rw [lift_mk]
  exact hE.liftDefect_class_eq hcent (b := s.comp ⟨c, c.continuous⟩) (fun g ↦ hs (c g)) hb

/-- The obstruction is independent of the continuous section used to compute it. -/
theorem centralObstruction_eq (s' : C(C, B)) (hs' : Function.RightInverse s' q) :
    hE.centralObstruction hcent s hs = hE.centralObstruction hcent s' hs' := by
  funext x
  induction x using NonabelianH1.induction_on with
  | mk c =>
    have hb (g : G) : q ((s.comp ⟨c, c.continuous⟩) g) = c g := hs (c g)
    rw [hE.centralObstruction_mk hcent s hs c hb, hE.centralObstruction_mk hcent s' hs' c hb]

/-- A quotient class has zero obstruction exactly when it is the image of a class of the
middle group. -/
theorem centralObstruction_eq_zero_iff (x : NonabelianH1 G C) :
    hE.centralObstruction hcent s hs x = 0 ↔
      x ∈ Set.range (NonabelianH1.map (ContinuousMonoidHom.id G) q hE.compatible_right) := by
  induction x using NonabelianH1.induction_on with
  | mk c =>
    let b : C(G, B) := s.comp ⟨c, c.continuous⟩
    have hb (g : G) : q (b g) = c g := hs (c g)
    rw [hE.centralObstruction_mk hcent s hs c hb,
      H2pi_eq_zero_iff_exists_cocycle_lift hE.isEmbedding hE.mulExact hE.map_smul_left hcent
        b.continuous hb (hE.apply_liftDefect hcent hb)]
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨NonabelianH1.mk d, by
        rw [NonabelianH1.map_mk]
        exact congrArg NonabelianH1.mk (Cocycle.ext fun g ↦ by
          rw [Cocycle.map_apply, ContinuousMonoidHom.coe_id, id_eq]
          exact hd g)⟩
    · rintro ⟨y, hy⟩
      obtain ⟨d, rfl⟩ := NonabelianH1.mk_surjective y
      rw [NonabelianH1.map_mk] at hy
      obtain ⟨a, ha⟩ := NonabelianH1.mk_eq_mk_iff.1 hy
      obtain ⟨u, hu⟩ := hE.surjective a
      have hu' : q.toMonoidHom u = a := hu
      have hq (g : G) : q.toMonoidHom (g • u) = g • q.toMonoidHom u := hE.map_smul_right g u
      refine ⟨d.twist u, fun g ↦ ?_⟩
      rw [Cocycle.twist_apply, map_mul, map_mul, map_inv, hq, hu', ha g,
        Cocycle.map_apply, ContinuousMonoidHom.coe_id, id_eq]
      rfl

/-- The obstruction sends the neutral class to zero. -/
@[simp]
theorem centralObstruction_one : hE.centralObstruction hcent s hs 1 = 0 :=
  (hE.centralObstruction_eq_zero_iff hcent s hs 1).2
    ⟨1, NonabelianH1.map_one _ _ _⟩

section Naturality

variable {N B' C' : Type*}
  [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [DistribMulAction G N]
  [ContinuousSMul G N]
  [Group B'] [TopologicalSpace B'] [IsTopologicalGroup B'] [MulDistribMulAction G B']
  [ContinuousSMul G B']
  [Group C'] [TopologicalSpace C'] [MulDistribMulAction G C']
  {i' : Multiplicative N →ₜ* B'} {q' : B' →ₜ* C'} (hE' : IsGroupExtension G i' q')
  (hcent' : (i' : Multiplicative N →* B').range ≤ Subgroup.center B')
  (s' : C(C', B')) (hs' : Function.RightInverse s' q')

/-- The central obstruction commutes with a morphism of extensions. The middle homomorphism
can send continuous lifts to continuous lifts even when the chosen sections do not commute. -/
theorem centralObstruction_natural
    (f : M →+[G] N) (hf : Continuous f) (v : B →ₜ* B') (w : C →ₜ* C')
    (hv : ∀ (g : G) (b : B), v (g • b) = g • v b)
    (hw : ∀ (g : G) (c : C), w (ContinuousMonoidHom.id G g • c) = g • w c)
    (hi : ∀ m : M, v (i (ofAdd m)) = i' (ofAdd (f m)))
    (hq : ∀ b : B, q' (v b) = w (q b)) (x : NonabelianH1 G C) :
    ContCohomology.explicitCoeff2 G M f hf (hE.centralObstruction hcent s hs x) =
      hE'.centralObstruction hcent' s' hs'
        (NonabelianH1.map (ContinuousMonoidHom.id G) w hw x) := by
  induction x using NonabelianH1.induction_on with
  | mk c =>
    let b : C(G, B) := s.comp ⟨c, c.continuous⟩
    let b' : C(G, B') := ⟨fun g ↦ v (b g), v.continuous.comp b.continuous⟩
    have hb (g : G) : q (b g) = c g := hs (c g)
    have hb' (g : G) : q' (b' g) = c.map (ContinuousMonoidHom.id G) w hw g := by
      rw [Cocycle.map_apply, ContinuousMonoidHom.coe_id, id_eq, ← hb]
      exact hq (b g)
    rw [NonabelianH1.map_mk, hE.centralObstruction_mk hcent s hs c hb,
      hE'.centralObstruction_mk hcent' s' hs' _ hb', ContCohomology.explicitCoeff2_mk]
    refine congrArg (ContCohomology.H2pi G N) (Subtype.ext (funext ?_))
    rintro ⟨g, k⟩
    apply ofAdd.injective
    apply hE'.isEmbedding.injective
    -- The coefficient map uses the identity source map in its equivariance proof.
    erw [ContCohomology.cocyclesMap2_apply]
    simp only [ContinuousMonoidHom.coe_id, id_eq]
    have hi' (m : M) : v (i (ofAdd m)) = i' (ofAdd ((f : M →+ N) m)) := hi m
    rw [← hi', hE.apply_liftDefect hcent hb, hE'.apply_liftDefect hcent' hb']
    exact map_defect v.toMonoidHom hv b (g, k)

end Naturality

end Obstruction

end IsGroupExtension

end TauCeti.NonabelianH1
