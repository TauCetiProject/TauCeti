/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.RepresentationTheory.Continuous.LpKoopman.RightTranslation
public import TauCeti.RepresentationTheory.Continuous.Unitary.CentralCharacter
public import TauCeti.MeasureTheory.Function.EquivariantL2.Maps
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.RepresentationTheory.Continuous.Unitary.Borel

/-!
# Right translation on square integrable equivariant functions

Let a group `H` act on a measurable space `X`, let `ω` be a unitary character of `H`, and let a
group `G` act on `X` on the right, commuting with `H` and preserving a measure `ρ` on `H \ X`. Then
`G` acts on the inner product space `L²(H \ X, ω; ρ)` of square integrable functions that transform
under `ω`, by `(R(g) f) x = f (x g)`. This representation is unitary.

It is strongly continuous if `H` is a closed subgroup of a second countable locally compact group
`X = G` and `ρ` is finite on compact sets. More generally this holds for a Baire topological
group `G` that acts jointly measurably on `X`, if `ρ` is the image of a separable s-finite measure
on `X`. The proof is by measurability: the matrix coefficients are
integrals over `X` of jointly measurable functions, hence measurable, and a unitary representation
of a Baire group on a separable Hilbert space with measurable matrix coefficients is strongly
continuous. It suffices to consider functions with values in a separable Hilbert space, as a
strongly measurable function has separable range. The integral is taken over `X` and not over
`H \ X`, because joint measurability on `G × (H \ X)` is not available for the quotient
σ-algebra.

For `X = G`, an element of `H` that is central in `G` acts by the value of `ω` at it, so `ω`
prescribes the central character. For the trivial character the representation is the right
translation representation `TauCeti.lpRightTranslation` on `L²(H \ X, ρ)`.

## Main definitions

* `TauCeti.EquivariantL2.rightTranslation`: the right translation representation.

## Main results

* `TauCeti.EquivariantL2.isUnitary_rightTranslation`: it is unitary.
* `TauCeti.EquivariantL2.continuous_rightTranslation_apply`,
  `TauCeti.EquivariantL2.continuous_rightTranslation_apply_of_isClosed`: it is strongly continuous.
* `TauCeti.EquivariantL2.rightTranslation_apply_of_mem_center`: the central character.
* `TauCeti.EquivariantL2.equivLp_rightTranslation`: the case of the trivial character.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, 1995, §6.1.
-/

public noncomputable section

open MeasureTheory MulAction MulOpposite TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {𝕜 G H X E : Type*} [RCLike 𝕜] [Group H] [MulAction H X] [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {ω : H →* unitary 𝕜}
  {ρ : Measure (orbitRel.Quotient H X)} {f : X → E}

/-- Translation by an element of a group `L` that commutes with `H` and preserves the measure on the
orbit space preserves the functions that are square integrable modulo `H` with character `ω`. -/
theorem IsEquivariantL2.comp_smul {L : Type*} [Group L] [MulAction L X] [SMulCommClass L H X]
    [MeasurableConstSMul L X] [SMulInvariantMeasure L (orbitRel.Quotient H X) ρ]
    (hf : IsEquivariantL2 ω ρ f) (l : L) : IsEquivariantL2 ω ρ fun x ↦ f (l • x) where
  stronglyMeasurable := hf.stronglyMeasurable.comp_measurable (measurable_const_smul l)
  map_smul h x := by rw [smul_comm, hf.map_smul]
  memLp_norm := by
    have h := MulAction.apply_smul_out_of_smul_invariant (F := fun x ↦ ‖f x‖) hf.norm_map_smul l
    simpa only [h, Function.comp_def] using
      hf.memLp_norm.comp_measurePreserving (measurePreserving_smul l ρ)

namespace EquivariantL2

variable [Group G] [MulAction Gᵐᵒᵖ X] [SMulCommClass Gᵐᵒᵖ H X]
  [MeasurableConstSMul Gᵐᵒᵖ X] [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H X) ρ]

/-- Right translation by one element, as a linear isometry. -/
private def translate (ω : H →* unitary 𝕜) (g : Gᵐᵒᵖ) :
    EquivariantL2 ω ρ E →ₗᵢ[𝕜] EquivariantL2 ω ρ E :=
  liftIsometry (fun _ hf ↦ (hf.comp_smul g).toEquivariantL2)
    (fun _ _ hf hg ↦ toEquivariantL2_add (hf.comp_smul g) (hg.comp_smul g))
    (fun c _ hf ↦ toEquivariantL2_const_smul (hf.comp_smul g) c) fun f hf ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toEquivariantL2,
        norm_sq_toEquivariantL2]
      exact integral_smul_out_eq_self ρ (f := fun x ↦ ‖f x‖ ^ 2)
        (fun h x ↦ by rw [hf.norm_map_smul]) g

@[simp]
private theorem translate_toEquivariantL2 (g : Gᵐᵒᵖ) (hf : IsEquivariantL2 ω ρ f) :
    translate ω g hf.toEquivariantL2 = (hf.comp_smul g).toEquivariantL2 :=
  liftIsometry_toEquivariantL2 _ _ _ _ hf

variable (G E ω ρ) in
/-- **The right translation representation** of `G` on `L²(H \ X, ω; ρ)`, for a right action of `G`
on `X` that commutes with `H` and preserves the measure `ρ` on `H \ X`: the element `g` sends the
class of `f` to the class of `x ↦ f (op g • x)`. For a subgroup `H` of `X = G` this is
`x ↦ f (x * g)`. -/
def rightTranslation : ContRepresentation 𝕜 G (EquivariantL2 ω ρ E) :=
  .ofMonoidHom
    { toFun g := (translate ω (op g)).toContinuousLinearMap
      map_one' := by
        ext u
        induction u using induction_on with
        | h f hf => simp
      map_mul' g k := by
        ext u
        induction u using induction_on with
        | h f hf => simp [mul_smul] }

private theorem rightTranslation_apply (g : G) (u : EquivariantL2 ω ρ E) :
    rightTranslation G E ω ρ g u = translate ω (op g) u :=
  (rfl)

/-- Right translation by `g` sends the class of `f` to the class of `x ↦ f (op g • x)`. -/
@[simp]
theorem rightTranslation_toEquivariantL2 (g : G) (hf : IsEquivariantL2 ω ρ f) :
    rightTranslation G E ω ρ g hf.toEquivariantL2 = (hf.comp_smul (op g)).toEquivariantL2 := by
  rw [rightTranslation_apply, translate_toEquivariantL2]

/-- **Right translation is unitary.** -/
theorem isUnitary_rightTranslation : (rightTranslation G E ω ρ).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).2 fun g u ↦ by
    rw [rightTranslation_apply, LinearIsometry.norm_map]

/-- For the trivial character, the identification with `L²(H \ X, ρ; E)` commutes with right
translation. -/
theorem equivLp_rightTranslation (g : G) (u : EquivariantL2 (1 : H →* unitary 𝕜) ρ E) :
    equivLp ρ (rightTranslation G E 1 ρ g u) = lpRightTranslation G 𝕜 E 2 ρ g (equivLp ρ u) := by
  induction u using induction_on with
  | h f hf =>
    simp only [rightTranslation_toEquivariantL2, equivLp_toEquivariantL2]
    refine Lp.ext ?_
    filter_upwards [(hf.comp_smul (op g)).memLp_out.coeFn_toLp,
      coeFn_lpRightTranslation (𝕜 := 𝕜) g hf.memLp_out.toLp,
      (measurePreserving_smul (op g) ρ).quasiMeasurePreserving.ae hf.memLp_out.coeFn_toLp]
      with q h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    exact MulAction.apply_smul_out_of_smul_invariant
      (fun h x ↦ by simpa using hf.map_smul h x) (op g) q

/-! ### Strong continuity -/

section Continuity

variable {m : Measure X} (hm : MeasurePreserving (Quotient.mk (orbitRel H X)) m ρ)

include hm in
/-- The matrix coefficients of right translation are measurable, if `ρ` is the image of an s-finite
measure on `X` and the action is jointly measurable. -/
theorem measurable_inner_rightTranslation [SFinite m] [MeasurableSpace G]
    [MeasurableSMul₂ Gᵐᵒᵖ X] (u v : EquivariantL2 ω ρ E) :
    Measurable fun g ↦ ⟪u, rightTranslation G E ω ρ g v⟫_𝕜 := by
  induction u using induction_on with | h k hk => ?_
  induction v using induction_on with | h f hf => ?_
  have hF : StronglyMeasurable fun p : G × X ↦ ⟪k p.2, f (op p.1 • p.2)⟫_𝕜 :=
    (hk.stronglyMeasurable.comp_measurable measurable_snd).inner
      (hf.stronglyMeasurable.comp_measurable
        ((measurable_mul_op.comp measurable_fst).smul measurable_snd))
  convert (hF.integral_prod_right' (ν := m)).measurable using 2 with g
  rw [← (toLp hm).inner_map_map, rightTranslation_toEquivariantL2, toLp_toEquivariantL2,
    toLp_toEquivariantL2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hk.memLp hm).coeFn_toLp, ((hf.comp_smul (op g)).memLp hm).coeFn_toLp]
    with x h₁ h₂
  rw [h₁, h₂]

variable [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]

include hm in
/-- **Strong continuity.** Let a Baire topological group `G` act on `X` on the right, jointly
measurably, and let `ρ` be the image of an s-finite separable measure on `X`. Then the orbit maps
`g ↦ R(g) u` of right translation on `L²(H \ X, ω; ρ)` are continuous. No continuity or
measurability of `ω` is needed. -/
theorem continuous_rightTranslation_apply [SFinite m] [IsSeparable m] [MeasurableSpace G]
    [BorelSpace G] [MeasurableSMul₂ Gᵐᵒᵖ X] (u : EquivariantL2 ω ρ E) :
    Continuous fun g ↦ rightTranslation G E ω ρ g u := by
  induction u using induction_on with | h f hf => ?_
  -- The function `f` has separable range. So it is the composite of a function `f'` with values in
  -- a separable Hilbert space `F`, contained in the completion of `E`.
  let F : Submodule 𝕜 (UniformSpace.Completion E) :=
    (Submodule.span 𝕜 (Set.range fun x ↦ (f x : UniformSpace.Completion E))).topologicalClosure
  have : CompleteSpace F := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : SeparableSpace F := by
    have h : TopologicalSpace.IsSeparable
        (Set.range fun x ↦ (f x : UniformSpace.Completion E)) :=
      ((UniformSpace.Completion.continuous_coe E).comp_stronglyMeasurable
        hf.stronglyMeasurable).isSeparable_range
    exact (h.span (R := 𝕜)).closure.separableSpace
  let f' (x : X) : F := ⟨f x, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)⟩
  have hf' : IsEquivariantL2 ω ρ f' :=
    { stronglyMeasurable := (Embedding.comp_stronglyMeasurable_iff .subtypeVal).1 <|
        (UniformSpace.Completion.continuous_coe E).comp_stronglyMeasurable hf.stronglyMeasurable
      map_smul h x := Subtype.ext <| by
        simp only [f', hf.map_smul, UniformSpace.Completion.coe_smul, Submodule.coe_smul]
      memLp_norm := by
        simpa only [f', ← Submodule.norm_coe, UniformSpace.Completion.norm_coe] using
          hf.memLp_norm }
  have : SeparableSpace (EquivariantL2 ω ρ F) := separableSpace hm
  have hc : Continuous fun g ↦ rightTranslation G F ω ρ g hf'.toEquivariantL2 :=
    isUnitary_rightTranslation.continuous_apply_of_measurable_inner
      (measurable_inner_rightTranslation hm) _
  -- The orbit maps of the classes of `f` and `f'` have the same distances between their values.
  have hd (g k : G) : ‖rightTranslation G E ω ρ g hf.toEquivariantL2 -
      rightTranslation G E ω ρ k hf.toEquivariantL2‖ =
      ‖rightTranslation G F ω ρ g hf'.toEquivariantL2 -
        rightTranslation G F ω ρ k hf'.toEquivariantL2‖ := by
    simp only [rightTranslation_toEquivariantL2, ← toEquivariantL2_sub]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toEquivariantL2,
      norm_sq_toEquivariantL2]
    simp only [Pi.sub_apply, f', ← Submodule.norm_coe, Submodule.coe_sub,
      ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
  refine continuous_iff_continuousAt.2 fun k ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  simpa only [hd] using tendsto_iff_norm_sub_tendsto_zero.1 (hc.tendsto k)

end Continuity

/-! ### Subgroups of a group -/

section Subgroup

variable {H : Subgroup G} {ω : H →* unitary 𝕜} [MeasurableSpace G]
  {ρ : Measure (orbitRel.Quotient H G)} [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ]

/-- **The central character**: an element `z` of `H` that is central in `G` acts on
`L²(H \ G, ω; ρ)` by the scalar `ω z`. -/
theorem rightTranslation_apply_of_mem_center [MeasurableMul G] (z : H)
    (hz : (z : G) ∈ Subgroup.center G) (u : EquivariantL2 ω ρ E) :
    rightTranslation G E ω ρ z u = (ω z : 𝕜) • u := by
  induction u using induction_on with
  | h f hf =>
    rw [rightTranslation_toEquivariantL2, ← toEquivariantL2_const_smul]
    have h (x : G) : f (op (z : G) • x) = (ω z : 𝕜) • f x := by
      rw [op_smul_eq_mul, Subgroup.mem_center_iff.1 hz, ← hf.map_smul, Subgroup.smul_def,
        smul_eq_mul]
    simp only [h]

/-- A subgroup of `H` that is central in `G` acts on `L²(H \ G, ω; ρ)` through a unitary
character, the restriction of `ω`. -/
theorem hasUnitaryCentralCharacter_rightTranslation [MeasurableMul G] {Z : Subgroup G}
    (hZH : Z ≤ H) (hZ : Z ≤ Subgroup.center G) :
    (rightTranslation G E ω ρ).HasUnitaryCentralCharacter Z :=
  ContRepresentation.hasUnitaryCentralCharacter_iff.2 ⟨ω.comp (Subgroup.inclusion hZH), fun z ↦
    rightTranslation_apply_of_mem_center (Subgroup.inclusion hZH z) (hZ z.property)⟩

/-- **Strong continuity for closed subgroups.** Let `H` be a closed subgroup of a second countable
locally compact Hausdorff group `G`, and let `ρ` be a right invariant measure on `H \ G` that is
finite on compact sets. Then right translation on `L²(H \ G, ω; ρ)` is strongly continuous. -/
theorem continuous_rightTranslation_apply_of_isClosed [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace G]
    [IsClosed (H : Set G)] [IsFiniteMeasureOnCompacts ρ] (u : EquivariantL2 ω ρ E) :
    Continuous fun g ↦ rightTranslation G E ω ρ g u := by
  have : LocallyCompactSpace H := IsClosed.locallyCompactSpace (s := (H : Set G)) inferInstance
  let ν : Measure H := (Measure.haar : Measure H).inv
  have : HasOrbitCutoff ν G := Subgroup.hasOrbitCutoff_of_isClosed ν
  have hm := Measure.measurePreserving_quotient_mk_quotientMeasure ν (ν.orbitUnfold ρ)
  rw [Measure.quotientMeasure_orbitUnfold] at hm
  have : SFinite (ν.cutoffMeasure (ν.orbitUnfold ρ)) := by
    rw [Measure.cutoffMeasure_def]
    infer_instance
  exact continuous_rightTranslation_apply hm u

end Subgroup

end EquivariantL2

end TauCeti
