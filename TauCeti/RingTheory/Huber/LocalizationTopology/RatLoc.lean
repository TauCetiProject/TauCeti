/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.AdicHom.Localization
public import TauCeti.RingTheory.Huber.LocalizationTopology.Plus
public import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction
public import Mathlib.Topology.Algebra.Algebra

/-!
# The completed rational localisation `A⟨T/s⟩` as a type

For a pair of definition `P` of a topological ring `A`, a finite set of numerators `T` and a
denominator `s` satisfying the standing hypothesis `HasDenominatorPower`, the completed rational
localisation `A⟨T/s⟩` is the separated completion of `A[1/s]` for the localisation topology
(`TauCeti.Huber.PairOfDefinition.completionLocalization`). The uniformity on `A[1/s]` is not an
instance, so every statement about this completion has to name it, together with the uniform group
and topological ring structures it carries.

This file fixes the carrier `A[1/s] = Localization.Away s` and names the completion
`TauCeti.Huber.ratLoc P T s hden`, with its uniform, ring, algebra and Huber structures as global
instances. Statements quantifying over all rational localisations of `A`, such as Kedlaya–Liu's
stably pseudocoherent modules, can then mention `A⟨T/s⟩` and modules over it without local
instances. Since `ratLoc` is reducible, the existing API of `UniformSpace.Completion S` at the
localisation uniformity applies to it unchanged; for instance
`TauCeti.Huber.PairOfDefinition.rationalLocalizationPair` is its Huber pair.

## Main definitions

* `TauCeti.Huber.ratLoc P T s hden`: the completed rational localisation `A⟨T/s⟩`.
* `TauCeti.Huber.ratLocCommRing`: its ring structure, that of the completion.
* `TauCeti.Huber.ratLocEquiv`: the isomorphism `A⟨T/s⟩ ≃+* C` given by a ring homomorphism
  `A[1/s] → C` with dense image to a complete Hausdorff topological ring, if the localisation
  topology is induced from `C`.

## Main results

* `TauCeti.Huber.algebraMap_ratLoc`: the structure map `A → A⟨T/s⟩` is
  `TauCeti.Huber.PairOfDefinition.toCompletionLoc`.
* `TauCeti.Huber.continuous_algebraMap_ratLoc`: it is continuous.
* `TauCeti.Huber.isAdicHom_algebraMap_ratLoc`: it is adic.
* `TauCeti.Huber.isUnit_algebraMap_ratLoc`: the denominator `s` becomes a unit in `A⟨T/s⟩`.
* The instances: `A⟨T/s⟩` is a complete Hausdorff uniform topological ring, a topological
  `A`-algebra and a Huber ring, and it is Tate when `A` is.
* `TauCeti.Huber.continuous_ratLocEquiv`, `TauCeti.Huber.continuous_ratLocEquiv_symm`: the
  isomorphism `ratLocEquiv` is a homeomorphism.
* `TauCeti.Huber.map_completedPlusSubring_ratLocEquiv`: it carries the plus ring of `A⟨T/s⟩` onto
  the closure of the image of the integral closure of `A⁺[T/s]`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*, §2.4.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic], §8.1.
-/

public noncomputable section

namespace TauCeti.Huber

open TauCeti.Localization

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (T : Finset A) (s : A)
  (hden : P.HasDenominatorPower T s (Localization.Away s))

/-- The completed rational localisation `A⟨T/s⟩`: the separated completion of `A[1/s]` for the
localisation topology of the pair of definition `P`, with numerators `T` and denominator `s`. -/
abbrev ratLoc : Type _ :=
  @UniformSpace.Completion (Localization.Away s) (P.locUniformSpace T s _ hden)

instance : UniformSpace (ratLoc P T s hden) :=
  @UniformSpace.Completion.uniformSpace _ (P.locUniformSpace T s _ hden)

/-- The ring structure of `A⟨T/s⟩`, that of the completion of `A[1/s]`. -/
abbrev ratLocCommRing : CommRing (ratLoc P T s hden) :=
  letI := P.locUniformSpace T s (Localization.Away s) hden
  haveI := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  haveI := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
  UniformSpace.Completion.commRing (Localization.Away s)

instance : CommRing (ratLoc P T s hden) := ratLocCommRing P T s hden

instance : IsUniformAddGroup (ratLoc P T s hden) :=
  letI := P.locUniformSpace T s (Localization.Away s) hden
  haveI := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  haveI := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
  inferInstanceAs (IsUniformAddGroup (UniformSpace.Completion (Localization.Away s)))

instance : IsTopologicalRing (ratLoc P T s hden) :=
  letI := P.locUniformSpace T s (Localization.Away s) hden
  haveI := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  haveI := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
  inferInstanceAs (IsTopologicalRing (UniformSpace.Completion (Localization.Away s)))

instance : CompleteSpace (ratLoc P T s hden) :=
  @UniformSpace.Completion.completeSpace _ (P.locUniformSpace T s _ hden)

instance : T2Space (ratLoc P T s hden) :=
  letI := P.locUniformSpace T s (Localization.Away s) hden
  inferInstanceAs (T2Space (UniformSpace.Completion (Localization.Away s)))

/-- The `A`-algebra structure of `A⟨T/s⟩`, Mathlib's algebra structure on a completion. Its
structure map is `PairOfDefinition.toCompletionLoc` (`TauCeti.Huber.algebraMap_ratLoc`), and its
scalar action is the one `UniformSpace.Completion` already carries. -/
instance : Algebra A (ratLoc P T s hden) :=
  letI := P.locUniformSpace T s (Localization.Away s) hden
  haveI := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  haveI := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
  haveI : UniformContinuousConstSMul A (Localization.Away s) :=
    uniformContinuousConstSMul_of_continuousConstSMul A _
  inferInstanceAs (Algebra A (UniformSpace.Completion (Localization.Away s)))

instance : IsHuberRing (ratLoc P T s hden) :=
  P.isHuberRing_completion_locTopology T s (Localization.Away s) hden

instance [IsTateRing A] : IsTateRing (ratLoc P T s hden) :=
  P.isTateRing_completion_locTopology_of_isTateRing T s (Localization.Away s) hden

/-- The structure map `A → A⟨T/s⟩` is `PairOfDefinition.toCompletionLoc`. -/
theorem algebraMap_ratLoc :
    algebraMap A (ratLoc P T s hden) = P.toCompletionLoc T s (Localization.Away s) hden := by
  let _ := P.locUniformSpace T s (Localization.Away s) hden
  have _ := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  have _ := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
  have _ : UniformContinuousConstSMul A (Localization.Away s) :=
    uniformContinuousConstSMul_of_continuousConstSMul A _
  ext a
  exact (UniformSpace.Completion.algebraMap_def (Localization.Away s) A a).trans
    (P.toCompletionLoc_apply T s (Localization.Away s) hden a).symm

/-- The structure map `A → A⟨T/s⟩` is continuous. -/
theorem continuous_algebraMap_ratLoc : Continuous (algebraMap A (ratLoc P T s hden)) := by
  rw [algebraMap_ratLoc]
  exact P.continuous_toCompletionLoc T s (Localization.Away s) hden

/-- The structure map `A → A⟨T/s⟩` is adic. -/
instance isAdicHom_algebraMap_ratLoc : IsAdicHom (algebraMap A (ratLoc P T s hden)) := by
  rw [algebraMap_ratLoc]
  exact P.isAdicHom_toCompletionLoc T s (Localization.Away s) hden

instance : ContinuousSMul A (ratLoc P T s hden) :=
  continuousSMul_of_algebraMap A _ (continuous_algebraMap_ratLoc P T s hden)

/-- **The denominator becomes a unit in `A⟨T/s⟩`**: it is already a unit of `A[1/s]`. -/
theorem isUnit_algebraMap_ratLoc : IsUnit (algebraMap A (ratLoc P T s hden) s) := by
  let _ := P.locUniformSpace T s (Localization.Away s) hden
  have _ := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  have _ := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
  rw [algebraMap_ratLoc, PairOfDefinition.toCompletionLoc_apply]
  exact (IsLocalization.Away.algebraMap_isUnit s).map UniformSpace.Completion.coeRingHom

/-! ### Recognising a completed rational localisation -/

section Recognition

variable {P T s hden}

/-- A ring homomorphism inducing the localisation topology also induces the localisation
uniformity. -/
private theorem isUniformInducing_locUniformSpace {C : Type*} [Ring C] [UniformSpace C]
    [IsUniformAddGroup C] {ψ : Localization.Away s →+* C}
    (hψ : @Topology.IsInducing _ _ (P.locTopology T s (Localization.Away s) hden) _ ψ) :
    @IsUniformInducing _ _ (P.locUniformSpace T s (Localization.Away s) hden) _ ψ := by
  let _ := P.locUniformSpace T s (Localization.Away s) hden
  have _ := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  rw [← P.locUniformSpace_toTopologicalSpace] at hψ
  exact AddMonoidHom.isUniformInducing_of_isInducing hψ

variable {C : Type*} [Ring C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [CompleteSpace C] [T2Space C] {ψ : Localization.Away s →+* C}

/-- **Recognition of `A⟨T/s⟩`.** Let `ψ : A[1/s] → C` be a ring homomorphism with dense image to a
complete Hausdorff topological ring, such that the localisation topology is induced from `C`. Then
`ψ` extends to an isomorphism `A⟨T/s⟩ ≃ C`, which is a homeomorphism (`continuous_ratLocEquiv` and
`continuous_ratLocEquiv_symm`). See `PairOfDefinition.isInducing_locTopology_of_preimage_subset`
for a criterion for the hypothesis on the topology. -/
def ratLocEquiv (hψ : @Topology.IsInducing _ _ (P.locTopology T s (Localization.Away s) hden) _ ψ)
    (hd : DenseRange ψ) : ratLoc P T s hden ≃+* C :=
  letI := P.locUniformSpace T s (Localization.Away s) hden
  haveI := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  haveI := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
  ((isUniformInducing_locUniformSpace hψ).completionRingEquiv hd).trans
    (UniformSpace.Completion.completeRingEquivSelf C)

variable (hψ : @Topology.IsInducing _ _ (P.locTopology T s (Localization.Away s) hden) _ ψ)
    (hd : DenseRange ψ)

/-- The isomorphism `A⟨T/s⟩ ≃ C` is a homeomorphism. -/
private theorem isHomeomorph_ratLocEquiv : IsHomeomorph (ratLocEquiv hψ hd) := by
  let _ := P.locUniformSpace T s (Localization.Away s) hden
  have _ := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  have _ := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
  let e := (isUniformInducing_locUniformSpace hψ).completionRingEquiv hd
  have he : IsHomeomorph e := isHomeomorph_iff_isEmbedding_surjective.2
    ⟨((isUniformInducing_locUniformSpace hψ).isUniformInducing_completionRingEquiv hd
      ).isUniformEmbedding.isEmbedding, e.surjective⟩
  rw [ratLocEquiv, RingEquiv.coe_trans, UniformSpace.Completion.coe_completeRingEquivSelf]
  exact (UniformSpace.Completion.UniformCompletion.completeEquivSelf.toHomeomorph.isHomeomorph).comp
    he

/-- The isomorphism `A⟨T/s⟩ ≃ C` extends `ψ`. -/
@[simp]
theorem ratLocEquiv_coe (x : Localization.Away s) :
    letI := P.locUniformSpace T s (Localization.Away s) hden
    ratLocEquiv hψ hd (x : UniformSpace.Completion (Localization.Away s)) = ψ x := by
  let _ := P.locUniformSpace T s (Localization.Away s) hden
  have _ := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  have _ := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
  rw [ratLocEquiv, RingEquiv.trans_apply]
  exact (congrArg _ (IsUniformInducing.completionRingEquiv_coe _ hd x)).trans
    (UniformSpace.Completion.completeRingEquivSelf_coe C _)

/-- The inverse of the isomorphism `A⟨T/s⟩ ≃ C` carries `ψ x` to the image of `x`. -/
@[simp]
theorem ratLocEquiv_symm_apply_coe (x : Localization.Away s) :
    letI := P.locUniformSpace T s (Localization.Away s) hden
    (ratLocEquiv hψ hd).symm (ψ x) = (x : UniformSpace.Completion (Localization.Away s)) :=
  (RingEquiv.symm_apply_eq _).2 (ratLocEquiv_coe hψ hd x).symm

/-- The isomorphism `A⟨T/s⟩ ≃ C` is continuous. -/
@[fun_prop]
theorem continuous_ratLocEquiv : Continuous (ratLocEquiv hψ hd) :=
  (isHomeomorph_ratLocEquiv hψ hd).continuous

/-- The inverse of the isomorphism `A⟨T/s⟩ ≃ C` is continuous. -/
@[fun_prop]
theorem continuous_ratLocEquiv_symm : Continuous (ratLocEquiv hψ hd).symm :=
  (ratLocEquiv hψ hd).toEquiv.continuous_symm_iff.2 (isHomeomorph_ratLocEquiv hψ hd).isOpenMap

/-- The isomorphism `A⟨T/s⟩ ≃ C` is compatible with the maps from `A`. -/
@[simp]
theorem ratLocEquiv_algebraMap (a : A) :
    ratLocEquiv hψ hd (algebraMap A _ a) = ψ (algebraMap A _ a) := by
  rw [algebraMap_ratLoc, PairOfDefinition.toCompletionLoc_apply]
  exact ratLocEquiv_coe hψ hd _

-- Not a `simp` lemma: `ratLocEquiv_symm_apply_coe` already rewrites the left-hand side.
/-- The inverse of the isomorphism `A⟨T/s⟩ ≃ C` is compatible with the maps from `A`. -/
theorem ratLocEquiv_symm_algebraMap (a : A) :
    (ratLocEquiv hψ hd).symm (ψ (algebraMap A _ a)) = algebraMap A _ a :=
  (RingEquiv.symm_apply_eq _).2 (ratLocEquiv_algebraMap hψ hd a).symm

/-- **The plus ring of `A⟨T/s⟩` in terms of `C`.** For a subring `A⁺` of `A`, the isomorphism
`A⟨T/s⟩ ≃ C` carries the plus ring `A_U⁺` of the rational localisation onto the closure of the image
of the integral closure of `A⁺[T/s]`. -/
theorem map_completedPlusSubring_ratLocEquiv (Aplus : Subring A) :
    (P.completedPlusSubring Aplus T s (Localization.Away s) hden).map
        (ratLocEquiv hψ hd : ratLoc P T s hden →+* C) =
      ((integralClosure (Algebra.adjoin Aplus (Set.range fun t : T ↦
        (divBy (t : A) s : Localization.Away s))) (Localization.Away s)).toSubring.map
          ψ).topologicalClosure := by
  let _ := P.locUniformSpace T s (Localization.Away s) hden
  have _ := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  have _ := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
  refine SetLike.coe_injective ?_
  rw [Subring.coe_map, PairOfDefinition.coe_completedPlusSubring, Subring.coe_topologicalClosure,
    Subring.coe_map]
  refine ((isHomeomorph_ratLocEquiv hψ hd).isClosedEmbedding.closure_image_eq _).symm.trans ?_
  rw [Set.image_image]
  exact congrArg closure (Set.image_congr fun x _ ↦ ratLocEquiv_coe hψ hd x)

end Recognition

variable (T' : Finset A) (s' : A) (hden' : P.HasDenominatorPower T' s' (Localization.Away s'))
  (r : A) (hs : s' = s * r) (hT : ∀ t ∈ T, t * r ∈ T')

/-- The restriction to a refining presentation as a continuous algebra homomorphism. -/
def ratLocRestriction : ratLoc P T s hden →A[A] ratLoc P T' s' hden' where
  toRingHom := P.restrictionRingHom _ _ _ hden _ _ _ hden' r hs hT
  commutes' a := by
    rw [algebraMap_ratLoc, algebraMap_ratLoc]
    exact DFunLike.congr_fun
      (P.restrictionRingHom_comp_toCompletionLoc _ _ _ hden _ _ _ hden' r hs hT) a
  cont := P.continuous_restrictionRingHom _ _ _ hden _ _ _ hden' r hs hT

/-- The underlying ring map is the canonical restriction of completed localizations. -/
@[simp]
theorem ratLocRestriction_toRingHom :
    (ratLocRestriction P T s hden T' s' hden' r hs hT : _ →+* _) =
      P.restrictionRingHom _ _ _ hden _ _ _ hden' r hs hT :=
  (rfl)

/-- On the dense localization, restriction is the canonical map inverting the factor `s`. -/
@[simp]
theorem ratLocRestriction_coe (x : Localization.Away s) :
    ratLocRestriction P T s hden T' s' hden' r hs hT x =
      ((IsLocalization.Away.lift s (IsLocalization.Away.isUnit_of_dvd s' ⟨r, hs⟩) x :
        Localization.Away s') : ratLoc P T' s' hden') :=
  P.restrictionRingHom_coe _ _ _ hden _ _ _ hden' r hs hT x

end TauCeti.Huber
