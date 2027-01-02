/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Polish
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Circle.Arc

/-!
# Topology of Pontryagin duals

Multiplication, inversion and natural powers of characters are pointwise: the dual carries
Mathlib's `IsMulApply`, `IsInvApply` and `IsPowApply` instances, so the generic `mul_apply`,
`inv_apply` and `pow_apply` lemmas apply to it. The characters mapping a compact set
into an open subset of the circle form a subbasic open set of the dual
(`PontryaginDual.isOpen_setOfPred_mapsTo`).

The Pontryagin dual of a second-countable locally compact monoid is Polish. For locally compact
abelian groups this ensures that finite Borel measures on the dual are tight and determined by
their Fourier–Stieltjes transforms.

A continuous character of the discrete group `ℤ` is determined by its value at `1`, which may be
any point of the unit circle. This file packages that correspondence as an isomorphism of
topological groups between the unit circle and the Pontryagin dual of `ℤ`. It lets statements
about the dual of `ℤ`, such as Fourier–Stieltjes transforms of measures on it, be read on the
concrete unit circle, where a character becomes the monomial `z ↦ zⁿ`.

For a subgroup of a topological group, `Subgroup.pontryaginAnnihilator` is the kernel
of restriction to that subgroup via Mathlib's `PontryaginDual.map`. The lemma
`Subgroup.mem_pontryaginAnnihilator` characterizes membership by evaluation. Since the half
circle `Circle.centeredArc (π / 2)` contains no nontrivial subgroup of the circle, the
annihilator consists of the characters mapping the subgroup into that arc, so the annihilator of a
compact subgroup is open (`Subgroup.isOpen_pontryaginAnnihilator`).

Precomposition with a normal-subgroup quotient identifies its dual homeomorphically with the
annihilator in the subspace compact-open topology via
`Subgroup.pontryaginDualQuotientEquivAnnihilator`, provided each compact subset of the quotient
is contained in the image of a compact subset of the group. Its forward map is Mathlib's
`PontryaginDual.map`, and its inverse uses Tau Ceti's `ContinuousMonoidHom.quotientLift`.

## Main definitions

* `TauCeti.circleEquivPontryaginDualInt`: the point `z` of the unit circle corresponds to the
  character `n ↦ zⁿ` of `ℤ`.
* `Subgroup.pontryaginDualQuotientEquivAnnihilator`: the dual of a normal quotient identifies
  with its annihilator when compact subsets of the quotient are covered by compact images.

## Main results

* `Subgroup.range_pontryaginDualMap_quotientMk`: quotient precomposition has range the annihilator.
* `Subgroup.isClosedEmbedding_pontryaginDualMap_quotientMk`: the compact-cover condition makes
  quotient precomposition a closed embedding.

## References

* W. Rudin, *Fourier Analysis on Groups*, Interscience (1962), §1.2 (the dual group).
* W. Rudin, *Fourier Analysis on Groups*, Theorem 2.1.2 (quotient duals).
-/

public section

noncomputable section

namespace PontryaginDual

variable {A : Type*} [Monoid A] [TopologicalSpace A]

instance : IsMulApply (PontryaginDual A) :=
  inferInstanceAs (IsMulApply (A →ₜ* Circle))

instance : IsInvApply (PontryaginDual A) :=
  inferInstanceAs (IsInvApply (A →ₜ* Circle))

instance : IsPowApply ℕ (PontryaginDual A) :=
  inferInstanceAs (IsPowApply ℕ (A →ₜ* Circle))

open Filter Set Topology in
/-- The characters mapping a compact set into an open subset of the circle form an open subset
of the Pontryagin dual. This is a subbasic open set of the compact-open topology. -/
theorem isOpen_setOfPred_mapsTo {K : Set A} (hK : IsCompact K) {U : Set Circle}
    (hU : IsOpen U) : IsOpen {χ : PontryaginDual A | MapsTo χ K U} :=
  (ContinuousMap.isOpen_setOfPred_mapsTo hK hU).preimage
    (ContinuousMonoidHom.isInducing_toContinuousMap A Circle).continuous

open Filter Set Topology in
/-- Characters close enough to the trivial character map a given compact set into a given
neighbourhood of `1` in the circle. -/
theorem eventually_mapsTo_of_mem_nhds_one {K : Set A} (hK : IsCompact K) {V : Set Circle}
    (hV : V ∈ 𝓝 1) : ∀ᶠ χ : PontryaginDual A in 𝓝 1, MapsTo χ K V := by
  obtain ⟨W, hWV, hWo, hW1⟩ := mem_nhds_iff.mp hV
  filter_upwards [(isOpen_setOfPred_mapsTo hK hWo).mem_nhds fun _ _ ↦ hW1] with χ hχ
  exact hχ.mono_right hWV

end PontryaginDual

namespace TauCeti

/-- The Pontryagin dual of a second-countable locally compact monoid is Polish. -/
instance instPolishSpacePontryaginDual {A : Type*} [Monoid A] [TopologicalSpace A]
    [LocallyCompactSpace A] [SecondCountableTopology A] : PolishSpace (PontryaginDual A) :=
  inferInstanceAs (PolishSpace (A →ₜ* Circle))

/-- The unit circle is the Pontryagin dual of `ℤ`: the point `z` corresponds to the character
`n ↦ zⁿ`, and a character corresponds to its value at `1`. -/
def circleEquivPontryaginDualInt : Circle ≃ₜ* PontryaginDual (Multiplicative ℤ) where
  toFun z := (⟨zpowersHom Circle z, continuous_of_discreteTopology⟩ : Multiplicative ℤ →ₜ* Circle)
  invFun χ := χ (Multiplicative.ofAdd 1)
  left_inv z := zpow_one z
  right_inv χ := PontryaginDual.ext fun n ↦
    DFunLike.congr_fun ((zpowersHom Circle).apply_symm_apply χ.toMonoidHom) n
  map_mul' z w := PontryaginDual.ext fun n ↦ mul_zpow z w n.toAdd
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    continuous_prod_of_discrete_right.mpr fun n ↦ continuous_zpow n.toAdd
  continuous_invFun :=
    continuous_eval_const (F := Multiplicative ℤ →ₜ* Circle) (Multiplicative.ofAdd 1)

/-- The character attached to `z` sends `n` to `zⁿ`. -/
@[simp]
theorem circleEquivPontryaginDualInt_apply_apply (z : Circle) (n : Multiplicative ℤ) :
    circleEquivPontryaginDualInt z n = z ^ n.toAdd :=
  (rfl)

/-- The point of the circle attached to a character of `ℤ` is its value at `1`. -/
@[simp]
theorem circleEquivPontryaginDualInt_symm_apply (χ : PontryaginDual (Multiplicative ℤ)) :
    circleEquivPontryaginDualInt.symm χ = χ (Multiplicative.ofAdd 1) :=
  (rfl)

end TauCeti

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The characters of the ambient group that are trivial on a subgroup. -/
def pontryaginAnnihilator (H : Subgroup G) : Subgroup (PontryaginDual G) :=
  (PontryaginDual.map (TauCeti.ContinuousMonoidHom.subgroupSubtype H)).ker

/-- The annihilator is the kernel of restriction to the subgroup. -/
theorem pontryaginAnnihilator_eq_ker (H : Subgroup G) :
    H.pontryaginAnnihilator =
      (PontryaginDual.map (TauCeti.ContinuousMonoidHom.subgroupSubtype H)).ker := (rfl)

/-- Membership in the annihilator means that every element of the subgroup has value one. -/
@[simp]
theorem mem_pontryaginAnnihilator {H : Subgroup G} {χ : PontryaginDual G} :
    χ ∈ H.pontryaginAnnihilator ↔ ∀ x ∈ H, χ x = 1 := by
  rw [pontryaginAnnihilator_eq_ker, MonoidHom.mem_ker]
  constructor
  · intro h x hx
    simpa using DFunLike.congr_fun h (⟨x, hx⟩ : H)
  · intro h
    apply PontryaginDual.ext
    intro x
    simpa using h x x.property

/-- The annihilator of the whole group consists of the trivial character. -/
@[simp]
theorem pontryaginAnnihilator_top :
    (⊤ : Subgroup G).pontryaginAnnihilator = ⊥ := by
  ext χ
  simp only [mem_pontryaginAnnihilator, mem_top, true_implies, mem_bot]
  exact ⟨fun h ↦ PontryaginDual.ext fun x ↦ h x, fun h x ↦ by simp [h]⟩

/-- Every character annihilates the trivial subgroup. -/
@[simp]
theorem pontryaginAnnihilator_bot :
    (⊥ : Subgroup G).pontryaginAnnihilator = ⊤ := by
  ext χ
  simp [mem_pontryaginAnnihilator]

/-- A larger subgroup has a smaller annihilator. -/
theorem pontryaginAnnihilator_anti :
    Antitone (pontryaginAnnihilator : Subgroup G → Subgroup (PontryaginDual G)) :=
  fun _ _ h _ hχ ↦ mem_pontryaginAnnihilator.2 fun x hx ↦ mem_pontryaginAnnihilator.1 hχ x (h hx)

/-- A character belongs to the annihilator exactly when its kernel contains the subgroup. -/
theorem mem_pontryaginAnnihilator_iff_le_ker {H : Subgroup G} {χ : PontryaginDual G} :
    χ ∈ H.pontryaginAnnihilator ↔ H ≤ (χ : G →* Circle).ker := by
  rw [mem_pontryaginAnnihilator]
  constructor
  · intro h x hx
    exact MonoidHom.mem_ker.mpr (h x hx)
  · intro h x hx
    exact MonoidHom.mem_ker.mp (h hx)

/-- The annihilator of the subgroup generated by a family is the intersection of the
annihilators. -/
theorem pontryaginAnnihilator_iSup {ι : Sort*} (H : ι → Subgroup G) :
    (⨆ i, H i).pontryaginAnnihilator = ⨅ i, (H i).pontryaginAnnihilator := by
  ext χ
  simp only [mem_iInf, mem_pontryaginAnnihilator_iff_le_ker, iSup_le_iff]

/-- The annihilators of a family of subgroups generating the group have trivial intersection. -/
theorem iInf_pontryaginAnnihilator_eq_bot {ι : Sort*} {H : ι → Subgroup G}
    (hSup : ⨆ i, H i = ⊤) : ⨅ i, (H i).pontryaginAnnihilator = ⊥ := by
  rw [← pontryaginAnnihilator_iSup, hSup, pontryaginAnnihilator_top]

open Set in
/-- A character is trivial on a subgroup exactly when it maps the subgroup into the half
circle, since that arc contains no nontrivial subgroup of the circle. -/
theorem coe_pontryaginAnnihilator_eq_setOf_mapsTo (H : Subgroup G) :
    (H.pontryaginAnnihilator : Set (PontryaginDual G)) =
      {χ : PontryaginDual G | MapsTo χ (H : Set G) (Circle.centeredArc (Real.pi / 2))} := by
  ext χ
  simp only [SetLike.mem_coe, mem_pontryaginAnnihilator, mem_ofPred_eq]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [h x hx]
    exact Circle.one_mem_centeredArc (by positivity)
  · refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
    rw [← map_pow]
    exact h (H.pow_mem hx n)

/-- The annihilator of a compact subgroup is open in the Pontryagin dual. -/
theorem isOpen_pontryaginAnnihilator {H : Subgroup G} (hH : IsCompact (H : Set G)) :
    IsOpen (H.pontryaginAnnihilator : Set (PontryaginDual G)) := by
  rw [coe_pontryaginAnnihilator_eq_setOf_mapsTo]
  exact PontryaginDual.isOpen_setOfPred_mapsTo hH (Circle.isOpen_centeredArc _)

/-- The annihilator of any subgroup is closed in the Pontryagin dual. -/
theorem isClosed_pontryaginAnnihilator (H : Subgroup G) :
    IsClosed (H.pontryaginAnnihilator : Set (PontryaginDual G)) := by
  rw [pontryaginAnnihilator_eq_ker]
  exact (PontryaginDual.map (TauCeti.ContinuousMonoidHom.subgroupSubtype H)).isClosed_ker

/-- Name the definitional carrier conversion once, before transporting subgroup predicates. -/
private def characterCarrierEquiv : (G →ₜ* Circle) ≃ PontryaginDual G :=
  Equiv.cast (by rfl)

section Quotient

variable (H : Subgroup G)

variable [H.Normal]

/-- The native quotient homomorphism equivalence with the dual carrier made explicit. -/
private def quotientCharacterEquiv : PontryaginDual (G ⧸ H) ≃ H.pontryaginAnnihilator :=
  (quotientContinuousMonoidHomEquiv (H := Circle) H).trans
    (characterCarrierEquiv.subtypeEquiv
      (p := fun f : G →ₜ* Circle ↦ H ≤ (f : G →* Circle).ker)
      (q := fun f : PontryaginDual G ↦ f ∈ H.pontryaginAnnihilator) fun f ↦ by
        exact (mem_pontryaginAnnihilator_iff_le_ker
          (H := H) (χ := characterCarrierEquiv f)).symm)

private theorem quotientCharacterEquiv_coe (χ : PontryaginDual (G ⧸ H)) :
    (quotientCharacterEquiv H χ : PontryaginDual G) =
      PontryaginDual.map (QuotientTopGroup.mk H) χ := by
  calc
    (quotientCharacterEquiv H χ : PontryaginDual G) =
        characterCarrierEquiv (quotientContinuousMonoidHomEquiv H χ).val := by
      -- The cast changes the carrier name and subtypeEquiv changes only the predicate proof.
      rfl
    _ = characterCarrierEquiv (χ.comp (QuotientTopGroup.mk H)) :=
      congrArg characterCarrierEquiv
        (quotientContinuousMonoidHomEquiv_apply_coe H χ)
    _ = PontryaginDual.map (QuotientTopGroup.mk H) χ := by
      apply PontryaginDual.ext
      intro x
      rw [PontryaginDual.map_apply]
      exact congrFun (ContinuousMonoidHom.coe_comp χ (QuotientTopGroup.mk H)) x

private theorem quotientCharacterEquiv_symm_transport (χ : H.pontryaginAnnihilator) :
    (quotientCharacterEquiv H).symm χ = (quotientContinuousMonoidHomEquiv H).symm
      ⟨χ.val, (mem_pontryaginAnnihilator_iff_le_ker (H := H)).mp χ.property⟩ := by
  -- Inverting the cast and subtype transport preserves the character and replaces its witness.
  rfl

private theorem quotientCharacterEquiv_symm (χ : H.pontryaginAnnihilator) :
    (quotientCharacterEquiv H).symm χ = ContinuousMonoidHom.quotientLift χ.val H
      ((mem_pontryaginAnnihilator_iff_le_ker (H := H)).mp χ.property) := by
  rw [quotientCharacterEquiv_symm_transport]
  exact quotientContinuousMonoidHomEquiv_symm_apply H _

private theorem quotientCharacterEquiv_symm_apply_mk (χ : H.pontryaginAnnihilator) (x : G) :
    (quotientCharacterEquiv H).symm χ (x : G ⧸ H) = χ.val x := by
  rw [quotientCharacterEquiv_symm]
  exact ContinuousMonoidHom.quotientLift_mk _ H _ x

open Set Filter Topology in
private theorem continuous_quotientCharacterEquiv_symm_of_compactLifts
    (hcompact : ∀ K : Set (G ⧸ H), IsCompact K →
      ∃ L : Set G, IsCompact L ∧ K ⊆ QuotientGroup.mk '' L) :
    Continuous (quotientCharacterEquiv H).symm := by
  apply (ContinuousMonoidHom.isInducing_toContinuousMap (G ⧸ H) Circle).continuous_iff.mpr
  apply continuous_iff_continuousAt.mpr
  intro χ
  apply ContinuousMap.tendsto_nhds_compactOpen.mpr
  intro K hK U hU hχ
  -- The compact-open hypothesis already elaborates to evaluation of the lifted character.
  obtain ⟨L, hL, hcover⟩ := hcompact K hK
  let ψ := (quotientCharacterEquiv H).symm χ
  let M := L ∩ χ.val ⁻¹' (ψ '' K)
  have hM : IsCompact M :=
    hL.inter_right ((hK.image ψ.continuous).isClosed.preimage χ.val.continuous)
  have hχM : MapsTo χ.val M U := fun x hx ↦ by
    obtain ⟨q, hq, heq⟩ := hx.2
    exact heq ▸ hχ hq
  have hnear := ((PontryaginDual.isOpen_setOfPred_mapsTo hM hU).preimage
    continuous_subtypeVal).mem_nhds hχM
  filter_upwards [hnear] with χ' hχ'
  intro q hq
  obtain ⟨x, hxL, rfl⟩ := hcover hq
  have hxM : x ∈ M := ⟨hxL, ⟨QuotientGroup.mk x, hq,
    quotientCharacterEquiv_symm_apply_mk H χ x⟩⟩
  exact (quotientCharacterEquiv_symm_apply_mk H χ' x).symm ▸ hχ' hxM

/-- Precomposition identifies quotient characters homeomorphically with characters trivial on
the normal subgroup, when each compact quotient set is contained in the image of a compact
subset of the group. The compact image may contain additional quotient points. -/
def pontryaginDualQuotientEquivAnnihilator
    (hcompact : ∀ K : Set (G ⧸ H), IsCompact K →
      ∃ L : Set G, IsCompact L ∧ K ⊆ QuotientGroup.mk '' L) :
    PontryaginDual (G ⧸ H) ≃ₜ* H.pontryaginAnnihilator :=
  { quotientCharacterEquiv H with
    map_mul' := fun χ ψ ↦ by
      apply Subtype.ext
      -- Express the inherited Equiv.toFun fields as bundled applications before rewriting.
      change (quotientCharacterEquiv H (χ * ψ) : PontryaginDual G) =
        (↑(quotientCharacterEquiv H χ * quotientCharacterEquiv H ψ) : PontryaginDual G)
      simp only [Subgroup.coe_mul, quotientCharacterEquiv_coe, map_mul]
    continuous_toFun :=
      ((PontryaginDual.map (QuotientTopGroup.mk H)).continuous.subtype_mk
        (fun χ ↦ (quotientCharacterEquiv_coe H χ) ▸
          (quotientCharacterEquiv H χ).property)).congr
            fun χ ↦ Subtype.ext (quotientCharacterEquiv_coe H χ).symm
    continuous_invFun := continuous_quotientCharacterEquiv_symm_of_compactLifts H hcompact }

private theorem pontryaginDualQuotientEquivAnnihilator_symm_coe
    (hcompact : ∀ K : Set (G ⧸ H), IsCompact K →
      ∃ L : Set G, IsCompact L ∧ K ⊆ QuotientGroup.mk '' L) :
    ⇑(H.pontryaginDualQuotientEquivAnnihilator hcompact).symm =
      (quotientCharacterEquiv H).symm := by
  -- Adding multiplication and topology fields preserves the underlying inverse function.
  rfl

/-- Applying the quotient-dual equivalence and coercing to the ambient dual is precomposition
with the quotient projection. -/
@[simp]
theorem coe_pontryaginDualQuotientEquivAnnihilator_apply
    (hcompact : ∀ K : Set (G ⧸ H), IsCompact K →
      ∃ L : Set G, IsCompact L ∧ K ⊆ QuotientGroup.mk '' L)
    (χ : PontryaginDual (G ⧸ H)) :
    (H.pontryaginDualQuotientEquivAnnihilator hcompact χ : PontryaginDual G) =
      PontryaginDual.map (QuotientTopGroup.mk H) χ := by
  exact quotientCharacterEquiv_coe H χ

/-- A lifted quotient character evaluates on a coset by evaluating on its representative. -/
@[simp]
theorem pontryaginDualQuotientEquivAnnihilator_symm_apply_mk
    (hcompact : ∀ K : Set (G ⧸ H), IsCompact K →
      ∃ L : Set G, IsCompact L ∧ K ⊆ QuotientGroup.mk '' L)
    (χ : H.pontryaginAnnihilator) (x : G) :
    (H.pontryaginDualQuotientEquivAnnihilator hcompact).symm χ (x : G ⧸ H) = χ.val x := by
  rw [pontryaginDualQuotientEquivAnnihilator_symm_coe]
  exact quotientCharacterEquiv_symm_apply_mk H χ x

end Quotient

variable (H : Subgroup G) [H.Normal]

/-- Precomposition with the quotient projection has range exactly the annihilator, without
any compact-lifting or closedness assumption. -/
theorem range_pontryaginDualMap_quotientMk :
    Set.range (PontryaginDual.map (QuotientTopGroup.mk H)) =
      (H.pontryaginAnnihilator : Set (PontryaginDual G)) := by
  apply Set.ext
  intro χ
  constructor
  · rintro ⟨ψ, rfl⟩
    exact quotientCharacterEquiv_coe H ψ ▸ (quotientCharacterEquiv H ψ).property
  · intro h
    exact ⟨(quotientCharacterEquiv H).symm ⟨χ, h⟩, by
      rw [← quotientCharacterEquiv_coe, Equiv.apply_symm_apply]⟩

/-- The annihilator of an open subgroup is compact. -/
theorem isCompact_pontryaginAnnihilator_of_isOpen
    [SeparatelyContinuousMul G] {N : Subgroup G} (hN : IsOpen (N : Set G)) :
    IsCompact (N.pontryaginAnnihilator : Set (PontryaginDual G)) := by
  let M := Subgroup.normalClosure (N : Set G)
  have hNM : N ≤ M := Subgroup.subset_normalClosure
  have : DiscreteTopology (G ⧸ M) := QuotientGroup.discreteTopology (isOpen_mono hNM hN)
  have hAnn : N.pontryaginAnnihilator = M.pontryaginAnnihilator := by
    ext χ
    simp only [mem_pontryaginAnnihilator_iff_le_ker]
    exact ⟨fun h ↦ Subgroup.normalClosure_le_normal h, fun h ↦ hNM.trans h⟩
  rw [hAnn, ← M.range_pontryaginDualMap_quotientMk]
  exact isCompact_range (PontryaginDual.map (QuotientTopGroup.mk M)).continuous

/-- Quotient precomposition is a closed embedding when each compact subset of the quotient
is contained in the image of a compact subset of the source. -/
theorem isClosedEmbedding_pontryaginDualMap_quotientMk
    (hcompact : ∀ K : Set (G ⧸ H), IsCompact K →
      ∃ L : Set G, IsCompact L ∧ K ⊆ QuotientGroup.mk '' L) :
    Topology.IsClosedEmbedding (PontryaginDual.map (QuotientTopGroup.mk H)) := by
  let e := Homeomorph.ofClass (H.pontryaginDualQuotientEquivAnnihilator hcompact)
  have hc := H.isClosed_pontryaginAnnihilator
  have he : Topology.IsClosedEmbedding ((Subtype.val : H.pontryaginAnnihilator →
      PontryaginDual G) ∘ e) :=
    (Topology.IsClosedEmbedding.subtypeVal hc).comp e.isClosedEmbedding
  simpa only [e, Function.comp_def, Homeomorph.coe_ofClass,
    Subgroup.coe_pontryaginDualQuotientEquivAnnihilator_apply H hcompact] using he

end Subgroup
