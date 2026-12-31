/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RelativeModulus
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Averaging
public import TauCeti.RepresentationTheory.Smooth.Dual.Functor
public import TauCeti.RepresentationTheory.Smooth.Dual.Invariants
public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.Twist
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder.CompactOpenSubgroup
public import Mathlib.Topology.Separation.Connected

/-!
# The smooth dual of a compactly induced representation

Let `H` be a closed subgroup of a locally profinite group `G`, and `σ` a smooth representation of
`H` over a commutative ring `A` in which the pro-order of some compact open subgroup of `G` is
invertible. The smooth dual of `c-Ind_H^G σ` is `Ind_H^G (σ^∨ ⊗ δ_H / δ_G)`, naturally in `σ`; for
`G` unimodular the twist is the modular character `δ_H`. No admissibility is assumed.

## Main definitions

* `Representation.smoothDualCompactInductionEquiv`: the isomorphism.
* `TauCeti.SmoothRep.smoothDualCIndIso`, `TauCeti.SmoothRep.cIndCompSmoothDualIso`: the same as an
  isomorphism in the smooth category and as an isomorphism of functors of `σ`.

## Main results

* `Representation.smoothDualCompactInductionEquiv_apply`: the function attached to a functional.
* `Representation.smoothDualCompactInductionEquiv_symm_apply`: the pairing as a sum over the double
  cosets `H \ G / K`.
* `Representation.smoothDualCompactInductionEquiv_smoothDualMap`: naturality in `σ`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, Theorem 2.4.2.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §3.5.
-/

public section

open Module Set TauCeti TauCeti.HaarMeasureWithValues TopologicalSpace MulOpposite
open scoped Pointwise

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TotallyDisconnectedSpace G] [AddCommGroup V] [Module A V] {H : Subgroup G}
  (σ : Representation A H V) [IsSmooth σ]

/-! ### Conjugates of a compact open subgroup -/

section Conj

variable {K : OpenSubgroup G} (hK : IsCompact (K : Set G))

/-- The open subgroup `g K g⁻¹`. -/
private abbrev conjOpen (g : G) : OpenSubgroup G :=
  (ContinuousAut.conj g • (⟨K, hK⟩ : CompactOpenSubgroup G)).toOpenSubgroup

omit [TotallyDisconnectedSpace G] in
private theorem isCompact_conjOpen (g : G) : IsCompact (conjOpen hK g : Set G) :=
  CompactOpenSubgroup.isCompact _

omit [TotallyDisconnectedSpace G] in
private theorem mem_conjOpen {g x : G} : x ∈ conjOpen hK g ↔ g⁻¹ * x * g ∈ K :=
  (CompactOpenSubgroup.mem_toOpenSubgroup _).trans <|
    ContinuousAut.mem_conj_smul_compactOpenSubgroup_iff.trans (CompactOpenSubgroup.mem_mk hK)

omit [TotallyDisconnectedSpace G] in
private theorem hasUnitProOrder_conjOpen (hKA : HasUnitProOrder A K) (g : G) :
    HasUnitProOrder A (conjOpen hK g) :=
  HasUnitProOrder.smul_compactOpenSubgroup (U := ⟨K, hK⟩) hKA _

end Conj

/-! ### The values of the dual function -/

section DualValue

variable {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : HasUnitProOrder A U₀)
  (hH : IsClosed (H : Set G)) (l : Dual A σ.compactInduction.toSubmodule)

/-- The Haar measure of `H` normalised on `U₀ ∩ H`. -/
private noncomputable abbrev measureH : HaarMeasureWithValues A H :=
  normalized A (U₀.comap H.subtype continuous_subtypeVal)
    (OpenSubgroup.isCompact_comap_subtype hU₀ hH) (hA.comap_subtype hU₀ H)

/-- The average over `S`, for the Haar measure of `H` normalised on `U₀ ∩ H`. -/
private noncomputable abbrev avg (S : CompactOpens G) : V →ₗ[A] σ.compactInduction.toSubmodule :=
  averageToCompactInduction σ hH (measureH hU₀ hA hH) S

/-- The functional `v ↦ μ_G(g K g⁻¹)⁻¹ l(∫_H 1_{gK}(h⁻¹ ·) σ(h) v dh)` on `V`. -/
private noncomputable def dualValue (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G) :
    Dual A V :=
  ((rightTranslationCharacter A hU₀ hA g : A) *
    Ring.inverse (normalized A U₀ hU₀ hA (K.toCompactOpens hK))) •
      l ∘ₗ avg σ hU₀ hA hH (g • K.toCompactOpens hK)

private theorem dualValue_apply (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G) (v : V) :
    dualValue σ hU₀ hA hH l K hK g v = ((rightTranslationCharacter A hU₀ hA g : A) *
      Ring.inverse (normalized A U₀ hU₀ hA (K.toCompactOpens hK))) *
        l (avg σ hU₀ hA hH (g • K.toCompactOpens hK) v) :=
  rfl

variable {l} {K K' : OpenSubgroup G} (hK : IsCompact (K : Set G)) (hK' : IsCompact (K' : Set G))

private theorem normalized_mul_apply_avg (hKK' : K' ≤ K)
    (hl : ∀ k ∈ K, ∀ f, l (σ.compactInduction.toRepresentation k f) = l f) (g : G) (v : V) :
    normalized A U₀ hU₀ hA (K'.toCompactOpens hK') *
        l (avg σ hU₀ hA hH (g • K.toCompactOpens hK) v) =
      normalized A U₀ hU₀ hA (K.toCompactOpens hK) *
        l (avg σ hU₀ hA hH (g • K'.toCompactOpens hK') v) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Finite (K ⧸ (K' : Subgroup G).subgroupOf K) := Subgroup.quotient_finite_of_isOpen _
    (K'.isOpen.preimage continuous_subtypeVal)
  have := Fintype.ofFinite (K ⧸ (K' : Subgroup G).subgroupOf K)
  have hT (i : K ⧸ (K' : Subgroup G).subgroupOf K) :
      l (avg σ hU₀ hA hH (op ((i.out : K) : G)⁻¹ • g • K'.toCompactOpens hK') v) =
        l (avg σ hU₀ hA hH (g • K'.toCompactOpens hK') v) := by
    rw [← hl _ (i.out : K).property (avg σ hU₀ hA hH (g • K'.toCompactOpens hK') v),
      compactInduction_apply_averageToCompactInduction]
  have hcard : (K' : Subgroup G).relIndex K =
      Fintype.card (K ⧸ (K' : Subgroup G).subgroupOf K) := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, Subgroup.relIndex]
  rw [averageToCompactInduction_smul_toCompactOpens_eq_sum σ hH _ hK hK' hKK', map_sum,
    Finset.sum_congr rfl fun i _ ↦ hT i,
    Finset.sum_const, Finset.card_univ, apply_toCompactOpens_eq_relIndex_smul _ hK hK' hKK', hcard,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

private theorem dualValue_eq_of_le (hKA : HasUnitProOrder A K) (hKK' : K' ≤ K)
    (hl : ∀ k ∈ K, ∀ f, l (σ.compactInduction.toRepresentation k f) = l f) (g : G) :
    dualValue σ hU₀ hA hH l K hK g = dualValue σ hU₀ hA hH l K' hK' g := by
  ext v
  rw [dualValue_apply, dualValue_apply, mul_assoc, mul_assoc]
  congr 1
  rw [Ring.inverse_mul_eq_iff_eq_mul _ _ _
      ((isUnit_normalized_apply_toCompactOpens_iff hU₀ hA K hK).2 hKA), mul_left_comm,
    ← normalized_mul_apply_avg σ hU₀ hA hH hK hK' hKK' hl g v, Ring.inverse_mul_cancel_left _ _
      ((isUnit_normalized_apply_toCompactOpens_iff hU₀ hA K' hK').2
        (hKA.mono_openSubgroup hK hKK'))]

/-- The functional does not depend on the compact open subgroup of invertible pro-order that fixes
`l`. -/
private theorem dualValue_eq (hKA : HasUnitProOrder A K) (hKA' : HasUnitProOrder A K')
    (hl : ∀ k ∈ K, ∀ f, l (σ.compactInduction.toRepresentation k f) = l f)
    (hl' : ∀ k ∈ K', ∀ f, l (σ.compactInduction.toRepresentation k f) = l f) (g : G) :
    dualValue σ hU₀ hA hH l K hK g = dualValue σ hU₀ hA hH l K' hK' g := by
  have hc : IsCompact ((K ⊓ K' : OpenSubgroup G) : Set G) := hK.inter_right K'.isClosed
  rw [dualValue_eq_of_le σ hU₀ hA hH hK hc hKA inf_le_left hl,
    dualValue_eq_of_le σ hU₀ hA hH hK' hc hKA' inf_le_right hl']

private theorem dualValue_mul_left (h : H) (g : G) (v : V) :
    dualValue σ hU₀ hA hH l K hK (h * g) v =
      (relativeModulus A hU₀ hA hH h : A) * dualValue σ hU₀ hA hH l K hK g (σ h⁻¹ v) := by
  rw [dualValue_apply, dualValue_apply, mul_smul,
    averageToCompactInduction_smul σ hH _ (OpenSubgroup.isCompact_comap_subtype hU₀ hH)
      (hA.comap_subtype hU₀ H),
    Units.smul_def, map_smul, smul_eq_mul, relativeModulus_apply, map_mul, Units.val_mul,
    Units.val_mul]
  ring

private theorem dualValue_mul_right (g : G) {k : G} (hk : k ∈ K) :
    dualValue σ hU₀ hA hH l K hK (g * k) = dualValue σ hU₀ hA hH l K hK g := by
  ext v
  rw [dualValue_apply, dualValue_apply, mul_smul, OpenSubgroup.smul_toCompactOpens hK hk, map_mul,
    rightTranslationCharacter_apply_of_mem hU₀ hA hK hk, mul_one]

private theorem dualValue_conjOpen (x g : G) :
    dualValue σ hU₀ hA hH (l ∘ₗ σ.compactInduction.toRepresentation x⁻¹) (conjOpen hK x)
      (isCompact_conjOpen hK x) g = dualValue σ hU₀ hA hH l K hK (g * x) := by
  ext v
  have e : avg σ hU₀ hA hH (g • op x⁻¹ • x • K.toCompactOpens hK) v =
      σ.compactInduction.toRepresentation x
        (avg σ hU₀ hA hH ((g * x) • K.toCompactOpens hK) v) := by
    rw [compactInduction_apply_averageToCompactInduction, mul_smul, smul_comm (op x⁻¹) g]
  rw [dualValue_apply, dualValue_apply, ContinuousAut.toCompactOpens_conj_smul_compactOpenSubgroup,
    apply_op_smul hU₀ hA, apply_smul, e, LinearMap.comp_apply, inv_self_apply, map_mul,
    Units.val_mul, map_inv]
  congr 1
  rw [Ring.mul_inverse_rev, Ring.inverse_unit, inv_inv]
  ring

/-- The functional `dualValue g` is a smooth vector of the dual of `σ`. -/
private theorem dualValue_mem_smoothVectors (g : G) :
    dualValue σ hU₀ hA hH l K hK g ∈ σ.dual.smoothVectors := by
  refine mem_smoothVectors_iff_exists_openSubgroup.2
    ⟨(conjOpen hK g).comap H.subtype continuous_subtypeVal, fun h hh ↦
      mem_stabilizer_dual_iff.2 fun v ↦ ?_⟩
  have hh' : (h : G) ∈ conjOpen hK g := OpenSubgroup.mem_comap.1 hh
  have key := dualValue_mul_left σ hU₀ hA hH (l := l) hK h g (σ h v)
  rwa [relativeModulus_apply_of_mem hU₀ hA hH (isCompact_conjOpen hK g) hh', Units.val_one, one_mul,
    inv_self_apply, show (h : G) * g = g * (g⁻¹ * h * g) by group,
    dualValue_mul_right σ hU₀ hA hH hK g ((mem_conjOpen hK).1 hh')] at key

end DualValue

/-! ### The map from the smooth dual to the induced representation -/

section DualMap

variable {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : HasUnitProOrder A U₀)
  (hH : IsClosed (H : Set G))

omit [TotallyDisconnectedSpace G] [IsSmooth σ] in
include hU₀ hA in
private theorem exists_openSubgroup_fixing
    (l : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule) :
    ∃ (K : OpenSubgroup G) (_ : IsCompact (K : Set G)), HasUnitProOrder A K ∧
      (K : Subgroup G) ≤ σ.compactInduction.toRepresentation.smoothDual.stabilizer l :=
  have ⟨K, hK, hKA, hl⟩ := exists_openSubgroup_forall_apply_eq
    (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation hU₀ hA l
  ⟨K, hK, hKA, fun k hk ↦ mem_stabilizer_smoothDual_iff.2 (hl k hk)⟩

omit [TotallyDisconnectedSpace G] [IsSmooth σ] in
include hU₀ hA in
private theorem exists_openSubgroup_fixing_both
    (l m : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule) :
    ∃ (K : OpenSubgroup G) (_ : IsCompact (K : Set G)), HasUnitProOrder A K ∧
      (K : Subgroup G) ≤ σ.compactInduction.toRepresentation.smoothDual.stabilizer l ∧
      (K : Subgroup G) ≤ σ.compactInduction.toRepresentation.smoothDual.stabilizer m :=
  have ⟨K₁, hK₁, hKA, hl⟩ := exists_openSubgroup_fixing σ hU₀ hA l
  have ⟨K₂, _, _, hm⟩ := exists_openSubgroup_fixing σ hU₀ hA m
  ⟨K₁ ⊓ K₂, hK₁.inter_right K₂.isClosed, hKA.mono_openSubgroup hK₁ inf_le_left,
    (OpenSubgroup.toSubgroup_le.2 inf_le_left).trans hl,
    (OpenSubgroup.toSubgroup_le.2 inf_le_right).trans hm⟩

/-- The function `g ↦ dualValue g` attached to a smooth functional. -/
private noncomputable def dualFun
    (l : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule) :
    ((charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coind
      H.subtype).smoothVectors.toSubmodule :=
  let hl := exists_openSubgroup_fixing σ hU₀ hA l
  let K := hl.choose
  have hK := hl.choose_spec.choose
  let f : (charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coindV H.subtype :=
    ⟨fun g ↦ ⟨dualValue σ hU₀ hA hH l.val K hK g,
      dualValue_mem_smoothVectors σ hU₀ hA hH hK g⟩, fun h g ↦ Subtype.ext <|
        LinearMap.ext fun v ↦ by
          rw [charTwist_apply_apply, Submodule.coe_smul, LinearMap.smul_apply,
            smoothDual_apply_coe, smul_eq_mul]
          exact dualValue_mul_left σ hU₀ hA hH hK h g v⟩
  ⟨f, mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, by
    rw [stabilizer_coind_eq]
    exact fun k hk ↦ mem_rightTranslationStabilizer.2 fun g ↦
      Subtype.ext (dualValue_mul_right σ hU₀ hA hH hK g hk)⟩⟩

private theorem dualFun_apply
    (l : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule)
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) (hKA : HasUnitProOrder A K)
    (hl : (K : Subgroup G) ≤ σ.compactInduction.toRepresentation.smoothDual.stabilizer l) (g : G) :
    ((dualFun σ hU₀ hA hH l).val.val g).val = dualValue σ hU₀ hA hH l.val K hK g :=
  -- by definition, `dualFun` takes at `g` the value `dualValue g` for the subgroup of `h`
  have h := (exists_openSubgroup_fixing σ hU₀ hA l).choose_spec.choose_spec
  dualValue_eq σ hU₀ hA hH _ hK h.1 hKA (fun _ hk ↦ mem_stabilizer_smoothDual_iff.1 (h.2 hk))
    (fun _ hk ↦ mem_stabilizer_smoothDual_iff.1 (hl hk)) g

omit [IsSmooth σ] in
private theorem dualFun_ext
    {φ ψ : ((charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coind
      H.subtype).smoothVectors.toSubmodule}
    (h : ∀ g, (φ.val.val g).val = (ψ.val.val g).val) : φ = ψ :=
  Subtype.ext <| Subtype.ext <| funext fun g ↦ Subtype.ext (h g)

private theorem dualFun_add
    (l m : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule) :
    dualFun σ hU₀ hA hH (l + m) = dualFun σ hU₀ hA hH l + dualFun σ hU₀ hA hH m := by
  obtain ⟨K, hK, hKA, hl, hm⟩ := exists_openSubgroup_fixing_both σ hU₀ hA l m
  refine dualFun_ext σ hU₀ hA hH fun g ↦ ?_
  rw [Submodule.coe_add, Submodule.coe_add, Pi.add_apply, Submodule.coe_add,
    dualFun_apply σ hU₀ hA hH (l + m) hK hKA ((le_inf hl hm).trans (le_stabilizer_add _ l m)),
    dualFun_apply σ hU₀ hA hH l hK hKA hl, dualFun_apply σ hU₀ hA hH m hK hKA hm]
  ext v
  simp only [LinearMap.add_apply, dualValue_apply, Submodule.coe_add, mul_add]

private theorem dualFun_smul (a : A)
    (l : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule) :
    dualFun σ hU₀ hA hH (a • l) = a • dualFun σ hU₀ hA hH l := by
  obtain ⟨K, hK, hKA, hl⟩ := exists_openSubgroup_fixing σ hU₀ hA l
  refine dualFun_ext σ hU₀ hA hH fun g ↦ ?_
  rw [Submodule.coe_smul, Submodule.coe_smul, Pi.smul_apply, Submodule.coe_smul,
    dualFun_apply σ hU₀ hA hH (a • l) hK hKA (hl.trans (le_stabilizer_smul _ a l)),
    dualFun_apply σ hU₀ hA hH l hK hKA hl]
  ext v
  simp only [LinearMap.smul_apply, dualValue_apply, Submodule.coe_smul, smul_eq_mul]
  ring

private theorem dualFun_smoothDual (x : G)
    (l : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule) (g : G) :
    ((dualFun σ hU₀ hA hH (σ.compactInduction.toRepresentation.smoothDual x l)).val.val g).val =
      ((dualFun σ hU₀ hA hH l).val.val (g * x)).val := by
  obtain ⟨K, hK, hKA, hl⟩ := exists_openSubgroup_fixing σ hU₀ hA l
  have hx : (conjOpen hK x : Subgroup G) ≤ σ.compactInduction.toRepresentation.smoothDual.stabilizer
      (σ.compactInduction.toRepresentation.smoothDual x l) := fun k hk ↦ by
    rw [stabilizer_conj, ← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv,
      MulAut.conj_symm_apply]
    exact hl ((mem_conjOpen hK).1 hk)
  have hval : (σ.compactInduction.toRepresentation.smoothDual x l).val =
      l.val ∘ₗ σ.compactInduction.toRepresentation x⁻¹ :=
    LinearMap.ext fun f ↦ by rw [smoothDual_apply_coe, LinearMap.comp_apply]
  rw [dualFun_apply σ hU₀ hA hH _ (isCompact_conjOpen hK x) (hasUnitProOrder_conjOpen hK hKA x) hx,
    hval, dualValue_conjOpen, dualFun_apply σ hU₀ hA hH l hK hKA hl]

/-- The intertwining map `l ↦ (g ↦ dualValue g)`. -/
private noncomputable def dualMap :
    σ.compactInduction.toRepresentation.smoothDual.IntertwiningMap
      ((charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coind
        H.subtype).smoothVectors.toRepresentation where
  toFun := dualFun σ hU₀ hA hH
  map_add' := dualFun_add σ hU₀ hA hH
  map_smul' := dualFun_smul σ hU₀ hA hH
  isIntertwining' x := LinearMap.ext fun l ↦ dualFun_ext σ hU₀ hA hH fun g ↦ by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Subrepresentation.coe_toRepresentation_apply, coe_coind_apply]
    exact dualFun_smoothDual σ hU₀ hA hH x l g

private theorem dualMap_apply
    (l : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule)
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) (hKA : HasUnitProOrder A K)
    (hl : (K : Subgroup G) ≤ σ.compactInduction.toRepresentation.smoothDual.stabilizer l) (g : G)
    (v : V) :
    ((dualMap σ hU₀ hA hH l).val.val g).val v =
      ((rightTranslationCharacter A hU₀ hA g : A) *
        Ring.inverse (normalized A U₀ hU₀ hA (K.toCompactOpens hK))) *
          l.val (avg σ hU₀ hA hH (g • K.toCompactOpens hK) v) := by
  rw [← dualValue_apply, ← dualFun_apply σ hU₀ hA hH l hK hKA hl]
  -- `dualFun` is the underlying function of `dualMap`
  rfl

end DualMap

/-! ### The pairing at a compact open level -/

section Pairing

variable {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : HasUnitProOrder A U₀)
  (hH : IsClosed (H : Set G)) {K : OpenSubgroup G} (hK : IsCompact (K : Set G))

/-- The group `H ∩ g K g⁻¹`, as a compact open subset of `H`. -/
private abbrev trace (g : G) : CompactOpens H :=
  CompactOpens.subgroupInvTransporter hH (g • K.toCompactOpens hK) g

/-- The volume of `H ∩ g K g⁻¹` for the Haar measure of `H` normalised on `U₀ ∩ H`. -/
private noncomputable abbrev traceVol (g : G) : A :=
  normalized A (U₀.comap H.subtype continuous_subtypeVal)
    (OpenSubgroup.isCompact_comap_subtype hU₀ hH) (hA.comap_subtype hU₀ H) (trace hH hK g)

variable {c : DoubleCoset.Quotient (H : Set G) (K : Subgroup G) → G}
  (hc : ∀ q, DoubleCoset.mk H (K : Subgroup G) (c q) = q)

/-- The pairing of a function `φ` with the `K`-fixed vectors of the compact induction, as a sum over
the double cosets `H \ G / K`. -/
private noncomputable def levelPairing
    (φ : (charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coindV H.subtype) :
    Dual A (invariants (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp K.toSubgroup.subtype)) :=
  open Classical in
  (DFinsupp.lsum ℕ fun q ↦
    (normalized A U₀ hU₀ hA (K.toCompactOpens hK) *
      ((rightTranslationCharacter A hU₀ hA (c q))⁻¹ : Aˣ) *
        Ring.inverse (traceVol (A := A) hU₀ hA hH hK (c q))) •
      ((φ.val (c q)).val ∘ₗ Submodule.subtype _)) ∘ₗ
    (σ.invariantsCompactInductionEquiv K K.isOpen hK hc).toLinearMap

omit [IsSmooth σ] in
private theorem levelPairing_apply
    (φ : (charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coindV H.subtype)
    (f : invariants (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp K.toSubgroup.subtype)) :
    levelPairing σ hU₀ hA hH hK hc φ f =
      ∑ᶠ q, normalized A U₀ hU₀ hA (K.toCompactOpens hK) *
        ((rightTranslationCharacter A hU₀ hA (c q))⁻¹ : Aˣ) *
          Ring.inverse (traceVol (A := A) hU₀ hA hH hK (c q)) *
            (φ.val (c q)).val (f.val.val.val (c q)) := by
  classical
  rw [levelPairing, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DFinsupp.lsum_apply_apply,
    DFinsupp.sumAddHom_apply, DFinsupp.sum, finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, coe_invariantsCompactInductionEquiv_apply, smul_eq_mul]
  · intro q hq
    rw [Finset.mem_coe, DFinsupp.mem_support_iff]
    intro h0
    refine hq ?_
    have h1 : f.val.val.val (c q) = 0 := by
      rw [← coe_invariantsCompactInductionEquiv_apply σ K.isOpen hK hc f q, h0]
      exact ZeroMemClass.coe_zero _
    simp only [h1, map_zero, mul_zero]

/-- The scalars of `levelPairing_avg` cancel. -/
private theorem unit_mul_inverse_mul_mul_eq {x : Aˣ} {n m L : A} (hn : IsUnit n) (hm : IsUnit m) :
    ((x : A) * Ring.inverse n) * (n * ((x⁻¹ : Aˣ) : A) * Ring.inverse m * (m * L)) = L := by
  obtain ⟨n, rfl⟩ := hn
  obtain ⟨m, rfl⟩ := hm
  simp only [Ring.inverse_unit, mul_assoc, Units.inv_mul_cancel_left,
    Units.mul_inv_cancel_left]

private theorem levelPairing_avg
    (φ : (charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coindV H.subtype)
    (hKA : HasUnitProOrder A K) (q : DoubleCoset.Quotient (H : Set G) (K : Subgroup G))
    (w : invariants (σ.comp ((mackeySubgroup (c q) (K : Subgroup G) H).subgroupOf H).subtype)) :
    ((rightTranslationCharacter A hU₀ hA (c q) : A) *
        Ring.inverse (normalized A U₀ hU₀ hA (K.toCompactOpens hK))) *
      levelPairing σ hU₀ hA hH hK hc φ ⟨_, averageToCompactInduction_mem_invariants σ hH
        (measureH hU₀ hA hH) hK (c q) (w : V)⟩ =
      (φ.val (c q)).val w := by
  classical
  rw [levelPairing, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    invariantsCompactInductionEquiv_averageToCompactInduction, DFinsupp.lsum_single,
    LinearMap.smul_apply, LinearMap.comp_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    Submodule.subtype_apply]
  exact unit_mul_inverse_mul_mul_eq
    ((isUnit_normalized_apply_toCompactOpens_iff hU₀ hA K hK).2 hKA)
    (isUnit_normalized_apply_subgroupInvTransporter (A := A)
      (OpenSubgroup.isCompact_comap_subtype hU₀ hH) (hA.comap_subtype hU₀ H) hH hK hKA (c q))

/-- A functional fixed by `K` is given on the `K`-fixed vectors by the pairing with its image. -/
private theorem apply_eq_levelPairing
    (l : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule)
    (hKA : HasUnitProOrder A K)
    (hl : (K : Subgroup G) ≤ σ.compactInduction.toRepresentation.smoothDual.stabilizer l)
    (f : invariants (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp K.toSubgroup.subtype)) :
    l.val f.val = levelPairing σ hU₀ hA hH hK hc (dualMap σ hU₀ hA hH l).val f := by
  classical
  let e := σ.invariantsCompactInductionEquiv K K.isOpen hK hc
  have key : (l.val ∘ₗ Submodule.subtype _) ∘ₗ e.symm.toLinearMap =
      levelPairing σ hU₀ hA hH hK hc (dualMap σ hU₀ hA hH l).val ∘ₗ e.symm.toLinearMap := by
    refine DFinsupp.lhom_ext fun q w ↦ ?_
    have hm := isUnit_normalized_apply_subgroupInvTransporter (A := A)
      (OpenSubgroup.isCompact_comap_subtype hU₀ hH) (hA.comap_subtype hU₀ H) hH hK hKA (c q)
    have hn := (isUnit_normalized_apply_toCompactOpens_iff hU₀ hA K hK).2 hKA
    have he : e.symm (DFinsupp.single q (traceVol (A := A) hU₀ hA hH hK (c q) • w)) =
        ⟨_, averageToCompactInduction_mem_invariants σ hH (measureH hU₀ hA hH) hK
      (c q) (w : V)⟩ :=
      (LinearEquiv.symm_apply_eq _).2
        (invariantsCompactInductionEquiv_averageToCompactInduction σ hH
        (measureH hU₀ hA hH) hK hc q w).symm
    refine hm.mul_left_cancel ?_
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← DFinsupp.single_smul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, Submodule.subtype_apply]
    refine ((Units.isUnit (rightTranslationCharacter A hU₀ hA (c q))).mul
      hn.ringInverse).mul_left_cancel ?_
    rw [levelPairing_avg σ hU₀ hA hH hK hc _ hKA q w, dualMap_apply σ hU₀ hA hH l hK hKA hl]
  have := LinearMap.congr_fun key (e f)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    Submodule.subtype_apply] using this

include hK in
/-- Two functionals fixed by `K` with the same image agree on the `K`-fixed vectors. -/
private theorem apply_eq_apply_of_dualMap_eq
    {l m : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule}
    (hKA : HasUnitProOrder A K) (h : dualMap σ hU₀ hA hH l = dualMap σ hU₀ hA hH m)
    (hl : (K : Subgroup G) ≤ σ.compactInduction.toRepresentation.smoothDual.stabilizer l)
    (hm : (K : Subgroup G) ≤ σ.compactInduction.toRepresentation.smoothDual.stabilizer m)
    (f : invariants (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp K.toSubgroup.subtype)) :
    l.val f.val = m.val f.val := by
  rw [apply_eq_levelPairing σ hU₀ hA hH hK DoubleCoset.out_eq' l hKA hl f, h,
    ← apply_eq_levelPairing σ hU₀ hA hH hK DoubleCoset.out_eq' m hKA hm f]

private theorem dualMap_injective : Function.Injective (dualMap σ hU₀ hA hH) := by
  intro l m h
  obtain ⟨K, hK, hKA, hl, hm⟩ := exists_openSubgroup_fixing_both σ hU₀ hA l m
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hl' : ∀ k ∈ K, ∀ f, l.val (σ.compactInduction.toRepresentation k f) = l.val f :=
    fun _ hk ↦ mem_stabilizer_smoothDual_iff.1 (hl hk)
  have hm' : ∀ k ∈ K, ∀ f, m.val (σ.compactInduction.toRepresentation k f) = m.val f :=
    fun _ hk ↦ mem_stabilizer_smoothDual_iff.1 (hm hk)
  have key (f : σ.compactInduction.toSubmodule)
      (hf : ∀ k ∈ K, σ.compactInduction.toRepresentation k f = f) : l.val f = m.val f :=
    apply_eq_apply_of_dualMap_eq σ hU₀ hA hH hK hKA h hl hm
      ⟨f, mem_invariants_comp_subtype_iff.2 fun k hk ↦ mem_stabilizer.2 (hf k hk)⟩
  -- elaborate the lemma without the expected type: its unification is slow here
  have h' := smoothDual_ext_of_invariants (V := σ.compactInduction.toSubmodule)
    σ.compactInduction.toRepresentation K hKA (l := l) (l' := m) hl' hm' key
  exact h'

omit [IsSmooth σ] in
include hK in
/-- The value at `g` of a right `K`-invariant function in the target is fixed by `H ∩ g K g⁻¹`. -/
private theorem coindV_val_apply_of_mem_conj
    {ψ : (charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coindV H.subtype}
    (hψ : ∀ g, ∀ k ∈ K, ψ.val (g * k) = ψ.val g) (g : G) (h : H)
    (hh : (h : G) ∈ conjOpen hK g) (v : V) :
    (ψ.val g).val (σ h v) = (ψ.val g).val v := by
  have hle : (mackeySubgroup g (K : Subgroup G) H).subgroupOf H ≤
      (relativeModulus A hU₀ hA hH).ker := fun x hx ↦
    MonoidHom.mem_ker.2 <| relativeModulus_apply_of_mem hU₀ hA hH (isCompact_conjOpen hK g)
      ((mem_conjOpen hK).2 (mem_mackeySubgroup_iff.1 (Subgroup.mem_subgroupOf.1 hx)).2)
  have h1 := coindV_val_mem_invariants_mackeySubgroup (V := σ.dual.smoothVectors.toSubmodule)
    (charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual) (K := (K : Subgroup G))
    ((mem_invariants_coind_comp_subtype_iff _).2 hψ) g
  rw [charTwist_comp_subtype_of_le_ker _ _ hle] at h1
  exact mem_stabilizer_smoothDual_iff.1 (mem_invariants_comp_subtype_iff.1 h1 <|
    Subgroup.mem_subgroupOf.2 <| mem_mackeySubgroup_iff.2
      ⟨h.property, (mem_conjOpen hK).1 hh⟩) v

include hK hc in
/-- Two right `K`-invariant functions in the target are equal if at each representative `c q` they
agree on the vectors fixed by `H ∩ (c q) K (c q)⁻¹`. -/
private theorem coindV_ext_of_invariants (hKA : HasUnitProOrder A K)
    {ψ φ : (charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coindV H.subtype}
    (hψ : ∀ g, ∀ k ∈ K, ψ.val (g * k) = ψ.val g) (hφ : ∀ g, ∀ k ∈ K, φ.val (g * k) = φ.val g)
    (h : ∀ q, ∀ w : invariants
      (σ.comp ((mackeySubgroup (c q) (K : Subgroup G) H).subgroupOf H).subtype),
        (ψ.val (c q)).val w = (φ.val (c q)).val w) : ψ = φ := by
  refine coindV_eq_of_forall_val_eq (V := σ.dual.smoothVectors.toSubmodule)
    (charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual) (K := (K : Subgroup G)) hc
    ((mem_invariants_coind_comp_subtype_iff _).2 hψ)
    ((mem_invariants_coind_comp_subtype_iff _).2 hφ) fun q ↦ ?_
  have : CompactSpace ((conjOpen hK (c q)).comap H.subtype continuous_subtypeVal) :=
    isCompact_iff_compactSpace.mp
      (OpenSubgroup.isCompact_comap_subtype (isCompact_conjOpen hK _) hH)
  exact smoothDual_ext_of_invariants σ
    ((conjOpen hK (c q)).comap H.subtype continuous_subtypeVal)
    ((hasUnitProOrder_conjOpen hK hKA _).comap_subtype (isCompact_conjOpen hK _) H)
    (fun u hu ↦ coindV_val_apply_of_mem_conj σ hU₀ hA hH hK hψ _ u (OpenSubgroup.mem_comap.1 hu))
    (fun u hu ↦ coindV_val_apply_of_mem_conj σ hU₀ hA hH hK hφ _ u (OpenSubgroup.mem_comap.1 hu))
    fun w hw ↦
      h q ⟨w, mem_invariants_comp_subtype_iff.2 fun x hx ↦ mem_stabilizer.2 <| hw x <|
        OpenSubgroup.mem_comap.2 <| (mem_conjOpen hK).2
          (mem_mackeySubgroup_iff.1 (Subgroup.mem_subgroupOf.1 hx)).2⟩

private theorem dualMap_surjective : Function.Surjective (dualMap σ hU₀ hA hH) := by
  intro φ
  obtain ⟨K, hK, hKA, hφ⟩ := exists_openSubgroup_forall_apply_eq_self_of_mem_smoothVectors
    _ hU₀ hA φ.property
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc (q : DoubleCoset.Quotient (H : Set G) (K : Subgroup G)) :
      DoubleCoset.mk H (K : Subgroup G) q.out = q := DoubleCoset.out_eq' q
  let e := smoothDualInvariantsEquiv (V := σ.compactInduction.toSubmodule)
    σ.compactInduction.toRepresentation K hKA
  let l₀ := e.symm (levelPairing σ hU₀ hA hH hK hc φ.val)
  have hval (f) : l₀.val.val f.val = levelPairing σ hU₀ hA hH hK hc φ.val f :=
    (smoothDualInvariantsEquiv_apply (V := σ.compactInduction.toSubmodule)
      σ.compactInduction.toRepresentation K hKA l₀ f).symm.trans
        (LinearMap.congr_fun (e.apply_symm_apply _) f)
  have hl := mem_invariants_comp_subtype_iff.1 l₀.property
  refine ⟨l₀.val, Subtype.ext <| coindV_ext_of_invariants σ hU₀ hA hH hK hc hKA (fun g k hk ↦ ?_)
    (fun g k hk ↦ ?_) fun q w ↦ ?_⟩
  · have h := (dualMap σ hU₀ hA hH).stabilizer_le l₀.val (hl hk)
    rw [Subrepresentation.stabilizer_toRepresentation, stabilizer_coind_eq] at h
    exact mem_rightTranslationStabilizer.1 h g
  · have h := mem_stabilizer.2 (hφ k hk)
    rw [stabilizer_coind_eq] at h
    exact mem_rightTranslationStabilizer.1 h g
  · rw [dualMap_apply σ hU₀ hA hH l₀.val hK hKA hl,
      hval ⟨_, averageToCompactInduction_mem_invariants σ hH
        (measureH hU₀ hA hH) hK q.out w⟩]
    exact levelPairing_avg σ hU₀ hA hH hK hc φ.val hKA q w

end Pairing

/-! ### The smooth dual of a compact induction -/

section Dual

variable {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : HasUnitProOrder A U₀)
  (hH : IsClosed (H : Set G))

/-- **The smooth dual of a compactly induced representation.** For a closed subgroup `H` of a
locally profinite group `G` that has a compact open subgroup `U₀` of pro-order invertible in `A`,
and a smooth representation `σ` of `H`, the smooth dual of `c-Ind_H^G σ` is the smooth induction
of `σ^∨ ⊗ (δ_H / δ_G)`. If `G` is unimodular, the twist is the modular character `δ_H`
(`TauCeti.HaarMeasureWithValues.relativeModulus_eq_inv`). Its values are computed by
`smoothDualCompactInductionEquiv_apply`, and the associated pairing by
`smoothDualCompactInductionEquiv_symm_apply`. -/
noncomputable def smoothDualCompactInductionEquiv :
    σ.compactInduction.toRepresentation.smoothDual.Equiv
      ((charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coind
        H.subtype).smoothVectors.toRepresentation :=
  (dualMap σ hU₀ hA hH).ofBijective
    ⟨dualMap_injective σ hU₀ hA hH, dualMap_surjective σ hU₀ hA hH⟩

private theorem coe_smoothDualCompactInductionEquiv :
    ⇑(smoothDualCompactInductionEquiv σ hU₀ hA hH) = dualMap σ hU₀ hA hH :=
  IntertwiningMap.coe_ofBijective _ _ (dualMap σ hU₀ hA hH) _

/-- The value at `g` of the function attached to a functional `l`. Let `K` be a compact open
subgroup of invertible pro-order that fixes `l`. Then the function takes at `g` the functional
`v ↦ μ_G(g K g⁻¹)⁻¹ l(∫_H 1_{gK}(h⁻¹ ·) σ(h) v dh)`, for the Haar measures of `G` and `H` normalised
on `U₀` and `U₀ ∩ H`. -/
theorem smoothDualCompactInductionEquiv_apply {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    (hKA : HasUnitProOrder A K)
    (l : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule)
    (hl : ∀ k ∈ K, ∀ f, l.val (σ.compactInduction.toRepresentation k f) = l.val f) (g : G) (v : V) :
    ((smoothDualCompactInductionEquiv σ hU₀ hA hH l).val.val g).val v =
      ((rightTranslationCharacter A hU₀ hA g : A) *
        Ring.inverse (normalized A U₀ hU₀ hA (K.toCompactOpens hK))) *
          l.val (averageToCompactInduction σ hH
            (normalized A (U₀.comap H.subtype continuous_subtypeVal)
              (OpenSubgroup.isCompact_comap_subtype hU₀ hH) (hA.comap_subtype hU₀ H))
            (g • K.toCompactOpens hK) v) := by
  rw [coe_smoothDualCompactInductionEquiv]
  exact dualMap_apply σ hU₀ hA hH l hK hKA
    (fun k hk ↦ mem_stabilizer_smoothDual_iff.2 (hl k hk)) g v

/-- **The pairing as a sum over `H \ G / K`.** Let `K` be a compact open subgroup of
invertible pro-order that fixes the function `φ` and the vector `f`, let `c q` represent the double
coset `q ∈ H \ G / K`, and let `W q = H ∩ c q K (c q)⁻¹`, written as
`CompactOpens.subgroupInvTransporter hH (c q • K.toCompactOpens hK) (c q)`. Then the functional
attached to `φ` takes at `f` the value `∑_q μ_G(c q K (c q)⁻¹) μ_H(W q)⁻¹ φ(c q)(f(c q))`, for the
Haar measures of `G` and `H` normalised on `U₀` and `U₀ ∩ H`. -/
theorem smoothDualCompactInductionEquiv_symm_apply {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) (hKA : HasUnitProOrder A K)
    {c : DoubleCoset.Quotient (H : Set G) (K : Subgroup G) → G}
    (hc : ∀ q, DoubleCoset.mk H (K : Subgroup G) (c q) = q)
    (φ : ((charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coind
      H.subtype).smoothVectors.toSubmodule)
    (hφ : ∀ k ∈ K, ∀ g, φ.val.val (g * k) = φ.val.val g)
    (f : σ.compactInduction.toSubmodule) (hf : ∀ k ∈ K, ∀ g, f.val.val (g * k) = f.val.val g) :
    ((smoothDualCompactInductionEquiv σ hU₀ hA hH).symm φ).val f =
      ∑ᶠ q, normalized A U₀ hU₀ hA (K.toCompactOpens hK) *
        ((rightTranslationCharacter A hU₀ hA (c q))⁻¹ : Aˣ) *
          Ring.inverse (normalized A (U₀.comap H.subtype continuous_subtypeVal)
            (OpenSubgroup.isCompact_comap_subtype hU₀ hH) (hA.comap_subtype hU₀ H)
            (CompactOpens.subgroupInvTransporter hH (c q • K.toCompactOpens hK) (c q))) *
              (φ.val.val (c q)).val (f.val.val (c q)) := by
  set Φ := smoothDualCompactInductionEquiv σ hU₀ hA hH
  have hφ' : dualMap σ hU₀ hA hH (Φ.symm φ) = φ := by
    rw [← coe_smoothDualCompactInductionEquiv]
    exact Φ.apply_symm_apply φ
  have hl : (K : Subgroup G) ≤
      σ.compactInduction.toRepresentation.smoothDual.stabilizer (Φ.symm φ) := by
    rw [Φ.symm.stabilizer_apply φ, Subrepresentation.stabilizer_toRepresentation,
      stabilizer_coind_eq]
    exact fun k hk ↦ mem_rightTranslationStabilizer.2 (hφ k hk)
  have hf' : f ∈ invariants (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp K.toSubgroup.subtype) :=
    Subrepresentation.mem_invariants_toRepresentation_comp_iff.2 <|
      (σ.mem_invariants_coind_comp_subtype_iff).2 fun g k hk ↦ hf k hk g
  have key := apply_eq_levelPairing σ hU₀ hA hH hK hc (Φ.symm φ) hKA hl ⟨f, hf'⟩
  rwa [hφ', levelPairing_apply] at key

/-- **Naturality in `σ`.** The isomorphism carries the transpose of the compact induction of an
intertwining map `t : σ → τ` to postcomposition with the transpose of `t`. -/
theorem smoothDualCompactInductionEquiv_smoothDualMap {W : Type*} [AddCommGroup W] [Module A W]
    {τ : Representation A H W} [IsSmooth τ] (t : σ.IntertwiningMap τ)
    (l : τ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule) (g : G) :
    (smoothDualCompactInductionEquiv σ hU₀ hA hH
        ((compactInductionMap t).smoothDualMap l)).val.val g =
      t.smoothDualMap ((smoothDualCompactInductionEquiv τ hU₀ hA hH l).val.val g) := by
  obtain ⟨K, hK, hKA, hl⟩ := exists_openSubgroup_fixing τ hU₀ hA l
  have hl' := hl.trans ((compactInductionMap t).smoothDualMap.stabilizer_le l)
  refine Subtype.ext <| LinearMap.ext fun v ↦ ?_
  rw [smoothDualCompactInductionEquiv_apply σ hU₀ hA hH hK hKA _
      fun k hk ↦ mem_stabilizer_smoothDual_iff.1 (hl' hk),
    IntertwiningMap.coe_smoothDualMap_apply, IntertwiningMap.coe_smoothDualMap_apply,
    LinearMap.dualMap_apply, LinearMap.dualMap_apply, IntertwiningMap.toLinearMap_apply,
    IntertwiningMap.toLinearMap_apply, compactInductionMap_averageToCompactInduction,
    smoothDualCompactInductionEquiv_apply τ hU₀ hA hH hK hKA l
      fun k hk ↦ mem_stabilizer_smoothDual_iff.1 (hl hk)]

end Dual

end Representation

/-! ### The duality in the smooth category -/

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe w u v

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [TotallyDisconnectedSpace G] {H : Subgroup G}
  {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : HasUnitProOrder A U₀)
  (hH : IsClosed (H : Set G))

/-- **The smooth dual of a compactly induced representation**: the smooth dual of `c-Ind_H^G V` is
`Ind_H^G (V^∨ ⊗ δ_H / δ_G)`. This is `Representation.smoothDualCompactInductionEquiv` as an
isomorphism in the smooth category. -/
noncomputable def smoothDualCIndIso (V : SmoothRep.{max u v w} A H) :
    smoothDualObj.{max v w} ((cIndFunctor.{u, v, max u w} A H).obj V) ≅
      (indFunctor.{u, v, max u w} A H).obj ((twist (relativeModulus A hU₀ hA hH)
        (isSmoothCharacter_relativeModulus hU₀ hA hH)).obj (smoothDualObj.{max v w} V)) :=
  mkIso (smoothDualCompactInductionEquiv V.obj.ρ hU₀ hA hH).toLinearEquiv
    (smoothDualCompactInductionEquiv V.obj.ρ hU₀ hA hH).toIntertwiningMap.isIntertwining'

/-- The isomorphism `smoothDualCIndIso` is `Representation.smoothDualCompactInductionEquiv`. This is
not a `simp` lemma, because `simp` first rewrites the representations in the type of the left
side. -/
theorem smoothDualCIndIso_hom_hom_hom_apply (V : SmoothRep.{max u v w} A H)
    (l : (smoothDualObj.{max v w} ((cIndFunctor.{u, v, max u w} A H).obj V)).obj) :
    (smoothDualCIndIso.{w} hU₀ hA hH V).hom.hom.hom l =
      smoothDualCompactInductionEquiv V.obj.ρ hU₀ hA hH l := by
  rw [smoothDualCIndIso, mkIso_hom_hom_hom_apply, Representation.Equiv.toLinearEquiv_apply,
    Representation.Equiv.coe_toIntertwiningMap]

/-- The inverse of `smoothDualCIndIso` is the inverse of
`Representation.smoothDualCompactInductionEquiv`. This is not a `simp` lemma, for the same reason as
`smoothDualCIndIso_hom_hom_hom_apply`. -/
theorem smoothDualCIndIso_inv_hom_hom_apply (V : SmoothRep.{max u v w} A H)
    (φ : ((indFunctor.{u, v, max u w} A H).obj ((twist (relativeModulus A hU₀ hA hH)
        (isSmoothCharacter_relativeModulus hU₀ hA hH)).obj (smoothDualObj.{max v w} V))).obj) :
    (smoothDualCIndIso.{w} hU₀ hA hH V).inv.hom.hom φ =
      (smoothDualCompactInductionEquiv V.obj.ρ hU₀ hA hH).symm φ := by
  rw [smoothDualCIndIso, mkIso_inv_hom_hom_apply, Representation.Equiv.coe_symm]

/-- **The isomorphism `(c-Ind_H^G V)^∨ ≅ Ind_H^G (V^∨ ⊗ δ_H / δ_G)` is natural in `V`.** -/
@[reassoc]
theorem smoothDualObjMap_cIndFunctor_comp_smoothDualCIndIso_hom
    {V W : SmoothRep.{max u v w} A H} (t : V ⟶ W) :
    smoothDualObjMap.{max v w} ((cIndFunctor.{u, v, max u w} A H).map t) ≫
        (smoothDualCIndIso.{w} hU₀ hA hH V).hom =
      (smoothDualCIndIso.{w} hU₀ hA hH W).hom ≫ (indFunctor.{u, v, max u w} A H).map
        ((twist (relativeModulus A hU₀ hA hH) (isSmoothCharacter_relativeModulus hU₀ hA hH)).map
          (smoothDualObjMap.{max v w} t)) := by
  refine hom_ext_apply fun l ↦ indFunctor_obj_ext.{u, v, max u w} fun g ↦ ?_
  rw [comp_hom_hom_apply, comp_hom_hom_apply]
  -- Both functors on the right act on values by the transpose of `t`.
  rw [indFunctor_map_hom_hom_apply_val_val.{u, v, max u w}, twist_map_hom_hom_apply,
    smoothDualCIndIso_hom_hom_hom_apply, smoothDualCIndIso_hom_hom_hom_apply]
  -- By definition `smoothDualObjMap f` is the transpose of the intertwining map underlying `f`.
  rw [ObjectProperty.homMk_hom, Rep.hom_ofHom, cIndFunctor_map_hom_hom.{u, v, max u w},
    ObjectProperty.homMk_hom, Rep.hom_ofHom, smoothDualCompactInductionEquiv_smoothDualMap]

/-- **The smooth dual exchanges compact and smooth induction**, up to the relative modulus: the
isomorphisms `(c-Ind_H^G V)^∨ ≅ Ind_H^G (V^∨ ⊗ δ_H / δ_G)` as an isomorphism of contravariant
functors of `V`. -/
noncomputable def cIndCompSmoothDualIso :
    cIndFunctor.{u, v, max u w} A H ⋙ smoothDualFunctor.{max v w} A G ≅
      smoothDualFunctor.{max v w} A H ⋙ (twist (relativeModulus A hU₀ hA hH)
        (isSmoothCharacter_relativeModulus hU₀ hA hH) ⋙ indFunctor.{u, v, max u w} A H).op :=
  compSmoothDualFunctorIso.{max v w} (smoothDualCIndIso.{w} hU₀ hA hH)
    (smoothDualObjMap_cIndFunctor_comp_smoothDualCIndIso_hom.{w} hU₀ hA hH)

/-- The components of `cIndCompSmoothDualIso` are the inverses of `smoothDualCIndIso`. -/
@[simp]
theorem cIndCompSmoothDualIso_hom_app (V : SmoothRep.{max u v w} A H) :
    (cIndCompSmoothDualIso.{w} hU₀ hA hH).hom.app V = (smoothDualCIndIso.{w} hU₀ hA hH V).inv.op :=
  compSmoothDualFunctorIso_hom_app.{max v w} _ _ V

/-- The components of the inverse of `cIndCompSmoothDualIso` are given by `smoothDualCIndIso`. -/
@[simp]
theorem cIndCompSmoothDualIso_inv_app (V : SmoothRep.{max u v w} A H) :
    (cIndCompSmoothDualIso.{w} hU₀ hA hH).inv.app V = (smoothDualCIndIso.{w} hU₀ hA hH V).hom.op :=
  compSmoothDualFunctorIso_inv_app.{max v w} _ _ V

end TauCeti.SmoothRep
