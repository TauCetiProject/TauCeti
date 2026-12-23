/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RelativeModulus
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Averaging
public import TauCeti.RepresentationTheory.Smooth.Dual.Invariants
public import TauCeti.RepresentationTheory.Smooth.Induction.Invariants

/-!
# The smooth dual of a compactly induced representation

Let `H` be a closed subgroup of a locally profinite group `G`, and `σ` a smooth representation of
`H` over a commutative ring `A` in which the pro-order of some compact open subgroup of `G` is
invertible. The smooth dual of `c-Ind_H^G σ` is `Ind_H^G (σ^∨ ⊗ δ_H / δ_G)`, naturally in `σ`; for
`G` unimodular the twist is the modular character `δ_H`. No admissibility is assumed.

## Main definitions

* `Representation.smoothDualCompactInductionEquiv`: the isomorphism.

## Main results

* `Representation.smoothDualCompactInductionEquiv_apply`: the function attached to a functional.
* `Representation.symm_smoothDualCompactInductionEquiv_apply`: the pairing as a sum over the double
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
  ContinuousAut.mem_conj_smul_compactOpenSubgroup_iff

omit [TotallyDisconnectedSpace G] in
private theorem hasUnitProOrder_conjOpen (hKA : HasUnitProOrder A K) (g : G) :
    HasUnitProOrder A (conjOpen hK g) :=
  HasUnitProOrder.smul_compactOpenSubgroup (U := ⟨K, hK⟩) hKA _

end Conj

/-! ### The values of the dual function -/

section DualValue

variable {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : HasUnitProOrder A U₀)
  (hH : IsClosed (H : Set G)) (l : Dual A σ.compactInduction.toSubmodule)

/-- The average over `S`, for the Haar measure of `H` normalised on `U₀ ∩ H`. -/
private noncomputable abbrev avg (S : CompactOpens G) : V →ₗ[A] σ.compactInduction.toSubmodule :=
  averageToCompactInduction σ hH (normalized A (U₀.comap H.subtype continuous_subtypeVal)
    (OpenSubgroup.isCompact_comap_subtype hU₀ hH) (hA.comap_subtype hU₀ H)) S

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

/-- The average over `g K` is the sum of the averages over the translates of `g K'` by the
representatives of `K / K'`. -/
private theorem avg_eq_sum (hKK' : K' ≤ K) (g : G) (v : V)
    [Fintype (K ⧸ (K' : Subgroup G).subgroupOf K)] :
    avg σ hU₀ hA hH (g • K.toCompactOpens hK) v =
      ∑ i : K ⧸ (K' : Subgroup G).subgroupOf K,
        avg σ hU₀ hA hH (op ((i.out : K) : G)⁻¹ • g • K'.toCompactOpens hK') v := by
  have hS (x : G) : x ∈ g • K.toCompactOpens hK ↔ g⁻¹ * x ∈ K := by
    simp only [CompactOpens.mem_smul_iff_inv_smul_mem, smul_eq_mul,
      OpenSubgroup.mem_toCompactOpens]
  have hT (i : K ⧸ (K' : Subgroup G).subgroupOf K) (x : G) :
      x ∈ op ((i.out : K) : G)⁻¹ • g • K'.toCompactOpens hK' ↔
        g⁻¹ * x * ((i.out : K) : G) ∈ K' := by
    simp only [CompactOpens.mem_smul_iff_inv_smul_mem, ← op_inv, inv_inv, op_smul_eq_mul,
      smul_eq_mul, OpenSubgroup.mem_toCompactOpens, mul_assoc]
  refine averageToCompactInduction_eq_sum σ hH _ (fun i x hx ↦ (hS x).2 ?_) (fun x hx ↦ ?_) v
  · simpa using mul_mem (hKK' ((hT i x).1 hx)) (inv_mem (i.out : K).property)
  · let z : K := ⟨g⁻¹ * x, (hS x).1 hx⟩
    have hz (i : K ⧸ (K' : Subgroup G).subgroupOf K) :
        x ∈ op ((i.out : K) : G)⁻¹ • g • K'.toCompactOpens hK' ↔
          ((z⁻¹ : K) : K ⧸ (K' : Subgroup G).subgroupOf K) = i := by
      conv_rhs => rw [← QuotientGroup.out_eq' i]
      rw [hT, QuotientGroup.eq, inv_inv, Subgroup.mem_subgroupOf]
      rfl
    exact ⟨_, (hz _).2 rfl, fun j hj ↦ ((hz j).1 hj).symm⟩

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
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    rfl
  rw [avg_eq_sum σ hU₀ hA hH hK hK' hKK', map_sum, Finset.sum_congr rfl fun i _ ↦ hT i,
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

/-- The functional does not depend on the compact open subgroup that fixes `l`. -/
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

private theorem dualValue_mul_right (hKA : HasUnitProOrder A K) (g : G) {k : G} (hk : k ∈ K) :
    dualValue σ hU₀ hA hH l K hK (g * k) = dualValue σ hU₀ hA hH l K hK g := by
  ext v
  rw [dualValue_apply, dualValue_apply, mul_smul, OpenSubgroup.smul_toCompactOpens hK hk, map_mul,
    rightTranslationCharacter_eq hU₀ hA hK hKA, rightTranslationCharacter_apply_of_mem hK hKA hk,
    mul_one]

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
private theorem dualValue_mem_smoothVectors (hKA : HasUnitProOrder A K) (g : G) :
    dualValue σ hU₀ hA hH l K hK g ∈ σ.dual.smoothVectors := by
  refine mem_smoothVectors_iff_exists_openSubgroup.2
    ⟨(conjOpen hK g).comap H.subtype continuous_subtypeVal, fun h hh ↦ mem_stabilizer.2 ?_⟩
  have hh' : (h : G) ∈ conjOpen hK g := hh
  ext v
  have key := dualValue_mul_left σ hU₀ hA hH (l := l) hK h g v
  rw [relativeModulus_apply_of_mem hU₀ hA hH (isCompact_conjOpen hK g)
    (hasUnitProOrder_conjOpen hK hKA g) hh', Units.val_one, one_mul,
    show (h : G) * g = g * (g⁻¹ * h * g) by group,
    dualValue_mul_right σ hU₀ hA hH hK hKA g ((mem_conjOpen hK).1 hh')] at key
  rw [dual_apply, key]
  rfl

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
      ∀ k ∈ K, ∀ f, l.val (σ.compactInduction.toRepresentation k f) = l.val f :=
  exists_openSubgroup_forall_apply_eq (V := σ.compactInduction.toSubmodule)
    σ.compactInduction.toRepresentation hU₀ hA l

omit [TotallyDisconnectedSpace G] [IsSmooth σ] in
include hU₀ hA in
private theorem exists_openSubgroup_fixing_both
    (l m : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule) :
    ∃ (K : OpenSubgroup G) (_ : IsCompact (K : Set G)), HasUnitProOrder A K ∧
      (∀ k ∈ K, ∀ f, l.val (σ.compactInduction.toRepresentation k f) = l.val f) ∧
      ∀ k ∈ K, ∀ f, m.val (σ.compactInduction.toRepresentation k f) = m.val f :=
  have ⟨K₁, hK₁, hKA, hl⟩ := exists_openSubgroup_fixing σ hU₀ hA l
  have ⟨K₂, _, _, hm⟩ := exists_openSubgroup_fixing σ hU₀ hA m
  ⟨K₁ ⊓ K₂, hK₁.inter_right K₂.isClosed, hKA.mono_openSubgroup hK₁ inf_le_left,
    fun k hk ↦ hl k hk.1, fun k hk ↦ hm k hk.2⟩

/-- The function `g ↦ dualValue g` attached to a smooth functional. -/
private noncomputable def dualFun
    (l : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule) :
    ((charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coind
      H.subtype).smoothVectors.toSubmodule :=
  let hl := exists_openSubgroup_fixing σ hU₀ hA l
  let K := hl.choose
  have hK := hl.choose_spec.choose
  have hKA := hl.choose_spec.choose_spec.1
  let f : (charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coindV H.subtype :=
    ⟨fun g ↦ ⟨dualValue σ hU₀ hA hH l.val K hK g,
      dualValue_mem_smoothVectors σ hU₀ hA hH hK hKA g⟩, fun h g ↦ Subtype.ext <|
        LinearMap.ext fun v ↦ by
          rw [charTwist_apply_apply, Submodule.coe_smul, LinearMap.smul_apply,
            smoothDual_apply_coe, smul_eq_mul]
          exact dualValue_mul_left σ hU₀ hA hH hK h g v⟩
  ⟨f, mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, fun k hk ↦ mem_stabilizer.2 <|
    Subtype.ext <| funext fun g ↦ Subtype.ext <| by
      rw [coe_coind_apply]
      exact dualValue_mul_right σ hU₀ hA hH hK hKA g hk⟩⟩

private theorem dualFun_apply
    (l : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule)
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) (hKA : HasUnitProOrder A K)
    (hl : ∀ k ∈ K, ∀ f, l.val (σ.compactInduction.toRepresentation k f) = l.val f) (g : G) :
    ((dualFun σ hU₀ hA hH l).val.val g).val = dualValue σ hU₀ hA hH l.val K hK g :=
  have h := (exists_openSubgroup_fixing σ hU₀ hA l).choose_spec.choose_spec
  dualValue_eq σ hU₀ hA hH _ hK h.1 hKA h.2 hl g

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
  -- the value of a sum in the subtypes is the sum of the values
  change _ = ((dualFun σ hU₀ hA hH l).val.val g).val + ((dualFun σ hU₀ hA hH m).val.val g).val
  rw [dualFun_apply σ hU₀ hA hH (l + m) hK hKA (fun k hk f ↦ by
      rw [Submodule.coe_add, LinearMap.add_apply, LinearMap.add_apply, hl k hk, hm k hk]),
    dualFun_apply σ hU₀ hA hH l hK hKA hl, dualFun_apply σ hU₀ hA hH m hK hKA hm]
  exact (congrArg _ (LinearMap.add_comp ..)).trans (smul_add ..)

private theorem dualFun_smul (a : A)
    (l : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule) :
    dualFun σ hU₀ hA hH (a • l) = a • dualFun σ hU₀ hA hH l := by
  obtain ⟨K, hK, hKA, hl⟩ := exists_openSubgroup_fixing σ hU₀ hA l
  refine dualFun_ext σ hU₀ hA hH fun g ↦ ?_
  -- the value of a multiple in the subtypes is the multiple of the value
  change _ = a • ((dualFun σ hU₀ hA hH l).val.val g).val
  rw [dualFun_apply σ hU₀ hA hH (a • l) hK hKA (fun k hk f ↦ by
      rw [Submodule.coe_smul, LinearMap.smul_apply, LinearMap.smul_apply, hl k hk]),
    dualFun_apply σ hU₀ hA hH l hK hKA hl]
  exact (congrArg _ (LinearMap.smul_comp ..)).trans (smul_comm ..)

private theorem dualFun_smoothDual (x : G)
    (l : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule) (g : G) :
    ((dualFun σ hU₀ hA hH (σ.compactInduction.toRepresentation.smoothDual x l)).val.val g).val =
      ((dualFun σ hU₀ hA hH l).val.val (g * x)).val := by
  obtain ⟨K, hK, hKA, hl⟩ := exists_openSubgroup_fixing σ hU₀ hA l
  rw [dualFun_apply σ hU₀ hA hH l hK hKA hl, ← dualValue_conjOpen σ hU₀ hA hH hK x g,
    dualFun_apply σ hU₀ hA hH _ (isCompact_conjOpen hK x) (hasUnitProOrder_conjOpen hK hKA x)
      (fun k hk f ↦ ?_)]
  · rfl
  · rw [smoothDual_apply_coe, smoothDual_apply_coe]
    refine Eq.trans ?_ (hl _ ((mem_conjOpen hK).1 hk) _)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    congr 3
    group

/-- The intertwining map `l ↦ (g ↦ dualValue g)`. -/
private noncomputable def dualMap :
    σ.compactInduction.toRepresentation.smoothDual.IntertwiningMap
      ((charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coind
        H.subtype).smoothVectors.toRepresentation where
  toFun := dualFun σ hU₀ hA hH
  map_add' := dualFun_add σ hU₀ hA hH
  map_smul' := dualFun_smul σ hU₀ hA hH
  isIntertwining' x := LinearMap.ext fun l ↦
    dualFun_ext σ hU₀ hA hH (dualFun_smoothDual σ hU₀ hA hH x l)

private theorem dualMap_apply
    (l : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule)
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) (hKA : HasUnitProOrder A K)
    (hl : ∀ k ∈ K, ∀ f, l.val (σ.compactInduction.toRepresentation k f) = l.val f) (g : G) (v : V) :
    ((dualMap σ hU₀ hA hH l).val.val g).val v =
      ((rightTranslationCharacter A hU₀ hA g : A) *
        Ring.inverse (normalized A U₀ hU₀ hA (K.toCompactOpens hK))) *
          l.val (avg σ hU₀ hA hH (g • K.toCompactOpens hK) v) := by
  rw [← dualValue_apply, ← dualFun_apply σ hU₀ hA hH l hK hKA hl]
  rfl

end DualMap

/-! ### The pairing at a compact open level -/

section Pairing

variable {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : HasUnitProOrder A U₀)
  (hH : IsClosed (H : Set G)) {K : OpenSubgroup G} (hK : IsCompact (K : Set G))

/-- The group `H ∩ g K g⁻¹`, as a compact open subset of `H`. -/
private def trace (g : G) : CompactOpens H :=
  ((conjOpen hK g).comap H.subtype continuous_subtypeVal).toCompactOpens
    (OpenSubgroup.isCompact_comap_subtype (isCompact_conjOpen hK g) hH)

omit [TotallyDisconnectedSpace G] in
private theorem mem_trace {g : G} {h : H} : h ∈ trace hH hK g ↔ g⁻¹ * h * g ∈ K :=
  OpenSubgroup.mem_toCompactOpens.trans <| OpenSubgroup.mem_comap.trans (mem_conjOpen hK)

omit [TotallyDisconnectedSpace G] in
private theorem mem_trace_iff_inv_mul_mem {g : G} {h : H} :
    h ∈ trace hH hK g ↔ (h : G)⁻¹ * g ∈ g • K.toCompactOpens hK := by
  rw [mem_trace, CompactOpens.mem_smul_iff_inv_smul_mem, OpenSubgroup.mem_toCompactOpens,
    ← inv_mem_iff]
  simp [mul_assoc]

/-- The volume of `H ∩ g K g⁻¹` for the Haar measure of `H` normalised on `U₀ ∩ H`. -/
private noncomputable abbrev traceVol (g : G) : A :=
  normalized A (U₀.comap H.subtype continuous_subtypeVal)
    (OpenSubgroup.isCompact_comap_subtype hU₀ hH) (hA.comap_subtype hU₀ H) (trace hH hK g)

private theorem isUnit_traceVol (hKA : HasUnitProOrder A K) (g : G) :
    IsUnit (traceVol (A := A) hU₀ hA hH hK g) :=
  (isUnit_normalized_apply_toCompactOpens_iff _ _ _ _).2 <|
    (hasUnitProOrder_conjOpen hK hKA g).comap_subtype (isCompact_conjOpen hK g) H

private theorem avg_mem_invariants (g : G) (v : V) :
    avg σ hU₀ hA hH (g • K.toCompactOpens hK) v ∈
      invariants (V := σ.compactInduction.toSubmodule)
        (σ.compactInduction.toRepresentation.comp K.toSubgroup.subtype) := fun k ↦ by
  -- unfold the restriction of the representation to `K`
  change σ.compactInduction.toRepresentation (k : G) _ = _
  rw [compactInduction_apply_averageToCompactInduction, smul_comm (op (k : G)⁻¹) g,
    OpenSubgroup.op_smul_toCompactOpens hK (inv_mem k.property)]

variable {c : DoubleCoset.Quotient (H : Set G) (K : Subgroup G) → G}
  (hc : ∀ q, DoubleCoset.mk H (K : Subgroup G) (c q) = q)

open Classical in
private theorem invariantsCompactInductionEquiv_avg
    (q : DoubleCoset.Quotient (H : Set G) (K : Subgroup G))
    (w : invariants (σ.comp ((mackeySubgroup (c q) (K : Subgroup G) H).subgroupOf H).subtype)) :
    σ.invariantsCompactInductionEquiv K K.isOpen hK hc
        ⟨_, avg_mem_invariants σ hU₀ hA hH hK (c q) (w : V)⟩ =
      DFinsupp.single q (traceVol (A := A) hU₀ hA hH hK (c q) • w) := by
  refine DFinsupp.ext fun q' ↦ Subtype.ext ?_
  rw [coe_invariantsCompactInductionEquiv_apply]
  -- the underlying function of the fixed vector is the average
  change (avg σ hU₀ hA hH (c q • K.toCompactOpens hK) (w : V)).val.val (c q') = _
  by_cases hq : q = q'
  · subst hq
    rw [DFinsupp.single_eq_same, averageToCompactInduction_apply_of_forall_apply_eq σ hH _
      (fun _ ↦ mem_trace_iff_inv_mul_mem hH hK) fun h hh ↦ ?_]
    · rfl
    · exact w.property ⟨h, Subgroup.mem_subgroupOf.2 <| mem_mackeySubgroup_iff.2
        ⟨h.property, (mem_trace hH hK).1 hh⟩⟩
  · rw [DFinsupp.single_eq_of_ne (Ne.symm hq),
      averageToCompactInduction_apply_of_forall_notMem]
    · rfl
    · intro h hh
      rw [CompactOpens.mem_smul_iff_inv_smul_mem, OpenSubgroup.mem_toCompactOpens] at hh
      refine hq ?_
      rw [← hc q, ← hc q', DoubleCoset.eq]
      exact ⟨h, h.property, _, hh, by simp [mul_assoc]⟩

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
      rfl
    simp only [h1, map_zero, mul_zero]

private theorem levelPairing_avg
    (φ : (charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coindV H.subtype)
    (hKA : HasUnitProOrder A K) (q : DoubleCoset.Quotient (H : Set G) (K : Subgroup G))
    (w : invariants (σ.comp ((mackeySubgroup (c q) (K : Subgroup G) H).subgroupOf H).subtype)) :
    ((rightTranslationCharacter A hU₀ hA (c q) : A) *
        Ring.inverse (normalized A U₀ hU₀ hA (K.toCompactOpens hK))) *
      levelPairing σ hU₀ hA hH hK hc φ ⟨_, avg_mem_invariants σ hU₀ hA hH hK (c q) (w : V)⟩ =
      (φ.val (c q)).val w := by
  classical
  rw [levelPairing, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    invariantsCompactInductionEquiv_avg, DFinsupp.lsum_single, LinearMap.smul_apply,
    LinearMap.comp_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Submodule.subtype_apply]
  have h1 := Ring.mul_inverse_cancel _ (isUnit_traceVol hU₀ hA hH hK hKA (c q))
  have h2 := Ring.mul_inverse_cancel _
    ((isUnit_normalized_apply_toCompactOpens_iff hU₀ hA K hK).2 hKA)
  have h3 := (rightTranslationCharacter A hU₀ hA (c q)).inv_mul
  generalize traceVol (A := A) hU₀ hA hH hK (c q) = m at *
  generalize normalized A U₀ hU₀ hA (K.toCompactOpens hK) = n at *
  generalize (φ.val (c q)).val (w : V) = L
  generalize ((rightTranslationCharacter A hU₀ hA (c q))⁻¹ : Aˣ).val = x' at *
  generalize (rightTranslationCharacter A hU₀ hA (c q)).val = x at *
  linear_combination (n * Ring.inverse n * x' * x * L) * h1 + (x' * x * L) * h2 + L * h3

/-- A functional fixed by `K` is given on the `K`-fixed vectors by the pairing with its image. -/
private theorem apply_eq_levelPairing
    (l : σ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule)
    (hKA : HasUnitProOrder A K)
    (hl : ∀ k ∈ K, ∀ f, l.val (σ.compactInduction.toRepresentation k f) = l.val f)
    (f : invariants (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp K.toSubgroup.subtype)) :
    l.val f.val = levelPairing σ hU₀ hA hH hK hc (dualMap σ hU₀ hA hH l).val f := by
  classical
  let e := σ.invariantsCompactInductionEquiv K K.isOpen hK hc
  have key : (l.val ∘ₗ Submodule.subtype _) ∘ₗ e.symm.toLinearMap =
      levelPairing σ hU₀ hA hH hK hc (dualMap σ hU₀ hA hH l).val ∘ₗ e.symm.toLinearMap := by
    refine DFinsupp.lhom_ext fun q w ↦ ?_
    have hm := isUnit_traceVol (A := A) hU₀ hA hH hK hKA (c q)
    have hn := (isUnit_normalized_apply_toCompactOpens_iff hU₀ hA K hK).2 hKA
    have he : e.symm (DFinsupp.single q (traceVol (A := A) hU₀ hA hH hK (c q) • w)) =
        ⟨_, avg_mem_invariants σ hU₀ hA hH hK (c q) (w : V)⟩ :=
      (LinearEquiv.symm_apply_eq _).2
        (invariantsCompactInductionEquiv_avg σ hU₀ hA hH hK hc q w).symm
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
    (hl : ∀ k ∈ K, ∀ f, l.val (σ.compactInduction.toRepresentation k f) = l.val f)
    (hm : ∀ k ∈ K, ∀ f, m.val (σ.compactInduction.toRepresentation k f) = m.val f)
    (f : invariants (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp K.toSubgroup.subtype)) :
    l.val f.val = m.val f.val := by
  have hc (q : DoubleCoset.Quotient (H : Set G) (K : Subgroup G)) :
      DoubleCoset.mk H (K : Subgroup G) q.out = q := Quotient.out_eq' q
  have h₁ := apply_eq_levelPairing σ hU₀ hA hH hK hc l hKA hl f
  have h₂ := apply_eq_levelPairing σ hU₀ hA hH hK hc m hKA hm f
  have h₃ := congrArg (fun φ ↦ levelPairing σ hU₀ hA hH hK hc φ.val f) h
  exact h₁.trans (h₃.trans h₂.symm)

private theorem dualMap_injective : Function.Injective (dualMap σ hU₀ hA hH) := by
  intro l m h
  obtain ⟨K, hK, hKA, hl, hm⟩ := exists_openSubgroup_fixing_both σ hU₀ hA l m
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have key (f : σ.compactInduction.toSubmodule)
      (hf : ∀ k ∈ K, σ.compactInduction.toRepresentation k f = f) : l.val f = m.val f :=
    apply_eq_apply_of_dualMap_eq σ hU₀ hA hH hK hKA h hl hm ⟨f, fun k ↦ hf k k.property⟩
  -- elaborate the lemma without the expected type: its unification is slow here
  have h' := smoothDual_ext_of_invariants (V := σ.compactInduction.toSubmodule)
    σ.compactInduction.toRepresentation K hKA (l := l) (l' := m) hl hm key
  exact h'

omit [IsSmooth σ] in
include hK in
/-- The value at `g` of a right `K`-invariant function in the target is fixed by `H ∩ g K g⁻¹`. -/
private theorem coindV_val_apply_of_mem_conj (hKA : HasUnitProOrder A K)
    {ψ : (charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coindV H.subtype}
    (hψ : ∀ g, ∀ k ∈ K, ψ.val (g * k) = ψ.val g) (g : G) (h : H)
    (hh : (h : G) ∈ conjOpen hK g) (v : V) :
    (ψ.val g).val (σ h v) = (ψ.val g).val v := by
  have h1 : charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual h⁻¹ (ψ.val g) = ψ.val g := by
    refine (ψ.property h⁻¹ g).symm.trans <| (congrArg ψ.val ?_).trans <|
      hψ g _ ((mem_conjOpen hK).1 (inv_mem hh))
    simp [mul_assoc]
  rw [charTwist_apply_apply,
    relativeModulus_apply_of_mem hU₀ hA hH (isCompact_conjOpen hK g)
      (hasUnitProOrder_conjOpen hK hKA g) (x := h⁻¹) (inv_mem hh), Units.val_one, one_smul] at h1
  have h2 := LinearMap.congr_fun (congrArg Subtype.val h1) v
  rwa [smoothDual_apply_coe, inv_inv] at h2

include hK hc in
/-- Two right `K`-invariant functions in the target agree if at each representative `c q` they agree
on the vectors fixed by `H ∩ (c q) K (c q)⁻¹`. -/
private theorem coindV_ext_of_invariants (hKA : HasUnitProOrder A K)
    {ψ φ : (charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coindV H.subtype}
    (hψ : ∀ g, ∀ k ∈ K, ψ.val (g * k) = ψ.val g) (hφ : ∀ g, ∀ k ∈ K, φ.val (g * k) = φ.val g)
    (h : ∀ q, ∀ w : invariants
      (σ.comp ((mackeySubgroup (c q) (K : Subgroup G) H).subgroupOf H).subtype),
        (ψ.val (c q)).val w = (φ.val (c q)).val w) : ψ = φ := by
  refine Subtype.ext <| funext fun g ↦ ?_
  obtain ⟨x, hx, k, hk, e⟩ :=
    DoubleCoset.eq.1 (hc (DoubleCoset.mk H (K : Subgroup G) g))
  set q := DoubleCoset.mk H (K : Subgroup G) g
  rw [e, hψ _ k hk, hφ _ k hk]
  refine (ψ.property ⟨x, hx⟩ (c q)).trans <| Eq.trans ?_ (φ.property ⟨x, hx⟩ (c q)).symm
  congr 1
  have : CompactSpace ((conjOpen hK (c q)).comap H.subtype continuous_subtypeVal) :=
    isCompact_iff_compactSpace.mp
      (OpenSubgroup.isCompact_comap_subtype (isCompact_conjOpen hK _) hH)
  exact smoothDual_ext_of_invariants σ
    ((conjOpen hK (c q)).comap H.subtype continuous_subtypeVal)
    ((hasUnitProOrder_conjOpen hK hKA _).comap_subtype (isCompact_conjOpen hK _) H)
    (coindV_val_apply_of_mem_conj σ hU₀ hA hH hK hKA hψ _)
    (coindV_val_apply_of_mem_conj σ hU₀ hA hH hK hKA hφ _) fun w hw ↦
      h q ⟨w, fun x ↦ hw x.val <| (mem_conjOpen hK).2
        (mem_mackeySubgroup_iff.1 (Subgroup.mem_subgroupOf.1 x.property)).2⟩

private theorem dualMap_surjective : Function.Surjective (dualMap σ hU₀ hA hH) := by
  intro φ
  obtain ⟨W, hW⟩ := mem_smoothVectors_iff_exists_openSubgroup.1 φ.property
  let K : OpenSubgroup G := U₀ ⊓ W
  have hK : IsCompact (K : Set G) := hU₀.inter_right W.isClosed
  have hKA : HasUnitProOrder A K := hA.mono_openSubgroup hU₀ inf_le_left
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc (q : DoubleCoset.Quotient (H : Set G) (K : Subgroup G)) :
      DoubleCoset.mk H (K : Subgroup G) q.out = q := Quotient.out_eq' q
  let e := smoothDualInvariantsEquiv (V := σ.compactInduction.toSubmodule)
    σ.compactInduction.toRepresentation K hKA
  let l₀ := e.symm (levelPairing σ hU₀ hA hH hK hc φ.val)
  have hval (f) : l₀.val.val f.val = levelPairing σ hU₀ hA hH hK hc φ.val f :=
    (smoothDualInvariantsEquiv_apply (V := σ.compactInduction.toSubmodule)
      σ.compactInduction.toRepresentation K hKA l₀ f).symm.trans
        (LinearMap.congr_fun (e.apply_symm_apply _) f)
  have hl : ∀ k ∈ K, ∀ f, l₀.val.val (σ.compactInduction.toRepresentation k f) = l₀.val.val f := by
    refine fun k hk ↦ (mem_stabilizer_dual_iff (V := σ.compactInduction.toSubmodule)
      (ρ := σ.compactInduction.toRepresentation)).1 <| mem_stabilizer.2 ?_
    have h : σ.compactInduction.toRepresentation.smoothDual k l₀.val = l₀.val :=
      l₀.property ⟨k, hk⟩
    exact congrArg Subtype.val h
  refine ⟨l₀.val, Subtype.ext <| coindV_ext_of_invariants σ hU₀ hA hH hK hc hKA (fun g k hk ↦ ?_)
    (fun g k hk ↦ ?_) fun q w ↦ ?_⟩
  · refine Subtype.ext ?_
    exact (dualFun_apply σ hU₀ hA hH l₀.val hK hKA hl (g * k)).trans <|
      (dualValue_mul_right σ hU₀ hA hH hK hKA g hk).trans
        (dualFun_apply σ hU₀ hA hH l₀.val hK hKA hl g).symm
  · have key := congrFun (congrArg Subtype.val (mem_stabilizer.1 (hW hk.2))) g
    rwa [coe_coind_apply] at key
  · rw [dualMap_apply σ hU₀ hA hH l₀.val hK hKA hl,
      hval ⟨_, avg_mem_invariants σ hU₀ hA hH hK q.out w⟩]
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
`symm_smoothDualCompactInductionEquiv_apply`. -/
noncomputable def smoothDualCompactInductionEquiv :
    σ.compactInduction.toRepresentation.smoothDual.Equiv
      ((charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coind
        H.subtype).smoothVectors.toRepresentation :=
  (dualMap σ hU₀ hA hH).ofBijective
    ⟨dualMap_injective σ hU₀ hA hH, dualMap_surjective σ hU₀ hA hH⟩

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
            (g • K.toCompactOpens hK) v) :=
  dualMap_apply σ hU₀ hA hH l hK hKA hl g v

/-- **The pairing as a sum over `H \ G / K`.** Let `K` be a compact open subgroup of
invertible pro-order that fixes the function `φ` and the vector `f`, let `c q` represent the double
coset `q ∈ H \ G / K`, and let `W q = H ∩ c q K (c q)⁻¹`. Then the functional attached to `φ` takes
at `f` the value `∑_q μ_G(c q K (c q)⁻¹) μ_H(W q)⁻¹ φ(c q)(f(c q))`, for the Haar measures of `G`
and `H` normalised on `U₀` and `U₀ ∩ H`. This is the finite form of an
integral over `H \ G`; the invariant functional on `c-Ind_H^G δ_H` itself is not defined here. -/
theorem symm_smoothDualCompactInductionEquiv_apply {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) (hKA : HasUnitProOrder A K)
    {c : DoubleCoset.Quotient (H : Set G) (K : Subgroup G) → G}
    (hc : ∀ q, DoubleCoset.mk H (K : Subgroup G) (c q) = q)
    {W : DoubleCoset.Quotient (H : Set G) (K : Subgroup G) → CompactOpens H}
    (hW : ∀ q, ∀ h : H, h ∈ W q ↔ (c q)⁻¹ * h * c q ∈ K)
    (φ : ((charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coind
      H.subtype).smoothVectors.toSubmodule)
    (hφ : ∀ k ∈ K, ∀ g, φ.val.val (g * k) = φ.val.val g)
    (f : σ.compactInduction.toSubmodule) (hf : ∀ k ∈ K, ∀ g, f.val.val (g * k) = f.val.val g) :
    ((smoothDualCompactInductionEquiv σ hU₀ hA hH).symm φ).val f =
      ∑ᶠ q, normalized A U₀ hU₀ hA (K.toCompactOpens hK) *
        ((rightTranslationCharacter A hU₀ hA (c q))⁻¹ : Aˣ) *
          Ring.inverse (normalized A (U₀.comap H.subtype continuous_subtypeVal)
            (OpenSubgroup.isCompact_comap_subtype hU₀ hH) (hA.comap_subtype hU₀ H) (W q)) *
              (φ.val.val (c q)).val (f.val.val (c q)) := by
  set Φ := smoothDualCompactInductionEquiv σ hU₀ hA hH
  have hφ' : dualMap σ hU₀ hA hH (Φ.symm φ) = φ := Φ.apply_symm_apply φ
  have hWq (q) : W q = trace hH hK (c q) :=
    CompactOpens.ext <| Set.ext fun h ↦ (hW q h).trans (mem_trace hH hK).symm
  have hl : ∀ k ∈ K, ∀ x, (Φ.symm φ).val (σ.compactInduction.toRepresentation k x) =
      (Φ.symm φ).val x := by
    refine fun k hk ↦ (mem_stabilizer_dual_iff (V := σ.compactInduction.toSubmodule)
      (ρ := σ.compactInduction.toRepresentation)).1 <| mem_stabilizer.2 ?_
    have h1 : ((charTwist (relativeModulus A hU₀ hA hH) σ.smoothDual).coind
        H.subtype).smoothVectors.toRepresentation k φ = φ :=
      Subtype.ext <| Subtype.ext <| funext fun g ↦ hφ k hk g
    have h2 : σ.compactInduction.toRepresentation.smoothDual k (Φ.symm φ) = Φ.symm φ := by
      refine dualMap_injective σ hU₀ hA hH ?_
      rw [(dualMap σ hU₀ hA hH).isIntertwining, hφ', h1]
    exact congrArg Subtype.val h2
  have hf' : f ∈ invariants (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp K.toSubgroup.subtype) :=
    fun k ↦ Subtype.ext <| Subtype.ext <| funext fun g ↦
      (compactInduction_apply_apply f k g).trans (hf k k.property g)
  have key := apply_eq_levelPairing σ hU₀ hA hH hK hc (Φ.symm φ) hKA hl ⟨f, hf'⟩
  rw [hφ', levelPairing_apply] at key
  simp only [hWq]
  exact key

/-- **Naturality in `σ`.** The isomorphism carries the transpose of the compact induction of an
intertwining map `t : σ → τ` to postcomposition with the transpose of `t`. -/
theorem smoothDualCompactInductionEquiv_smoothDualMap {W : Type*} [AddCommGroup W] [Module A W]
    {τ : Representation A H W} [IsSmooth τ] (t : σ.IntertwiningMap τ)
    (l : τ.compactInduction.toRepresentation.dual.smoothVectors.toSubmodule) (g : G) :
    (smoothDualCompactInductionEquiv σ hU₀ hA hH
        ((compactInductionMap t).smoothDualMap l)).val.val g =
      t.smoothDualMap ((smoothDualCompactInductionEquiv τ hU₀ hA hH l).val.val g) := by
  obtain ⟨K, hK, hKA, hl⟩ := exists_openSubgroup_fixing τ hU₀ hA l
  refine Subtype.ext <| LinearMap.ext fun v ↦ ?_
  rw [IntertwiningMap.coe_smoothDualMap_apply]
  refine (dualMap_apply σ hU₀ hA hH ((compactInductionMap t).smoothDualMap l) hK hKA
    (fun k hk f ↦ ?_) g v).trans ?_
  · rw [IntertwiningMap.coe_smoothDualMap_apply]
    refine Eq.trans ?_ (hl k hk (compactInductionMap t f))
    exact congrArg l.val ((compactInductionMap t).isIntertwining _ _ _ _)
  · rw [IntertwiningMap.coe_smoothDualMap_apply]
    refine Eq.trans ?_ (dualMap_apply τ hU₀ hA hH l hK hKA hl g (t v)).symm
    congr 2
    exact congrArg l.val (compactInductionMap_averageToCompactInduction σ hH _ t _ v)

end Dual

end Representation
