/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Reciprocity
public import TauCeti.RepresentationTheory.Coinvariants.Whittaker
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.Character
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.RepresentationTheory.Smooth.Coinvariants.Exact

/-!
# Whittaker coinvariants of smooth representations

Let `V` be a smooth representation of a topological group `G`, and `ψ` a character of a group `H`
with a homomorphism `H → G`, such as the unipotent radical of a Borel subgroup of a reductive group.
By Frobenius reciprocity the linear forms on the Whittaker coinvariants `V_{H,ψ}`
(`Representation.WhittakerCoinvariants`) are the maps from `V` to the smoothly induced
representation of `ψ`.

Whittaker coinvariants are right exact. If `ψ` is a smooth character and `H = G` is a directed union
of compact subgroups with pro-order invertible in the ring of coefficients, they are exact on smooth
representations.

## Main definitions

* `Representation.WhittakerCoinvariants.dualEquivSmoothVectorsCoind`: for a smooth
  representation of `G` and a character `ψ` of a group `H` mapping to `G`, the linear forms on
  `V_{H,ψ}` are the intertwining maps from `V` to the smooth induction of `ψ`.

## Main results

* `Representation.WhittakerCoinvariants.map_injective_of_isSmooth`: for a smooth character `ψ`, left
  exactness on smooth representations.
* `Representation.WhittakerCoinvariants.subsingleton_subquotient_of_le_sup`: if two nested
  subrepresentations have the same image in the Whittaker coinvariants, then the Whittaker
  coinvariants of their quotient vanish.
* `Representation.WhittakerCoinvariants.mk_eq_zero_iff_exists_smoothAverage_eq_zero`: Jacquet's
  lemma, the description of the kernel of `V → V_{G,ψ}` by averages.
* `Representation.WhittakerCoinvariants.mk_section_eq_zero_iff`,
  `Representation.WhittakerCoinvariants.exists_mk_section_eq`: the Whittaker coinvariants of a space
  of compactly supported functions on `G` with values in a module `X` are a copy of `X`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive `p`-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §1.8.
-/

public section

open Module TauCeti

namespace Representation

variable {k G V W ι : Type*} [CommRing k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}
  {K : ι → Subgroup G} [∀ i, CompactSpace (K i)]

/-- **Whittaker coinvariants are left exact on smooth representations.** Let `U` be the union of a
directed family of compact subgroups with pro-order invertible in `k`, and let `ψ` be a smooth
character of `U`. An injective map into a smooth representation of `U` is injective on Whittaker
coinvariants. -/
theorem WhittakerCoinvariants.map_injective_of_isSmooth [IsSmooth σ] {ψ : G →* kˣ}
    (hψ : IsSmoothCharacter ψ) {f : IntertwiningMap ρ σ} (hf : Function.Injective f)
    (hK : Directed (· ≤ ·) K) (hU : ⨆ i, K i = ⊤) (hk : ∀ i, HasUnitProOrder k (K i)) :
    Function.Injective (map ψ f) := by
  have : IsSmooth ρ := .of_injective f hf
  have := hψ.inv.isSmooth_charTwist ρ
  have := hψ.inv.isSmooth_charTwist σ
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ x
  have htop : Function.Surjective (⊤ : Subgroup G).subtype := fun g ↦ ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩
  have h := (IntertwiningMap.charTwistLinearEquiv ψ⁻¹ f).apply_mem_coinvariantsKer_iff_of_injective
    (by simpa using hf) hK hU.symm hk (v := v)
  rw [coinvariantsKer_comp_of_surjective _ _ htop, coinvariantsKer_comp_of_surjective _ _ htop,
    IntertwiningMap.coe_charTwistLinearEquiv] at h
  rw [map_mk, Coinvariants.mk_eq_zero, h] at hx
  exact (Coinvariants.mk_eq_zero _).2 hx

section Subquotient

variable {H : Type*} [Group H] {τ : Representation k H V} {φ : G →* H} [IsSmooth (τ.comp φ)]
  {ψ : G →* kˣ}

/-- **Whittaker coinvariants of subquotients.** Let `S ≤ T` be subrepresentations of a
representation `τ` of `H`, whose restriction along `φ : G → H` is smooth, where `G` is a directed
union of compact subgroups of invertible pro-order. If `S` and `T` have the same image in the
Whittaker coinvariants of `τ` for a smooth character `ψ` of `G`, then the Whittaker coinvariants of
`T ⧸ S` vanish. -/
theorem WhittakerCoinvariants.subsingleton_subquotient_of_le_sup (hψ : IsSmoothCharacter ψ)
    (hK : Directed (· ≤ ·) K) (hG : ⨆ i, K i = ⊤)
    (hk : ∀ i, HasUnitProOrder k (K i)) {S T : Subrepresentation τ} (hST : S ≤ T)
    (h : T.toSubmodule ≤ S.toSubmodule ⊔ LinearMap.ker (mk (τ.comp φ) ψ)) :
    Subsingleton (WhittakerCoinvariants ((S.comap T.subtype).quotient.comp φ) ψ) := by
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective _ y
  obtain ⟨t, rfl⟩ := (S.comap T.subtype).mkQ_surjective y
  obtain ⟨s, hs, n, hn, hsn⟩ := Submodule.mem_sup.1 (h t.property)
  have hsT : s ∈ T.toSubmodule := hST hs
  have hnT : n ∈ T.toSubmodule := by
    rw [← add_sub_cancel_left s n, hsn]
    exact T.toSubmodule.sub_mem t.property hsT
  have hn0 : mk (T.toRepresentation.comp φ) ψ ⟨n, hnT⟩ = 0 := by
    refine map_injective_of_isSmooth hψ (f := T.subtype.res φ) ?_ hK hG hk ?_
    · rw [IntertwiningMap.coe_res, Subrepresentation.coe_subtype]
      exact Subtype.val_injective
    · rw [map_mk, map_zero, IntertwiningMap.coe_res, Subrepresentation.coe_subtype]
      exact hn
  have ht : (S.comap T.subtype).mkQ t = (S.comap T.subtype).mkQ ⟨n, hnT⟩ := by
    rw [← sub_eq_zero, ← map_sub, Subrepresentation.mkQ_comap_subtype_eq_zero_iff]
    simpa [← hsn] using hs
  have hq := map_mk (ψ := ψ) ((S.comap T.subtype).mkQ.res φ) ⟨n, hnT⟩
  rw [hn0, map_zero, IntertwiningMap.coe_res] at hq
  rw [ht, hq]

end Subquotient

/-- **Jacquet's lemma for Whittaker coinvariants**: if `G` is a directed union of compact subgroups
of invertible pro-order, and the twist of `ρ` by `ψ⁻¹` is smooth, for instance because `ρ` and `ψ`
are smooth, then a vector has class `0` in the Whittaker coinvariants of `ψ` if and
only if one of these subgroups averages it to `0` against `ψ⁻¹`. -/
theorem WhittakerCoinvariants.mk_eq_zero_iff_exists_smoothAverage_eq_zero
    {ψ : G →* kˣ} [IsSmooth (charTwist ψ⁻¹ ρ)] [Nonempty ι] (hK : Directed (· ≤ ·) K)
    (hG : ⨆ i, K i = ⊤) (hk : ∀ i, HasUnitProOrder k (K i)) {v : V} :
    mk ρ ψ v = 0 ↔
      ∃ i, smoothAverage ((charTwist ψ⁻¹ ρ).comp (K i).subtype) (hk i) v = 0 := by
  rw [Coinvariants.mk_eq_zero, ← mem_coinvariantsKer_comp_subtype_iff_exists_smoothAverage_eq_zero
    _ hK hG.symm hk, coinvariantsKer_comp_of_surjective _ _ fun g ↦ ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩]

section FunctionSpace

variable {X : Type*} [AddCommGroup X] [Module k X] [IsSmooth ρ] {ψ : G →* kˣ}
  (hψ : IsSmoothCharacter ψ) {U : Subgroup G} (hUo : IsOpen (U : Set G)) (hUψ : U ≤ ψ.ker)
  {e : V →ₗ[k] X} {s : X →ₗ[k] V} (hsU : ∀ x, U ≤ stabilizer ρ (s x)) (hs : ∀ x, e (s x) = x)
  (hs0 : ∀ x, ∀ g ∉ U, e (ρ g (s x)) = 0)

omit [IsSmooth ρ] in
include hUψ hUo hsU hs hs0 in
/-- The value under `e` of the `ψ`-average of `s x` over `C` is `x / [C : U ∩ C]`. -/
private theorem apply_smoothAverage_charTwist_section [IsSmooth (charTwist ψ⁻¹ ρ)]
    {C : Subgroup G} [CompactSpace C] (hC : HasUnitProOrder k C) (x : X) :
    e (smoothAverage ((charTwist ψ⁻¹ ρ).comp C.subtype) hC (s x)) =
      Ring.inverse (U.relIndex C : k) • x := by
  have hst : U.subgroupOf C ≤ stabilizer ((charTwist ψ⁻¹ ρ).comp C.subtype) (s x) := fun c hc ↦ by
    have hψc : ψ c = 1 := hUψ hc
    have hc' : ρ c (s x) = s x := mem_stabilizer.1 (hsU x hc)
    exact mem_stabilizer.2 (by simp [hψc, hc'])
  -- Only the coset of `1` contributes.
  refine (map_smoothAverage_eq_smul_of_support _ hC e (M := ⊥)
    (hUo.preimage continuous_subtypeVal) hst (by simp) fun c hc ↦ ⟨1, one_mem _, ?_⟩).trans ?_
  · by_contra hcU
    exact hc <| by simp [hs0 x c (by simpa [Subgroup.mem_subgroupOf] using hcU)]
  · rw [hs, Subgroup.relIndex_bot_right, Nat.cast_one, mul_one, Subgroup.relIndex]

variable [Nonempty ι] (hK : Directed (· ≤ ·) K) (hG : ⨆ i, K i = ⊤)
  (hk : ∀ i, HasUnitProOrder k (K i))

include hψ hUo hUψ hsU hs hs0 hK hG hk in
/-- **The class of a section determines the vector.** Let `ρ` be a smooth representation of `G` on
`V`, and `ψ` a smooth character of `G`. Let `s : X → V` be a linear section of `e : V → X` with
values in the vectors fixed by an open subgroup `U ≤ ker ψ`, such that the function `g ↦ e (ρ g (s
x))` vanishes outside `U`. If `G` is a directed union of compact subgroups of invertible pro-order,
then `s x` has class `0` in the Whittaker coinvariants only for `x = 0`. -/
theorem WhittakerCoinvariants.mk_section_eq_zero_iff {x : X} : mk ρ ψ (s x) = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero, map_zero]⟩
  have := hψ.inv.isSmooth_charTwist ρ
  obtain ⟨i, hi⟩ := (mk_eq_zero_iff_exists_smoothAverage_eq_zero hK hG hk).1 hx
  have h := apply_smoothAverage_charTwist_section hUo hUψ hsU hs hs0 (hk i) x
  rw [hi, map_zero, eq_comm] at h
  exact ((hk i).isUnit_index (H := U.subgroupOf (K i))
    (hUo.preimage continuous_subtypeVal)).ringInverse.smul_eq_zero.1 h

include hψ hUo hUψ hsU hs hs0 hK hG hk in
/-- **The classes of a section exhaust a function space.** In the situation of
`WhittakerCoinvariants.mk_section_eq_zero_iff`, let `D` be a subrepresentation that contains the
image of `s`, and whose vectors `v` are determined by the functions `g ↦ e (ρ g v)`. Suppose that
`U` is contained in some `K i`. If the function of `v` vanishes outside some `K i`, then `v` has the
class of some `s x`.

Representations by right translation on spaces of functions `G → X` are of this form, with `e` the
evaluation at `1` and `s x` the function with value `x` on `U` and `0` outside `U`. -/
theorem WhittakerCoinvariants.exists_mk_section_eq (D : Subrepresentation ρ)
    (hsD : ∀ x, s x ∈ D) (hD : ∀ v ∈ D, (∀ g, e (ρ g v) = 0) → v = 0)
    (hUK : ∃ i, U ≤ K i) {v : V} (hv : v ∈ D) (hvK : ∃ i, ∀ g ∉ K i, e (ρ g v) = 0) :
    ∃ x, mk ρ ψ (s x) = mk ρ ψ v := by
  have := hψ.inv.isSmooth_charTwist ρ
  obtain ⟨i, hi⟩ := hUK
  obtain ⟨j, hj⟩ := hvK
  obtain ⟨l, hil, hjl⟩ := hK i j
  let τ := (charTwist ψ⁻¹ ρ).comp (K l).subtype
  let y := smoothAverage τ (hk l) v
  refine ⟨(U.relIndex (K l) : k) • e y, sub_eq_zero.1 ?_⟩
  rw [← map_sub, mk_eq_zero_iff_exists_smoothAverage_eq_zero hK hG hk]
  refine ⟨l, ?_⟩
  set v' := s ((U.relIndex (K l) : k) • e y) - v
  have hv' : v' ∈ D := D.toSubmodule.sub_mem (hsD _) hv
  -- The average of the difference vanishes under `e`, and it transforms under `K l` by `ψ`.
  have hu : IsUnit (U.relIndex (K l) : k) :=
    (hk l).isUnit_index (H := U.subgroupOf (K l)) (hUo.preimage continuous_subtypeVal)
  have he : e (smoothAverage τ (hk l) v') = 0 := by
    rw [map_sub, map_sub, apply_smoothAverage_charTwist_section hUo hUψ hsU hs hs0, smul_smul,
      Ring.inverse_mul_cancel _ hu, one_smul, sub_self]
  let D' := ((subrepresentationCharTwistOrderIso ψ⁻¹ ρ).symm D).res (K l).subtype
  have hD' {u : V} : u ∈ D' ↔ u ∈ D := by
    rw [Subrepresentation.mem_res, ← Subrepresentation.mem_toSubmodule,
      toSubmodule_subrepresentationCharTwistOrderIso_symm, Subrepresentation.mem_toSubmodule]
  have hmem : smoothAverage τ (hk l) v' ∈ D :=
    hD'.1 (smoothAverage_apply_mem τ (hk l) D' (hD'.2 hv'))
  have hzero (g : G) (hg : g ∉ K l) : e (ρ g v') = 0 := by
    rw [map_sub, map_sub, hs0 _ _ fun hgU ↦ hg (hil (hi hgU)), hj _ fun hgj ↦ hg (hjl hgj),
      sub_self]
  refine hD _ hmem fun g ↦ ?_
  by_cases hg : g ∈ K l
  · have h := congrArg e (apply_smoothAverage_apply τ (hk l) ⟨g, hg⟩ v')
    rw [he] at h
    have h' : ((ψ g)⁻¹ : kˣ) • e (ρ g (smoothAverage τ (hk l) v')) = 0 := by
      simpa [τ, Units.smul_def] using h
    exact (smul_eq_zero_iff_eq _).1 h'
  · refine (map_smoothAverage_of_forall_apply_eq τ (hk l) (e ∘ₗ ρ g) fun c ↦ ?_).trans (hzero g hg)
    have hgc : g * c ∉ K l := fun h ↦ hg (((K l).mul_mem_cancel_right c.property).1 h)
    have h1 := hzero _ hgc
    rw [map_mul, mul_apply_eq_comp] at h1
    simp [τ, h1, hzero g hg]

end FunctionSpace

/-- **Frobenius reciprocity for the Whittaker coinvariants.** Let `ρ` be a smooth representation of
`G`, let `φ : H → G` be a homomorphism, such as the inclusion of a subgroup, and `ψ` a character of
`H`. The linear forms on the Whittaker coinvariants `V_{H,ψ}` are the intertwining maps from `ρ` to
the smooth induction of `ψ` along `φ`, the space of smooth functions `f` on `G` with
`f (φ h * g) = ψ h * f g`. The form `ℓ` corresponds to `v ↦ (g ↦ ℓ [ρ g v])`. -/
def WhittakerCoinvariants.dualEquivSmoothVectorsCoind (ρ : Representation k G V) [IsSmooth ρ]
    {H : Type*} [Monoid H] (φ : H →* G) (ψ : H →* kˣ) :
    Dual k (WhittakerCoinvariants (ρ.comp φ) ψ) ≃ₗ[k]
      IntertwiningMap ρ ((ofLinearCharacter ψ).coind φ).smoothVectors.toRepresentation :=
  dualEquiv _ ψ ≪≫ₗ coindLiftEquiv φ ρ (ofLinearCharacter ψ) ≪≫ₗ
    IntertwiningMap.liftSmoothVectorsEquiv ρ _

/-- The function on `G` attached to a linear form `ℓ` on `V_{H,ψ}` and a vector `v` is
`g ↦ ℓ [ρ g v]`. -/
@[simp]
theorem WhittakerCoinvariants.dualEquivSmoothVectorsCoind_apply_apply_val_val
    (ρ : Representation k G V) [IsSmooth ρ] {H : Type*} [Monoid H] (φ : H →* G) (ψ : H →* kˣ)
    (ℓ : Dual k (WhittakerCoinvariants (ρ.comp φ) ψ)) (v : V) (g : G) :
    (dualEquivSmoothVectorsCoind ρ φ ψ ℓ v).val.val g = ℓ (mk _ ψ (ρ g v)) := by
  simp [dualEquivSmoothVectorsCoind]

/-- The linear form on `V_{H,ψ}` attached to an intertwining map `Φ` from `ρ` to the smooth
induction of `ψ` sends the class of `v` to the value of `Φ v` at `1`. -/
@[simp]
theorem WhittakerCoinvariants.dualEquivSmoothVectorsCoind_symm_apply_mk (ρ : Representation k G V)
    [IsSmooth ρ] {H : Type*} [Monoid H] (φ : H →* G) (ψ : H →* kˣ)
    (Φ : IntertwiningMap ρ ((ofLinearCharacter ψ).coind φ).smoothVectors.toRepresentation) (v : V) :
    (dualEquivSmoothVectorsCoind ρ φ ψ).symm Φ (mk _ ψ v) = (Φ v).val.val 1 := by
  obtain ⟨ℓ, rfl⟩ := (dualEquivSmoothVectorsCoind ρ φ ψ).surjective Φ
  simp

end Representation
