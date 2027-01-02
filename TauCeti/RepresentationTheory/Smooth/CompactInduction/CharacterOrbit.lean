/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.RepresentationTheory.Coinvariants.CharTwist
public import TauCeti.RepresentationTheory.Smooth.Coinvariants.CharacterFibers.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
import Mathlib.Topology.Maps.Strict.Basic
import TauCeti.RepresentationTheory.Coinduced.Reciprocity

/-!
# Representations over an open orbit of characters are compactly induced

Let `N` be a normal subgroup of a topological group `G`, the image of a commutative topological
group `X` that is paired with `Y` by `(x, y) ↦ ψ (L x y)`. The conjugates of a character `θ` of `N`
are then given by points of `Y`: conjugation by `g` carries `θ` to the character of a point `q g`.
Let `H` be the stabilizer of `θ`, and suppose that the orbit map `q : G → Y` is continuous and open
(`LinearMap.IsOpenCharacterOrbit`).

For a smooth representation `V` of `G`, write `V_{N,θ}` for the twisted coinvariants
(`Representation.toTwistedCoinvariants`), a representation of `H`. This file shows that the map
`v ↦ (g ↦ [ρ g v])` identifies the vectors of `V` supported on the orbit with the compact induction
`c-Ind_H^G V_{N,θ}`, if the pairing is adapted to averaging (`LinearMap.IsAveragingPairing`). If the
orbit consists of all nonzero points of `Y`, then the vectors supported on it are those which die in
the coinvariants `V_N`, and we obtain the exact sequence

`0 → c-Ind_H^G V_{N,θ} → V → V_N → 0`

of Bernstein and Zelevinsky. No finiteness condition is imposed on `V`.

The class of `ρ g v` in `V_{N,θ}` vanishes exactly when `v` dies in the fibre of `V` at `q g`, so
the results of `TauCeti.RepresentationTheory.Smooth.Coinvariants.CharacterFibers.Basic` apply: the
support of a vector is compact, a vector is determined by its fibres, and a function in the compact
induction defines a locally constant family of classes with compact support, which comes from a
vector.

The mirabolic subgroup of `GL (n + 1)` over a nonarchimedean local field is treated in
`TauCeti.RepresentationTheory.Smooth.CompactInduction.Mirabolic`.

## Main definitions

* `LinearMap.IsOpenCharacterOrbit`: the conjugates of `θ` form an open orbit in `Y`.
* `LinearMap.IsOpenCharacterOrbit.toCoind`: the map `v ↦ (g ↦ [ρ g v])`.
* `LinearMap.IsOpenCharacterOrbit.coinvariantsKerEquivCompactInduction`: if the orbit is
  `Y \ {0}`, the isomorphism of the kernel of `V → V_N` with `c-Ind_H^G V_{N,θ}`.
* `LinearMap.IsOpenCharacterOrbit.compactInductionInclusion`: the resulting embedding
  `c-Ind_H^G V_{N,θ} → V`.

## Main results

* `LinearMap.IsOpenCharacterOrbit.toCoind_apply_mem_compactInduction`,
  `LinearMap.IsOpenCharacterOrbit.eq_zero_of_toCoind_apply_eq_zero`,
  `LinearMap.IsOpenCharacterOrbit.exists_toCoind_apply_eq`: the vectors supported on the orbit
  map injectively into the compact induction, and onto it.
* `LinearMap.IsOpenCharacterOrbit.compactInductionInclusion_eq_iff`: the vector attached to a
  function of the compact induction.
* `LinearMap.IsOpenCharacterOrbit.compactInductionInclusion_injective`,
  `LinearMap.IsOpenCharacterOrbit.exact_compactInductionInclusion_toCoinvariantsMkQ`: the exact
  sequence.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive `p`-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), §3.2.
* M. Emerton and D. Helm, *The local Langlands correspondence for `GL_n` in families*, Ann. Sci.
  École Norm. Sup. (4) 47 (2014), §3.1, for coefficient rings other than `ℂ`.
-/

public section

open Multiplicative Representation TauCeti Topology Function

namespace LinearMap

variable {R X Y A G V : Type*} [CommSemiring R] [AddCommGroup X] [Module R X]
  [TopologicalSpace X] [AddCommGroup Y] [Module R Y]
  [TopologicalSpace Y] [CommRing A] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module A V] {N : Subgroup G} [N.Normal]

/-- The conjugates of a character `θ` of a normal subgroup `N` of `G` **form an open orbit** in `Y`.
Here `e` is a continuous surjection onto `N` from a commutative group `X` paired with `Y` by
`(x, y) ↦ ψ (L x y)`, and `q : G → Y` is a continuous open map such that the conjugate of `θ` by `g`
is the character of the point `q g`. Two elements of `G` have the same image under `q` exactly when
they lie in the same right coset of `H`, so `H` stabilizes `θ` and `q` identifies `H \ G` with an
open subset of `Y`. -/
structure IsOpenCharacterOrbit (L : X →ₗ[R] Y →ₗ[R] R) (ψ : AddChar R Aˣ) (θ : N →* Aˣ)
    (e : Multiplicative X →* N) (H : Subgroup G) (q : G → Y) : Prop where
  continuous_hom : Continuous e
  hom_surjective : Surjective e
  apply_conjNormal (g : G) (x : Multiplicative X) :
    θ (MulAut.conjNormal g (e x)) = ψ (L x.toAdd (q g))
  continuous_orbit : Continuous q
  isOpenMap_orbit : IsOpenMap q
  orbit_eq_iff (g g' : G) : q g = q g' ↔ g * g'⁻¹ ∈ H

namespace IsOpenCharacterOrbit

variable {L : X →ₗ[R] Y →ₗ[R] R} {ψ : AddChar R Aˣ} {θ : N →* Aˣ} {e : Multiplicative X →* N}
  {H : Subgroup G} {q : G → Y}

/-- The elements of `H` fix the character `θ`. -/
theorem apply_conjNormal_of_mem (h : IsOpenCharacterOrbit L ψ θ e H q) :
    ∀ g ∈ H, ∀ n, θ (MulAut.conjNormal g n) = θ n := fun g hg n ↦ by
  obtain ⟨x, rfl⟩ := h.hom_surjective n
  have h1 := h.apply_conjNormal 1 x
  rw [map_one, MulAut.one_apply] at h1
  rw [h.apply_conjNormal, h1, (h.orbit_eq_iff g 1).2 (by simpa using hg)]

/-- The vector `ρ g v` dies in the twisted coinvariants `V_{N,θ}` exactly when `v` dies in the fibre
at the point `q g` of the orbit. -/
theorem apply_mem_coinvariantsKer_iff (h : IsOpenCharacterOrbit L ψ θ e H q)
    (ρ : Representation A G V) {g : G} {v : V} :
    ρ g v ∈ Coinvariants.ker (charTwist θ⁻¹ (ρ.comp N.subtype)) ↔
      v ∈ Coinvariants.ker (charTwist (L.pairingChar ψ (q g))⁻¹ (ρ.comp (N.subtype.comp e))) := by
  rw [ρ.apply_mem_coinvariantsKer_charTwist_inv_iff (g := g)
    (θ' := θ.comp (MulAut.conjNormal g).toMonoidHom) fun _ ↦ rfl,
    ← coinvariantsKer_comp_of_surjective _ e h.hom_surjective]
  have : (charTwist (θ.comp (MulAut.conjNormal g).toMonoidHom)⁻¹ (ρ.comp N.subtype)).comp e =
      charTwist (L.pairingChar ψ (q g))⁻¹ (ρ.comp (N.subtype.comp e)) := by
    ext x v
    simp [h.apply_conjNormal]
  rw [this]

/-- The orbit map `g⁻¹ H ↦ q g`, a homeomorphism of `G ⧸ H` onto the open orbit. -/
private theorem exists_isOpenEmbedding [IsTopologicalGroup G]
    (h : IsOpenCharacterOrbit L ψ θ e H q) :
    ∃ r : G ⧸ H → Y, IsOpenEmbedding r ∧ ∀ g : G, r (g⁻¹ : G) = q g := by
  -- By definition `G ⧸ H` is `Quotient (QuotientGroup.leftRel H)` with the quotient topology. The
  -- relation is the kernel of the continuous open map `g ↦ q g⁻¹`, so we argue for that kernel.
  have hker : QuotientGroup.leftRel H = Setoid.ker fun g ↦ q g⁻¹ := Setoid.ext fun a b ↦ by
    rw [QuotientGroup.leftRel_apply, Setoid.ker_def, h.orbit_eq_iff, inv_inv]
  have ho : IsOpenMap fun g ↦ q g⁻¹ := h.isOpenMap_orbit.comp (Homeomorph.inv G).isOpenMap
  have hs := ho.isStrictMap (h.continuous_orbit.comp continuous_inv)
  suffices ∀ s : Setoid G, s = Setoid.ker (fun g ↦ q g⁻¹) →
      ∃ r : Quotient s → Y, IsOpenEmbedding r ∧ ∀ g : G, r (Quotient.mk s g⁻¹) = q g from
    this _ hker
  rintro _ rfl
  refine ⟨Setoid.kerLift _, ⟨isStrictMap_iff_isEmbedding_kerLift.1 hs, ?_⟩, fun g ↦ ?_⟩
  · rw [Setoid.range_kerLift_eq_range]
    exact ho.isOpen_range
  · rw [Setoid.kerLift_mk, inv_inv]

variable (h : IsOpenCharacterOrbit L ψ θ e H q) (ρ : Representation A G V)

/-- The map `v ↦ (g ↦ [ρ g v])` from `V` to the functions on `G` with values in `V_{N,θ}`. -/
noncomputable def toCoind :
    ρ.IntertwiningMap ((ρ.toTwistedCoinvariants h.apply_conjNormal_of_mem).coind H.subtype) :=
  (ρ.toTwistedCoinvariantsMkQ h.apply_conjNormal_of_mem).coindLift

@[simp]
theorem toCoind_apply_apply (v : V) (g : G) :
    (h.toCoind ρ v).val g = Coinvariants.mk _ (ρ g v) := by
  simp [toCoind]

/-- The function `g ↦ [ρ g v]` vanishes at `g` exactly when `v` dies in the fibre at `q g`. -/
theorem toCoind_apply_apply_eq_zero_iff {v : V} {g : G} :
    (h.toCoind ρ v).val g = 0 ↔
      v ∈ Coinvariants.ker (charTwist (L.pairingChar ψ (q g))⁻¹ (ρ.comp (N.subtype.comp e))) := by
  rw [toCoind_apply_apply, Coinvariants.mk_eq_zero, h.apply_mem_coinvariantsKer_iff]

/-- A function `f` in the coinduction can be lifted to vectors: there is a family `w : Y → V` with
`[ρ g (w (q g))] = f g` for all `g`, which vanishes outside the orbit. -/
private theorem exists_forall_toCoind_apply_eq
    (f : (ρ.toTwistedCoinvariants h.apply_conjNormal_of_mem).coindV H.subtype) :
    ∃ w : Y → V, (∀ g, (h.toCoind ρ (w (q g))).val g = f.val g) ∧ ∀ y ∉ Set.range q, w y = 0 := by
  have hw (y : Y) : ∃ w : V, (∀ g, q g = y → (h.toCoind ρ w).val g = f.val g) ∧
      (y ∉ Set.range q → w = 0) := by
    by_cases hy : y ∈ Set.range q
    · obtain ⟨g₀, rfl⟩ := hy
      obtain ⟨u, hu⟩ := Coinvariants.mk_surjective _ (f.val g₀)
      refine ⟨ρ g₀⁻¹ u, fun g hg ↦ ?_, fun hy ↦ (hy ⟨g₀, rfl⟩).elim⟩
      have hm : g * g₀⁻¹ ∈ H := (h.orbit_eq_iff g g₀).1 hg
      have hc := f.property ⟨_, hm⟩ g₀
      rw [Subgroup.subtype_apply, inv_mul_cancel_right, ← hu, toTwistedCoinvariants_apply_mk] at hc
      rw [hc, toCoind_apply_apply, ← mul_apply_eq_comp, ← map_mul]
    · exact ⟨0, fun g hg ↦ (hy ⟨g, hg⟩).elim, fun _ ↦ rfl⟩
  choose w hwf hw0 using hw
  exact ⟨w, fun g ↦ hwf _ g rfl, hw0⟩

variable [IsTopologicalGroup G] [ρ.IsSmooth]

omit [IsTopologicalGroup G] in
include h in
/-- The restriction of a smooth representation to `X` along `e` is smooth. -/
theorem isSmooth_comp : IsSmooth (ρ.comp (N.subtype.comp e)) :=
  IsSmooth.comp (continuous_subtypeVal.comp h.continuous_hom)

/-- If `v` dies in the fibres at all points outside the orbit, then `g ↦ [ρ g v]` lies in the
compact induction. -/
theorem toCoind_apply_mem_compactInduction [ContinuousSub Y]
    (hL : L.HasCharacterReflexiveSubgroups ψ)
    (hLψ : ∀ x, {y | ψ (L x y) = 1} ∈ 𝓝 0) (hψ : ∀ r, ψ r ≠ 1 → IsUnit ((ψ r : A) - 1)) {v : V}
    (hv : ∀ y ∉ Set.range q, v ∈ Coinvariants.ker
      (charTwist (L.pairingChar ψ y)⁻¹ (ρ.comp (N.subtype.comp e)))) :
    h.toCoind ρ v ∈ (ρ.toTwistedCoinvariants h.apply_conjNormal_of_mem).compactInduction := by
  have := h.isSmooth_comp ρ
  obtain ⟨r, hr, hrq⟩ := h.exists_isOpenEmbedding
  refine mem_compactInduction_iff.2 ⟨(h.toCoind ρ).apply_mem_smoothVectors
    (mem_smoothVectors_iff.2 (IsSmooth.isOpen_stabilizer v)), ?_⟩
  have hc := isCompact_setOf_notMem_coinvariantsKer_charTwist_inv
    (τ := ρ.comp (N.subtype.comp e)) hL hLψ hψ v
  convert hr.isInducing.isCompact_preimage' hc fun y hy ↦ ?_ using 1
  · ext x
    obtain ⟨g, rfl⟩ := (QuotientGroup.isOpenQuotientMap_mk_inv (K := H)).surjective x
    rw [coindSupport_mk_inv_mem_iff, Ne, h.toCoind_apply_apply_eq_zero_iff]
    simp [hrq]
  · by_contra hy'
    refine hy (hv y fun ⟨g, hg⟩ ↦ hy' ⟨_, (hrq g).trans hg⟩)

variable [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]

omit [IsTopologicalGroup G] in
/-- A vector `v` which dies in the fibres at all points outside the orbit is determined by the
function `g ↦ [ρ g v]`. -/
theorem eq_zero_of_toCoind_apply_eq_zero (hL : L.HasCharacterReflexiveSubgroups ψ)
    (hLψ : ∀ x, {y | ψ (L x y) = 1} ∈ 𝓝 0) (hψ : ∀ r, ψ r ≠ 1 → IsUnit ((ψ r : A) - 1)) {v : V}
    (hv : ∀ y ∉ Set.range q, v ∈ Coinvariants.ker
      (charTwist (L.pairingChar ψ y)⁻¹ (ρ.comp (N.subtype.comp e))))
    (h0 : h.toCoind ρ v = 0) : v = 0 := by
  have := h.isSmooth_comp ρ
  refine eq_zero_of_forall_mem_coinvariantsKer_charTwist_inv (τ := ρ.comp (N.subtype.comp e))
    hL hLψ hψ fun y ↦ ?_
  by_cases hy : y ∈ Set.range q
  · obtain ⟨g, rfl⟩ := hy
    rw [← h.toCoind_apply_apply_eq_zero_iff, h0, Submodule.coe_zero, Pi.zero_apply]
  · exact hv y hy

/-- Every function in the compact induction is `g ↦ [ρ g v]` for some `v` which dies in the fibres
at all points outside the orbit. -/
theorem exists_toCoind_apply_eq (hL : L.HasCharacterReflexiveSubgroups ψ)
    (hψ : ∀ r, ψ r ≠ 1 → IsUnit ((ψ r : A) - 1))
    {f : (ρ.toTwistedCoinvariants h.apply_conjNormal_of_mem).coindV H.subtype}
    (hf : f ∈ (ρ.toTwistedCoinvariants h.apply_conjNormal_of_mem).compactInduction) :
    ∃ v, (∀ y ∉ Set.range q, v ∈ Coinvariants.ker
      (charTwist (L.pairingChar ψ y)⁻¹ (ρ.comp (N.subtype.comp e)))) ∧ h.toCoind ρ v = f := by
  classical
  have := h.isSmooth_comp ρ
  obtain ⟨r, hr, hrq⟩ := h.exists_isOpenEmbedding
  obtain ⟨hfs, hfc⟩ := mem_compactInduction_iff.1 hf
  obtain ⟨w, hwf, hw0⟩ := h.exists_forall_toCoind_apply_eq ρ f
  have hsub {v : V} {g : G} : v - w (q g) ∈ Coinvariants.ker
      (charTwist (L.pairingChar ψ (q g))⁻¹ (ρ.comp (N.subtype.comp e))) ↔
      (h.toCoind ρ v).val g = f.val g := by
    rw [← h.toCoind_apply_apply_eq_zero_iff, map_sub, ← hwf g, Submodule.coe_sub,
      Pi.sub_apply, sub_eq_zero]
  have hoff : ∀ y ∉ r '' coindSupport f, w y ∈ Coinvariants.ker
      (charTwist (L.pairingChar ψ y)⁻¹ (ρ.comp (N.subtype.comp e))) := fun y hy ↦ by
    by_cases hy' : y ∈ Set.range q
    · obtain ⟨g, rfl⟩ := hy'
      rw [← h.toCoind_apply_apply_eq_zero_iff, hwf g]
      by_contra hne
      exact hy ⟨_, coindSupport_mk_inv_mem_iff.2 hne, hrq g⟩
    · simp [hw0 y hy']
  have hloc : ∀ y ∈ r '' coindSupport f, ∃ u, ∀ᶠ t in 𝓝 y, u - w t ∈ Coinvariants.ker
      (charTwist (L.pairingChar ψ t)⁻¹ (ρ.comp (N.subtype.comp e))) := by
    rintro _ ⟨x, -, rfl⟩
    obtain ⟨g₀, rfl⟩ := (QuotientGroup.isOpenQuotientMap_mk_inv (K := H)).surjective x
    simp only [hrq]
    -- The functions of `w (q g₀)` and `f` are locally constant, and they agree at `g₀`.
    have h₁ := isLocallyConstant_coindV_of_mem_smoothVectors
      ((h.toCoind ρ).apply_mem_smoothVectors (mem_smoothVectors_iff.2
        (IsSmooth.isOpen_stabilizer (ρ := ρ) (w (q g₀)))))
    have h₂ := isLocallyConstant_coindV_of_mem_smoothVectors hfs
    have h₃ : {g | (h.toCoind ρ (w (q g₀))).val g = f.val g} ∈ 𝓝 g₀ := by
      filter_upwards [h₁.eventually_eq g₀, h₂.eventually_eq g₀] with g hg₁ hg₂
      exact hg₁.trans ((hwf g₀).trans hg₂.symm)
    refine ⟨w (q g₀), Filter.mem_of_superset (h.isOpenMap_orbit.image_mem_nhds h₃) ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact hsub.2 hg
  obtain ⟨v, hv⟩ := exists_forall_sub_mem_coinvariantsKer_charTwist_inv
    (τ := ρ.comp (N.subtype.comp e)) hL hψ (hfc.image hr.continuous) w hoff hloc
  refine ⟨v, fun y hy ↦ ?_, Subtype.ext <| funext fun g ↦ hsub.1 (hv (q g))⟩
  simpa [hw0 y hy] using hv y

variable (hL : L.IsAveragingPairing ψ) (hq : Set.range q = {0}ᶜ)

omit [IsTopologicalGroup G] [ρ.IsSmooth] [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y] in
include h in
/-- The fibre at `0` is the module of `N`-coinvariants. -/
theorem coinvariantsKer_charTwist_inv_pairingChar_zero :
    Coinvariants.ker (charTwist (L.pairingChar ψ 0)⁻¹ (ρ.comp (N.subtype.comp e))) =
      Coinvariants.ker (ρ.comp N.subtype) := by
  have h1 : (L.pairingChar ψ 0)⁻¹ = 1 := by ext; simp
  rw [h1, charTwist_one, ← MonoidHom.comp_assoc,
    coinvariantsKer_comp_of_surjective _ e h.hom_surjective]

omit [IsTopologicalGroup G] [ρ.IsSmooth] [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y] in
include h hq in
/-- If the orbit consists of the nonzero points, then the `N`-coinvariants are the only fibre
outside the orbit. -/
private theorem mem_coinvariantsKer_iff {v : V} :
    v ∈ Coinvariants.ker (ρ.comp N.subtype) ↔ ∀ y ∉ Set.range q, v ∈ Coinvariants.ker
      (charTwist (L.pairingChar ψ y)⁻¹ (ρ.comp (N.subtype.comp e))) := by
  rw [← h.coinvariantsKer_charTwist_inv_pairingChar_zero ρ]
  simp [hq]

omit [IsTopologicalAddGroup X] in
/-- The map `v ↦ (g ↦ [ρ g v])` from `V(N)` to the compact induction. -/
private noncomputable def kerToCompactInduction :
    (ρ.toCoinvariantsKer N).IntertwiningMap
      (ρ.toTwistedCoinvariants h.apply_conjNormal_of_mem).compactInduction.toRepresentation :=
  ((h.toCoind ρ).comp
    (Rep.subtype (Rep.of ρ) _ (Coinvariants.le_comap_ker ρ N)).hom).codRestrict _ fun v ↦ by
    rw [IntertwiningMap.comp_apply, Rep.subtype_hom_toFun]
    exact h.toCoind_apply_mem_compactInduction ρ hL.hasCharacterReflexiveSubgroups
      hL.setOf_apply_eq_one_mem_nhds hL.isUnit_sub_one
      ((h.mem_coinvariantsKer_iff ρ hq).1 v.property)

omit [IsTopologicalAddGroup X] in
private theorem coe_kerToCompactInduction_apply (v : Coinvariants.ker (ρ.comp N.subtype)) :
    (h.kerToCompactInduction ρ hL hq v).val = h.toCoind ρ v :=
  (IntertwiningMap.codRestrict_apply_coe _ _ _ v).trans <| by
    rw [IntertwiningMap.comp_apply, Rep.subtype_hom_toFun]

private theorem kerToCompactInduction_bijective :
    Bijective (h.kerToCompactInduction ρ hL hq) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext ?_, fun f ↦ ?_⟩
  · refine h.eq_zero_of_toCoind_apply_eq_zero ρ hL.hasCharacterReflexiveSubgroups
      hL.setOf_apply_eq_one_mem_nhds hL.isUnit_sub_one
      ((h.mem_coinvariantsKer_iff ρ hq).1 v.property) ?_
    rw [← h.coe_kerToCompactInduction_apply ρ hL hq, hv, Submodule.coe_zero]
  · obtain ⟨v, hv, hvf⟩ := h.exists_toCoind_apply_eq ρ hL.hasCharacterReflexiveSubgroups
      hL.isUnit_sub_one f.property
    exact ⟨⟨v, (h.mem_coinvariantsKer_iff ρ hq).2 hv⟩,
      Subtype.ext ((h.coe_kerToCompactInduction_apply ρ hL hq _).trans hvf)⟩

/-- If the orbit of `θ` consists of the nonzero points of `Y`, then `v ↦ (g ↦ [ρ g v])` is an
isomorphism from the kernel of `V → V_N` to the compact induction `c-Ind_H^G V_{N,θ}`. -/
noncomputable def coinvariantsKerEquivCompactInduction :
    (ρ.toCoinvariantsKer N).Equiv
      (ρ.toTwistedCoinvariants h.apply_conjNormal_of_mem).compactInduction.toRepresentation :=
  (h.kerToCompactInduction ρ hL hq).ofBijective
    (h.kerToCompactInduction_bijective ρ hL hq)

/-- The isomorphism sends `v` to the function `g ↦ [ρ g v]`. -/
@[simp]
theorem coinvariantsKerEquivCompactInduction_apply_apply
    (v : Coinvariants.ker (ρ.comp N.subtype)) (g : G) :
    (h.coinvariantsKerEquivCompactInduction ρ hL hq v).val.val g =
      Coinvariants.mk _ (ρ g v) := by
  rw [coinvariantsKerEquivCompactInduction, IntertwiningMap.coe_ofBijective,
    coe_kerToCompactInduction_apply, toCoind_apply_apply]

/-- If the orbit of `θ` consists of the nonzero points of `Y`, the embedding of the compact
induction `c-Ind_H^G V_{N,θ}` into `V`. It sends a function `f` to the vector `v` of the kernel of
`V → V_N` with `[ρ g v] = f g` for all `g`. -/
noncomputable def compactInductionInclusion :
    IntertwiningMap
      (ρ.toTwistedCoinvariants h.apply_conjNormal_of_mem).compactInduction.toRepresentation ρ :=
  (Rep.subtype (Rep.of ρ) _ (Coinvariants.le_comap_ker ρ N)).hom.comp
    (h.coinvariantsKerEquivCompactInduction ρ hL hq).symm.toIntertwiningMap

/-- The embedding of the compact induction sends the function `g ↦ [ρ g v]` back to `v`. -/
@[simp]
theorem compactInductionInclusion_coinvariantsKerEquivCompactInduction
    (v : Coinvariants.ker (ρ.comp N.subtype)) :
    h.compactInductionInclusion ρ hL hq
      (h.coinvariantsKerEquivCompactInduction ρ hL hq v) = v := by
  rw [compactInductionInclusion, IntertwiningMap.comp_apply, Equiv.coe_toIntertwiningMap,
    (h.coinvariantsKerEquivCompactInduction ρ hL hq).symm_apply_apply, Rep.subtype_hom_toFun]

/-- The function `f` in the compact induction is `g ↦ [ρ g v]` for its image `v` in `V`. -/
@[simp]
theorem coinvariantsMk_apply_compactInductionInclusion
    (f : (ρ.toTwistedCoinvariants h.apply_conjNormal_of_mem).compactInduction.toSubmodule) (g : G) :
    Coinvariants.mk (charTwist θ⁻¹ (ρ.comp N.subtype))
      (ρ g (h.compactInductionInclusion ρ hL hq f)) = f.val.val g := by
  obtain ⟨v, rfl⟩ := EquivLike.surjective (h.coinvariantsKerEquivCompactInduction ρ hL hq) f
  rw [compactInductionInclusion_coinvariantsKerEquivCompactInduction,
    coinvariantsKerEquivCompactInduction_apply_apply]

/-- The image of `f` in `V` is the only vector `v` with zero class in `V_N` and `[ρ g v] = f g` for
all `g`. -/
theorem compactInductionInclusion_eq_iff
    {f : (ρ.toTwistedCoinvariants h.apply_conjNormal_of_mem).compactInduction.toSubmodule} {v : V} :
    h.compactInductionInclusion ρ hL hq f = v ↔ v ∈ Coinvariants.ker (ρ.comp N.subtype) ∧
      ∀ g, Coinvariants.mk (charTwist θ⁻¹ (ρ.comp N.subtype)) (ρ g v) = f.val.val g := by
  refine ⟨?_, fun ⟨hv, hf⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨?_, h.coinvariantsMk_apply_compactInductionInclusion ρ hL hq f⟩
    obtain ⟨v, rfl⟩ := EquivLike.surjective (h.coinvariantsKerEquivCompactInduction ρ hL hq) f
    rw [compactInductionInclusion_coinvariantsKerEquivCompactInduction]
    exact v.property
  · obtain rfl : h.coinvariantsKerEquivCompactInduction ρ hL hq ⟨v, hv⟩ = f :=
      Subtype.ext <| Subtype.ext <| funext fun g ↦ by
        rw [coinvariantsKerEquivCompactInduction_apply_apply, hf]
    rw [compactInductionInclusion_coinvariantsKerEquivCompactInduction]

/-- The map from the compact induction `c-Ind_H^G V_{N,θ}` to `V` is injective. -/
theorem compactInductionInclusion_injective :
    Injective (h.compactInductionInclusion ρ hL hq) := fun f f' hf ↦
  Subtype.ext <| Subtype.ext <| funext fun g ↦ by
    rw [← h.coinvariantsMk_apply_compactInductionInclusion ρ hL hq, hf, coinvariantsMk_apply_compactInductionInclusion]

/-- **The Bernstein–Zelevinsky exact sequence**: if the orbit of `θ` consists of the nonzero points
of `Y`, then the image of `c-Ind_H^G V_{N,θ}` in `V` is the kernel of `V → V_N`. -/
theorem exact_compactInductionInclusion_toCoinvariantsMkQ :
    Exact (h.compactInductionInclusion ρ hL hq) (ρ.toCoinvariantsMkQ N) := by
  have hcomp : ⇑(h.compactInductionInclusion ρ hL hq) =
      (Coinvariants.ker (ρ.comp N.subtype)).subtype ∘ₗ
        (h.coinvariantsKerEquivCompactInduction ρ hL hq).symm.toLinearEquiv.toLinearMap :=
    funext fun f ↦ by
      rw [compactInductionInclusion, IntertwiningMap.comp_apply, Rep.subtype_hom_toFun]
      simp
  rw [hcomp]
  -- The quotient map to the coinvariants is `Submodule.mkQ` of its kernel by definition.
  exact LinearEquiv.precomp_exact_iff_exact.2 (exact_subtype_mkQ _)

end IsOpenCharacterOrbit

end LinearMap
