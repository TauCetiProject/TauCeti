/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Above
public import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Inertia

/-!
# Homomorphisms of L-groups are unramified almost everywhere

Let `F` be a number field, let `W` be a topological group acting on affine groups `G₁` and `G₂` over
a field `k`, and let `ρ : G₁(K) ⋊ W → G₂(K) ⋊ W` be a continuous homomorphism over `W`, where `K` is
a normed `k`-algebra such as `ℂ`. Assume that `G₂` is of finite type over `k` and that a
neighbourhood of `1` in `W` acts trivially on `G₂`. This file proves that `ρ` is unramified on
almost all members of certain families of subgroups of `W` indexed by the finite places of `F`. No
semisimplicity is assumed, so this applies to L-homomorphisms that are not admissible.

* For the Galois form, `W` is the absolute Galois group of `F`. There is a finite normal extension
  `L/F` such that `ρ` is unramified on `Gal(Fᵃˡᵍ/L)`, and `ρ` is unramified at all places that are
  unramified in `L`. So `ρ` is unramified at all but finitely many finite places of `F`.
* For the Weil form, `W` is any topological group with a continuous homomorphism from the idele
  class group `C_L` of an extension `L/F`. The case in mind is the relative Weil group `W_{L/F}`, an
  extension of `Gal(L/F)` by `C_L`. If `I v` are subgroups of `W` such that `I v` lies in the image
  of the local units above `v` for almost all `v`, then `ρ` is unramified on `I v` for almost all
  `v`. This containment is a hypothesis: the file does not construct `W_{L/F}`, and it does not
  prove the containment for the inertia groups in it.

## Main results

* `TauCeti.Langlands.LGroup.exists_isUnramifiedOn_fixingSubgroup`: over the absolute Galois group,
  `ρ` is unramified on the Galois group of a finite normal extension.
* `TauCeti.Langlands.LGroup.IsUnramifiedOn.inertiaGroup`: if `ρ` is unramified on the Galois group
  of a finite extension, then it is unramified at the places that are unramified in this extension.
* `TauCeti.Langlands.LGroup.eventually_isUnramifiedOn_inertiaGroup`: over the absolute Galois group,
  `ρ` is unramified at almost all places.
* `TauCeti.Langlands.LGroup.eventually_isUnramifiedOn_of_le_unitsAboveIdeleClass`: over a group `W`
  that receives `C_L`, `ρ` is unramified on almost all members of a family of subgroups, if almost
  all of them lie in the images of the local units.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§8 and 15.
* J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
-/

public section

noncomputable section

open CategoryTheory Filter IsDedekindDomain NumberField SemidirectProduct TauCeti.GaloisRep
  TauCeti.GlobalNumberFields Topology

namespace TauCeti.Langlands.LGroup

universe u

section Ramification

variable {F : Type*} [Field F] [NumberField F] {k : Type u} [CommRing k]
  {H₁ H₂ : _root_.CommHopfAlgCat.{u} k} {σ₁ : Field.absoluteGaloisGroup F →* Aut H₁}
  {σ₂ : Field.absoluteGaloisGroup F →* Aut H₂} {K : Type*} [CommRing K] [Algebra k K]
  {ρ : LGroup σ₁ K →* LGroup σ₂ K}

/-- If `ρ` is unramified on the Galois group of a finite extension `L/F`, then it is
unramified at every finite place `v` of `F` that is unramified in `L`, that is, on the inertia group
of each prime above `v`. -/
theorem IsUnramifiedOn.inertiaGroup {L : IntermediateField F (AlgebraicClosure F)} [NumberField L]
    (h : IsUnramifiedOn ρ L.fixingSubgroup)
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} [Q.IsPrime]
    {v : HeightOneSpectrum (𝓞 F)} (hQ : Q.under (𝓞 F) = v.asIdeal)
    (hv : v ∉ Chebotarev.ramifiedPrimes F L) : IsUnramifiedOn ρ (inertiaGroup F Q) := by
  -- `L` lies in the maximal extension that is unramified outside the places that ramify in `L`.
  have hL : L ≤ RestrictedRamification.maxUnramifiedOutside F (AlgebraicClosure F)
      (Chebotarev.ramifiedPrimes F L) :=
    RestrictedRamification.le_maxUnramifiedOutside fun v hv ↦
      (Chebotarev.notMem_ramifiedPrimes_iff_isUnramifiedIn v).mp hv
  exact h.mono <| (RestrictedRamification.inertiaGroup_le_fixingSubgroup_maxUnramifiedOutside
    (Finset.mem_coe.not.mpr hv) Q hQ).trans (IntermediateField.fixingSubgroup_le hL)

end Ramification

section Galois

variable {F : Type*} [Field F] {k : Type u} [Field k] {H₁ H₂ : _root_.CommHopfAlgCat.{u} k}
  {σ₁ : Field.absoluteGaloisGroup F →* Aut H₁} {σ₂ : Field.absoluteGaloisGroup F →* Aut H₂}
  [Algebra.FiniteType k H₂] {K : Type*} [NormedCommRing K] [NormSMulClass ℤ K] [Algebra k K]
  {ρ : LGroup σ₁ K →* LGroup σ₂ K}

/-- **Finite level.** Let `ρ` be a homomorphism of L-groups over the absolute Galois group of `F`
whose restriction to the Galois group is continuous at `1`, with `G₂` of finite type over the field
`k` and with points in a normed `k`-algebra `K` such as `ℂ` (`NormSMulClass ℤ K`). Let a
neighbourhood of `1` in the Galois group act trivially on `G₂`. Then there is a finite normal
extension `L/F` such that `ρ` is unramified on `Gal(Fᵃˡᵍ/L)`. -/
theorem exists_isUnramifiedOn_fixingSubgroup (hρ : rightHom.comp ρ = rightHom)
    (hc : ContinuousAt (fun w ↦ ρ (inr w)) 1)
    (hσ : (σ₂.ker : Set (Field.absoluteGaloisGroup F)) ∈ 𝓝 1) :
    ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ Normal F L ∧
      IsUnramifiedOn ρ L.fixingSubgroup := by
  obtain ⟨N, hN, h⟩ := exists_mem_nhds_one_forall_isUnramifiedOn hρ hc hσ
    (PointTopology.hasNoSmallSubgroups_of_finiteType k H₂ K)
  obtain ⟨L, hL, hL', hLN⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F) N).mp hN
  exact ⟨L, hL, hL', h _ hLN⟩

/-- **Homomorphisms of L-groups are unramified almost everywhere: the Galois form.** Under the
hypotheses of `TauCeti.Langlands.LGroup.exists_isUnramifiedOn_fixingSubgroup`, for a number field
`F`, the homomorphism `ρ` is unramified at all but finitely many finite places `v` of `F`: it is
unramified on the inertia group of each prime above `v`. -/
theorem eventually_isUnramifiedOn_inertiaGroup [NumberField F] (hρ : rightHom.comp ρ = rightHom)
    (hc : ContinuousAt (fun w ↦ ρ (inr w)) 1)
    (hσ : (σ₂.ker : Set (Field.absoluteGaloisGroup F)) ∈ 𝓝 1) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      ∀ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsPrime →
        Q.under (𝓞 F) = v.asIdeal → IsUnramifiedOn ρ (inertiaGroup F Q) := by
  obtain ⟨L, _, _, h⟩ := exists_isUnramifiedOn_fixingSubgroup hρ hc hσ
  filter_upwards [eventually_inertiaGroup_le_of_isOpen L.fixingSubgroup_isOpen] with v hv Q hQ hQv
  exact h.mono (hv Q hQ hQv)

end Galois

section Weil

variable {F L : Type*} [Field F] [Field L] [NumberField L] [Algebra F L] {k : Type u} [Field k]
  {H₁ H₂ : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H₂] {W : Type*} [Group W]
  [TopologicalSpace W] {σ₁ : W →* Aut H₁} {σ₂ : W →* Aut H₂}
  {K : Type*} [NormedCommRing K] [NormSMulClass ℤ K] [Algebra k K] {ρ : LGroup σ₁ K →* LGroup σ₂ K}

/-- **Homomorphisms of L-groups are unramified almost everywhere: groups that receive the idele
classes.** Let `W` be a topological group with a continuous homomorphism `j` from the idele class
group `C_L`, for example the relative Weil group `W_{L/F}`. Let `I v`, for the finite places `v` of
`F`, be subgroups of `W` such that for almost all `v` the subgroup `I v` is contained in the image
of the local units above `v`. Let `ρ` be a homomorphism of L-groups over `W` whose restriction to
`W` is continuous at `1`, with `G₂` of finite type over the field `k` and with points in a normed
`k`-algebra `K` such as `ℂ` (`NormSMulClass ℤ K`). Let a neighbourhood of `1` in `W` act trivially
on `G₂`. Then `ρ` is unramified on `I v` for almost all `v`. -/
theorem eventually_isUnramifiedOn_of_le_unitsAboveIdeleClass (hρ : rightHom.comp ρ = rightHom)
    (hc : ContinuousAt (fun w ↦ ρ (inr w)) 1) (hσ : (σ₂.ker : Set W) ∈ 𝓝 1)
    (j : IdeleClassGroup (𝓞 L) L →ₜ* W) {I : HeightOneSpectrum (𝓞 F) → Subgroup W}
    (hI : ∀ᶠ v in cofinite, I v ≤ (unitsAboveIdeleClass L v).map j.toMonoidHom) :
    ∀ᶠ v in cofinite, IsUnramifiedOn ρ (I v) := by
  have hj := (tendsto_image_smallSets.mpr (j.continuous.tendsto' 1 1 (_root_.map_one j))).comp
    (tendsto_unitsAboveIdeleClass F L)
  have h := eventually_isUnramifiedOn hρ hc hσ
    (PointTopology.hasNoSmallSubgroups_of_finiteType k H₂ K)
    (I := fun v : HeightOneSpectrum (𝓞 F) ↦ (unitsAboveIdeleClass L v).map j.toMonoidHom)
    (hj.congr fun v ↦ (Subgroup.coe_map j.toMonoidHom _).symm)
  filter_upwards [h, hI] with v hv hIv using hv.mono hIv

end Weil

end TauCeti.Langlands.LGroup
