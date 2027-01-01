/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
import TauCeti.RepresentationTheory.Dual

/-!
# Fixed vectors of the smooth dual

For a smooth representation and a compact open subgroup of invertible pro-order, restriction
identifies the fixed smooth functionals with the algebraic dual of the fixed vectors. Its inverse
extends a functional by precomposing with the averaging projector. This fixed-space dual
equivalence commutes with smooth transposes for compact open subgroups of invertible pro-order.
A smooth functional fixed by a compact subgroup of invertible pro-order, open or not, is determined
by its values on the fixed vectors (`Representation.smoothDual_ext_of_invariants`). Every smooth
functional is fixed by a compact open subgroup of invertible pro-order as soon as one exists
(`Representation.exists_openSubgroup_forall_apply_eq`). In that case the smooth dual also separates
points, if the module is projective (`Representation.exists_smoothDual_apply_ne_zero`).
The general restriction square for every subgroup is proved in `RepresentationTheory.Invariants`.

Over a field, fixed smooth functionals lift along an injective map into a smooth representation
at a prescribed compact open subgroup of invertible pro-order. For two smooth representations,
injectivity only on that subgroup's fixed vectors suffices. Cofinality of these subgroups turns
prescribed-subgroup lifting into surjectivity of the smooth transpose
(`Representation.IntertwiningMap.smoothDualMap_surjective_of_injective`, and
`Representation.IntertwiningMap.exists_dualMap_eq_of_injective` for the unbundled transpose).

## References

* J. Bernstein, *Representations of p-adic groups*, Chapter I, §2.2, Proposition 6 and Lemma 5.
* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §§2.8–2.9.
-/

public section

open Module

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] (ρ : Representation A G V) [IsSmooth ρ]

/-- If some compact open subgroup `U₀` has invertible pro-order, then every smooth functional is
fixed by a compact open subgroup of invertible pro-order. -/
theorem exists_openSubgroup_forall_apply_eq {A G V : Type*} [CommSemiring A] [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V]
    (ρ : Representation A G V) {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (hA : TauCeti.HasUnitProOrder A U₀) (l : ρ.dual.smoothVectors.toSubmodule) :
    ∃ (K : OpenSubgroup G) (_ : IsCompact (K : Set G)), TauCeti.HasUnitProOrder A K ∧
      ∀ k ∈ K, ∀ v, l.val (ρ k v) = l.val v :=
  have ⟨K, hK, hKA, hl⟩ :=
    exists_openSubgroup_forall_apply_eq_self_of_mem_smoothVectors ρ.dual hU₀ hA l.property
  ⟨K, hK, hKA, fun k hk ↦ mem_stabilizer_dual_iff.1 (mem_stabilizer.2 (hl k hk))⟩

omit [IsSmooth ρ] in
/-- Two smooth functionals that are fixed by a compact subgroup of invertible pro-order, on which
the representation is smooth, agree if they agree on its fixed vectors. -/
theorem smoothDual_ext_of_invariants (K : Subgroup G) [CompactSpace K] [IsSmooth (ρ.comp K.subtype)]
    (hK : TauCeti.HasUnitProOrder A K) {l l' : ρ.dual.smoothVectors.toSubmodule}
    (hl : ∀ u ∈ K, ∀ v, l.val (ρ u v) = l.val v) (hl' : ∀ u ∈ K, ∀ v, l'.val (ρ u v) = l'.val v)
    (h : ∀ v, (∀ u ∈ K, ρ u v = v) → l.val v = l'.val v) : l = l' :=
  Subtype.ext <| linearMap_ext_of_invariants (ρ.comp K.subtype) hK (fun u ↦ hl u u.property)
    (fun u ↦ hl' u u.property) fun v hv ↦ h v fun u hu ↦ hv ⟨u, hu⟩

omit [IsSmooth ρ] in
/-- A linear form is a smooth vector of the dual exactly when, for some open subgroup `K`, it
vanishes on the span `V(K)` of the vectors `k w - w` with `k ∈ K`. -/
theorem mem_smoothVectors_dual_iff_exists_openSubgroup_coinvariantsKer_le {l : Dual A V} :
    l ∈ ρ.dual.smoothVectors ↔ ∃ K : OpenSubgroup G,
      Coinvariants.ker (ρ.comp K.toSubgroup.subtype) ≤ LinearMap.ker l := by
  simp_rw [mem_smoothVectors_iff_exists_openSubgroup_mem_invariants, ← dual_comp,
    ← dualAnnihilator_coinvariantsKer, Submodule.mem_dualAnnihilator, IsMemLE.le_iff_mem_imp_mem,
    LinearMap.mem_ker]

omit [IsSmooth ρ] in
/-- For an open subgroup `K`, every linear form on the coinvariants `V_K` induces a smooth linear
form on `V`. -/
theorem comp_coinvariantsMk_mem_smoothVectors_dual (K : OpenSubgroup G)
    (l : Dual A (Coinvariants (ρ.comp K.toSubgroup.subtype))) :
    l ∘ₗ Coinvariants.mk (ρ.comp K.toSubgroup.subtype) ∈ ρ.dual.smoothVectors :=
  ρ.mem_smoothVectors_dual_iff_exists_openSubgroup_coinvariantsKer_le.2
    ⟨K, (Coinvariants.ker_mk _).ge.trans (LinearMap.ker_le_ker_comp _ l)⟩

/-- If some compact open subgroup `U₀` has invertible pro-order, then every smooth functional `l`
factors through an average: `l ∘ e_K = l` for some compact open subgroup `K` of invertible
pro-order. -/
theorem exists_openSubgroup_comp_smoothAverage_eq {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder A U₀) {l : Dual A V}
    (hl : l ∈ ρ.dual.smoothVectors) :
    ∃ (K : OpenSubgroup G) (_ : CompactSpace K) (hK : TauCeti.HasUnitProOrder A K),
      l ∘ₗ smoothAverage (ρ.comp K.toSubgroup.subtype) hK = l :=
  have ⟨K, hKc, hK, h⟩ := ρ.exists_openSubgroup_forall_apply_eq hU₀ hA ⟨l, hl⟩
  have := isCompact_iff_compactSpace.1 hKc
  ⟨K, this, hK, LinearMap.ext fun v ↦
    map_smoothAverage_of_forall_apply_eq (ρ.comp K.toSubgroup.subtype) hK l fun k ↦
      h k k.property v⟩

section Invariants

variable (U : OpenSubgroup G) [CompactSpace U] (hU : TauCeti.HasUnitProOrder A U)

/-- A linear form composed with the averaging projector of an open subgroup is a smooth vector of
the dual. -/
theorem comp_smoothAverage_mem_smoothVectors_dual (l : Dual A V) :
    l ∘ₗ smoothAverage (ρ.comp U.toSubgroup.subtype) hU ∈ ρ.dual.smoothVectors :=
  ρ.mem_smoothVectors_dual_iff_exists_openSubgroup_coinvariantsKer_le.2
    ⟨U, (ker_smoothAverage (ρ.comp U.toSubgroup.subtype) hU).ge.trans
      (LinearMap.ker_le_ker_comp _ l)⟩

private noncomputable def smoothDualInvariantsEquivAlgebraic :
    invariants (V := ρ.dual.smoothVectors.toSubmodule)
        (ρ.smoothDual.comp U.toSubgroup.subtype) ≃ₗ[A]
      (dual (ρ.comp U.toSubgroup.subtype)).invariants :=
  ρ.dual.smoothVectorsInvariantsEquiv U ≪≫ₗ
    LinearEquiv.ofEq _ _ (by rw [dual_comp])

omit [IsSmooth ρ] [CompactSpace U] in
private theorem smoothDualInvariantsEquivAlgebraic_apply
    (f : invariants (V := ρ.dual.smoothVectors.toSubmodule)
      (ρ.smoothDual.comp U.toSubgroup.subtype)) :
    (ρ.smoothDualInvariantsEquivAlgebraic U f).val = f.val.val := by
  simp only [smoothDualInvariantsEquivAlgebraic, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, smoothVectorsInvariantsEquiv_apply]

omit [IsSmooth ρ] [CompactSpace U] in
private theorem smoothDualInvariantsEquivAlgebraic_symm_apply
    (f : (dual (ρ.comp U.toSubgroup.subtype)).invariants) :
    ((ρ.smoothDualInvariantsEquivAlgebraic U).symm f).val.val = f.val := by
  simp only [smoothDualInvariantsEquivAlgebraic, LinearEquiv.symm_trans_apply,
    smoothVectorsInvariantsEquiv_symm_apply, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]

/-- For a smooth representation and a compact open subgroup `U` of pro-order invertible in the
coefficient ring, restriction identifies the `U`-fixed smooth functionals with the dual of the
`U`-fixed vectors. The inverse extends a functional by averaging its argument over `U`. -/
noncomputable def smoothDualInvariantsEquiv :
    invariants (V := ρ.dual.smoothVectors.toSubmodule)
        (ρ.smoothDual.comp U.toSubgroup.subtype) ≃ₗ[A]
      Dual A (invariants (ρ.comp U.toSubgroup.subtype)) :=
  let σ : Representation A U V := ρ.comp U.toSubgroup.subtype
  letI : IsSmooth σ := IsSmooth.comp (ρ := ρ) continuous_subtypeVal
  ρ.smoothDualInvariantsEquivAlgebraic U ≪≫ₗ
    σ.dualInvariantsEquivOfProjection (σ.isProj_smoothAverage hU)
    (σ.smoothAverage_apply_apply hU) fun f hf v ↦
      σ.map_smoothAverage_of_forall_apply_eq hU f
        (fun u ↦ TauCeti.Representation.apply_of_mem_invariants_dual hf u v)

/-- The fixed-space dual equivalence evaluates a fixed smooth functional by restriction to the
fixed vectors. -/
@[simp]
theorem smoothDualInvariantsEquiv_apply
    (f : invariants (V := ρ.dual.smoothVectors.toSubmodule)
      (ρ.smoothDual.comp U.toSubgroup.subtype))
    (v : invariants (ρ.comp U.toSubgroup.subtype)) :
    ρ.smoothDualInvariantsEquiv U hU f v = f.val.val v := by
  simp only [smoothDualInvariantsEquiv, LinearEquiv.trans_apply,
    dualInvariantsEquivOfProjection_apply, smoothDualInvariantsEquivAlgebraic_apply]

/-- The inverse fixed-space dual equivalence extends a functional by averaging its argument
over `U` before evaluation. -/
@[simp]
theorem smoothDualInvariantsEquiv_symm_apply (l : Dual A (invariants (ρ.comp U.toSubgroup.subtype)))
    (v : V) :
    ((ρ.smoothDualInvariantsEquiv U hU).symm l).val.val v =
      l ((isProj_smoothAverage (ρ.comp U.toSubgroup.subtype) hU).codRestrict v) := by
  simp only [smoothDualInvariantsEquiv, LinearEquiv.symm_trans_apply,
    smoothDualInvariantsEquivAlgebraic_symm_apply, dualInvariantsEquivOfProjection_symm_apply]

variable {W : Type*} [AddCommGroup W] [Module A W]
  {σ : Representation A G W} [IsSmooth σ] in
/-- Under the fixed-space dual equivalence, restriction of a fixed smooth functional along an
intertwining map is precomposition by its map on fixed vectors. -/
@[simp]
theorem IntertwiningMap.smoothDualInvariantsEquiv_invariantsMap_smoothDualMap
    (f : IntertwiningMap ρ σ)
    (l : invariants (V := σ.dual.smoothVectors.toSubmodule)
      (σ.smoothDual.comp U.toSubgroup.subtype)) :
    ρ.smoothDualInvariantsEquiv U hU
        ((f.smoothDualMap.res U.toSubgroup.subtype).invariantsMap l) =
      (f.res U.toSubgroup.subtype).invariantsMap.dualMap
        (σ.smoothDualInvariantsEquiv U hU l) := by
  calc
    _ = (invariants (ρ.comp U.toSubgroup.subtype)).dualRestrict
        (f.toLinearMap.dualMap l.val.val) := by
      ext v
      simp
    _ = (f.res U.toSubgroup.subtype).invariantsMap.dualMap
        ((invariants (σ.comp U.toSubgroup.subtype)).dualRestrict l.val.val) := by
      simpa only [IntertwiningMap.toLinearMap_res] using
        (f.res U.toSubgroup.subtype).dualRestrict_dualMap_invariants l.val.val
    _ = _ := by
      ext v
      simp

variable {W : Type*} [AddCommGroup W] [Module A W]
  {σ : Representation A G W} in
/-- Over a commutative ring, fixed smooth functionals lift exactly when the algebraic dual
of the map on fixed vectors is surjective. The subgroup is compact open of unit pro-order. -/
theorem IntertwiningMap.smoothDualMap_invariantsMap_surjective_iff_dualMap_surjective
    [IsSmooth σ] (f : IntertwiningMap ρ σ)
    (hU : TauCeti.HasUnitProOrder A U) :
    Function.Surjective ((f.smoothDualMap.res U.toSubgroup.subtype).invariantsMap
      (V := σ.dual.smoothVectors.toSubmodule) (W := ρ.dual.smoothVectors.toSubmodule)) ↔
      Function.Surjective (f.res U.toSubgroup.subtype).invariantsMap.dualMap := by
  constructor
  · intro hs l
    obtain ⟨m, hm⟩ := hs ((ρ.smoothDualInvariantsEquiv U hU).symm l)
    refine ⟨σ.smoothDualInvariantsEquiv U hU m, ?_⟩
    rw [← f.smoothDualInvariantsEquiv_invariantsMap_smoothDualMap (U := U) (hU := hU),
      hm, (ρ.smoothDualInvariantsEquiv U hU).apply_symm_apply]
  · intro hs l
    obtain ⟨m, hm⟩ := hs (ρ.smoothDualInvariantsEquiv U hU l)
    refine ⟨(σ.smoothDualInvariantsEquiv U hU).symm m, ?_⟩
    apply (ρ.smoothDualInvariantsEquiv U hU).injective
    rw [f.smoothDualInvariantsEquiv_invariantsMap_smoothDualMap (U := U) (hU := hU),
      (σ.smoothDualInvariantsEquiv U hU).apply_symm_apply]
    exact hm

end Invariants

/-- A nonzero vector of a smooth representation on a projective module has a nonzero value under
some smooth functional, as soon as one compact open subgroup of invertible pro-order exists. -/
theorem exists_smoothDual_apply_ne_zero [Module.Projective A V] {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder A U₀) {v : V} (hv : v ≠ 0) :
    ∃ l : ρ.dual.smoothVectors.toSubmodule, l.val v ≠ 0 := by
  obtain ⟨U, hUc, hU, hUv⟩ := exists_openSubgroup_forall_apply_eq_self_of_mem_smoothVectors ρ
    hU₀ hA (IsSmooth.mem_smoothVectors v)
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc
  have : IsSmooth (ρ.comp U.toSubgroup.subtype) := .comp continuous_subtypeVal
  -- A linear form `l` with `l v ≠ 0`, precomposed with the average over `U`, is smooth.
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero A hv
  refine ⟨⟨_, ρ.comp_smoothAverage_mem_smoothVectors_dual U hU l⟩, ?_⟩
  rwa [LinearMap.comp_apply, smoothAverage_apply_of_mem_invariants _ hU <|
    mem_invariants_comp_subtype_iff.2 fun u hu ↦ mem_stabilizer.2 (hUv u hu)]

/-- The smooth dual of a nonzero smooth representation on a projective module is nonzero if some
compact open subgroup has invertible pro-order. -/
theorem nontrivial_smoothDual [Module.Projective A V] [Nontrivial V] {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder A U₀) :
    Nontrivial ρ.dual.smoothVectors.toSubmodule := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨l, hlv⟩ := ρ.exists_smoothDual_apply_ne_zero hU₀ hA hv
  exact ⟨l, 0, fun h ↦ hlv (by simp [h])⟩

section Field

variable {k G V W : Type*} [Field k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
  [IsSmooth ρ] [IsSmooth σ]

/-- Over a field, fixed smooth functionals lift exactly when the map on fixed vectors is
injective, at a compact open subgroup of invertible pro-order. -/
theorem IntertwiningMap.smoothDualMap_invariantsMap_surjective_iff_invariantsMap_injective
    (f : IntertwiningMap ρ σ) (U : OpenSubgroup G) [CompactSpace U]
    (hU : TauCeti.HasUnitProOrder k U) :
    Function.Surjective ((f.smoothDualMap.res U.toSubgroup.subtype).invariantsMap
      (V := σ.dual.smoothVectors.toSubmodule) (W := ρ.dual.smoothVectors.toSubmodule)) ↔
      Function.Injective (f.res U.toSubgroup.subtype).invariantsMap := by
  rw [f.smoothDualMap_invariantsMap_surjective_iff_dualMap_surjective (U := U) (hU := hU),
    LinearMap.dualMap_surjective_iff]

omit [IsSmooth ρ] in
/-- Over a field, an injective map into a smooth representation lifts fixed smooth functionals
at the prescribed compact open subgroup of invertible pro-order. -/
theorem IntertwiningMap.smoothDualMap_invariantsMap_surjective_of_injective
    (f : IntertwiningMap ρ σ) (hf : Function.Injective f) (U : OpenSubgroup G) [CompactSpace U]
    (hU : TauCeti.HasUnitProOrder k U) :
    Function.Surjective ((f.smoothDualMap.res U.toSubgroup.subtype).invariantsMap
      (V := σ.dual.smoothVectors.toSubmodule) (W := ρ.dual.smoothVectors.toSubmodule)) := by
  have : IsSmooth ρ := IsSmooth.of_injective f hf
  exact (f.smoothDualMap_invariantsMap_surjective_iff_invariantsMap_injective U hU).2
    ((f.res U.toSubgroup.subtype).invariantsMap_injective (by
      simpa only [IntertwiningMap.coe_res] using hf))

omit [IsSmooth ρ] in
/-- Over a field, the smooth transpose of an injective map into a smooth representation is
surjective when compact open subgroups of invertible pro-order form a neighbourhood basis. -/
theorem IntertwiningMap.smoothDualMap_surjective_of_injective (f : IntertwiningMap ρ σ)
    (hf : Function.Injective f) (hG : TauCeti.HasCofinalUnitProOrder k G) :
    Function.Surjective f.smoothDualMap :=
  IntertwiningMap.surjective_of_forall_invariantsMap (V := σ.dual.smoothVectors.toSubmodule)
    (W := ρ.dual.smoothVectors.toSubmodule) (U := fun U : OpenSubgroup G ↦ U.toSubgroup)
    hG.hasBasis_nhds_one f.smoothDualMap fun U ⟨hUc, hU⟩ ↦
      have : CompactSpace U := isCompact_iff_compactSpace.mp hUc
      f.smoothDualMap_invariantsMap_surjective_of_injective hf U hU

omit [IsSmooth ρ] in
/-- Over a field in which the compact open subgroups of invertible pro-order form a neighbourhood
basis, every smooth linear form on the source of an injective map into a smooth representation is
the transpose of a smooth linear form on the target. This is
`IntertwiningMap.smoothDualMap_surjective_of_injective` for the unbundled transpose. -/
theorem IntertwiningMap.exists_dualMap_eq_of_injective (f : IntertwiningMap ρ σ)
    (hf : Function.Injective f) (hG : TauCeti.HasCofinalUnitProOrder k G) {l : Dual k V}
    (hl : l ∈ ρ.dual.smoothVectors) : ∃ m ∈ σ.dual.smoothVectors, f.dualMap m = l := by
  obtain ⟨m, hm⟩ := f.smoothDualMap_surjective_of_injective hf hG ⟨l, hl⟩
  exact ⟨m.val, m.property, LinearMap.ext fun w ↦ by
    simpa using LinearMap.congr_fun (congrArg Subtype.val hm) w⟩

end Field

end Representation
