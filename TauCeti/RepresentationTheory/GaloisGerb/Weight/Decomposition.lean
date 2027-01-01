/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Idempotents.OrthogonalFamily
public import TauCeti.RepresentationTheory.GaloisGerb.Abelian
public import TauCeti.RepresentationTheory.GaloisGerb.OrbitProjection
public import TauCeti.RepresentationTheory.GaloisGerb.Weight.Basic
import TauCeti.RepresentationTheory.Basic

/-!
# Decomposition of a gerb representation by Galois orbits of weights

A gerb representation `V` is the biproduct of its parts at the finitely many Galois orbits
that meet its weights. The orbit part `V.orbitPart x` is the image of the projection
`V.orbitProj x`, so its inclusion and projection are `IsIdempotentElem.imageι` and
`IsIdempotentElem.imageπ`. The biproduct is indexed by orbits and uses the representative
`Quotient.out`. For a weight `x`, `mk_mem_weightOrbits_iff` gives the index of its orbit, and
`orbitPartOutIso` identifies the summand there with `V.orbitPart x`.

## Main definitions

* `GroupExtension.GerbRep.orbitPart`: the image of the projection onto the orbit of `x`.
* `GroupExtension.GerbRep.orbitPartIso`: the parts at two elements of one orbit are isomorphic.
* `GroupExtension.GerbRep.orbitPartOutIso`: the case of the representative `Quotient.out`.
* `GroupExtension.GerbRep.weightOrbits`: the finite set of Galois orbits that meet the weights.
* `GroupExtension.GerbRep.orbitDecomposition`: the isomorphism from `V` to the biproduct of its
  orbit parts.

## Main results

* `GroupExtension.GerbRep.completeOrthogonalIdempotents_weightProj`: the projections for pairwise
  disjoint Galois-stable sets that cover the weights are orthogonal idempotents with sum `1`.
* `GroupExtension.GerbRep.completeOrthogonalIdempotents_orbitProj`: the case of the orbits.
* `GroupExtension.GerbRep.weights_image_weightProj`, `GroupExtension.GerbRep.weights_orbitPart`:
  the image of a projection has exactly the weights of `V` in the chosen set, with the same
  multiplicities.
* `GroupExtension.GerbRep.mk_mem_weightOrbits_iff`: the orbit of `x` meets the weights exactly when
  `x` is a weight.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §§2.3–2.4 (algebraic cocycles).
-/

public section

open CategoryTheory CategoryTheory.Limits MulAction Module TauCeti TauCeti.DirectSum

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S ρ)

/-- The projections onto pairwise disjoint Galois-stable sets that cover the weights form a
complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_weightProj {I : Type*} [Fintype I] (s : I → Set X)
    (hs : ∀ i (σ : K ≃ₐ[F] K) x, ρ σ x ∈ s i ↔ x ∈ s i)
    (hd : Pairwise (Function.onFun Disjoint s)) (hc : ∀ x ∈ V.weights, ∃ i, x ∈ s i) :
    CompleteOrthogonalIdempotents fun i ↦ End.of (V.weightProj (s i) (hs i)) := by
  let := MulSemiringAction.compHom K S.rightHom
  refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨fun i j hij ↦ ?_, ?_⟩
  · apply End.ext
    apply hom_ext
    apply EquivariantModuleCat.hom_ext
    ext v
    have h : s i ∩ s j = ∅ := (hd hij).inter_eq
    simp [h]
  · apply End.ext
    rw [End.sum_asHom, End.one_asHom]
    apply hom_ext
    apply EquivariantModuleCat.hom_ext
    ext v
    have hv : v ∈ ⨆ x : (⋃ i, s i : Set X), V.grading.piece x := by
      refine (mem_iSup_iff_decompose_eq_zero _ _).mpr fun x hx ↦ ?_
      have hx' : V.grading.piece x = ⊥ := by
        by_contra h
        exact hx (Set.mem_iUnion.mpr (hc x ((V.mem_weights_iff x).mpr h)))
      exact (Submodule.eq_bot_iff _).mp hx' _ (Subtype.property _)
    simp only [sum_hom, EquivariantModuleCat.sum_hom, LinearMap.sum_apply, weightProj_hom_hom,
      id_hom, EquivariantModuleCat.id_hom, LinearMap.id_apply]
    rw [← supportedProj_iUnion _ hd, supportedProj_eq_self hv]

/-- The projection onto a Galois-stable set is an idempotent of the endomorphism ring. -/
theorem isIdempotentElem_weightProj (s : Set X)
    (hs : ∀ (σ : K ≃ₐ[F] K) x, ρ σ x ∈ s ↔ x ∈ s) :
    IsIdempotentElem (End.of (V.weightProj s hs)) :=
  End.ext (V.weightProj_idem s hs)

/-- The image of the projection onto a Galois-stable set has exactly the weights in that set,
with the same multiplicities. -/
@[simp]
theorem weights_image_weightProj (s : Set X) [DecidablePred (· ∈ s)]
    (hs : ∀ (σ : K ≃ₐ[F] K) x, ρ σ x ∈ s ↔ x ∈ s) :
    (V.isIdempotentElem_weightProj s hs).image.weights = V.weights.filter (· ∈ s) := by
  have hp := V.isIdempotentElem_weightProj s hs
  let := MulSemiringAction.compHom K S.rightHom
  have hπι (v : V.toEquivariant) :
      hp.imageι.hom.hom (hp.imageπ.hom.hom v) = supportedProj V.grading.piece s v := by
    rw [← V.weightProj_hom_hom s hs, ← LinearMap.comp_apply, ← EquivariantModuleCat.comp_hom,
      ← comp_hom, hp.imageπ_comp_imageι]
  have hιπ (u : hp.image.toEquivariant) : hp.imageπ.hom.hom (hp.imageι.hom.hom u) = u := by
    rw [← LinearMap.comp_apply, ← EquivariantModuleCat.comp_hom, ← comp_hom,
      hp.imageι_comp_imageπ]
    simp only [id_hom, EquivariantModuleCat.id_hom, LinearMap.id_apply]
  apply Multiset.ext.mpr
  intro x
  rw [Multiset.count_filter, count_weights, count_weights]
  split_ifs with hx
  · refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      (hp.imageι.hom.hom.restrict (hp.imageι.mapsTo x)) ⟨fun u w h ↦ ?_, fun v ↦ ?_⟩)
    · apply Subtype.ext
      rw [← hιπ u, ← hιπ w]
      exact congrArg hp.imageπ.hom.hom (congrArg Subtype.val h)
    · refine ⟨⟨_, hp.imageπ.mapsTo x v.property⟩, Subtype.ext ?_⟩
      exact (hπι v).trans (supportedProj_of_mem v.property hx)
  · rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro u hu
    have h := hπι (hp.imageι.hom.hom u)
    rw [hιπ, supportedProj_of_notMem (hp.imageι.mapsTo x hu) hx] at h
    rw [← hιπ u, h, map_zero]

/-- The projection onto a Galois orbit is an idempotent of the endomorphism ring. -/
theorem isIdempotentElem_orbitProj (x : X) : IsIdempotentElem (End.of (V.orbitProj x)) := by
  rw [V.orbitProj_eq_weightProj x (ρ.apply_mem_orbit_iff x)]
  exact V.isIdempotentElem_weightProj _ _

/-- The part of a gerb representation at the Galois orbit of `x`: the image of the projection
onto that orbit. -/
-- An abbreviation, so that the `IsIdempotentElem.image` API applies to orbit parts directly.
noncomputable abbrev orbitPart (x : X) : GerbRep S ρ :=
  (V.isIdempotentElem_orbitProj x).image

/-- The parts at two elements of the same Galois orbit are isomorphic. -/
-- An abbreviation, so that the compatibility of `IsIdempotentElem.imageIsoOfEq` with the
-- inclusions and the projections applies directly.
noncomputable abbrev orbitPartIso {x y : X}
    (h : letI := MulAction.compHom X ρ; y ∈ orbit (K ≃ₐ[F] K) x) :
    V.orbitPart y ≅ V.orbitPart x :=
  (V.isIdempotentElem_orbitProj y).imageIsoOfEq (V.isIdempotentElem_orbitProj x)
    (congrArg End.of (V.orbitProj_eq_of_mem_orbit h))

/-- The part at the chosen representative of the orbit of `x` is isomorphic to the part at `x`. -/
-- An abbreviation for the same reason as `orbitPartIso`.
noncomputable abbrev orbitPartOutIso (x : X) :
    letI := MulAction.compHom X ρ
    V.orbitPart (Quotient.out (Quotient.mk'' x : orbitRel.Quotient (K ≃ₐ[F] K) X)) ≅
      V.orbitPart x :=
  letI := MulAction.compHom X ρ
  V.orbitPartIso (orbitRel_apply.mp (Quotient.mk_out' x))

/-- The weights of the part at the orbit of `x` are the weights in that orbit, with the same
multiplicities. -/
@[simp]
theorem weights_orbitPart (x : X) :
    letI := MulAction.compHom X ρ
    ∀ [DecidablePred (· ∈ orbit (K ≃ₐ[F] K) x)],
      (V.orbitPart x).weights = V.weights.filter (· ∈ orbit (K ≃ₐ[F] K) x) := by
  let := MulAction.compHom X ρ
  intro _
  simp only [orbitPart, V.orbitProj_eq_weightProj x (ρ.apply_mem_orbit_iff x),
    weights_image_weightProj]

/-- The finite set of Galois orbits that meet the weights of a gerb representation. -/
noncomputable def weightOrbits :
    letI := MulAction.compHom X ρ
    Finset (orbitRel.Quotient (K ≃ₐ[F] K) X) := by
  classical
  letI := MulAction.compHom X ρ
  exact V.weights.toFinset.image Quotient.mk''

/-- An orbit belongs to `weightOrbits` exactly when it contains a weight. -/
-- Not a `simp` lemma: for the orbit of a given element, `mk_mem_weightOrbits_iff` is simpler.
theorem mem_weightOrbits_iff :
    letI := MulAction.compHom X ρ
    ∀ o : orbitRel.Quotient (K ≃ₐ[F] K) X, o ∈ V.weightOrbits ↔ ∃ x ∈ V.weights, x ∈ o.orbit := by
  let := MulAction.compHom X ρ
  intro o
  simp only [weightOrbits, Finset.mem_image, Multiset.mem_toFinset, orbitRel.Quotient.mem_orbit]

/-- The orbit of `x` belongs to `weightOrbits` exactly when `x` is a weight. -/
@[simp]
theorem mk_mem_weightOrbits_iff (x : X) :
    letI := MulAction.compHom X ρ
    (Quotient.mk'' x : orbitRel.Quotient (K ≃ₐ[F] K) X) ∈ V.weightOrbits ↔ x ∈ V.weights := by
  let := MulAction.compHom X ρ
  rw [mem_weightOrbits_iff, orbitRel.Quotient.orbit_mk]
  refine ⟨?_, fun hx ↦ ⟨x, hx, mem_orbit_self x⟩⟩
  rintro ⟨_, hy, σ, rfl⟩
  have hσ : σ • x = ρ σ x :=
    (MulAction.compHom_smul_def ρ σ x).trans (Module.End.smul_def _ _)
  beta_reduce at hy
  rw [hσ, ← V.map_weights σ] at hy
  exact (Multiset.mem_map_of_injective (ρ.apply_bijective σ).injective).mp hy

/-- The projections onto the Galois orbits that meet the weights form a complete orthogonal family
of idempotents. -/
theorem completeOrthogonalIdempotents_orbitProj :
    letI := MulAction.compHom X ρ
    CompleteOrthogonalIdempotents
      fun o : V.weightOrbits ↦ End.of (V.orbitProj (Quotient.out o.val)) := by
  let := MulAction.compHom X ρ
  have ho (o : V.weightOrbits) : orbit (K ≃ₐ[F] K) (Quotient.out o.val) = o.val.orbit :=
    (orbitRel.Quotient.orbit_eq_orbit_out _ Quotient.out_eq').symm
  simp only [fun x ↦ V.orbitProj_eq_weightProj x (ρ.apply_mem_orbit_iff x)]
  refine V.completeOrthogonalIdempotents_weightProj _ _ (fun i j hij ↦ ?_) fun x hx ↦ ?_
  · refine Set.disjoint_left.mpr fun x hi hj ↦ hij (Subtype.ext ?_)
    simp only [ho, orbitRel.Quotient.mem_orbit] at hi hj
    exact hi.symm.trans hj
  · refine ⟨⟨Quotient.mk'' x, (V.mk_mem_weightOrbits_iff x).mpr hx⟩, ?_⟩
    rw [ho]
    exact orbitRel.Quotient.mem_orbit.mpr rfl

/-- **Decomposition by orbits of weights**: a gerb representation is the biproduct of its parts at
the Galois orbits that meet its weights. -/
noncomputable def orbitDecomposition :
    letI := MulAction.compHom X ρ
    V ≅ ⨁ fun o : V.weightOrbits ↦ V.orbitPart (Quotient.out o.val) :=
  letI := MulAction.compHom X ρ
  biproduct.uniqueUpToIso _ V.completeOrthogonalIdempotents_orbitProj.imageBiconeIsBilimit

/-- The components of the decomposition are the projections onto the orbit parts. -/
@[reassoc (attr := simp)]
theorem orbitDecomposition_hom_π :
    letI := MulAction.compHom X ρ
    ∀ o : V.weightOrbits, V.orbitDecomposition.hom ≫ biproduct.π _ o =
      (V.isIdempotentElem_orbitProj (Quotient.out o.val)).imageπ := by
  let := MulAction.compHom X ρ
  intro o
  rw [orbitDecomposition, biproduct.uniqueUpToIso_hom]
  -- The point of `imageBicone` is `V`, by definition.
  exact (biproduct.lift_π _ o).trans (CompleteOrthogonalIdempotents.imageBicone_π _ o)

/-- The inverse of the decomposition restricts to the inclusions of the orbit parts. -/
@[reassoc (attr := simp)]
theorem ι_orbitDecomposition_inv :
    letI := MulAction.compHom X ρ
    ∀ o : V.weightOrbits, biproduct.ι _ o ≫ V.orbitDecomposition.inv =
      (V.isIdempotentElem_orbitProj (Quotient.out o.val)).imageι := by
  let := MulAction.compHom X ρ
  intro o
  rw [orbitDecomposition, biproduct.uniqueUpToIso_inv]
  -- The point of `imageBicone` is `V`, by definition.
  exact (biproduct.ι_desc _ o).trans (CompleteOrthogonalIdempotents.imageBicone_ι _ o)

end GroupExtension.GerbRep
