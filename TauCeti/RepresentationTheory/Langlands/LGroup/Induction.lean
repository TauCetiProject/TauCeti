/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Induction
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.Local.Geometric.Induction
import TauCeti.GroupTheory.Index.Basic
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Induction of representations of an L-group

Let `G = Spec H` be an affine group on which a finite group `Γ` acts, for example the dual group of
a reductive group over a local field `F` with the action of the Galois group `Γ` of a splitting
field.
Let `j : Δ → Γ` be an injective homomorphism, for example the inclusion of the Galois group over a
finite extension `E` of `F`. This file studies the algebraic representation of `G ⋊ Γ` induced from
a finite-dimensional algebraic representation `M` of `G ⋊ Δ`, on the elements of an L-parameter.

Let `φ : W → G(K) ⋊ Γ` be a homomorphism whose projection to `Γ` is transitive on the cosets of
`Δ`, and let `φ' : W' → G(K) ⋊ Δ` be its restriction to the preimage `W'` of `Δ`
(`TauCeti.Langlands.LGroup.IsRestriction`). If the spectrum of `K` is connected, then the composite
with `φ` of the induced representation is the representation of `W` coinduced along `W' → W`
(`Representation.coind`) from the composite of `M` with `φ'`. Let `K` be a field of characteristic
zero, and let `φ'` have finite image on the elements of degree zero. By the results on geometric
representations under coinduction, the induced representation has integer weights on `φ` relative to
`q` exactly when `M` has integer weights on `φ'` relative to `q ^ f`, where `f` is the ratio of the
degrees of `W'` and `W`. If `W` and `W'` are the Weil groups of `F` and `E`, then these are the
cardinalities of the two residue fields. The base has to change with the field: an eigenvalue
`q ^ (1 / 2)` has weight `1` relative to `q`, but weight `1 / 2` relative to `q ^ 2`.

## Main definitions

* `TauCeti.Langlands.LGroup.IsRestriction`: the restriction of a homomorphism to an L-group.
* `TauCeti.Langlands.LGroup.representation`: the representation of the group `G(K) ⋊ Γ` attached to
  an algebraic representation of `G ⋊ Γ`.
* `TauCeti.Langlands.LGroup.inducedCompEquiv`: the composite of an induced representation with `φ`
  is a coinduced representation, if the spectrum of `K` is connected.

## Main results

* `TauCeti.Langlands.LGroup.exists_isRestriction`: existence of the restriction.
* `TauCeti.Langlands.LGroup.isGeometric_representation_induced_comp_iff` and
  `TauCeti.Langlands.LGroup.weightMultiset_representation_induced`: weights of an induced
  representation.
* `TauCeti.Langlands.LGroup.isGeometric_representation_induced_comp_iff_weilTransfer` and
  `TauCeti.Langlands.LGroup.weightMultiset_representation_induced_weilTransfer`: the case of a
  finite extension of nonarchimedean local fields.

## References

* A. Borel, *Automorphic L-functions*, §2, for the L-group.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, for parameters with integer weights on test representations.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.Comodule
  TauCeti.ConstantGroup
open scoped TensorProduct

namespace TauCeti.Langlands.LGroup

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ Δ : Type u} [Group Γ]
  [Group Δ]

section Restriction

variable {K : Type u} [CommRing K] [Algebra k K] {W W' : Type*} [Group W] [Group W']

/-- **Restriction of a homomorphism to an L-group.** Let `Γ` act on `G` and let `j : Δ → Γ` be a
homomorphism. The homomorphism `φ' : W' → G(K) ⋊ Δ` is the restriction of `φ : W → G(K) ⋊ Γ` along
`ψ : W' → W` if `ψ` is injective, `φ` and `φ'` agree on `W'`, the image of `W'` is the preimage of
`j(Δ)` under the projection of `φ` to `Γ`, and every coset `j(Δ) γ` contains the projection of an
element of `W`.

The example to have in mind is an L-parameter `φ` of a local field `F` and its restriction `φ'` to
the Weil group of a finite extension `E`, where `Γ` and `Δ` are the Galois groups over `F` and `E`
of a Galois extension of `F` that contains `E`. -/
structure IsRestriction {ρ : Γ →* Aut H} {j : Δ →* Γ} (φ : W →* LGroup ρ K)
    (φ' : W' →* LGroup (ρ.comp j) K) (ψ : W' →* W) : Prop where
  /-- `W'` is a subgroup of `W`. -/
  injective : Function.Injective ψ
  /-- `φ` and `φ'` agree on `W'`. -/
  map_comp : (map (𝟙 H) j (fun _ ↦ by simp) K).comp φ' = φ.comp ψ
  /-- `W'` contains the preimage of `j(Δ)`. -/
  mem_range (w : W) : (φ w).right ∈ j.range → w ∈ ψ.range
  /-- `W` acts transitively on the cosets of `j(Δ)`. -/
  exists_mul_eq (γ : Γ) : ∃ (δ : Δ) (w : W), j δ * (φ w).right = γ

variable {ρ : Γ →* Aut H} {j : Δ →* Γ} {φ : W →* LGroup ρ K} {φ' : W' →* LGroup (ρ.comp j) K}
  {ψ : W' →* W}

namespace IsRestriction

/-- The components in `Γ` of `φ` and `φ'` agree. -/
theorem map_right (h : IsRestriction φ φ' ψ) (w : W') : j (φ' w).right = (φ (ψ w)).right := by
  simpa using congrArg SemidirectProduct.right (DFunLike.congr_fun h.map_comp w)

/-- The components in `G(K)` of `φ` and `φ'` agree. -/
theorem map_left (h : IsRestriction φ φ' ψ) (w : W') : (φ' w).left = (φ (ψ w)).left := by
  simpa using congrArg SemidirectProduct.left (DFunLike.congr_fun h.map_comp w)

/-- The image of `W'` is the preimage of the image of `Δ`. -/
theorem range_eq (h : IsRestriction φ φ' ψ) : ψ.range = j.range.comap (rightHom.comp φ) := by
  refine le_antisymm ?_ fun w hw ↦ h.mem_range w hw
  rintro _ ⟨w, rfl⟩
  exact ⟨(φ' w).right, h.map_right w⟩

/-- The index of `W'` in `W` is the index of the image of `Δ` in `Γ`. -/
theorem index_range (h : IsRestriction φ φ' ψ) : ψ.range.index = j.range.index := by
  rw [h.range_eq, Subgroup.index_comap]
  refine Subgroup.relIndex_eq_index_of_mul_eq_univ (Set.eq_univ_of_forall fun γ ↦ ?_)
  obtain ⟨δ, w, hw⟩ := h.exists_mul_eq γ⁻¹
  refine ⟨((φ w).right)⁻¹, inv_mem ⟨w, rfl⟩, (j δ)⁻¹, inv_mem ⟨δ, rfl⟩, ?_⟩
  simp only [← mul_inv_rev, hw, inv_inv]

/-- If the image of `Δ` in `Γ` has finite index, then so does the image of `W'` in `W`. -/
theorem finiteIndex_range [j.range.FiniteIndex] (h : IsRestriction φ φ' ψ) :
    ψ.range.FiniteIndex :=
  ⟨h.index_range ▸ Subgroup.FiniteIndex.index_ne_zero⟩

end IsRestriction

/-- If `j` is injective and `W` acts transitively on the cosets of `j(Δ)` in `Γ`, then `φ` has a
restriction to the preimage of `j(Δ)` in `W`. -/
theorem exists_isRestriction (hj : Function.Injective j) (φ : W →* LGroup ρ K)
    (hφ : ∀ γ : Γ, ∃ (δ : Δ) (w : W), j δ * (φ w).right = γ) :
    ∃ φ' : j.range.comap (rightHom.comp φ) →* LGroup (ρ.comp j) K,
      IsRestriction φ φ' (j.range.comap (rightHom.comp φ)).subtype := by
  choose δ hδ using fun w : j.range.comap (rightHom.comp φ) ↦ w.property
  have hδ' (w) : j (δ w) = (φ w).right := hδ w
  refine ⟨⟨⟨fun w ↦ ⟨(φ w).left, δ w⟩, ?_⟩, fun w w' ↦ ?_⟩, Subtype.val_injective, ?_, ?_, hφ⟩
  · exact SemidirectProduct.ext (by simp) (hj (by simp [hδ']))
  · refine SemidirectProduct.ext ?_ (hj (by simp [hδ']))
    simp [pointsAction_comp, hδ']
  · ext1 w
    exact SemidirectProduct.ext (by simp) (by simp [hδ'])
  · exact fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩

end Restriction

variable [Finite Γ] [Finite Δ] (ρ : Γ →* Aut H)

/-- **The representation of an L-group attached to an algebraic representation.** Let a finite group
`Γ` act on `G = Spec H`. An algebraic representation `V` of the affine group `G ⋊ Γ` gives a
representation of the group `G(K) ⋊ Γ` on `K ⊗ V`. -/
abbrev representation (K : Type u) [CommRing K] [Algebra k K] (V : Type*)
    [AddCommMonoid V] [Module k V] [Comodule k (action ρ).coordinateHopfAlgebra V] :
    Representation K (LGroup ρ K) (K ⊗[k] V) :=
  (pointsRepresentation (A := K) V : Representation K _ _).comp (semidirectPoint ρ K)

variable {j : Δ →* Γ} (M : Type*) [AddCommGroup M] [Module k M]
  [Comodule k (action (ρ.comp j)).coordinateHopfAlgebra M]

section Mackey

variable {K : Type u} [CommRing K] [Algebra k K]

/-- On points, restriction of functions to `G ⋊ Δ` is the homomorphism of L-groups given by `j`. -/
theorem mapDomain_restrictActing_semidirectPoint_eq_map (x : LGroup (ρ.comp j) K) :
    BialgHom.mapDomain (restrictActing ρ j).hom (semidirectPoint (ρ.comp j) K x) =
      semidirectPoint ρ K (map (𝟙 H) j (fun _ ↦ by simp) K x) :=
  (mapDomain_restrictActing_semidirectPoint ρ j x.left x.right).trans <|
    congrArg _ <| SemidirectProduct.ext (by simp) (by simp)

variable [Module.Flat k H] {W W' : Type*} [Group W] [Group W'] {φ : W →* LGroup ρ K}
  {φ' : W' →* LGroup (ρ.comp j) K} {ψ : W' →* W}

omit [Module.Flat k H] in
/-- The points of `G ⋊ Δ` and `G ⋊ Γ` given by `φ'` and `φ` agree along `ψ`. -/
private theorem IsRestriction.mapDomain_comp (h : IsRestriction φ φ' ψ) :
    (BialgHom.mapDomain (restrictActing ρ j).hom).comp ((semidirectPoint (ρ.comp j) K).comp φ') =
      ((semidirectPoint ρ K).comp φ).comp ψ := by
  ext1 w
  exact (mapDomain_restrictActing_semidirectPoint_eq_map ρ (φ' w)).trans
    (congrArg _ (DFunLike.congr_fun h.map_comp w))

omit [Module.Flat k H] in
/-- Every point of `G ⋊ Γ` is the product of a point of `G ⋊ Δ` and a value of `φ`. -/
private theorem IsRestriction.exists_mapDomain_mul_eq [PreconnectedSpace (PrimeSpectrum K)]
    (h : IsRestriction φ φ' ψ) (g : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[k] K)) :
    ∃ x w, BialgHom.mapDomain (restrictActing ρ j).hom x * ((semidirectPoint ρ K).comp φ) w =
      g := by
  obtain ⟨⟨n, γ⟩, rfl⟩ := semidirectPoint_surjective ρ g
  obtain ⟨δ, w, hw⟩ := h.exists_mul_eq γ
  let y : LGroup ρ K := ⟨n, γ⟩ * (φ w)⁻¹
  refine ⟨semidirectPoint (ρ.comp j) K ⟨y.left, δ⟩, w, ?_⟩
  rw [mapDomain_restrictActing_semidirectPoint, MonoidHom.comp_apply, ← map_mul]
  refine congrArg _ (eq_mul_inv_iff_mul_eq.mp ?_)
  exact SemidirectProduct.ext rfl (by simp [← hw])

omit [Module.Flat k H] in
/-- If `φ w` is the image of a point `x` of `G ⋊ Δ`, then `w` is the image of some `w'` in `W'` with
`φ' w' = x`. -/
private theorem IsRestriction.exists_eq_of_eq_mapDomain [ConnectedSpace (PrimeSpectrum K)]
    (hj : Function.Injective j) (h : IsRestriction φ φ' ψ) (w : W)
    (x : WithConv ((action (ρ.comp j)).coordinateHopfAlgebra →ₐ[k] K))
    (hw : ((semidirectPoint ρ K).comp φ) w = BialgHom.mapDomain (restrictActing ρ j).hom x) :
    ∃ w', ψ w' = w ∧ ((semidirectPoint (ρ.comp j) K).comp φ') w' = x := by
  have := nontrivial_of_connectedSpace_primeSpectrum (R := K)
  obtain ⟨⟨n, δ⟩, rfl⟩ := semidirectPoint_surjective (ρ.comp j) x
  rw [mapDomain_restrictActing_semidirectPoint] at hw
  have hw' : φ w = ⟨n, j δ⟩ := semidirectPoint_injective ρ hw
  obtain ⟨w', rfl⟩ := h.mem_range w (by rw [hw']; exact ⟨δ, rfl⟩)
  exact ⟨w', rfl, congrArg _ (SemidirectProduct.ext (by rw [h.map_left, hw'])
    (hj (by rw [h.map_right, hw'])))⟩

/-- **Induction of algebraic representations and restriction to `W`.** Let `Δ → Γ` be injective, let
the spectrum of `K` be connected, let `M` be an algebraic representation of `G ⋊ Δ`, and let
`φ' : W' → G(K) ⋊ Δ` be the restriction of `φ : W → G(K) ⋊ Γ` along `ψ : W' → W`. The composite with
`φ` of the representation of `G ⋊ Γ` induced from `M` is the representation of `W` coinduced along
`ψ` (`Representation.coind`) from the composite of `M` with `φ'`. -/
def inducedCompEquiv [ConnectedSpace (PrimeSpectrum K)] (hj : Function.Injective j)
    (h : IsRestriction φ φ' ψ) :
    Representation.Equiv
      ((representation ρ K (induced (restrictActing ρ j).hom.toCoalgHom M)).comp φ)
      (Representation.coind ψ ((representation (ρ.comp j) K M).comp φ')) :=
  inducedPointsCompEquiv (φ := (semidirectPoint ρ K).comp φ)
    (φ' := (semidirectPoint (ρ.comp j) K).comp φ')
    (isRightTransversal_restrictActing_of_isComplement ρ hj
      (j.range.exists_isComplement_right 1).choose_spec.1)
    (h.mapDomain_comp ρ) (h.exists_mapDomain_mul_eq ρ) (h.exists_eq_of_eq_mapDomain ρ hj)

-- The next two lemmas are not `@[simp]`: `simp` rewrites the carrier of `coordinateHopfAlgebra` in
-- the types of their left-hand sides.
/-- `inducedCompEquiv` sends an element of the induced representation, read as a function on the
points of `G ⋊ Γ`, to its composite with `φ`. -/
theorem inducedCompEquiv_apply [ConnectedSpace (PrimeSpectrum K)] (hj : Function.Injective j)
    (h : IsRestriction φ φ' ψ)
    (x : K ⊗[k] induced (restrictActing ρ j).hom.toCoalgHom M) (w : W) :
    (inducedCompEquiv ρ M hj h x).val w =
      (inducedPointsHom M K (restrictActing ρ j).hom x).val (semidirectPoint ρ K (φ w)) := by
  rw [inducedCompEquiv, inducedPointsCompEquiv_apply, MonoidHom.comp_apply]

/-- The inverse of `inducedCompEquiv` sends `F` to an element whose function on the points of
`G ⋊ Γ` has the value `F w` at `φ w`. -/
theorem inducedPointsHom_inducedCompEquiv_symm_apply [ConnectedSpace (PrimeSpectrum K)]
    (hj : Function.Injective j) (h : IsRestriction φ φ' ψ)
    (F : Representation.coindV ψ ((representation (ρ.comp j) K M).comp φ')) (w : W) :
    (inducedPointsHom M K (restrictActing ρ j).hom ((inducedCompEquiv ρ M hj h).symm F)).val
      (semidirectPoint ρ K (φ w)) = F.val w := by
  rw [← inducedCompEquiv_apply ρ M hj h, Representation.Equiv.apply_symm_apply]

end Mackey

section Weights

variable [Module.Flat k H] [Module.Finite k M] {K : Type u} [Field K] [Algebra k K] [Algebra ℚ K]
  {W W' N : Type*} [Group W] [Group W'] [CommGroup N] {φ : W →* LGroup ρ K}
  {φ' : W' →* LGroup (ρ.comp j) K} {ψ : W' →* W} {d : W →* N} {q : ℝ} {f : ℕ}

omit [Finite Γ] [Module.Flat k H] [Module.Finite k M] [Algebra ℚ K] in
/-- If a homomorphism to an L-group has finite image on a set, then so does its composite with an
algebraic representation. -/
private theorem finite_image_representation_comp {S : Set W'} (hS : (φ' '' S).Finite) :
    ((representation (ρ.comp j) K M).comp φ' '' S).Finite := by
  rw [MonoidHom.coe_comp, Set.image_comp]
  exact hS.image _

/-- **Integer weights under induction.** Let `φ' : W' → G(K) ⋊ Δ` be the restriction of
`φ : W → G(K) ⋊ Γ`, with finite image on the kernel of `d ∘ ψ`, for a homomorphism `d` from `W` to a
commutative group whose values on `W'` are the `f`-th powers of its values on `W`. Then the
representation of `G ⋊ Γ` induced from a finite-dimensional representation `M` of `G ⋊ Δ` has
integer weights relative to `q` on `φ` exactly when `M` has integer weights relative to `q ^ f` on
`φ'`. -/
theorem isGeometric_representation_induced_comp_iff (hj : Function.Injective j)
    (h : IsRestriction φ φ' ψ) (hd : (φ' '' ((d.comp ψ).ker : Set W')).Finite) (hf : f ≠ 0)
    (hq : 0 ≤ q) (hdψ : (d.comp ψ).range = (d ^ f).range) :
    haveI := finite_induced_restrictActing ρ hj M
    Representation.IsGeometric
        ((representation ρ K (induced (restrictActing ρ j).hom.toCoalgHom M)).comp φ) q ↔
      Representation.IsGeometric ((representation (ρ.comp j) K M).comp φ') (q ^ f) := by
  have := finite_induced_restrictActing ρ hj M
  have := h.finiteIndex_range
  let e := inducedCompEquiv ρ M hj h
  rw [← Representation.isGeometric_coind_iff h.injective
    (finite_image_representation_comp ρ M hd) hf hq hdψ]
  exact ⟨fun hg ↦ hg.of_injective e.symm.toIntertwiningMap e.symm.injective,
    fun hg ↦ hg.of_injective e.toIntertwiningMap e.injective⟩

/-- **The weights of an induced representation.** In the situation of
`TauCeti.Langlands.LGroup.isGeometric_representation_induced_comp_iff`, let `d w ^ f = d (ψ w')` for
`w` in `W` and `w'` in `W'`. The weights of the induced representation at `φ w` relative to `q` are
those of `M` at `φ' w'` relative to `q ^ f`, each with its multiplicity multiplied by the index of
`Δ` in `Γ`. -/
theorem weightMultiset_representation_induced (hj : Function.Injective j)
    (h : IsRestriction φ φ' ψ) (hd : (φ' '' ((d.comp ψ).ker : Set W')).Finite) (hf : f ≠ 0)
    (hq : 0 ≤ q) {w : W} {w' : W'} (hw : d w ^ f = d (ψ w')) :
    haveI := finite_induced_restrictActing ρ hj M
    weightMultiset q (representation ρ K (induced (restrictActing ρ j).hom.toCoalgHom M) (φ w)) =
      j.range.index • weightMultiset (q ^ f) (representation (ρ.comp j) K M (φ' w')) := by
  have := finite_induced_restrictActing ρ hj M
  have := h.finiteIndex_range
  let e := inducedCompEquiv ρ M hj h
  have key := Representation.weightMultiset_coind_apply h.injective
    (finite_image_representation_comp ρ M hd) hf hq hw
  rw [h.index_range, ← Representation.Equiv.conj_apply_self w e] at key
  simpa only [weightMultiset_conj, MonoidHom.comp_apply] using key

end Weights

section Local

open _root_.ValuativeRel ClassFieldTheory

variable [Module.Flat k H] [Module.Finite k M] {K : Type u} [Field K] [Algebra k K] [Algebra ℚ K]
  {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]
  [ValuativeExtension F E] {ι : E →ₐ[F] SeparableClosure F} {φ : WeilGroup F →* LGroup ρ K}
  {φ' : WeilGroup E →* LGroup (ρ.comp j) K}

/-- **Integer weights under induction, for a finite extension of local fields.** Let `φ'` be the
restriction to `W_E` of a homomorphism `φ` from `W_F` to an L-group, with open kernel, and let `M`
be a finite-dimensional representation of `G ⋊ Δ`. The induced representation of `G ⋊ Γ` has integer
weights on `φ` relative to the cardinality `q_F` of the residue field of `F` exactly when `M` has
integer weights on `φ'` relative to `q_E`. -/
theorem isGeometric_representation_induced_comp_iff_weilTransfer (hj : Function.Injective j)
    (h : IsRestriction φ φ' (weilTransfer F E ι)) (hφ' : IsOpen (φ'.ker : Set (WeilGroup E))) :
    haveI := finite_induced_restrictActing ρ hj M
    Representation.IsGeometric
        ((representation ρ K (induced (restrictActing ρ j).hom.toCoalgHom M)).comp φ)
          (Nat.card 𝓀[F]) ↔
      Representation.IsGeometric ((representation (ρ.comp j) K M).comp φ') (Nat.card 𝓀[E]) := by
  rw [isGeometric_representation_induced_comp_iff ρ M hj h
    (ker_weilDegree_comp_weilTransfer ι ▸ finite_image_ker_weilDegree φ' hφ')
    inertiaDegree_pos.ne' (Nat.cast_nonneg _) (range_weilDegree_comp_weilTransfer ι),
    natCard_residueField F E, Nat.cast_pow]

/-- **The weights of an induced representation, for a finite extension of local fields.** Let
`w ∈ W_F` and `w' ∈ W_E` have the same degree. The weights of the induced representation at `φ w`
relative to `q_F` are those of `M` at `φ' w'` relative to `q_E`, each with its multiplicity
multiplied by `[E : F]`. -/
theorem weightMultiset_representation_induced_weilTransfer (hj : Function.Injective j)
    (h : IsRestriction φ φ' (weilTransfer F E ι)) (hφ' : IsOpen (φ'.ker : Set (WeilGroup E)))
    {w : WeilGroup F} {w' : WeilGroup E} (hw : weilDegree F w = weilDegree E w') :
    haveI := finite_induced_restrictActing ρ hj M
    weightMultiset (Nat.card 𝓀[F])
        (representation ρ K (induced (restrictActing ρ j).hom.toCoalgHom M) (φ w)) =
      Module.finrank F E •
        weightMultiset (Nat.card 𝓀[E]) (representation (ρ.comp j) K M (φ' w')) := by
  rw [weightMultiset_representation_induced ρ M hj h
    (ker_weilDegree_comp_weilTransfer ι ▸ finite_image_ker_weilDegree φ' hφ')
    (f := inertiaDegree F E) (w' := w') inertiaDegree_pos.ne' (Nat.cast_nonneg _)
    (by rw [weilDegree_weilTransfer, hw]), ← h.index_range, index_range_weilTransfer,
    natCard_residueField F E, Nat.cast_pow]

end Local

end TauCeti.Langlands.LGroup
