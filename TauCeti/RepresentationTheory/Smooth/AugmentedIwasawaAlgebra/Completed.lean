/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.Coset.Completion
public import TauCeti.RepresentationTheory.Smooth.CompletedGroupAlgebra
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Map
public import Mathlib.GroupTheory.Complement
import TauCeti.Algebra.MonoidAlgebra.ComapDomain
import TauCeti.RepresentationTheory.OfMulAction.Coset.Transfer

/-!
# Completed group algebras of compact subgroups in the coset completion

Let `G` be a topological group and `Γ` a compact group with a continuous homomorphism
`φ : Γ → G`, for instance the inclusion of a compact subgroup. The completed group algebra
`A[[Γ]]` acts on every smooth representation of `G`, in particular on the permutation modules
`A[G ⧸ U]` of the open subgroups `U`, and its action on the cosets `U` defines an algebra
homomorphism from `A[[Γ]]` to the completion `lim_U A[G ⧸ U]` of `A[G]`
(`TauCeti.cosetCompletion.ofCompleted`).

When `φ` is an open embedding, for instance the inclusion of a compact open subgroup, this map has
a left inverse, the restriction to the cosets of the open subgroups of `Γ`
(`TauCeti.cosetCompletion.restrict`). Its image consists of the elements supported on `φ(Γ)`, where
an element of the completion is supported on `C ⊆ G` when each of its components in `A[G ⧸ U]` is
supported on the cosets that meet `C`. An element supported on a compact set `C` is a finite sum
`∑ s * x_s` over representatives `s` of the left cosets of `φ(Γ)`, with `x_s ∈ A[[Γ]]`: only the
finitely many cosets meeting `C` contribute.

The restriction, and the decomposition along the cosets, follow the restriction of a completed
group algebra to an open subgroup of finite index, `TauCeti.completedGroupAlgebra.restrict` and
`TauCeti.completedGroupAlgebra.sum_of_mul_map_restrict`. Here the image of `Γ` need not have finite
index, so the sums range over the cosets meeting the support.

## Main definitions

* `TauCeti.cosetCompletion.IsSupportedOn x C`: the element `x` is supported on `C ⊆ G`.
* `TauCeti.cosetCompletion.ofCompleted φ hφ`: the algebra homomorphism from `A[[Γ]]` to the
  completion of `A[G]` induced by `φ : Γ → G`.
* `TauCeti.cosetCompletion.restrict ho hi`: for an injective open homomorphism `φ`, the restriction
  of an element of the completion of `A[G]` to `A[[Γ]]`.

## Main results

* `TauCeti.cosetCompletion.IsSupportedOn.mul`: the product of elements supported on `C` and `D` is
  supported on `C * D`.
* `Representation.cosetCompletionHom_ofCompleted`: on a smooth representation of `G`, an
  element of `A[[Γ]]` acts through `Representation.completedSMul`.
* `TauCeti.cosetCompletion.ofCompleted_map_mul_of`, `TauCeti.cosetCompletion.ofCompleted_mul_of`:
  moving an element of a completed group algebra past a group element conjugates the homomorphism.
* `TauCeti.cosetCompletion.proj_ofCompleted_eq_mapDomain`,
  `TauCeti.cosetCompletion.coeff_proj_restrict`: the components of the image of an element of
  `A[[Γ]]`, and the coefficients of a restriction.
* `TauCeti.cosetCompletion.restrict_ofCompleted`, `TauCeti.cosetCompletion.ofCompleted_injective`:
  the completed group algebra of a compact open subgroup embeds in the completion of `A[G]`.
* `TauCeti.cosetCompletion.restrict_ofCompleted_mul`,
  `TauCeti.cosetCompletion.restrict_mul_ofCompleted`: the restriction is linear for the left and
  right multiplications by `A[[Γ]]`.
* `TauCeti.cosetCompletion.isSupportedOn_sub_ofCompleted_restrict`: an element differs from the
  image of its restriction by an element supported on the complement of the subgroup.
* `TauCeti.cosetCompletion.IsSupportedOn.ofCompleted_restrict`: the image consists of the elements
  supported on the subgroup.
* `TauCeti.cosetCompletion.IsSupportedOn.exists_eq_sum`: the decomposition along the left cosets of
  a compact open subgroup.

## References

* J. Shotton, *The category of finitely presented smooth mod `p` representations of `GL₂(F)`*,
  Doc. Math. 25 (2020), 143–157, §3.
-/

public section

open Representation Topology

universe u v

namespace TauCeti.cosetCompletion

variable {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-! ### Supports -/

section Support

variable {A : Type u} [CommSemiring A]

/-- An element `x` of the completion of `A[G]` is **supported on** a set `C ⊆ G` when each of its
components in `A[G ⧸ U]` is supported on the cosets `g U` with `g ∈ C`. -/
def IsSupportedOn (x : cosetCompletion A G) (C : Set G) : Prop :=
  ∀ U : OpenSubgroup G, proj A G U x ∈ MonoidAlgebra.supported A A
    ((QuotientGroup.mk : G → G ⧸ (U : Subgroup G)) '' C)

/-- `x` is supported on `C` when the coefficients of its components vanish at every coset without
a representative in `C`. -/
theorem isSupportedOn_iff {x : cosetCompletion A G} {C : Set G} :
    IsSupportedOn x C ↔ ∀ (U : OpenSubgroup G) (q : G ⧸ (U : Subgroup G)),
      q ∉ (QuotientGroup.mk : G → G ⧸ (U : Subgroup G)) '' C → (proj A G U x).coeff q = 0 :=
  forall_congr' fun _ ↦ MonoidAlgebra.mem_supported'

/-- An element supported on a set is supported on every larger set. -/
theorem IsSupportedOn.mono {x : cosetCompletion A G} {C D : Set G} (hx : IsSupportedOn x C)
    (h : C ⊆ D) : IsSupportedOn x D :=
  fun U ↦ MonoidAlgebra.supported_mono (Set.image_mono h) (hx U)

/-- Zero is supported on every set. -/
@[simp]
theorem isSupportedOn_zero (C : Set G) : IsSupportedOn (0 : cosetCompletion A G) C :=
  fun U ↦ by rw [map_zero]; exact zero_mem _

/-- A sum of two elements supported on `C` is supported on `C`. -/
theorem IsSupportedOn.add {x y : cosetCompletion A G} {C : Set G} (hx : IsSupportedOn x C)
    (hy : IsSupportedOn y C) : IsSupportedOn (x + y) C :=
  fun U ↦ by rw [map_add]; exact add_mem (hx U) (hy U)

/-- A scalar multiple of an element supported on `C` is supported on `C`. -/
theorem IsSupportedOn.smul {x : cosetCompletion A G} {C : Set G} (a : A) (hx : IsSupportedOn x C) :
    IsSupportedOn (a • x) C :=
  fun U ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ (hx U)

/-- A group element is supported on every set containing it. -/
theorem isSupportedOn_of {g : G} {C : Set G} (hg : g ∈ C) : IsSupportedOn (of A G g) C :=
  fun U ↦ by
    rw [proj_of, MonoidAlgebra.supported_eq_span_single]
    exact Submodule.subset_span ⟨_, ⟨g, hg, rfl⟩, rfl⟩

open scoped Pointwise in
/-- **Supports multiply**: the product of an element supported on `C` and an element supported on
`D` is supported on `C * D`. -/
theorem IsSupportedOn.mul {x y : cosetCompletion A G} {C D : Set G} (hx : IsSupportedOn x C)
    (hy : IsSupportedOn y D) : IsSupportedOn (x * y) (C * D) := fun U ↦ by
  suffices h : MonoidAlgebra.supported A A ((QuotientGroup.mk : G → G ⧸ (U : Subgroup G)) '' D) ≤
      (MonoidAlgebra.supported A A (QuotientGroup.mk '' (C * D))).comap
        ((ofMulAction A G (G ⧸ (U : Subgroup G))).cosetCompletionHom x) by
    rw [proj_mul]
    exact h (hy U)
  rw [MonoidAlgebra.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  -- On the coset `d U` the element `x` acts through its component at the stabilizer `W` of `d U`.
  obtain ⟨W, hW⟩ : ∃ W : OpenSubgroup G, (W : Subgroup G) ≤
      (ofMulAction A G (G ⧸ (U : Subgroup G))).stabilizer
        (MonoidAlgebra.single (d : G ⧸ (U : Subgroup G)) 1) :=
    ⟨⟨_, IsSmooth.isOpen_stabilizer _⟩, le_rfl⟩
  suffices h : MonoidAlgebra.supported A A ((QuotientGroup.mk : G → G ⧸ (W : Subgroup G)) '' C) ≤
      (MonoidAlgebra.supported A A (QuotientGroup.mk '' (C * D))).comap
        ((ofMulAction A G (G ⧸ (U : Subgroup G))).cosetLift W _ hW).toLinearMap by
    rw [SetLike.mem_coe, Submodule.mem_comap, cosetCompletionHom_apply_eq_cosetLift _ _ W hW]
    exact h (hx W)
  rw [MonoidAlgebra.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  have hcd : MonoidAlgebra.single ((c * d : G) : G ⧸ (U : Subgroup G)) (1 : A) ∈
      MonoidAlgebra.supported A A (QuotientGroup.mk '' (C * D)) := by
    rw [MonoidAlgebra.supported_eq_span_single]
    exact Submodule.subset_span ⟨_, ⟨c * d, Set.mul_mem_mul hc hd, rfl⟩, rfl⟩
  simpa [ofMulAction_single, MulAction.Quotient.smul_mk] using hcd

end Support

/-! ### Completed group algebras of compact groups -/

section Completed

variable {A : Type u} [CommRing A] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  (φ : Γ →* G) (hφ : Continuous φ)

/-- The action of `A[[Γ]]` on a vector `v` of a smooth representation of `G` is the image under the
coset lift of `v` of its action on the coset `U`, for an open subgroup `U` fixing `v`. -/
private theorem cosetLift_completedSMul_single_one {V : Type*} [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) [IsSmooth ρ] (x : completedGroupAlgebra A Γ) {v : V}
    (U : OpenSubgroup G) (hU : (U : Subgroup G) ≤ ρ.stabilizer v) :
    haveI := IsSmooth.hasOpenNormalInvariants_comp (ρ := ρ) hφ
    haveI := IsSmooth.hasOpenNormalInvariants_comp
      (ρ := ofMulAction A G (G ⧸ (U : Subgroup G))) hφ
    ρ.cosetLift U v hU (completedSMul ((ofMulAction A G (G ⧸ (U : Subgroup G))).comp φ) x
      (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1)) =
        completedSMul (ρ.comp φ) x v := by
  have := IsSmooth.hasOpenNormalInvariants_comp (ρ := ρ) hφ
  have := IsSmooth.hasOpenNormalInvariants_comp (ρ := ofMulAction A G (G ⧸ (U : Subgroup G))) hφ
  have h := ((ρ.cosetLift U v hU).res φ).map_completedSMul x
    (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1)
  simpa using h

/-- The map underlying `cosetCompletion.ofCompleted`. -/
private noncomputable def ofCompletedFun (x : completedGroupAlgebra A Γ) : cosetCompletion A G :=
  have h (U : OpenSubgroup G) := IsSmooth.hasOpenNormalInvariants_comp
    (ρ := ofMulAction A G (G ⧸ (U : Subgroup G))) hφ
  mk (fun U ↦ completedSMul ((ofMulAction A G (G ⧸ (U : Subgroup G))).comp φ) x
    (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1)) fun U V hUV ↦ by
      rw [← cosetProjection_apply_eq_mapDomain_quotientMapOfLE]
      simpa using ((cosetProjection A hUV).res φ).map_completedSMul x
        (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1)

private theorem proj_ofCompletedFun (x : completedGroupAlgebra A Γ) (U : OpenSubgroup G) :
    haveI := IsSmooth.hasOpenNormalInvariants_comp
      (ρ := ofMulAction A G (G ⧸ (U : Subgroup G))) hφ
    proj A G U (ofCompletedFun φ hφ x) =
      completedSMul ((ofMulAction A G (G ⧸ (U : Subgroup G))).comp φ) x
        (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1) :=
  proj_mk ..

private theorem cosetCompletionHom_ofCompletedFun {V : Type*} [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) [IsSmooth ρ] (x : completedGroupAlgebra A Γ) (v : V) :
    haveI := IsSmooth.hasOpenNormalInvariants_comp (ρ := ρ) hφ
    ρ.cosetCompletionHom (ofCompletedFun φ hφ x) v = completedSMul (ρ.comp φ) x v := by
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup G, (U : Subgroup G) ≤ ρ.stabilizer v :=
    ⟨⟨_, IsSmooth.isOpen_stabilizer v⟩, le_rfl⟩
  rw [ρ.cosetCompletionHom_apply_eq_cosetLift _ U hU, proj_ofCompletedFun,
    cosetLift_completedSMul_single_one φ hφ]

/-- **The completed group algebra of a compact group maps to the coset completion.** A continuous
homomorphism `φ : Γ → G` from a compact group, for instance the inclusion of a compact subgroup,
induces an algebra homomorphism from `A[[Γ]]` to the completion of `A[G]`. The component of the
image of `x` at `U` is the action of `x` on the coset `U` in the smooth representation `A[G ⧸ U]`
of `Γ`. -/
noncomputable def ofCompleted : completedGroupAlgebra A Γ →ₐ[A] cosetCompletion A G :=
  { toFun := ofCompletedFun φ hφ
    map_one' := ext fun U ↦ by rw [proj_ofCompletedFun, one_completedSMul, proj_one]
    map_mul' x y := ext fun U ↦ by
      rw [proj_mul, cosetCompletionHom_ofCompletedFun, proj_ofCompletedFun, proj_ofCompletedFun,
        mul_completedSMul]
    map_zero' := ext fun U ↦ by rw [proj_ofCompletedFun, zero_completedSMul, map_zero]
    map_add' x y := ext fun U ↦ by
      rw [map_add, proj_ofCompletedFun, proj_ofCompletedFun, proj_ofCompletedFun,
        add_completedSMul]
    commutes' a := ext fun U ↦ by
      rw [proj_ofCompletedFun, completedSMul_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul,
        proj_one] }

/-- The component of `ofCompleted φ hφ x` at `U` is the action of `x` on the coset `U` in the
smooth representation `A[G ⧸ U]`. -/
theorem proj_ofCompleted (x : completedGroupAlgebra A Γ) (U : OpenSubgroup G) :
    haveI := IsSmooth.hasOpenNormalInvariants_comp
      (ρ := ofMulAction A G (G ⧸ (U : Subgroup G))) hφ
    proj A G U (ofCompleted φ hφ x) =
      completedSMul ((ofMulAction A G (G ⧸ (U : Subgroup G))).comp φ) x
        (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1) :=
  proj_ofCompletedFun φ hφ x U

/-- **`A[[Γ]]` acts on a smooth representation of `G` through its action as a completed group
algebra.** -/
@[simp]
theorem _root_.Representation.cosetCompletionHom_ofCompleted {V : Type*} [AddCommGroup V]
    [Module A V] (ρ : Representation A G V) [IsSmooth ρ] (x : completedGroupAlgebra A Γ) (v : V) :
    haveI := IsSmooth.hasOpenNormalInvariants_comp (ρ := ρ) hφ
    ρ.cosetCompletionHom (ofCompleted φ hφ x) v = completedSMul (ρ.comp φ) x v :=
  cosetCompletionHom_ofCompletedFun φ hφ ρ x v

/-- The group elements of `A[[Γ]]` go to the group elements of the completion of `A[G]`. -/
@[simp]
theorem ofCompleted_of (γ : Γ) :
    ofCompleted φ hφ (completedGroupAlgebra.of A Γ γ) = of A G (φ γ) := ext fun U ↦ by
  simp [proj_ofCompleted, ofMulAction_single, MulAction.Quotient.smul_mk]

/-- **Group elements intertwine the maps from completed group algebras.** Let `φ : Γ → G` and
`ψ : Δ → G` be continuous homomorphisms from compact groups, and let `α : Ξ → Γ` and `β : Ξ → Δ` be
continuous homomorphisms with `φ(α(ξ)) g = g ψ(β(ξ))` for all `ξ`. Then
`φ_*(α_*(x)) g = g ψ_*(β_*(x))` for all `x ∈ A[[Ξ]]`. The group `Ξ` need not be compact. -/
theorem ofCompleted_map_mul_of {Δ Ξ : Type*} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
    (ψ : Δ →* G) (hψ : Continuous ψ) [Group Ξ] [TopologicalSpace Ξ] (α : Ξ →* Γ)
    (hα : Continuous α) (β : Ξ →* Δ) (hβ : Continuous β) {g : G}
    (h : ∀ ξ, φ (α ξ) * g = g * ψ (β ξ)) (x : completedGroupAlgebra A Ξ) :
    ofCompleted φ hφ (completedGroupAlgebra.map A α hα x) * of A G g =
      of A G g * ofCompleted ψ hψ (completedGroupAlgebra.map A β hβ x) := ext fun U ↦ by
  let ρ := ofMulAction A G (G ⧸ (U : Subgroup G))
  have := IsSmooth.hasOpenNormalInvariants_comp (ρ := ρ) hφ
  have := IsSmooth.hasOpenNormalInvariants_comp (ρ := ρ) hψ
  have := HasOpenNormalInvariants.comp (ρ := ρ.comp φ) hα
  have := HasOpenNormalInvariants.comp (ρ := ρ.comp ψ) hβ
  -- The action of `g` intertwines the restrictions of `A[G ⧸ U]` to `Ξ` along `ψ ∘ β` and `φ ∘ α`.
  let f : IntertwiningMap ((ρ.comp ψ).comp β) ((ρ.comp φ).comp α) := ⟨ρ g, fun ξ ↦ by
    simp only [MonoidHom.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, h]⟩
  have hf := f.map_completedSMul x (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1)
  rw [proj_mul, cosetCompletionHom_ofCompleted, completedSMul_map, proj_of_mul, proj_ofCompleted,
    completedSMul_map, proj_of]
  simpa [f, ρ, ofMulAction_single, MulAction.Quotient.smul_mk] using hf.symm

/-- If `φ` and `ψ` are continuous homomorphisms from a compact group to `G` with `φ(γ) g = g ψ(γ)`
for all `γ`, then `φ_*(x) g = g ψ_*(x)` for all `x ∈ A[[Γ]]`. For `Γ = U ∩ gUg⁻¹` this moves an
element of `A[[Γ]]` past `g` at the cost of a conjugation. -/
theorem ofCompleted_mul_of (ψ : Γ →* G) (hψ : Continuous ψ) {g : G}
    (h : ∀ γ, φ γ * g = g * ψ γ) (x : completedGroupAlgebra A Γ) :
    ofCompleted φ hφ x * of A G g = of A G g * ofCompleted ψ hψ x := by
  simpa only [completedGroupAlgebra.map_id, AlgHom.id_apply] using
    ofCompleted_map_mul_of φ hφ ψ hψ (.id Γ) continuous_id (.id Γ) continuous_id h x

/-- **Functoriality in the compact group**: the map from `A[[Δ]]` to the completion of `A[G]`
induced by a composite `Δ → Γ → G` factors through `A[[Γ]]`. For nested compact subgroups this is
the compatibility of the maps from their completed group algebras. -/
@[simp]
theorem ofCompleted_map {Δ : Type*} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
    (ψ : Δ →* Γ) (hψ : Continuous ψ) (x : completedGroupAlgebra A Δ) :
    ofCompleted φ hφ (completedGroupAlgebra.map A ψ hψ x) =
      ofCompleted (φ.comp ψ) (hφ.comp hψ) x := ext fun U ↦ by
  have := IsSmooth.hasOpenNormalInvariants_comp (ρ := ofMulAction A G (G ⧸ (U : Subgroup G))) hφ
  rw [proj_ofCompleted, completedSMul_map, proj_ofCompleted]
  rfl

/-- **The components of the image of `A[[Γ]]`.** For an open normal subgroup `N` of `Γ` that `φ`
maps into the open subgroup `U`, the component at `U` of the image of `x` is the pushforward of the
projection of `x` to `A[Γ ⧸ N]` along the map `Γ ⧸ N → G ⧸ U`, `γ N ↦ φ(γ) U`. -/
theorem proj_ofCompleted_eq_mapDomain (x : completedGroupAlgebra A Γ) {N : OpenNormalSubgroup Γ}
    {U : OpenSubgroup G} (hN : N.toSubgroup ≤ (U : Subgroup G).comap φ) :
    proj A G U (ofCompleted φ hφ x) =
      MonoidAlgebra.mapDomain (Subgroup.quotientMapₑ φ hN)
        (completedGroupAlgebra.proj A Γ N x) := by
  have := IsSmooth.hasOpenNormalInvariants_comp (ρ := ofMulAction A G (G ⧸ (U : Subgroup G))) hφ
  have hN' : N.toSubgroup ≤ stabilizer ((ofMulAction A G (G ⧸ (U : Subgroup G))).comp φ)
      (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1) := fun n hn ↦
    le_stabilizer_ofMulAction_single_one A (U : Subgroup G) (hN hn)
  rw [proj_ofCompleted, completedSMul_eq_completedAsAlgebraHom _ x
    (mem_invariants_comp_subtype_iff.2 hN'), completedAsAlgebraHom_apply,
    coe_asAlgebraHom_quotientToInvariants_apply _ _ _ hN']
  exact (cosetLift_mapDomain_quotientMapₑ φ hN
    (le_stabilizer_ofMulAction_single_one A _) _).symm.trans (cosetLift_single_one_apply _)

/-- The image of `A[[Γ]]` is supported on the image of `Γ`. -/
theorem isSupportedOn_ofCompleted (x : completedGroupAlgebra A Γ) :
    IsSupportedOn (ofCompleted φ hφ x) (φ.range : Set G) := by
  refine isSupportedOn_iff.2 fun U q hq ↦ ?_
  obtain ⟨N, hN⟩ := U.exists_openNormalSubgroup_le_comap hφ
  rw [proj_ofCompleted_eq_mapDomain φ hφ x hN, MonoidAlgebra.coeff_mapDomain]
  refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨p, hp⟩ ↦ hq ?_
  induction p using QuotientGroup.induction_on with | H γ =>
  exact ⟨φ γ, ⟨γ, rfl⟩, (Subgroup.quotientMapₑ_mk φ hN γ).symm.trans hp⟩

end Completed

/-! ### Restriction to an open subgroup -/

section Restrict

variable {A : Type u} [CommRing A] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {φ : Γ →* G}
  (ho : IsOpenMap φ) (hi : Function.Injective φ)

omit [SeparatelyContinuousMul G] in
/-- An open normal subgroup `N` of `Γ` lies in the preimage of its image. -/
private theorem le_comap_map (N : OpenNormalSubgroup Γ) :
    N.toSubgroup ≤ (N.toOpenSubgroup.map φ ho : Subgroup G).comap φ := by
  rw [OpenSubgroup.toSubgroup_map]
  exact Subgroup.le_comap_map φ _

omit [SeparatelyContinuousMul G] in
include hi in
private theorem injective_quotientMapₑ (N : OpenNormalSubgroup Γ) :
    Function.Injective (Subgroup.quotientMapₑ φ (le_comap_map ho N)) := by
  rw [Subgroup.quotientMapₑ_injective_iff, OpenSubgroup.toSubgroup_map,
    Subgroup.comap_map_eq_self_of_injective hi]

omit [SeparatelyContinuousMul G] in
/-- A coset `g φ(N)` meets the image of `φ` only when `g` lies in it. -/
private theorem mk_mem_range_quotientMapₑ_map_iff (N : OpenNormalSubgroup Γ) (g : G) :
    (g : G ⧸ (N.toOpenSubgroup.map φ ho : Subgroup G)) ∈
      Set.range (Subgroup.quotientMapₑ φ (le_comap_map ho N)) ↔ g ∈ φ.range := by
  refine Subgroup.mk_mem_range_quotientMapₑ_iff _ ?_
  rw [OpenSubgroup.toSubgroup_map]
  exact Subgroup.map_le_range φ _

/-- **Restriction to an open subgroup.** For an injective open homomorphism `φ : Γ → G`, for
instance the inclusion of an open subgroup, the part of an element of the completion of `A[G]` that
is supported on the image of `φ`, as an element of `A[[Γ]]`. Its coefficients are those of the
element at the cosets of the image (`cosetCompletion.coeff_proj_restrict`). When `Γ` is compact and
`φ` is continuous, it is a left inverse of `cosetCompletion.ofCompleted`
(`cosetCompletion.restrict_ofCompleted`). -/
noncomputable def restrict : cosetCompletion A G →ₗ[A] completedGroupAlgebra A Γ where
  toFun y := completedGroupAlgebra.mk A Γ
    (fun N ↦ MonoidAlgebra.comapDomain _ (injective_quotientMapₑ ho hi N)
      (proj A G (N.toOpenSubgroup.map φ ho) y)) fun N N' h ↦ by
        rw [MonoidAlgebra.mapDomain_comapDomain_eq_comapDomain_mapDomain _
          (injective_quotientMapₑ ho hi N')
          (b := Subgroup.quotientMapOfLE (OpenSubgroup.map_mono φ ho h)),
          mapDomain_quotientMapOfLE_proj]
        · intro m
          induction m using QuotientGroup.induction_on
          rw [Subgroup.quotientMapₑ_mk, Subgroup.quotientMapOfLE_apply_mk]
          simp
        · intro n
          induction n using QuotientGroup.induction_on
          rw [Subgroup.quotientMapOfLE_apply_mk, mk_mem_range_quotientMapₑ_map_iff ho,
            mk_mem_range_quotientMapₑ_map_iff ho]
          exact id
  map_add' x y := completedGroupAlgebra.ext fun N ↦ by simp
  map_smul' a x := completedGroupAlgebra.ext fun N ↦ by simp

private theorem proj_restrict (y : cosetCompletion A G) (N : OpenNormalSubgroup Γ) :
    completedGroupAlgebra.proj A Γ N (restrict ho hi y) =
      MonoidAlgebra.comapDomain _ (injective_quotientMapₑ ho hi N)
        (proj A G (N.toOpenSubgroup.map φ ho) y) :=
  completedGroupAlgebra.proj_mk ..

/-- **The coefficients of the restriction.** The coefficient of the restriction of `y` at the class
of `γ` modulo `N` is the coefficient of `y` at the coset of `φ γ` modulo `φ(N)`. -/
@[simp]
theorem coeff_proj_restrict (y : cosetCompletion A G) (N : OpenNormalSubgroup Γ) (γ : Γ) :
    (completedGroupAlgebra.proj A Γ N (restrict ho hi y)).coeff (γ : Γ ⧸ N.toSubgroup) =
      (proj A G (N.toOpenSubgroup.map φ ho) y).coeff
        (φ γ : G ⧸ (N.toOpenSubgroup.map φ ho : Subgroup G)) := by
  rw [proj_restrict, MonoidAlgebra.coeff_comapDomain, Finsupp.comapDomain_apply,
    Subgroup.quotientMapₑ_mk]

/-- The restriction of an element supported away from the image of `Γ` vanishes. -/
theorem IsSupportedOn.restrict_eq_zero {y : cosetCompletion A G} {C : Set G}
    (hy : IsSupportedOn y C) (hC : Disjoint C (φ.range : Set G)) : restrict ho hi y = 0 := by
  refine completedGroupAlgebra.ext fun N ↦ ?_
  ext q
  induction q using QuotientGroup.induction_on with | H γ =>
  rw [coeff_proj_restrict, map_zero, MonoidAlgebra.coeff_zero, zero_apply]
  refine isSupportedOn_iff.1 hy _ _ ?_
  rintro ⟨c, hc, h⟩
  exact Set.disjoint_left.1 hC hc <|
    (mk_mem_range_quotientMapₑ_map_iff ho N c).1
      ⟨(γ : Γ ⧸ N.toSubgroup), (Subgroup.quotientMapₑ_mk ..).trans h.symm⟩

/-- The restriction of a group element in the image of `Γ` is that element of `Γ`. -/
@[simp]
theorem restrict_of (γ : Γ) :
    restrict ho hi (of A G (φ γ)) = completedGroupAlgebra.of A Γ γ :=
  completedGroupAlgebra.ext fun N ↦ by
    rw [proj_restrict, proj_of, completedGroupAlgebra.proj_of,
      ← Subgroup.quotientMapₑ_mk φ (le_comap_map ho N), MonoidAlgebra.comapDomain_single_map]

/-- The restriction of a group element outside the image of `Γ` vanishes. -/
@[simp]
theorem restrict_of_notMem {g : G} (hg : g ∉ φ.range) : restrict ho hi (of A G g) = 0 :=
  (isSupportedOn_of (Set.mem_singleton g)).restrict_eq_zero ho hi
    (Set.disjoint_singleton_left.2 hg)

/-- The restriction of `1` is `1`. -/
@[simp]
theorem restrict_one : restrict ho hi (1 : cosetCompletion A G) = 1 := by
  rw [← map_one (of A G), ← map_one φ, restrict_of, map_one]

variable [CompactSpace Γ] (hφ : IsOpenEmbedding φ)

/-- **`A[[Γ]]` is recovered from its image**: restricting to the image of an open embedding is a
left inverse of the map from `A[[Γ]]` to the completion of `A[G]`. -/
@[simp]
theorem restrict_ofCompleted (hc : Continuous φ) (x : completedGroupAlgebra A Γ) :
    restrict ho hi (ofCompleted φ hc x) = x :=
  completedGroupAlgebra.ext fun N ↦ by
    rw [proj_restrict, proj_ofCompleted_eq_mapDomain φ hc x (le_comap_map ho N),
      MonoidAlgebra.comapDomain_mapDomain]

/-- **The completed group algebra of a compact open subgroup embeds in the completion of
`A[G]`.** -/
theorem ofCompleted_injective : Function.Injective (ofCompleted (A := A) φ hφ.continuous) :=
  Function.LeftInverse.injective (restrict_ofCompleted hφ.isOpenMap hφ.injective hφ.continuous)

/-- Restricting to the image of `Γ` and mapping back cuts the components off outside the image. -/
private theorem coeff_proj_ofCompleted_restrict (y : cosetCompletion A G)
    (N : OpenNormalSubgroup Γ) (g : G) [Decidable (g ∈ φ.range)] :
    (proj A G (N.toOpenSubgroup.map φ hφ.isOpenMap)
      (ofCompleted φ hφ.continuous (restrict hφ.isOpenMap hφ.injective y))).coeff g =
      if g ∈ φ.range then (proj A G (N.toOpenSubgroup.map φ hφ.isOpenMap) y).coeff g else 0 := by
  rw [proj_ofCompleted_eq_mapDomain φ hφ.continuous _ (le_comap_map hφ.isOpenMap N),
    MonoidAlgebra.coeff_mapDomain]
  split_ifs with hg
  · obtain ⟨γ, rfl⟩ := hg
    rw [← Subgroup.quotientMapₑ_mk φ (le_comap_map hφ.isOpenMap N),
      Finsupp.mapDomain_apply_of_injective (injective_quotientMapₑ hφ.isOpenMap hφ.injective N),
      coeff_proj_restrict, Subgroup.quotientMapₑ_mk]
  · exact Finsupp.mapDomain_of_notMem_range _ _
      (mt (mk_mem_range_quotientMapₑ_map_iff hφ.isOpenMap N g).1 hg)

/-- **The elements supported on a compact open subgroup are those of its completed group
algebra**: an element supported on the image of `φ` is the image of its restriction. -/
theorem IsSupportedOn.ofCompleted_restrict {y : cosetCompletion A G}
    (hy : IsSupportedOn y (φ.range : Set G)) :
    ofCompleted φ hφ.continuous (restrict hφ.isOpenMap hφ.injective y) = y := by
  classical
  refine ext_of_forall_exists_le fun U ↦ ?_
  obtain ⟨N, hN⟩ := OpenSubgroup.exists_openNormalSubgroup_map_le hφ.isOpenMap hφ.continuous U
  refine ⟨_, hN, ?_⟩
  ext q
  induction q using QuotientGroup.induction_on with | H g =>
  rw [coeff_proj_ofCompleted_restrict hφ, ite_eq_left_iff]
  refine fun hg ↦ (isSupportedOn_iff.1 hy _ _ ?_).symm
  rintro ⟨_, ⟨γ, rfl⟩, h⟩
  exact hg <| (mk_mem_range_quotientMapₑ_map_iff hφ.isOpenMap N g).1
    ⟨(γ : Γ ⧸ N.toSubgroup), (Subgroup.quotientMapₑ_mk ..).trans h⟩

/-- An element of the completion differs from the image of its restriction to a compact open
subgroup by an element supported on the complement of the subgroup. -/
theorem isSupportedOn_sub_ofCompleted_restrict (y : cosetCompletion A G) :
    IsSupportedOn (y - ofCompleted φ hφ.continuous (restrict hφ.isOpenMap hφ.injective y))
      (φ.range : Set G)ᶜ := by
  classical
  refine isSupportedOn_iff.2 fun U q hq ↦ ?_
  obtain ⟨N, hN⟩ := OpenSubgroup.exists_openNormalSubgroup_map_le hφ.isOpenMap hφ.continuous U
  rw [← mapDomain_quotientMapOfLE_proj hN, MonoidAlgebra.coeff_mapDomain]
  refine Finsupp.mapDomain_of_notMem_image_support ?_
  rintro ⟨p, hp, rfl⟩
  induction p using QuotientGroup.induction_on with | H g =>
  have hg : g ∈ φ.range := by_contra fun hg ↦ hq ⟨g, hg, rfl⟩
  refine Finsupp.mem_support_iff.1 hp ?_
  rw [map_sub, MonoidAlgebra.coeff_sub, sub_apply, coeff_proj_ofCompleted_restrict hφ,
    ite_eq_left hg, sub_self]

/-- **The restriction is left `A[[Γ]]`-linear**: restricting `a * x`, for `a` in the image of
`A[[Γ]]`, is multiplying the restriction of `x` on the left by `a`. -/
@[simp]
theorem restrict_ofCompleted_mul (hc : Continuous φ) (a : completedGroupAlgebra A Γ)
    (x : cosetCompletion A G) :
    restrict ho hi (ofCompleted φ hc a * x) = a * restrict ho hi x := by
  have hφ : IsOpenEmbedding φ := .of_continuous_injective_isOpenMap hc hi ho
  -- The part of `x` supported off the image of `Γ` stays there after multiplication by `a`.
  have h := ((isSupportedOn_ofCompleted φ hc a).mul
    (isSupportedOn_sub_ofCompleted_restrict hφ x)).restrict_eq_zero ho hi <| by
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, t, ht, rfl⟩ hst
      exact ht ((Subgroup.mul_mem_cancel_left _ hs).1 hst)
  rwa [mul_sub, map_sub, ← map_mul, restrict_ofCompleted, sub_eq_zero] at h

/-- **The restriction is right `A[[Γ]]`-linear**: restricting `x * a`, for `a` in the image of
`A[[Γ]]`, is multiplying the restriction of `x` on the right by `a`. -/
@[simp]
theorem restrict_mul_ofCompleted (hc : Continuous φ) (x : cosetCompletion A G)
    (a : completedGroupAlgebra A Γ) :
    restrict ho hi (x * ofCompleted φ hc a) = restrict ho hi x * a := by
  have hφ : IsOpenEmbedding φ := .of_continuous_injective_isOpenMap hc hi ho
  have h := ((isSupportedOn_sub_ofCompleted_restrict hφ x).mul
    (isSupportedOn_ofCompleted φ hc a)).restrict_eq_zero ho hi <| by
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, t, ht, rfl⟩ hst
      exact hs ((Subgroup.mul_mem_cancel_right _ ht).1 hst)
  rwa [sub_mul, map_sub, ← map_mul, restrict_ofCompleted, sub_eq_zero] at h

/-- **The coset decomposition.** Let `φ : Γ → G` be an open embedding of a compact group and `S` a
set of representatives of the left cosets of its image. An element `x` of the completion supported
on a compact set is a finite sum of pieces `s * x_s`, `s ∈ S`, where `x_s ∈ A[[Γ]]` is the
restriction of `s⁻¹ * x`. -/
theorem IsSupportedOn.exists_eq_sum {S : Set G} (hS : Subgroup.IsComplement S (φ.range : Set G))
    {x : cosetCompletion A G} {C : Set G} (hC : IsCompact C) (hx : IsSupportedOn x C) :
    ∃ F : Finset S, x = ∑ s ∈ F, of A G s *
      ofCompleted φ hφ.continuous (restrict hφ.isOpenMap hφ.injective (of A G (s : G)⁻¹ * x)) := by
  classical
  have : DiscreteTopology (G ⧸ φ.range) := QuotientGroup.discreteTopology hφ.isOpen_range
  -- The representatives of the finitely many cosets of the image of `Γ` that meet `C`.
  have hS' := Subgroup.isComplement_subgroup_right_iff_bijective.1 hS
  have hfin : {s : S | ((s : G) : G ⧸ φ.range) ∈ QuotientGroup.mk '' C}.Finite :=
    (hC.image QuotientGroup.continuous_mk).finite_of_discrete.preimage hS'.1.injOn
  refine ⟨hfin.toFinset, ext_of_forall_exists_le fun U ↦ ?_⟩
  obtain ⟨N, hN⟩ := OpenSubgroup.exists_openNormalSubgroup_map_le hφ.isOpenMap hφ.continuous U
  refine ⟨_, hN, ?_⟩
  ext q
  induction q using QuotientGroup.induction_on with | H g =>
  obtain ⟨s₀, hs₀⟩ := hS'.2 (g : G ⧸ φ.range)
  have hterm (s : S) : (proj A G (N.toOpenSubgroup.map φ hφ.isOpenMap) (of A G s *
      ofCompleted φ hφ.continuous (restrict hφ.isOpenMap hφ.injective
        (of A G (s : G)⁻¹ * x)))).coeff g =
      if s = s₀ then (proj A G (N.toOpenSubgroup.map φ hφ.isOpenMap) x).coeff g else 0 := by
    have hs : (s : G)⁻¹ * g ∈ φ.range ↔ s = s₀ := by
      rw [← QuotientGroup.eq, ← hs₀]
      exact hS'.1.eq_iff
    rw [coeff_proj_of_mul, coeff_proj_ofCompleted_restrict hφ, coeff_proj_of_mul, inv_inv,
      mul_inv_cancel_left]
    simp only [hs]
  simp only [map_sum, MonoidAlgebra.coeff_sum, sum_apply, hterm, Finset.sum_ite_eq',
    Set.Finite.mem_toFinset]
  refine (ite_eq_left_iff.2 fun hs ↦ ?_).symm
  -- If `g` lies in none of these cosets, then `g φ(N)` does not meet `C`.
  refine (isSupportedOn_iff.1 hx _ _ ?_).symm
  rintro ⟨c, hc, h⟩
  refine hs ⟨c, hc, ?_⟩
  have hcg : c⁻¹ * g ∈ φ.range := by
    rw [QuotientGroup.eq, OpenSubgroup.toSubgroup_map] at h
    exact Subgroup.map_le_range φ _ h
  exact (QuotientGroup.eq.2 hcg).trans hs₀.symm

end Restrict

end TauCeti.cosetCompletion
