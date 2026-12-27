/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.Coset.Completion
public import TauCeti.RepresentationTheory.Smooth.CompletedGroupAlgebra
public import Mathlib.GroupTheory.Complement
import TauCeti.Algebra.MonoidAlgebra.ComapDomain
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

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

## Main definitions

* `TauCeti.cosetCompletion.IsSupportedOn x C`: the element `x` is supported on `C ⊆ G`.
* `TauCeti.cosetCompletion.ofCompleted φ hφ`: the algebra homomorphism from `A[[Γ]]` to the
  completion of `A[G]` induced by `φ : Γ → G`.
* `TauCeti.cosetCompletion.restrict hφ`: for an open embedding `φ`, the restriction of an element
  of the completion of `A[G]` to `A[[Γ]]`.

## Main results

* `TauCeti.cosetCompletion.IsSupportedOn.mul`: the product of elements supported on `C` and `D` is
  supported on `C * D`.
* `TauCeti.cosetCompletion.cosetCompletionHom_ofCompleted`: on a smooth representation of `G`, an
  element of `A[[Γ]]` acts through `Representation.completedSMul`.
* `TauCeti.cosetCompletion.restrict_ofCompleted`, `TauCeti.cosetCompletion.ofCompleted_injective`:
  the completed group algebra of a compact open subgroup embeds in the completion of `A[G]`.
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

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-! ### Supports -/

section Support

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
  rw [SetLike.mem_coe, Submodule.mem_comap, IntertwiningMap.coe_toLinearMap, cosetLift_single,
    one_smul, ofMulAction_single, MulAction.Quotient.smul_mk, smul_eq_mul,
    MonoidAlgebra.supported_eq_span_single]
  exact Submodule.subset_span ⟨_, ⟨c * d, Set.mul_mem_mul hc hd, rfl⟩, rfl⟩

end Support

/-! ### Completed group algebras of compact groups -/

section Completed

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  [SeparatelyContinuousMul Γ] (φ : Γ →* G) (hφ : Continuous φ)

omit [SeparatelyContinuousMul G] in
include hφ in
/-- The restriction of a smooth representation of `G` to the compact group `Γ` has the property
under which `A[[Γ]]` acts on it. -/
private theorem hasOpenNormalInvariants_comp {V : Type*} [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) [IsSmooth ρ] : HasOpenNormalInvariants (ρ.comp φ) :=
  have := IsSmooth.comp (ρ := ρ) hφ
  inferInstance

/-- The map underlying `cosetCompletion.ofCompleted`. -/
private noncomputable def ofCompletedFun (x : completedGroupAlgebra A Γ) : cosetCompletion A G :=
  have h (U : OpenSubgroup G) := hasOpenNormalInvariants_comp φ hφ
    (ofMulAction A G (G ⧸ (U : Subgroup G)))
  mk (fun U ↦ completedSMul ((ofMulAction A G (G ⧸ (U : Subgroup G))).comp φ) x
    (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1)) fun U V hUV ↦ by
      rw [← cosetLift_single_one_apply (le_stabilizer_ofMulAction_single_one A _)
          (MonoidAlgebra.mapDomain _ _), cosetLift_mapDomain_quotientMapOfLE,
        ← IntertwiningMap.coe_res _ φ, IntertwiningMap.map_completedSMul, IntertwiningMap.coe_res,
        cosetLift_single, map_one, one_apply_eq_self, one_smul]

private theorem proj_ofCompletedFun (x : completedGroupAlgebra A Γ) (U : OpenSubgroup G)
    [HasOpenNormalInvariants ((ofMulAction A G (G ⧸ (U : Subgroup G))).comp φ)] :
    proj A G U (ofCompletedFun φ hφ x) =
      completedSMul ((ofMulAction A G (G ⧸ (U : Subgroup G))).comp φ) x
        (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1) :=
  proj_mk ..

private theorem cosetCompletionHom_ofCompletedFun {V : Type*} [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) [IsSmooth ρ] [HasOpenNormalInvariants (ρ.comp φ)]
    (x : completedGroupAlgebra A Γ) (v : V) :
    ρ.cosetCompletionHom (ofCompletedFun φ hφ x) v = completedSMul (ρ.comp φ) x v := by
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup G, (U : Subgroup G) ≤ ρ.stabilizer v :=
    ⟨⟨_, IsSmooth.isOpen_stabilizer v⟩, le_rfl⟩
  have := hasOpenNormalInvariants_comp φ hφ (ofMulAction A G (G ⧸ (U : Subgroup G)))
  rw [ρ.cosetCompletionHom_apply_eq_cosetLift _ U hU, proj_ofCompletedFun,
    ← IntertwiningMap.coe_res _ φ, IntertwiningMap.map_completedSMul, IntertwiningMap.coe_res,
    cosetLift_single, map_one, one_apply_eq_self, one_smul]

/-- **The completed group algebra of a compact group maps to the coset completion.** A continuous
homomorphism `φ : Γ → G` from a compact group, for instance the inclusion of a compact subgroup,
induces an algebra homomorphism from `A[[Γ]]` to the completion of `A[G]`. The component of the
image of `x` at `U` is the action of `x` on the coset `U` in the smooth representation `A[G ⧸ U]`
of `Γ`. -/
noncomputable def ofCompleted : completedGroupAlgebra A Γ →ₐ[A] cosetCompletion A G :=
  have h (U : OpenSubgroup G) := hasOpenNormalInvariants_comp φ hφ
    (ofMulAction A G (G ⧸ (U : Subgroup G)))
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
theorem proj_ofCompleted (x : completedGroupAlgebra A Γ) (U : OpenSubgroup G)
    [HasOpenNormalInvariants ((ofMulAction A G (G ⧸ (U : Subgroup G))).comp φ)] :
    proj A G U (ofCompleted φ hφ x) =
      completedSMul ((ofMulAction A G (G ⧸ (U : Subgroup G))).comp φ) x
        (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1) :=
  proj_ofCompletedFun φ hφ x U

/-- **`A[[Γ]]` acts on a smooth representation of `G` through its action as a completed group
algebra.** -/
@[simp]
theorem cosetCompletionHom_ofCompleted {V : Type*} [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) [IsSmooth ρ] [HasOpenNormalInvariants (ρ.comp φ)]
    (x : completedGroupAlgebra A Γ) (v : V) :
    ρ.cosetCompletionHom (ofCompleted φ hφ x) v = completedSMul (ρ.comp φ) x v :=
  cosetCompletionHom_ofCompletedFun φ hφ ρ x v

/-- The group elements of `A[[Γ]]` go to the group elements of the completion of `A[G]`. -/
@[simp]
theorem ofCompleted_of (γ : Γ) :
    ofCompleted φ hφ (completedGroupAlgebra.of A Γ γ) = of A G (φ γ) := ext fun U ↦ by
  have := hasOpenNormalInvariants_comp φ hφ (ofMulAction A G (G ⧸ (U : Subgroup G)))
  rw [proj_ofCompleted, completedSMul_of, MonoidHom.comp_apply, ofMulAction_single,
    MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, proj_of]

/-- **Functoriality in the compact group**: the map from `A[[Δ]]` to the completion of `A[G]`
induced by a composite `Δ → Γ → G` factors through `A[[Γ]]`. For nested compact subgroups this is
the compatibility of the maps from their completed group algebras. -/
@[simp]
theorem ofCompleted_map {Δ : Type*} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
    [SeparatelyContinuousMul Δ] (ψ : Δ →* Γ) (hψ : Continuous ψ) (x : completedGroupAlgebra A Δ) :
    ofCompleted φ hφ (completedGroupAlgebra.map A ψ hψ x) =
      ofCompleted (φ.comp ψ) (hφ.comp hψ) x := ext fun U ↦ by
  have := hasOpenNormalInvariants_comp φ hφ (ofMulAction A G (G ⧸ (U : Subgroup G)))
  have h := hasOpenNormalInvariants_comp (φ.comp ψ) (hφ.comp hψ)
    (ofMulAction A G (G ⧸ (U : Subgroup G)))
  have : HasOpenNormalInvariants (((ofMulAction A G (G ⧸ (U : Subgroup G))).comp φ).comp ψ) := h
  rw [proj_ofCompleted, completedSMul_map, proj_ofCompleted]
  rfl

/-- The image of `A[[Γ]]` is supported on the image of `Γ`. -/
theorem isSupportedOn_ofCompleted (x : completedGroupAlgebra A Γ) :
    IsSupportedOn (ofCompleted φ hφ x) (φ.range : Set G) := fun U ↦ by
  have := hasOpenNormalInvariants_comp φ hφ (ofMulAction A G (G ⧸ (U : Subgroup G)))
  obtain ⟨N, hN⟩ := HasOpenNormalInvariants.exists_mem_invariants
    (ρ := (ofMulAction A G (G ⧸ (U : Subgroup G))).comp φ)
    (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1)
  rw [proj_ofCompleted, completedSMul_eq_completedAsAlgebraHom _ x hN, completedAsAlgebraHom_apply,
    coe_asAlgebraHom_quotientToInvariants_apply _ _ _ (mem_invariants_comp_subtype_iff.1 hN)]
  induction completedGroupAlgebra.proj A Γ N x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single q c =>
    induction q using QuotientGroup.induction_on with | H γ =>
    rw [cosetLift_single, MonoidHom.comp_apply, ofMulAction_single, MulAction.Quotient.smul_mk,
      smul_eq_mul, mul_one, MonoidAlgebra.supported_eq_span_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨φ γ, ⟨γ, rfl⟩, rfl⟩, rfl⟩)

end Completed

/-! ### Restriction to an open subgroup -/

section Restrict

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {φ : Γ →* G} (hφ : IsOpenEmbedding φ)

/-- The image of an open normal subgroup under an open embedding of groups. -/
private def mapOpen (N : OpenNormalSubgroup Γ) : OpenSubgroup G :=
  ⟨N.toSubgroup.map φ, hφ.isOpenMap _ N.isOpen'⟩

/-- The map `Γ ⧸ N → G ⧸ φ(N)` induced by an open embedding `φ`. -/
private def quotientMap (N : OpenNormalSubgroup Γ) :
    Γ ⧸ N.toSubgroup → G ⧸ (mapOpen hφ N : Subgroup G) :=
  Quotient.map' φ fun a b h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact ⟨_, h, by simp⟩

omit [SeparatelyContinuousMul G] in
private theorem quotientMap_mk (N : OpenNormalSubgroup Γ) (γ : Γ) :
    quotientMap hφ N (γ : Γ ⧸ N.toSubgroup) = (φ γ : G ⧸ (mapOpen hφ N : Subgroup G)) :=
  rfl

omit [SeparatelyContinuousMul G] in
private theorem quotientMap_injective (N : OpenNormalSubgroup Γ) :
    Function.Injective (quotientMap hφ N) := by
  intro a b h
  induction a using QuotientGroup.induction_on with | H a =>
  induction b using QuotientGroup.induction_on with | H b =>
  obtain ⟨n, hn, h⟩ := QuotientGroup.eq.1 h
  rw [QuotientGroup.eq]
  rwa [← hφ.injective (h.trans (by simp : (φ a)⁻¹ * φ b = φ (a⁻¹ * b)))]

omit [SeparatelyContinuousMul G] in
/-- A coset `g φ(N)` meets the image of `φ` only when `g` lies in it. -/
private theorem mk_mem_range_quotientMap_iff (N : OpenNormalSubgroup Γ) (g : G) :
    (g : G ⧸ (mapOpen hφ N : Subgroup G)) ∈ Set.range (quotientMap hφ N) ↔ g ∈ φ.range := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with | H γ =>
    obtain ⟨n, -, h⟩ := QuotientGroup.eq.1 hq
    exact ⟨γ * n, by simp [h]⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨γ, rfl⟩

omit [SeparatelyContinuousMul G] in
private theorem mapOpen_mono {N N' : OpenNormalSubgroup Γ} (h : N ≤ N') :
    mapOpen hφ N ≤ mapOpen hφ N' :=
  Subgroup.map_mono (f := φ) h

/-- **Restriction to an open subgroup.** For an open embedding of groups `φ : Γ → G`, for instance
the inclusion of an open subgroup, the part of an element of the completion of `A[G]` that is
supported on the image of `φ`, as an element of `A[[Γ]]`. It is a left inverse of
`cosetCompletion.ofCompleted` (`cosetCompletion.restrict_ofCompleted`). -/
noncomputable def restrict : cosetCompletion A G →ₗ[A] completedGroupAlgebra A Γ where
  toFun y := completedGroupAlgebra.mk A Γ
    (fun N ↦ MonoidAlgebra.comapDomain (quotientMap hφ N) (quotientMap_injective hφ N)
      (proj A G (mapOpen hφ N) y)) fun N N' h ↦ by
        rw [MonoidAlgebra.mapDomain_comapDomain_eq_comapDomain_mapDomain _
          (quotientMap_injective hφ N') (b := Subgroup.quotientMapOfLE (mapOpen_mono hφ h)),
          mapDomain_quotientMapOfLE_proj]
        · intro m
          induction m using QuotientGroup.induction_on
          rw [quotientMap_mk, Subgroup.quotientMapOfLE_apply_mk]
          simp [quotientMap_mk]
        · intro n
          induction n using QuotientGroup.induction_on
          rw [Subgroup.quotientMapOfLE_apply_mk, mk_mem_range_quotientMap_iff,
            mk_mem_range_quotientMap_iff]
          exact id
  map_add' x y := completedGroupAlgebra.ext fun N ↦ by simp
  map_smul' a x := completedGroupAlgebra.ext fun N ↦ by simp

private theorem proj_restrict (y : cosetCompletion A G) (N : OpenNormalSubgroup Γ) :
    completedGroupAlgebra.proj A Γ N (restrict hφ y) =
      MonoidAlgebra.comapDomain (quotientMap hφ N) (quotientMap_injective hφ N)
        (proj A G (mapOpen hφ N) y) :=
  completedGroupAlgebra.proj_mk ..

variable [CompactSpace Γ] [SeparatelyContinuousMul Γ]

/-- The component of `ofCompleted φ x` at the image of `N` is the pushforward of the projection of
`x` to `A[Γ ⧸ N]`. -/
private theorem proj_mapOpen_ofCompleted (x : completedGroupAlgebra A Γ)
    (N : OpenNormalSubgroup Γ) :
    proj A G (mapOpen hφ N) (ofCompleted φ hφ.continuous x) =
      MonoidAlgebra.mapDomain (quotientMap hφ N) (completedGroupAlgebra.proj A Γ N x) := by
  have := hasOpenNormalInvariants_comp φ hφ.continuous
    (ofMulAction A G (G ⧸ (mapOpen hφ N : Subgroup G)))
  have hN : N.toSubgroup ≤ stabilizer ((ofMulAction A G (G ⧸ (mapOpen hφ N : Subgroup G))).comp φ)
      (MonoidAlgebra.single ((1 : G) : G ⧸ (mapOpen hφ N : Subgroup G)) 1) := fun n hn ↦
    le_stabilizer_ofMulAction_single_one A (mapOpen hφ N : Subgroup G) ⟨n, hn, rfl⟩
  rw [proj_ofCompleted, completedSMul_eq_completedAsAlgebraHom _ x
    (mem_invariants_comp_subtype_iff.2 hN), completedAsAlgebraHom_apply,
    coe_asAlgebraHom_quotientToInvariants_apply _ _ _ hN]
  induction completedGroupAlgebra.proj A Γ N x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, MonoidAlgebra.mapDomain_add, hx, hy]
  | single q c =>
    induction q using QuotientGroup.induction_on with | H γ =>
    rw [cosetLift_single, MonoidAlgebra.mapDomain_single, quotientMap_mk, MonoidHom.comp_apply,
      ofMulAction_single, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- **`A[[Γ]]` is recovered from its image**: restricting to the image of an open embedding is a
left inverse of the map from `A[[Γ]]` to the completion of `A[G]`. -/
@[simp]
theorem restrict_ofCompleted (x : completedGroupAlgebra A Γ) :
    restrict hφ (ofCompleted φ hφ.continuous x) = x :=
  completedGroupAlgebra.ext fun N ↦ by
    rw [proj_restrict, proj_mapOpen_ofCompleted, MonoidAlgebra.comapDomain_mapDomain]

/-- **The completed group algebra of a compact open subgroup embeds in the completion of
`A[G]`.** -/
theorem ofCompleted_injective : Function.Injective (ofCompleted (A := A) φ hφ.continuous) :=
  Function.LeftInverse.injective (restrict_ofCompleted hφ)

omit [SeparatelyContinuousMul G] in
include hφ in
/-- The images of the open normal subgroups of the compact group `Γ` are cofinal among the open
subgroups of `G`. -/
private theorem exists_mapOpen_le (U : OpenSubgroup G) :
    ∃ N : OpenNormalSubgroup Γ, mapOpen hφ N ≤ U := by
  have := (U.comap φ hφ.continuous).toSubgroup.quotient_finite_of_isOpen
    (U.comap φ hφ.continuous).isOpen'
  have : (U.comap φ hφ.continuous).toSubgroup.FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨N, hN, -⟩ := (U.comap φ hφ.continuous).exists_openNormalSubgroup_le
  exact ⟨N, Subgroup.map_le_iff_le_comap.2 hN⟩

/-- Restricting to the image of `Γ` and mapping back cuts the components off outside the image. -/
private theorem coeff_proj_ofCompleted_restrict (y : cosetCompletion A G)
    (N : OpenNormalSubgroup Γ) (g : G) [Decidable (g ∈ φ.range)] :
    (proj A G (mapOpen hφ N) (ofCompleted φ hφ.continuous (restrict hφ y))).coeff g =
      if g ∈ φ.range then (proj A G (mapOpen hφ N) y).coeff g else 0 := by
  rw [proj_mapOpen_ofCompleted, proj_restrict]
  split_ifs with hg
  · obtain ⟨γ, rfl⟩ := hg
    rw [← quotientMap_mk, MonoidAlgebra.coeff_mapDomain,
      Finsupp.mapDomain_apply_of_injective (quotientMap_injective hφ N),
      MonoidAlgebra.coeff_comapDomain, Finsupp.comapDomain_apply]
  · rw [MonoidAlgebra.coeff_mapDomain]
    exact Finsupp.mapDomain_of_notMem_range _ _ (mt (mk_mem_range_quotientMap_iff hφ N g).1 hg)

omit [CompactSpace Γ] [SeparatelyContinuousMul Γ] in
/-- The restriction of an element supported away from the image of `Γ` vanishes. -/
theorem IsSupportedOn.restrict_eq_zero {y : cosetCompletion A G} {C : Set G}
    (hy : IsSupportedOn y C) (hC : Disjoint C (φ.range : Set G)) : restrict hφ y = 0 := by
  refine completedGroupAlgebra.ext fun N ↦ ?_
  rw [proj_restrict, map_zero]
  ext q
  induction q using QuotientGroup.induction_on with | H γ =>
  rw [MonoidAlgebra.coeff_comapDomain, Finsupp.comapDomain_apply]
  refine isSupportedOn_iff.1 hy _ _ ?_
  rintro ⟨c, hc, h⟩
  exact Set.disjoint_left.1 hC hc <|
    (mk_mem_range_quotientMap_iff hφ N c).1 ⟨(γ : Γ ⧸ N.toSubgroup), h.symm⟩

/-- **The elements supported on a compact open subgroup are those of its completed group
algebra**: an element supported on the image of `φ` is the image of its restriction. -/
theorem IsSupportedOn.ofCompleted_restrict {y : cosetCompletion A G}
    (hy : IsSupportedOn y (φ.range : Set G)) :
    ofCompleted φ hφ.continuous (restrict hφ y) = y := by
  classical
  refine ext_of_forall_exists_le fun U ↦ ?_
  obtain ⟨N, hN⟩ := exists_mapOpen_le hφ U
  refine ⟨mapOpen hφ N, hN, ?_⟩
  ext q
  induction q using QuotientGroup.induction_on with | H g =>
  rw [coeff_proj_ofCompleted_restrict, ite_eq_left_iff]
  refine fun hg ↦ (isSupportedOn_iff.1 hy _ _ ?_).symm
  rintro ⟨_, ⟨γ, rfl⟩, h⟩
  exact hg <| (mk_mem_range_quotientMap_iff hφ N g).1 ⟨(γ : Γ ⧸ N.toSubgroup), h⟩

/-- **The coset decomposition.** Let `φ : Γ → G` be an open embedding of a compact group and `S` a
set of representatives of the left cosets of its image. An element `x` of the completion supported
on a compact set is a finite sum of pieces `s * x_s`, `s ∈ S`, where `x_s ∈ A[[Γ]]` is the
restriction of `s⁻¹ * x`. -/
theorem IsSupportedOn.exists_eq_sum {S : Set G} (hS : Subgroup.IsComplement S (φ.range : Set G))
    {x : cosetCompletion A G} {C : Set G} (hC : IsCompact C) (hx : IsSupportedOn x C) :
    ∃ F : Finset S, x = ∑ s ∈ F, of A G s *
      ofCompleted φ hφ.continuous (restrict hφ (of A G (s : G)⁻¹ * x)) := by
  classical
  have : DiscreteTopology (G ⧸ φ.range) := QuotientGroup.discreteTopology hφ.isOpen_range
  -- The representatives of the finitely many cosets of the image of `Γ` that meet `C`.
  have hS' := Subgroup.isComplement_subgroup_right_iff_bijective.1 hS
  have hfin : {s : S | ((s : G) : G ⧸ φ.range) ∈ QuotientGroup.mk '' C}.Finite :=
    (hC.image QuotientGroup.continuous_mk).finite_of_discrete.preimage hS'.1.injOn
  refine ⟨hfin.toFinset, ext_of_forall_exists_le fun U ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_mapOpen_le hφ U
  refine ⟨mapOpen hφ N, hN, ?_⟩
  ext q
  induction q using QuotientGroup.induction_on with | H g =>
  obtain ⟨s₀, hs₀⟩ := hS'.2 (g : G ⧸ φ.range)
  have hterm (s : S) : (proj A G (mapOpen hφ N) (of A G s *
      ofCompleted φ hφ.continuous (restrict hφ (of A G (s : G)⁻¹ * x)))).coeff g =
      if s = s₀ then (proj A G (mapOpen hφ N) x).coeff g else 0 := by
    have hs : (s : G)⁻¹ * g ∈ φ.range ↔ s = s₀ := by
      rw [← QuotientGroup.eq, ← hs₀]
      exact hS'.1.eq_iff
    rw [proj_of_mul, coeff_ofMulAction, MulAction.Quotient.smul_mk, smul_eq_mul,
      coeff_proj_ofCompleted_restrict, proj_of_mul, coeff_ofMulAction, inv_inv,
      MulAction.Quotient.smul_mk, smul_eq_mul, mul_inv_cancel_left]
    simp only [hs]
  rw [map_sum, MonoidAlgebra.coeff_sum, sum_apply, Finset.sum_congr rfl fun s _ ↦ hterm s,
    Finset.sum_ite_eq', eq_comm, ite_eq_left_iff, Set.Finite.mem_toFinset]
  -- If `g` lies in none of these cosets, then `g φ(N)` does not meet `C`.
  refine fun hs ↦ (isSupportedOn_iff.1 hx _ _ ?_).symm
  rintro ⟨c, hc, h⟩
  refine hs ⟨c, hc, ?_⟩
  obtain ⟨n, -, hn⟩ := QuotientGroup.eq.1 h
  exact (QuotientGroup.eq.2 ⟨n, hn⟩ : (c : G ⧸ φ.range) = g).trans hs₀.symm

end Restrict

end TauCeti.cosetCompletion
