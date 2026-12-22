/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import TauCeti.Topology.Homotopy.Covering

import Mathlib.Data.Finite.Perm
import TauCeti.Topology.Homotopy.Monodromy.Functoriality

/-!
# The subgroup a cover recovers from a chosen lift of the basepoint

Let `p : E → X` be a covering map and let `e` be a point of the fibre over `x`. Mathlib's
`IsCoveringMap.fundamentalGroupMulAction` makes `π₁(X, x)` act on that fibre by monodromy.
This file identifies the stabiliser of `e` for that action with the image of `π₁(E, e)` under
`p`:

`MulAction.stabilizer (π₁(X, x)) e = (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range`.

That image is the subgroup the classification of covering spaces attaches to the *pointed*
cover `(E, e)`, so the identification is the bridge between the topological side (which loops
of the base lift to loops of the cover) and the group-theoretic side (which subgroup of
`π₁(X, x)` is recovered).

Three consequences follow, and are the reason the identification is worth isolating.

* A covering map is injective on fundamental groups
  (`IsCoveringMap.mapOfEq_injective`, in `TauCeti.Topology.Homotopy.Covering`), so the
  recovered subgroup is a copy of `π₁(E, e)` itself.
* When `E` is path connected the monodromy action is transitive, so the orbit-stabiliser
  theorem turns the fibre into the coset space of the recovered subgroup; in particular the
  number of sheets of the cover is the index of that subgroup.
* Changing the lift `e` inside the fibre conjugates the recovered subgroup, and when `E` is
  path connected every conjugate arises this way: a pointed cover recovers a subgroup, an
  unpointed connected cover only its conjugacy class. The recovered subgroup is normal exactly
  when it does not depend on the chosen lift.

Mathlib proves the analogous statement `IsQuotientCoveringMap.ker_monodromyPerm` only for a
cover presented as a quotient by a group action, where the stabiliser of a single point is
automatically the kernel of the whole monodromy representation. For a general cover the two
subgroups differ, and it is the stabiliser, not the kernel, that the classification uses.

## Main declarations

* `TauCeti.coveringFiberEquiv`: monodromy along a homotopy class of paths is a bijection between
  the fibres over its endpoints.
* `IsCoveringMap.toPermHom_eq_monodromyPerm`: the permutation representation of the monodromy
  action is `IsCoveringMap.monodromyPerm`.
* `IsCoveringMap.monodromy_eq_self_iff_mem_range`: a loop class of the base fixes the
  chosen lift under monodromy exactly when it is the image of a loop class of the cover.
* `IsCoveringMap.stabilizer_eq_range`, `IsCoveringMap.comap_stabilizer_monodromyPerm`: the same
  statement for the monodromy `MulAction` and for the monodromy homomorphism.
* `IsCoveringMap.monodromyPerm_pow_eq_one`: over a fibre with `d` points, the `n`-th power of
  every loop class has trivial monodromy whenever `d !` divides `n`.
* `IsCoveringMap.exists_monodromy_eq_of_joined`,
  `IsCoveringMap.exists_monodromy_eq` and
  `IsCoveringMap.monodromy_isPretransitive`: monodromy carries a lift to any lift joined
  to it by a path, so it is transitive on a fibre of a path-connected cover.
* `IsCoveringMap.joined_monodromy` and `IsCoveringMap.pathConnectedSpace_iff`: conversely a
  point is joined to its image under monodromy, so over a path-connected base the total space is
  path connected exactly when monodromy is transitive on a nonempty fibre.
* `IsCoveringMap.exists_section_iff_forall_monodromy_eq`: over a path-connected, locally
  path-connected base, a continuous section through a lift of the basepoint exists exactly when
  monodromy around every loop fixes that lift.
* `IsCoveringMap.fiberEquivQuotientRange` and
  `IsCoveringMap.card_fiber_eq_index`: the fibre is the coset space of the recovered
  subgroup, so the number of sheets is its index.
* `IsCoveringMap.range_mapOfEq_monodromy`,
  `IsCoveringMap.exists_range_eq_map_conj_of_joined` and
  `IsCoveringMap.exists_range_eq_map_conj`: changing the lift conjugates the recovered
  subgroup, and on a path-connected cover realises every conjugate.
* `IsCoveringMap.normal_range_iff`: the recovered subgroup is normal exactly when it is
  independent of the chosen lift.

## References

Everything here is built from Junyan Xu's monodromy API in
`Mathlib/Topology/Homotopy/Lifting.lean`; no Mathlib proof is vendored.
-/

public section

namespace TauCeti

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {x : X}

/-! ### Monodromy as a bijection between fibres -/

/-- **Monodromy along a homotopy class of paths is a bijection between the fibres** over its
endpoints. It is `IsCoveringMap.monodromy`, whose bijectivity Mathlib records, packaged as an
equivalence. -/
noncomputable def coveringFiberEquiv (hp : IsCoveringMap p) {x y : X}
    (γ : Path.Homotopic.Quotient x y) : ↥(p ⁻¹' {x}) ≃ ↥(p ⁻¹' {y}) :=
  Equiv.ofBijective _ (hp.monodromy_bijective γ)

@[simp]
theorem coveringFiberEquiv_apply (hp : IsCoveringMap p) {x y : X}
    (γ : Path.Homotopic.Quotient x y) (e : ↥(p ⁻¹' {x})) :
    coveringFiberEquiv hp γ e = hp.monodromy γ e :=
  Equiv.ofBijective_apply _ _ _

/-- The inverse of monodromy along `γ` is monodromy along the reversed class `γ.symm`. -/
@[simp]
theorem coveringFiberEquiv_symm_apply (hp : IsCoveringMap p) {x y : X}
    (γ : Path.Homotopic.Quotient x y) (e : ↥(p ⁻¹' {y})) :
    (coveringFiberEquiv hp γ).symm e = hp.monodromy γ.symm e := by
  rw [Equiv.symm_apply_eq, coveringFiberEquiv_apply, ← hp.monodromy_trans_apply,
    Path.Homotopic.Quotient.symm_trans, hp.monodromy_refl, id]

/-- The permutation representation of the monodromy action of `π₁(X, x)` on the fibre over `x`
is Mathlib's monodromy homomorphism `IsCoveringMap.monodromyPerm`, which is defined as it. -/
theorem _root_.IsCoveringMap.toPermHom_eq_monodromyPerm (hp : IsCoveringMap p) (x : X) :
    letI := hp.fundamentalGroupMulAction x
    MulAction.toPermHom (FundamentalGroup X x) (p ⁻¹' {x}) = hp.monodromyPerm x :=
  (rfl)

section

/-! ### The recovered subgroup -/

/-- A loop class of the base fixes a chosen lift `e` of the basepoint under monodromy exactly
when it is the image of a loop class of the total space based at `e`.

The image subgroup on the right is the subgroup of `π₁(X, x)` that the classification of covers
attaches to the pointed cover `(E, e)`. -/
theorem _root_.IsCoveringMap.monodromy_eq_self_iff_mem_range (hp : IsCoveringMap p) (e : p ⁻¹' {x})
    (γ : FundamentalGroup X x) :
    hp.monodromy γ.toPath e = e ↔
      γ ∈ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.property).range := by
  have he : p (e : E) = x := by simpa only [Set.mem_preimage,
      Set.mem_singleton_iff] using e.property
  -- Rewriting `mapOfEq_apply` cannot type-check the fibre-membership proof `e.2` at implicit
  -- transparency. Use the explicit equality `he` so the map's basepoint argument is visible.
  change hp.monodromy γ.toPath e = e ↔
    γ ∈ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he).range
  constructor
  · intro h
    refine ⟨FundamentalGroup.fromPath
      ((hp.liftPathQuotient γ.toPath e).cast rfl (congrArg Subtype.val h.symm)), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    refine CategoryTheory.End.ext ?_
    dsimp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow]
    let δ := (hp.liftPathQuotient γ.toPath e).cast rfl (congrArg Subtype.val h.symm)
    let γ'' := δ.map ⟨p, hp.continuous⟩
    let γ' := (hp.liftPathQuotient γ.toPath e).map ⟨p, hp.continuous⟩
    have hγ' : γ' ≍ γ.toPath := by
      dsimp only [γ']
      rw [hp.map_liftPathQuotient]
      exact Path.Homotopic.Quotient.cast_heq _ _
    have hγ'' : γ'' ≍ γ.toPath := by
      dsimp only [γ'', δ]
      rw [Path.Homotopic.Quotient.map_cast]
      exact (show _ ≍ γ' from Path.Homotopic.Quotient.cast_heq _ _).trans hγ'
    apply eq_of_heq
    exact (show _ ≍ γ'' from Path.Homotopic.Quotient.cast_heq _ _).trans hγ''
  · rintro ⟨δ, rfl⟩
    refine hp.monodromy_eq_of_map_eq δ.toPath ?_
    rw [FundamentalGroup.mapOfEq_apply]
    dsimp only [FundamentalGroup.toPath, FundamentalGroup.toArrow]
    erw [Path.Homotopic.Quotient.cast_cast]
    exact eq_of_heq (Path.Homotopic.Quotient.cast_heq _ _).symm

/-- The stabiliser of a chosen lift `e` of the basepoint, for the monodromy action of
`π₁(X, x)` on the fibre over `x`, is the image of `π₁(E, e)` under the covering map. -/
@[simp]
theorem _root_.IsCoveringMap.stabilizer_eq_range (hp : IsCoveringMap p) (e : p ⁻¹' {x}) :
    letI := hp.fundamentalGroupMulAction x
    MulAction.stabilizer (FundamentalGroup X x) e =
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.property).range := by
  let := hp.fundamentalGroupMulAction x
  ext γ
  exact IsCoveringMap.monodromy_eq_self_iff_mem_range hp e γ

/-- The preimage under the monodromy homomorphism `IsCoveringMap.monodromyPerm` of the stabiliser
of a chosen lift `e` of the basepoint is the image of `π₁(E, e)` under the covering map. -/
theorem _root_.IsCoveringMap.comap_stabilizer_monodromyPerm (hp : IsCoveringMap p)
    (e : p ⁻¹' {x}) :
    (MulAction.stabilizer (Equiv.Perm (p ⁻¹' {x})) e).comap (hp.monodromyPerm x) =
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.property).range := by
  ext γ
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def,
    IsCoveringMap.coe_monodromyPerm, IsCoveringMap.monodromy_eq_self_iff_mem_range]

/-- **Over a finite fibre, a suitable power of every loop has trivial monodromy.** If the fibre
over `x` has `d` points and `d !` divides `n`, then the `n`-th power of every loop class at `x`
acts trivially on that fibre, because the monodromy permutation lies in a group of order `d !`. -/
theorem _root_.IsCoveringMap.monodromyPerm_pow_eq_one (hp : IsCoveringMap p)
    [Finite (p ⁻¹' {x})] {n : ℕ} (hn : (Nat.card (p ⁻¹' {x})).factorial ∣ n)
    (γ : FundamentalGroup X x) : hp.monodromyPerm x (γ ^ n) = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [map_pow, pow_mul, ← Nat.card_perm, pow_card_eq_one', one_pow]

/-! ### Transitivity on a fibre -/

/-- A path joining two lifts of the basepoint projects to a loop of the base whose monodromy
carries the first lift to the second. -/
theorem _root_.IsCoveringMap.exists_monodromy_eq_of_joined (hp : IsCoveringMap p) {e e' : p ⁻¹' {x}}
    (h : Joined (e : E) (e' : E)) : ∃ γ : FundamentalGroup X x, hp.monodromy γ.toPath e = e' := by
  have he : p (e : E) = x := by simpa only [Set.mem_preimage,
      Set.mem_singleton_iff] using e.property
  have he' : p (e' : E) = x := by simpa only [Set.mem_preimage,
      Set.mem_singleton_iff] using e'.property
  set Γ : Path.Homotopic.Quotient (e : E) (e' : E) := Path.Homotopic.Quotient.mk h.somePath
  refine ⟨FundamentalGroup.fromPath
    ((Γ.map ⟨p, hp.continuous⟩).cast he.symm he'.symm), hp.monodromy_eq_of_map_eq Γ ?_⟩
  dsimp only [FundamentalGroup.toPath, FundamentalGroup.toArrow, FundamentalGroup.fromPath,
    FundamentalGroup.fromArrow]
  erw [Path.Homotopic.Quotient.cast_cast]
  exact (eq_of_heq (Path.Homotopic.Quotient.cast_heq _ _)).symm

/-- On a fibre of a path-connected cover, monodromy is transitive. -/
theorem _root_.IsCoveringMap.exists_monodromy_eq
    [PathConnectedSpace E] (hp : IsCoveringMap p) (e e' : p ⁻¹' {x}) :
    ∃ γ : FundamentalGroup X x, hp.monodromy γ.toPath e = e' :=
  IsCoveringMap.exists_monodromy_eq_of_joined hp (PathConnectedSpace.joined (e : E) (e' : E))

/-- The monodromy action of `π₁(X, x)` on a fibre of a path-connected cover is transitive. -/
theorem _root_.IsCoveringMap.monodromy_isPretransitive
    [PathConnectedSpace E] (hp : IsCoveringMap p) (x : X) :
    letI := hp.fundamentalGroupMulAction x
    MulAction.IsPretransitive (FundamentalGroup X x) (p ⁻¹' {x}) := by
  let := hp.fundamentalGroupMulAction x
  exact ⟨fun e e' => IsCoveringMap.exists_monodromy_eq hp e e'⟩

/-- A point of a fibre is joined to its image under monodromy, by the lifted path. -/
theorem _root_.IsCoveringMap.joined_monodromy (hp : IsCoveringMap p) {x y : X}
    (γ : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) : Joined (e : E) (hp.monodromy γ e) := by
  obtain ⟨Γ⟩ := hp.liftPathQuotient γ e
  exact ⟨Γ⟩

/-- Every connected component of a covering space over a path-connected base projects onto
the whole base. -/
theorem _root_.IsCoveringMap.comp_subtypeVal_connectedComponent_surjective
    (hp : IsCoveringMap p) (e₀ : E) [PathConnectedSpace X] :
    Function.Surjective (fun e : connectedComponent e₀ ↦ p e) := by
  intro x
  obtain ⟨e, he⟩ := hp.comp_subtypeVal_pathComponent_surjective e₀ x
  exact ⟨⟨e, pathComponent_subset_component e₀ e.property⟩, he⟩

/-- **A cover of a path-connected space is path connected exactly when monodromy is transitive on
a nonempty fibre.** Every point of the total space is joined to the fibre over `x` by lifting a
path to `x`, and two points of that fibre are joined by lifting a loop. -/
theorem _root_.IsCoveringMap.pathConnectedSpace_iff [PathConnectedSpace X] (hp : IsCoveringMap p)
    (x : X) :
    PathConnectedSpace E ↔ Nonempty (p ⁻¹' {x}) ∧
      (letI := hp.fundamentalGroupMulAction x
       MulAction.IsPretransitive (FundamentalGroup X x) (p ⁻¹' {x})) := by
  let := hp.fundamentalGroupMulAction x
  refine ⟨fun _ => ?_, fun ⟨⟨e₀⟩, h⟩ => ⟨⟨e₀⟩, fun e e' => ?_⟩⟩
  · obtain ⟨e⟩ := (inferInstance : Nonempty E)
    obtain ⟨f, hf⟩ := hp.comp_subtypeVal_pathComponent_surjective e x
    exact ⟨⟨f, hf⟩, hp.monodromy_isPretransitive x⟩
  · obtain ⟨⟨f, hf⟩, hfx⟩ := hp.comp_subtypeVal_pathComponent_surjective e x
    obtain ⟨⟨f', hf'⟩, hf'x⟩ := hp.comp_subtypeVal_pathComponent_surjective e' x
    let f : p ⁻¹' {x} := ⟨f, hfx⟩
    let f' : p ⁻¹' {x} := ⟨f', hf'x⟩
    rw [mem_pathComponent_iff] at hf hf'
    obtain ⟨γ, hγ⟩ := h.exists_smul_eq f f'
    have hff' : Joined (f : E) (f' : E) := by
      rw [← hγ]
      exact hp.joined_monodromy γ.toPath f
    exact (hf.trans hff').trans hf'.symm

/-! ### Sections -/

/-- **A covering map has a section through a lift exactly when monodromy fixes that lift.** Over
a path-connected, locally path-connected base, there is a continuous section `s` of `p` with
`s x = e` if and only if monodromy around every loop at `x` fixes `e`. -/
theorem _root_.IsCoveringMap.exists_section_iff_forall_monodromy_eq [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hp : IsCoveringMap p) (e : p ⁻¹' {x}) :
    (∃ s : C(X, E), s x = e ∧ p ∘ s = id) ↔
      ∀ γ : FundamentalGroup X x, hp.monodromy γ.toPath e = e := by
  constructor
  · rintro ⟨s, hsx, hps⟩ γ
    have h := hp.monodromy_section s.continuous (fun y ↦ congrFun hps y) γ.toPath
    rwa [show (⟨s x, congrFun hps x⟩ : p ⁻¹' {x}) = e from Subtype.ext hsx] at h
  · intro h
    obtain ⟨s, ⟨hsx, hps⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le_subgroup
      (f := ContinuousMap.id X) (a₀ := x) (e₀ := e) e.property ⊤ le_top
      fun γ _ ↦ (hp.monodromy_eq_self_iff_mem_range e γ).1 (h γ)
    exact ⟨s, hsx, hps⟩

/-! ### The fibre as a coset space -/

/-- **Orbit-stabiliser for a covering map.** Choosing a lift `e` of the basepoint identifies the
fibre over `x` with the coset space of the subgroup of `π₁(X, x)` recovered from `(E, e)`,
provided the cover is path connected. -/
noncomputable def _root_.IsCoveringMap.fiberEquivQuotientRange
    [PathConnectedSpace E] (hp : IsCoveringMap p)
    (e : p ⁻¹' {x}) :
    p ⁻¹' {x} ≃
      FundamentalGroup X x ⧸ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.property).range :=
  letI := hp.fundamentalGroupMulAction x
  haveI := IsCoveringMap.monodromy_isPretransitive hp x
  (Equiv.subtypeUnivEquiv (p := fun e' : p ⁻¹' {x} =>
        e' ∈ MulAction.orbit (FundamentalGroup X x) e)
      fun e' =>
        (MulAction.orbit_eq_univ (FundamentalGroup X x) e).symm ▸ Set.mem_univ e').symm.trans
    ((MulAction.orbitEquivQuotientStabilizer (FundamentalGroup X x) e).trans
      (Subgroup.quotientEquivOfEq (IsCoveringMap.stabilizer_eq_range hp e)))

/-- The inverse of the orbit-stabiliser identification sends the coset of a loop class to the
monodromy translate of the chosen lift. -/
@[simp]
theorem _root_.IsCoveringMap.fiberEquivQuotientRange_symm_apply_mk
    [PathConnectedSpace E] (hp : IsCoveringMap p)
    (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) :
    (IsCoveringMap.fiberEquivQuotientRange hp e).symm (QuotientGroup.mk γ) =
      hp.monodromy γ.toPath e := by
  let := hp.fundamentalGroupMulAction x
  have := IsCoveringMap.monodromy_isPretransitive hp x
  -- transporting along the equality of subgroups leaves the coset representative alone,
  have hq : (Subgroup.quotientEquivOfEq (IsCoveringMap.stabilizer_eq_range hp e)).symm
      (QuotientGroup.mk γ) =
      QuotientGroup.mk γ :=
    (Equiv.symm_apply_eq _).mpr (Subgroup.quotientEquivOfEq_mk _ γ).symm
  -- and orbit-stabiliser sends the coset of `γ` to the translate of `e` by `γ`,
  have ho : ((MulAction.orbitEquivQuotientStabilizer (FundamentalGroup X x) e).symm
      (QuotientGroup.mk γ) : p ⁻¹' {x}) = γ • e :=
    MulAction.orbitEquivQuotientStabilizer_symm_apply (FundamentalGroup X x) e γ
  -- which is the monodromy translate, the action being defined by monodromy.
  have hsmul : γ • e = hp.monodromy γ.toPath e := rfl
  simp only [IsCoveringMap.fiberEquivQuotientRange, Equiv.symm_trans_apply, Equiv.symm_symm, hq,
    Equiv.subtypeUnivEquiv_apply, ho, hsmul]

/-- **The number of sheets of a path-connected cover is the index of the recovered subgroup.** -/
theorem _root_.IsCoveringMap.card_fiber_eq_index
    [PathConnectedSpace E] (hp : IsCoveringMap p) (e : p ⁻¹' {x}) :
    Nat.card (p ⁻¹' {x}) =
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.property).range.index := by
  let := hp.fundamentalGroupMulAction x
  have := IsCoveringMap.monodromy_isPretransitive hp x
  rw [← IsCoveringMap.stabilizer_eq_range hp e, MulAction.index_stabilizer_of_transitive]

/-! ### Dependence on the chosen lift -/

/-- Moving the chosen lift by monodromy conjugates the recovered subgroup. -/
theorem _root_.IsCoveringMap.range_mapOfEq_monodromy
    (hp : IsCoveringMap p) (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) :
    (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (hp.monodromy γ.toPath e).property).range =
      ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.property).range).map
        (MulAut.conj γ).toMonoidHom := by
  let := hp.fundamentalGroupMulAction x
  rw [← IsCoveringMap.stabilizer_eq_range hp e, ← IsCoveringMap.stabilizer_eq_range hp
      (hp.monodromy γ.toPath e)]
  exact MulAction.stabilizer_smul_eq_stabilizer_map_conj γ e

/-- Two lifts of the basepoint joined by a path in the cover recover conjugate subgroups. -/
theorem _root_.IsCoveringMap.exists_range_eq_map_conj_of_joined
    (hp : IsCoveringMap p) {e e' : p ⁻¹' {x}}
    (h : Joined (e : E) (e' : E)) :
    ∃ γ : FundamentalGroup X x,
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e'.property).range =
        ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.property).range).map
          (MulAut.conj γ).toMonoidHom := by
  obtain ⟨γ, hγ⟩ := IsCoveringMap.exists_monodromy_eq_of_joined hp h
  exact ⟨γ, by rw [← hγ, IsCoveringMap.range_mapOfEq_monodromy hp e γ]⟩

/-- On a path-connected cover, any two lifts of the basepoint recover conjugate subgroups: an
unpointed connected cover determines only the conjugacy class of the subgroup. -/
theorem _root_.IsCoveringMap.exists_range_eq_map_conj
    [PathConnectedSpace E] (hp : IsCoveringMap p) (e e' : p ⁻¹' {x}) :
    ∃ γ : FundamentalGroup X x,
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e'.property).range =
        ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.property).range).map
          (MulAut.conj γ).toMonoidHom :=
  IsCoveringMap.exists_range_eq_map_conj_of_joined hp (PathConnectedSpace.joined (e : E) (e' : E))

/-- On a path-connected cover, the subgroup recovered from a lift of the basepoint is normal
exactly when it does not depend on which lift is chosen. This is the subgroup-side criterion for
the cover to be regular. -/
theorem _root_.IsCoveringMap.normal_range_iff
    [PathConnectedSpace E] (hp : IsCoveringMap p) (e : p ⁻¹' {x}) :
    (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.property).range.Normal ↔
      ∀ e' : p ⁻¹' {x},
        (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e'.property).range =
          (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.property).range := by
  constructor
  · intro hnormal e'
    obtain ⟨γ, hγ⟩ := IsCoveringMap.exists_range_eq_map_conj hp e e'
    rw [hγ, MulEquiv.toMonoidHom_eq_coe]
    exact Subgroup.normal_iff_map_conj_eq.mp hnormal γ
  · intro hconst
    refine Subgroup.normal_iff_map_conj_eq.mpr fun γ => ?_
    rw [← MulEquiv.toMonoidHom_eq_coe, ← IsCoveringMap.range_mapOfEq_monodromy hp e γ]
    exact hconst _

end

end TauCeti
