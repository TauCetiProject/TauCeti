/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import TauCeti.RingTheory.Etale.Torsor.Tower.Basic

import Mathlib.Data.Fintype.Order
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Compactness.InverseSystem

/-!
# The profinite group of a finite étale torsor tower and its action on the colimit

Let `T` be a finite étale torsor tower over a commutative ring `A`
(`TauCeti.FiniteEtaleTorsorTower`), with finite groups `G i`, surjections `π h : G j →* G i` and
levels `A_i`. This file constructs the profinite group `G = lim_i G i` of the tower and its action
on the colimit `A_∞ = colim_i A_i`, and shows that `G` is a Galois group of `A_∞` over `A`:
`Spec A_∞ → Spec A` is a pro-finite étale Galois cover under `G`.

The finite groups `G i` carry the discrete topology. The limit group is realised as the closed
subgroup of compatible families in `∏_i G i` (`TauCeti.FiniteEtaleTorsorTower.limitSubgroup`), a
compact totally disconnected topological group, bundled as the profinite group
`TauCeti.FiniteEtaleTorsorTower.group`. Its projections
`TauCeti.FiniteEtaleTorsorTower.toLevelGroup i : G →ₜ* G i` are surjective, by Kőnig's lemma for
the surjective inverse system of the finite groups.

An element `g ∈ G` acts on the `A`-algebra `A_∞` through its components: on the image of `A_i`
it acts by `toLevelGroup i g`, and these actions are compatible with the transition maps because
the transition maps are equivariant. The action is by
`A`-algebra automorphisms, every element of `A_∞` has an open stabiliser (it comes from some
`A_i`, so it is fixed by the open kernel of `G → G i`), and the invariants are `A`: an invariant
element comes from some `A_i`, where it is invariant under `G i` because `G → G i` is surjective
and `A_i → A_∞` is injective, and the invariants of the torsor `A_i` are `A`. Over a nonzero base
the action is moreover faithful, since each `G i` acts faithfully on the torsor `A_i`.

## Main definitions

* `TauCeti.FiniteEtaleTorsorTower.group`: the profinite group `G = lim_i G i` of a tower.
* `TauCeti.FiniteEtaleTorsorTower.toLevelGroup`: the projections `G →ₜ* G i`.
* `TauCeti.FiniteEtaleTorsorTower.ofCompatible`: the element of `G` with given compatible
  components.
* `TauCeti.FiniteEtaleTorsorTower.colimRingHom`: the ring endomorphism of `A_∞` induced by an
  element of `G`.
* `TauCeti.FiniteEtaleTorsorTower.colimAction`: the action of `G` on `A_∞`, through
  `colimRingHom`.

## Main results

* `TauCeti.FiniteEtaleTorsorTower.toLevelGroup_surjective`: the projections are surjective.
* `TauCeti.FiniteEtaleTorsorTower.isEmbedding_pi_toLevelGroup` and
  `TauCeti.FiniteEtaleTorsorTower.range_pi_toLevelGroup`: the projections embed `G` onto the
  compatible families in `∏_i G i`.
* `TauCeti.FiniteEtaleTorsorTower.hasBasis_nhds_one`: the kernels of the projections form a basis
  of neighbourhoods of `1`.
* `TauCeti.FiniteEtaleTorsorTower.exists_eq_comp_toLevelGroup`: every locally constant function
  on `G` factors through some projection `G → G i`.
* `TauCeti.FiniteEtaleTorsorTower.exists_apply_eq_toColim_toLevelGroup`: every locally constant
  function `G → A_∞` comes from a function `G i → A_i` at some level.
* `TauCeti.FiniteEtaleTorsorTower.smul_toColim`: `A_i → A_∞` is equivariant along `G → G i`.
* `TauCeti.FiniteEtaleTorsorTower.isOpen_stabilizer`: every element of `A_∞` has an open
  stabiliser.
* `TauCeti.FiniteEtaleTorsorTower.isInvariant`: the invariants of `A_∞` under `G` are `A`.
* `TauCeti.FiniteEtaleTorsorTower.isGaloisGroup`: over a nonzero base, `G` is a Galois group of
  `A_∞` over `A`.
* `TauCeti.FiniteEtaleTorsorTower.exists_smul_toColim_ne`: over a nonzero base, an element of `G`
  whose image in `G i` is nontrivial moves some element of the image of `A_i`.

## References

* P. Scholze, *Étale cohomology of diamonds*, §15, proof of Lemma 15.3.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Lecture 10, proof of
  Lemma 10.1.6.
-/

public section

universe u

open Topology

namespace TauCeti

namespace FiniteEtaleTorsorTower

variable {A : Type u} [CommRing A] (T : FiniteEtaleTorsorTower A) {i j : T.ι}

section Group

/-- The finite groups of a finite étale torsor tower carry the discrete topology. -/
instance (i : T.ι) : TopologicalSpace (T.G i) := ⊥

instance (i : T.ι) : DiscreteTopology (T.G i) := ⟨rfl⟩

/-- The subgroup of compatible families `(g_i)` in `∏_i G i`, those with `π h (g j) = g i` for
all `i ≤ j`: the inverse limit of the finite groups of the tower. -/
def limitSubgroup : Subgroup (∀ i, T.G i) where
  carrier := {g | ∀ ⦃i j⦄ (h : i ≤ j), T.π h (g j) = g i}
  mul_mem' {g g'} hg hg' i j h := by simp [hg h, hg' h]
  one_mem' _ _ h := map_one (T.π h)
  inv_mem' {g} hg i j h := by simp [hg h]

/-- A family lies in the limit subgroup if and only if it is compatible with the surjections
`π`. -/
@[simp]
theorem mem_limitSubgroup {g : ∀ i, T.G i} :
    g ∈ T.limitSubgroup ↔ ∀ ⦃i j⦄ (h : i ≤ j), T.π h (g j) = g i :=
  (Iff.rfl)

/-- The limit subgroup is closed in the product of the discrete groups `G i`. -/
theorem isClosed_limitSubgroup : IsClosed (T.limitSubgroup : Set (∀ i, T.G i)) := by
  have : (T.limitSubgroup : Set (∀ i, T.G i)) =
      ⋂ (i) (j) (h : i ≤ j), {g | T.π h (g j) = g i} := by
    ext g
    simp
  rw [this]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun h ↦
    isClosed_eq ((continuous_of_discreteTopology (f := T.π h)).comp (continuous_apply j))
      (continuous_apply i)

/-- The limit subgroup is compact, as a closed subset of a product of finite discrete groups. -/
instance : CompactSpace T.limitSubgroup :=
  isCompact_iff_compactSpace.mp T.isClosed_limitSubgroup.isCompact

/-- The profinite group `G = lim_i G i` of a finite étale torsor tower: the compatible families
in the product of the discrete finite groups `G i`. -/
-- `@[expose]` is mandated by the compiler under the module system: without it, the computable
-- definitions `toLevelGroup` and `ofCompatible` below are rejected because their locally inferred
-- compilation type differs from the type that would be inferred in other modules. Consumers
-- should use `ofCompatible`, `toLevelGroup` and `group_ext` rather than unfold `group`.
@[expose] def group : ProfiniteGrp :=
  ProfiniteGrp.of T.limitSubgroup

/-- The projection `G →ₜ* G i` from the limit group of a tower to its group at level `i`. -/
def toLevelGroup (i : T.ι) : T.group →ₜ* T.G i where
  toFun g := Subtype.val (g : T.limitSubgroup) i
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_apply i).comp continuous_subtypeVal

/-- The element of the limit group with given compatible components `x i ∈ G i`. -/
def ofCompatible (x : ∀ i, T.G i) (hx : ∀ ⦃i j⦄ (h : i ≤ j), T.π h (x j) = x i) : T.group :=
  (⟨x, T.mem_limitSubgroup.mpr hx⟩ : T.limitSubgroup)

/-- The projections of the element of the limit group with given compatible components are those
components. -/
@[simp]
theorem toLevelGroup_ofCompatible (x : ∀ i, T.G i)
    (hx : ∀ ⦃i j⦄ (h : i ≤ j), T.π h (x j) = x i) (i : T.ι) :
    T.toLevelGroup i (T.ofCompatible x hx) = x i :=
  (rfl)

/-- The projections from the limit group are compatible with the surjections `π`. -/
@[simp]
theorem π_toLevelGroup (h : i ≤ j) (g : T.group) :
    T.π h (T.toLevelGroup j g) = T.toLevelGroup i g :=
  T.mem_limitSubgroup.mp (Subtype.property (g : T.limitSubgroup)) h

/-- An element of the limit group is determined by its projections. -/
theorem group_ext {g g' : T.group} (h : ∀ i, T.toLevelGroup i g = T.toLevelGroup i g') :
    g = g' :=
  Subtype.ext (funext h)

/-- The projections embed the limit group, as a topological space, into the product of the
discrete groups `G i`. -/
theorem isEmbedding_pi_toLevelGroup : IsEmbedding fun (g : T.group) i ↦ T.toLevelGroup i g :=
  IsEmbedding.subtypeVal

/-- The image of the limit group in `∏_i G i` consists of the compatible families. -/
theorem range_pi_toLevelGroup : Set.range (fun (g : T.group) i ↦ T.toLevelGroup i g) =
    {x | ∀ ⦃i j⦄ (h : i ≤ j), T.π h (x j) = x i} :=
  Subtype.range_coe

/-- **The projections from the limit group are surjective.** Since the surjections `π` between
the finite groups are surjective, every element of `G i` extends to a compatible family. -/
theorem toLevelGroup_surjective (i : T.ι) : Function.Surjective (T.toLevelGroup i) := fun y ↦ by
  obtain ⟨x, hx, rfl⟩ := exists_forall_map_eq_and_eq_of_surjective (fun _ _ h ↦ ⇑(T.π h))
    T.π_surjective y
  exact ⟨T.ofCompatible x hx, rfl⟩

/-- The kernel of the projection to `G i` is an open subgroup of the limit group. -/
theorem isOpen_ker_toLevelGroup (i : T.ι) :
    IsOpen ((T.toLevelGroup i).toMonoidHom.ker : Set T.group) := by
  rw [MonoidHom.coe_ker]
  exact (isOpen_discrete ({1} : Set (T.G i))).preimage (T.toLevelGroup i).continuous

/-- The kernels of the projections `G → G i` form a basis of neighbourhoods of `1` in the limit
group. -/
theorem hasBasis_nhds_one :
    (𝓝 (1 : T.group)).HasBasis (fun _ : T.ι ↦ True)
      fun i ↦ ((T.toLevelGroup i).toMonoidHom.ker : Set T.group) := by
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, fun ⟨i, _, hi⟩ ↦
    Filter.mem_of_superset ((T.isOpen_ker_toLevelGroup i).mem_nhds (one_mem _)) hi⟩⟩
  -- A neighbourhood of `1` contains the compatible families agreeing with `1` on a finite set
  -- `I` of indices, hence the kernel of the projection to any upper bound of `I`.
  rw [T.isEmbedding_pi_toLevelGroup.isInducing.nhds_eq_comap, Filter.mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  rw [nhds_pi, Filter.mem_pi] at ht
  obtain ⟨I, hI, u, hu, hut⟩ := ht
  obtain ⟨j, hj⟩ := hI.bddAbove
  refine ⟨j, trivial, fun g hg ↦ hts (hut fun i hi ↦ ?_)⟩
  have hg : T.toLevelGroup j g = 1 := MonoidHom.mem_ker.mp hg
  have h1 := mem_of_mem_nhds (hu i)
  rw [map_one] at h1
  dsimp only
  rwa [← T.π_toLevelGroup (hj hi), hg, map_one]

/-- **Locally constant functions on the limit group come from a level.** A locally constant
function on the limit group `G = lim_i G i` factors through the projection to some `G i`. -/
theorem exists_eq_comp_toLevelGroup {X : Type*} {f : T.group → X} (hf : IsLocallyConstant f) :
    ∃ i, ∃ F : T.G i → X, f = F ∘ T.toLevelGroup i := by
  -- The function factors through the finite quotient by an open normal subgroup `U`, which
  -- contains the kernel of some projection.
  obtain ⟨U, F, rfl⟩ := hf.exists_comp_quotientMk_eq
  obtain ⟨i, -, hi⟩ := T.hasBasis_nhds_one.mem_iff.mp (U.isOpen.mem_nhds U.one_mem)
  refine ⟨i, F ∘ (↑) ∘ Function.surjInv (T.toLevelGroup_surjective i), funext fun g ↦ ?_⟩
  simp only [Function.comp_apply]
  congr 1
  refine QuotientGroup.eq.mpr (hi ?_)
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv]
  simp [Function.surjInv_eq]

/-- **Locally constant functions on the limit group with values in the colimit come from a
level.** Every locally constant function `f : G → A_∞` is of the form
`g ↦ toColim i (φ (toLevelGroup i g))` for some level `i` and some `φ : G i → A_i`. -/
theorem exists_apply_eq_toColim_toLevelGroup (f : LocallyConstant T.group T.colim) :
    ∃ i, ∃ φ : T.G i → T.level i, ∀ g, f g = T.toColim i (φ (T.toLevelGroup i g)) := by
  obtain ⟨i, F, hF⟩ := T.exists_eq_comp_toLevelGroup f.isLocallyConstant
  -- The finitely many values of `F` all come from a common level `k ≥ i`.
  choose j a ha using fun h ↦ T.exists_toColim (F h)
  obtain ⟨M, hM⟩ := Finite.exists_le j
  obtain ⟨k, hik, hMk⟩ := exists_ge_ge i M
  refine ⟨k, fun h ↦ T.transition ((hM _).trans hMk) (a (T.π hik h)), fun g ↦ ?_⟩
  rw [toColim_transition, ha, π_toLevelGroup]
  exact congrFun hF g

end Group

section Action

/-- The ring endomorphism of the colimit `A_∞` of a tower induced by an element `g` of the limit
group `G = lim_i G i`: on the image of level `i`, it acts through the image of `g` in `G i`
(`colimRingHom_toColim`). -/
noncomputable def colimRingHom (g : T.group) : T.colim →+* T.colim :=
  Ring.DirectLimit.map (fun i ↦ MulSemiringAction.toRingHom _ _ (T.toLevelGroup i g))
    fun i j h ↦ RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply]
      rw [← T.π_toLevelGroup h g]
      exact (T.transition_smul h _ x).symm

/-- The ring endomorphism of the colimit induced by an element of the limit group acts on the
image of level `i` through the image of that element in `G i`. -/
@[simp]
theorem colimRingHom_toColim (g : T.group) (a : T.level i) :
    T.colimRingHom g (T.toColim i a) = T.toColim i (T.toLevelGroup i g • a) := by
  rw [toColim_def]
  exact Ring.DirectLimit.map_apply_of ..

/-- An element of the limit group `G = lim_i G i` of a tower acts on its colimit `A_∞` through
its components (`colimRingHom`): on the image of level `i`, it acts through its image in `G i`
(`smul_toColim`). -/
noncomputable instance smulColim : SMul T.group T.colim where
  smul g := T.colimRingHom g

/-- The action of the limit group on the colimit is through `colimRingHom`. -/
theorem smul_def (g : T.group) (x : T.colim) : g • x = T.colimRingHom g x :=
  rfl

/-- **Equivariance of the levels.** The map `A_i → A_∞` is equivariant along `G → G i`. -/
@[simp]
theorem smul_toColim (g : T.group) (a : T.level i) :
    g • T.toColim i a = T.toColim i (T.toLevelGroup i g • a) := by
  rw [smul_def, colimRingHom_toColim]

/-- The action of the limit group `G = lim_i G i` of a tower on its colimit `A_∞`, by ring
automorphisms. -/
noncomputable instance colimAction : MulSemiringAction T.group T.colim where
  smul g x := g • x
  one_smul x := by
    obtain ⟨i, a, rfl⟩ := T.exists_toColim x
    rw [smul_toColim, map_one, one_smul]
  mul_smul g g' x := by
    obtain ⟨i, a, rfl⟩ := T.exists_toColim x
    rw [smul_toColim, smul_toColim, smul_toColim, map_mul, mul_smul]
  smul_zero g := map_zero (T.colimRingHom g)
  smul_add g := map_add (T.colimRingHom g)
  smul_one g := map_one (T.colimRingHom g)
  smul_mul g := map_mul (T.colimRingHom g)

/-- The limit group acts on the colimit by `A`-algebra automorphisms. -/
instance : SMulCommClass T.group A T.colim where
  smul_comm g a x := by
    obtain ⟨i, b, rfl⟩ := T.exists_toColim x
    have key (c : T.level i) : a • T.toColim i c = T.toColim i (a • c) := by
      rw [← toColimAlgHom_apply, ← toColimAlgHom_apply, map_smul]
    rw [key, smul_toColim, smul_toColim, smul_comm (T.toLevelGroup i g) a b, key]

/-- **Open stabilisers.** Every element of the colimit has an open stabiliser in the limit group:
it comes from some level `i`, and is fixed by the kernel of `G → G i`. -/
theorem isOpen_stabilizer (x : T.colim) :
    IsOpen (MulAction.stabilizer T.group x : Set T.group) := by
  obtain ⟨i, a, rfl⟩ := T.exists_toColim x
  refine Subgroup.isOpen_mono (H₁ := (T.toLevelGroup i).toMonoidHom.ker) (fun g hg ↦ ?_)
    (T.isOpen_ker_toLevelGroup i)
  have hg : T.toLevelGroup i g = 1 := MonoidHom.mem_ker.mp hg
  rw [MulAction.mem_stabilizer_iff, smul_toColim, hg, one_smul]

/-- **The invariants of the colimit are the base.** An element of `A_∞` fixed by the limit group
lies in the image of `A`. -/
instance isInvariant : Algebra.IsInvariant A T.colim T.group where
  isInvariant x hx := by
    obtain ⟨i, a, rfl⟩ := T.exists_toColim x
    -- The element `a` is invariant under `G i`, because `G → G i` is surjective and `A_i → A_∞`
    -- is injective; so it comes from `A`, as the torsor `A_i` has invariants `A`.
    obtain ⟨b, hb⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := T.G i) a fun h ↦ by
      obtain ⟨g, rfl⟩ := T.toLevelGroup_surjective i h
      exact T.toColim_injective i (by rw [← smul_toColim, hx g])
    exact ⟨b, by rw [algebraMap_colim_apply T i, hb]⟩

/-- **Faithfulness on the levels.** Over a nonzero base, an element of the limit group whose image
in `G i` is nontrivial moves some element of the image of level `i` in the colimit. -/
theorem exists_smul_toColim_ne [Nontrivial A] {g : T.group} (hg : T.toLevelGroup i g ≠ 1) :
    ∃ a : T.level i, g • T.toColim i a ≠ T.toColim i a := by
  -- The group `G i` acts faithfully on the torsor `A_i` over a nonzero base.
  have := (Algebra.IsFiniteEtaleTorsor.isGaloisGroup (G := T.G i) (A := A)
    (B := T.level i)).faithful
  obtain ⟨a, ha⟩ : ∃ a : T.level i, T.toLevelGroup i g • a ≠ a := by
    by_contra! h
    exact hg (FaithfulSMul.eq_of_smul_eq_smul fun a ↦ by rw [h, one_smul])
  exact ⟨a, by rw [smul_toColim]; exact (T.toColim_injective i).ne ha⟩

/-- **The limit group is a Galois group of the colimit.** Over a nonzero base, the limit group
of a tower acts faithfully on its colimit by `A`-algebra automorphisms, with invariants `A`. -/
instance isGaloisGroup [Nontrivial A] : IsGaloisGroup T.group A T.colim where
  faithful := ⟨fun {g g'} h ↦ by
    by_contra hne
    -- Some projection of `g'⁻¹ * g` is nontrivial, so it moves an element of the colimit.
    obtain ⟨i, hi⟩ : ∃ i, T.toLevelGroup i (g'⁻¹ * g) ≠ 1 := by
      by_contra! hall
      have : g'⁻¹ * g = 1 := T.group_ext fun i ↦ by rw [hall i, map_one]
      exact hne (inv_mul_eq_one.mp this).symm
    obtain ⟨a, ha⟩ := T.exists_smul_toColim_ne hi
    exact ha (by rw [mul_smul, h, ← mul_smul, inv_mul_cancel, one_smul])⟩
  commutes := inferInstance
  isInvariant := inferInstance

end Action

end FiniteEtaleTorsorTower

end TauCeti
