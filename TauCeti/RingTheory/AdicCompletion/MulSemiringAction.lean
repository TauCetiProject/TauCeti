/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Ideal.Pointwise
public import TauCeti.RingTheory.LocalRing.Pointwise

/-!
# Group actions on adic completions

Let a monoid `G` act on a commutative ring `S` by ring endomorphisms which map an ideal `J` into
itself. By functoriality of the adic completion, `G` acts on `AdicCompletion J S`
(`AdicCompletion.mulSemiringAction`). A group acting on a local ring preserves the maximal ideal, so
it acts on the completion of the local ring; this is an instance, and the results from
`AdicCompletion.smul_eq_mapₐ` on are about it.

## Main definitions and results

* `AdicCompletion.mulSemiringAction`: the action on the completion along a stable ideal.
* `AdicCompletion.mulSemiringAction_smul_eq_mapₐ`: it is given by `AdicCompletion.mapₐ`.
* `AdicCompletion.instMulSemiringActionMaximalIdeal`: the action of a group on the completion of a
  local ring.
* `AdicCompletion.smul_eq_mapₐ`: an element of `G` acts through `AdicCompletion.mapₐ`.
* `AdicCompletion.smul_of`: the action extends the action on the ring.
* `AdicCompletion.evalₐ_smul`: the action is compatible with the action modulo powers of `𝔪`.
* `AdicCompletion.mapₐ_smul`: completions of equivariant maps are equivariant.
* `AdicCompletion.faithfulSMul`: the action is faithful if the action on the ring is faithful and
  the ring is separated.
-/

public section

open IsLocalRing
open scoped Pointwise

namespace AdicCompletion

/-- A monoid acting on `S` by ring endomorphisms which map the ideal `J` into itself acts on the
`J`-adic completion of `S`. It is not an instance, because it depends on the stability of `J`. -/
noncomputable abbrev mulSemiringAction {G S : Type*} [Monoid G] [CommRing S] [MulSemiringAction G S]
    {J : Ideal S} (hJ : ∀ g : G, J ≤ J.comap (MulSemiringAction.toAlgHom ℤ S g)) :
    MulSemiringAction G (AdicCompletion J S) where
  smul g := mapₐ (MulSemiringAction.toAlgHom ℤ S g) (hJ g)
  one_smul x := (mapₐ_congr (f₂ := AlgHom.id ℤ S) (hf₂ := le_rfl) (fun s ↦ by simp) x).trans
    (DFunLike.congr_fun (mapₐ_id _) x)
  mul_smul g h x := (mapₐ_congr (fun s ↦ by simp [mul_smul]) x).trans
    (mapₐ_mapₐ _ (hJ g) _ (hJ h) x).symm
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

/-- Under the action `mulSemiringAction hJ`, an element `g` acts on the completion as the completion
of its action on the ring, over any base ring `R` whose scalars commute with the action. -/
theorem mulSemiringAction_smul_eq_mapₐ (R : Type*) {G S : Type*} [CommRing R] [Monoid G]
    [CommRing S] [MulSemiringAction G S] [Algebra R S] [SMulCommClass G R S] {J : Ideal S}
    (hJ : ∀ g : G, J ≤ J.comap (MulSemiringAction.toAlgHom ℤ S g)) (g : G)
    (hg : J ≤ J.comap (MulSemiringAction.toAlgHom R S g)) (x : AdicCompletion J S) :
    letI := mulSemiringAction hJ
    g • x = mapₐ (MulSemiringAction.toAlgHom R S g) hg x :=
  mapₐ_congr (R₁ := ℤ) (R₂ := R) (fun s ↦ by simp) x

variable {G S : Type*} [Group G] [CommRing S] [IsLocalRing S] [MulSemiringAction G S]

/-- A group acting on a local ring acts on its completion. -/
noncomputable instance instMulSemiringActionMaximalIdeal :
    MulSemiringAction G (AdicCompletion (maximalIdeal S) S) :=
  mulSemiringAction fun g ↦ (maximalIdeal S).le_comap_toAlgHom_of_mem_stabilizer
    (MulAction.mem_stabilizer_iff.mpr (TauCeti.IsLocalRing.smul_maximalIdeal g))

/-- An element of the group acts on the completion of a local ring as the completion of its action
on the ring, over any base ring `R` whose scalars commute with the action. -/
theorem smul_eq_mapₐ (R : Type*) [CommRing R] [Algebra R S] [SMulCommClass G R S] (g : G)
    (x : AdicCompletion (maximalIdeal S) S) :
    g • x = mapₐ (MulSemiringAction.toAlgHom R S g)
      ((maximalIdeal S).le_comap_toAlgHom_of_mem_stabilizer
        (MulAction.mem_stabilizer_iff.mpr (TauCeti.IsLocalRing.smul_maximalIdeal g))) x :=
  mulSemiringAction_smul_eq_mapₐ R _ g _ x

/-- The action on the completion extends the action on the local ring. -/
@[simp]
theorem smul_of (g : G) (s : S) :
    g • of (maximalIdeal S) S s = of (maximalIdeal S) S (g • s) := by
  rw [smul_eq_mapₐ ℤ, mapₐ_of, MulSemiringAction.toAlgHom_apply]

/-- The action on the completion is compatible with the action on `S ⧸ 𝔪 ^ n`: if `s` represents
`x` modulo `𝔪 ^ n`, then `g • s` represents `g • x`. -/
theorem evalₐ_smul {g : G} {n : ℕ} {x : AdicCompletion (maximalIdeal S) S} {s : S}
    (h : evalₐ (maximalIdeal S) n x = Ideal.Quotient.mk _ s) :
    evalₐ (maximalIdeal S) n (g • x) = Ideal.Quotient.mk _ (g • s) := by
  simp [smul_eq_mapₐ ℤ, h]

/-- The action on the completion is semilinear over the local ring. -/
instance : SMulDistribClass G S (AdicCompletion (maximalIdeal S) S) where
  smul_distrib_smul g s x := by
    simp only [Algebra.smul_def, smul_mul', algebraMap_apply, Algebra.algebraMap_self_apply,
      smul_of]

/-- If the action on the local ring commutes with the scalars of `R`, so does the action on the
completion. -/
instance {R : Type*} [CommRing R] [Algebra R S] [SMulCommClass G R S] :
    SMulCommClass G R (AdicCompletion (maximalIdeal S) S) where
  smul_comm g r x := by
    rw [smul_eq_mapₐ R, smul_eq_mapₐ R, map_smul]

/-- The completion of an equivariant map of local rings is equivariant. -/
theorem mapₐ_smul {R S' : Type*} [CommRing R] [Algebra R S] [CommRing S'] [IsLocalRing S']
    [MulSemiringAction G S'] [Algebra R S'] (f : S →ₐ[R] S')
    (hf : maximalIdeal S ≤ (maximalIdeal S').comap f) (h : ∀ (g : G) s, f (g • s) = g • f s) (g : G)
    (x : AdicCompletion (maximalIdeal S) S) :
    mapₐ f hf (g • x) = g • mapₐ f hf x :=
  ext_evalₐ fun n ↦ by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (evalₐ (maximalIdeal S) n x)
    rw [evalₐ_smul (s := f s) (by simp [← hs]), evalₐ_mapₐ, evalₐ_smul hs.symm]
    simp [h]

/-- If a group acts faithfully on a separated local ring, then it acts faithfully on the
completion. -/
instance faithfulSMul [FaithfulSMul G S] [IsHausdorff (maximalIdeal S) S] :
    FaithfulSMul G (AdicCompletion (maximalIdeal S) S) where
  eq_of_smul_eq_smul h := FaithfulSMul.eq_of_smul_eq_smul (α := S) fun s ↦
    of_injective (maximalIdeal S) S (by simpa using h (of (maximalIdeal S) S s))

end AdicCompletion
