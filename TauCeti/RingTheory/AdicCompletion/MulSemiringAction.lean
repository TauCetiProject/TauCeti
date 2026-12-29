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
it acts on the completion of the local ring. This is an instance, defined by
`AdicCompletion.mulSemiringAction`, so the results about the general action apply to it.

## Main definitions and results

* `AdicCompletion.mulSemiringAction`: the action on the completion along a stable ideal.
* `AdicCompletion.smul_eq_mapₐ`: an element of `G` acts through `AdicCompletion.mapₐ`.
* `AdicCompletion.smul_of`: the action extends the action on the ring.
* `AdicCompletion.evalₐ_smul`: the action is compatible with the action modulo powers of `J`.
* `AdicCompletion.smulDistribClass`, `AdicCompletion.smulCommClass`: the action is semilinear over
  `S`, and it commutes with the scalars which commute with the action on `S`.
* `AdicCompletion.mapₐ_smul`: completions of equivariant maps are equivariant.
* `AdicCompletion.faithfulSMul`: the action is faithful if the action on the ring is faithful and
  the ring is separated.
* `AdicCompletion.instMulSemiringActionMaximalIdeal`: the action of a group on the completion of a
  local ring.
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

section Stable

variable {G S : Type*} [Monoid G] [CommRing S] [MulSemiringAction G S] {J : Ideal S}
  {hJ : ∀ g : G, J ≤ J.comap (MulSemiringAction.toAlgHom ℤ S g)}

/-- Under the action `mulSemiringAction hJ`, an element `g` acts on the completion as the completion
of its action on the ring, over any base ring `R` whose scalars commute with the action. -/
theorem smul_eq_mapₐ (R : Type*) [CommRing R] [Algebra R S] [SMulCommClass G R S] (g : G)
    (x : AdicCompletion J S) :
    letI := mulSemiringAction hJ
    g • x = mapₐ (MulSemiringAction.toAlgHom R S g) (fun s hs ↦ by simpa using hJ g hs) x :=
  mapₐ_congr (R₁ := ℤ) (R₂ := R) (fun s ↦ by simp) x

/-- The action on the completion extends the action on the ring. -/
@[simp]
theorem smul_of (g : G) (s : S) :
    letI := mulSemiringAction hJ
    g • of J S s = of J S (g • s) := by
  rw [smul_eq_mapₐ ℤ, mapₐ_of, MulSemiringAction.toAlgHom_apply]

/-- The action on the completion is compatible with the action on `S ⧸ J ^ n`: if `s` represents
`x` modulo `J ^ n`, then `g • s` represents `g • x`. -/
theorem evalₐ_smul {g : G} {n : ℕ} {x : AdicCompletion J S} {s : S}
    (h : evalₐ J n x = Ideal.Quotient.mk _ s) :
    letI := mulSemiringAction hJ
    evalₐ J n (g • x) = Ideal.Quotient.mk _ (g • s) := by
  simp [smul_eq_mapₐ ℤ, h]

variable (hJ) in
/-- The action `mulSemiringAction hJ` on the completion is semilinear over the ring. -/
theorem smulDistribClass :
    letI := mulSemiringAction hJ
    SMulDistribClass G S (AdicCompletion J S) :=
  letI := mulSemiringAction hJ
  ⟨fun g s x ↦ by
    simp only [Algebra.smul_def, smul_mul', algebraMap_apply, Algebra.algebraMap_self_apply,
      smul_of]⟩

variable (hJ) in
/-- If the action on the ring commutes with the scalars of `R`, so does the action
`mulSemiringAction hJ` on the completion. -/
theorem smulCommClass (R : Type*) [CommRing R] [Algebra R S] [SMulCommClass G R S] :
    letI := mulSemiringAction hJ
    SMulCommClass G R (AdicCompletion J S) :=
  letI := mulSemiringAction hJ
  ⟨fun g r x ↦ by rw [smul_eq_mapₐ R, smul_eq_mapₐ R, map_smul]⟩

/-- The completion of an equivariant map is equivariant. -/
theorem mapₐ_smul {R S' : Type*} [CommRing R] [Algebra R S] [CommRing S'] [MulSemiringAction G S']
    [Algebra R S'] {J' : Ideal S'}
    {hJ' : ∀ g : G, J' ≤ J'.comap (MulSemiringAction.toAlgHom ℤ S' g)} (f : S →ₐ[R] S')
    (hf : J ≤ J'.comap f) (h : ∀ (g : G) s, f (g • s) = g • f s) (g : G) (x : AdicCompletion J S) :
    letI := mulSemiringAction hJ
    letI := mulSemiringAction hJ'
    mapₐ f hf (g • x) = g • mapₐ f hf x :=
  ext_evalₐ fun n ↦ by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (evalₐ J n x)
    rw [evalₐ_smul (s := f s) (by simp [← hs]), evalₐ_mapₐ, evalₐ_smul hs.symm]
    simp [h]

variable (hJ) in
/-- If the action on the ring is faithful and the ring is `J`-adically separated, then the action
`mulSemiringAction hJ` on the completion is faithful. -/
theorem faithfulSMul [FaithfulSMul G S] [IsHausdorff J S] :
    letI := mulSemiringAction hJ
    FaithfulSMul G (AdicCompletion J S) :=
  letI := mulSemiringAction hJ
  ⟨fun h ↦ FaithfulSMul.eq_of_smul_eq_smul (α := S) fun s ↦
    of_injective J S (by simpa using h (of J S s))⟩

end Stable

section IsLocalRing

variable {G S : Type*} [Group G] [CommRing S] [IsLocalRing S] [MulSemiringAction G S]

/-- A group acting on a local ring acts on its completion. -/
noncomputable instance instMulSemiringActionMaximalIdeal :
    MulSemiringAction G (AdicCompletion (maximalIdeal S) S) :=
  mulSemiringAction fun g ↦ (maximalIdeal S).le_comap_toAlgHom_of_mem_stabilizer
    (MulAction.mem_stabilizer_iff.mpr (TauCeti.IsLocalRing.smul_maximalIdeal g))

instance : SMulDistribClass G S (AdicCompletion (maximalIdeal S) S) :=
  smulDistribClass _

instance {R : Type*} [CommRing R] [Algebra R S] [SMulCommClass G R S] :
    SMulCommClass G R (AdicCompletion (maximalIdeal S) S) :=
  smulCommClass _ R

instance [FaithfulSMul G S] [IsHausdorff (maximalIdeal S) S] :
    FaithfulSMul G (AdicCompletion (maximalIdeal S) S) :=
  faithfulSMul _

end IsLocalRing

end AdicCompletion
