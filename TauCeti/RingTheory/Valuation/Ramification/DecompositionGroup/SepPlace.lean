/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Inertia.Subgroup
import Mathlib.FieldTheory.PurelyInseparable.Basic
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.RingTheory.Henselian.IntegrallyClosed
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Inertia.Field
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Topology
import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.RingTheory.Valuation.ValuationSubring.ResidueFieldMap
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Separably closed places and the Galois group of the residue field

Let `O` be a valuation subring of a field `K`, with residue field `k`. The residue field of a
valuation subring of `Kˢ` over `O` is separably closed, and the decomposition group acts on it. To
compare that action with the absolute Galois group of `k`, which is by definition the Galois group
of a chosen separable closure `kˢ`, one needs an embedding of `kˢ` into this residue field. A
`ValuationSubring.SepPlace` is a valuation subring over `O` together with such an embedding.

The decomposition group maps onto the absolute Galois group of `k`, with kernel the inertia group.
No henselian or discreteness hypothesis is made on `O`.

## Main definitions

* `ValuationSubring.SepPlace`: a separably closed place over `O`.
* `ValuationSubring.SepPlace.galoisResidueHom`: the continuous homomorphism from the decomposition
  group to the absolute Galois group of the residue field.
* `ValuationSubring.SepPlace.galoisResidueEquiv`: the resulting isomorphism from the quotient of
  the decomposition group by the inertia group.

## Main results

* `ValuationSubring.SepPlace.nonempty`: separably closed places exist.
* `ValuationSubring.SepPlace.galoisResidueHom_surjective`: every automorphism of `kˢ` over `k` comes
  from the decomposition group.
* `ValuationSubring.SepPlace.galoisResidueHom_eq_one_iff`: the kernel is the inertia group.

## References

* J.-P. Serre, *Local Fields*, Chapter I, §7.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VII, §1.
-/

public section

open IsLocalRing TauCeti

namespace ValuationSubring

variable {K : Type*} [Field K]

/-- A **separably closed place** over a valuation subring `O` of `K`: a valuation subring of the
separable closure `Kˢ` lying over `O`, with an embedding of a separable closure of the residue
field of `O` into its residue field. -/
structure SepPlace (O : ValuationSubring K) where
  /-- The valuation subring of `Kˢ`. -/
  place : ValuationSubring (SeparableClosure K)
  /-- The valuation subring of `Kˢ` lies over `O`. -/
  comap_place : place.comap (algebraMap K (SeparableClosure K)) = O
  /-- The embedding of the separable closure of the residue field of `O` into the residue field of
  the place. -/
  residueEmbedding : SeparableClosure (ResidueField O) →+* ResidueField place
  /-- The embedding is compatible with the residue map of `O`. -/
  residueEmbedding_algebraMap_residue (a : O) :
    residueEmbedding (algebraMap (ResidueField O) _ (residue O a)) =
      residue place ⟨algebraMap K _ a, mem_comap.1 (comap_place.ge a.property)⟩

namespace SepPlace

variable {O : ValuationSubring K} (w : SepPlace O)

/-- Every valuation subring of `K` has a separably closed place over it. -/
instance nonempty (O : ValuationSubring K) : Nonempty (SepPlace O) := by
  obtain ⟨B, rfl⟩ := O.exists_comap_eq (algebraMap K (SeparableClosure K))
  let _ := (B.residueFieldMapComap (algebraMap K (SeparableClosure K))).toAlgebra
  have : IsSepClosed (ResidueField B) :=
    (ValuationRing.isStrictlyHenselianLocalRing B (SeparableClosure K)).isSepClosed_residueField
  let ι : SeparableClosure (ResidueField (B.comap (algebraMap K (SeparableClosure K))))
      →ₐ[ResidueField (B.comap (algebraMap K (SeparableClosure K)))] ResidueField B :=
    IsSepClosed.lift
  exact ⟨B, rfl, ι, fun a ↦ (ι.commutes _).trans (B.residueFieldMapComap_residue _ a)⟩

/-- A natural number invertible in `O` is invertible at the place. -/
theorem isUnit_natCast_place {n : ℕ} (hn : IsUnit (n : O)) : IsUnit (n : w.place) := by
  let _ : Algebra O w.place := ((algebraMap K (SeparableClosure K)).restrict O w.place fun _ hx ↦
    mem_comap.1 (w.comap_place.ge hx)).toAlgebra
  exact hn.natCast_of_algebra

/-- The residue field of the place as an algebra over the residue field of `O`. -/
private noncomputable abbrev algebraResidueField :
    Algebra (ResidueField O) (ResidueField w.place) :=
  (w.residueEmbedding.comp (algebraMap (ResidueField O) _)).toAlgebra

private theorem algebraMap_algebraResidueField (x : ResidueField O) :
    letI := w.algebraResidueField
    algebraMap (ResidueField O) (ResidueField w.place) x =
      w.residueEmbedding (algebraMap (ResidueField O) _ x) :=
  rfl

/-- The residue embedding as a map of algebras over the residue field of `O`. -/
private noncomputable def residueEmbeddingₐ :
    letI := w.algebraResidueField
    SeparableClosure (ResidueField O) →ₐ[ResidueField O] ResidueField w.place :=
  letI := w.algebraResidueField
  { w.residueEmbedding with commutes' := fun x ↦ (w.algebraMap_algebraResidueField x).symm }

private theorem residueEmbeddingₐ_apply (x : SeparableClosure (ResidueField O)) :
    w.residueEmbeddingₐ x = w.residueEmbedding x :=
  rfl

private theorem smul_algebraMap (d : w.place.decompositionSubgroup K) (x : ResidueField O) :
    d • w.residueEmbedding (algebraMap _ _ x) = w.residueEmbedding (algebraMap _ _ x) := by
  obtain ⟨a, rfl⟩ := residue_surjective x
  rw [w.residueEmbedding_algebraMap_residue, ← ResidueField.residue_smul]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_decompositionSubgroup_smul, AlgEquiv.commutes]

/-- The action of the decomposition group on the residue field of the place. -/
private noncomputable def residueAut :
    letI := w.algebraResidueField
    w.place.decompositionSubgroup K →* Gal(ResidueField w.place/ResidueField O) :=
  letI := w.algebraResidueField
  haveI : SMulCommClass (w.place.decompositionSubgroup K) (ResidueField O)
      (ResidueField w.place) := ⟨fun d x y ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', algebraMap_algebraResidueField,
      smul_algebraMap]⟩
  MulSemiringAction.toAlgAut _ _ _

private theorem residueAut_apply (d : w.place.decompositionSubgroup K) (x : ResidueField w.place) :
    w.residueAut d x = d • x :=
  rfl

/-- The residue map of Galois groups as a homomorphism of abstract groups. -/
private noncomputable def galoisResidueHomAux :
    w.place.decompositionSubgroup K →* AbsoluteGaloisGroup (ResidueField O) :=
  letI := w.algebraResidueField
  w.residueEmbeddingₐ.restrictNormalHom.comp w.residueAut

private theorem residueEmbedding_galoisResidueHomAux (d : w.place.decompositionSubgroup K)
    (x : SeparableClosure (ResidueField O)) :
    w.residueEmbedding (w.galoisResidueHomAux d x) = d • w.residueEmbedding x := by
  let _ := w.algebraResidueField
  have h := w.residueEmbeddingₐ.restrictNormalHom_commutes (w.residueAut d) x
  rwa [residueAut_apply, residueEmbeddingₐ_apply, residueEmbeddingₐ_apply] at h

/-- **The residue map of Galois groups**, from the decomposition group of the place to the absolute
Galois group of the residue field of `O`: an element of the decomposition group acts on the residue
field of the place, and by restriction on the separable closure of the residue field of `O`
(`residueEmbedding_galoisResidueHom`). -/
noncomputable def galoisResidueHom :
    w.place.decompositionSubgroup K →ₜ* AbsoluteGaloisGroup (ResidueField O) where
  toMonoidHom := w.galoisResidueHomAux
  continuous_toFun := continuous_of_smul_eq_smul_of_isOpen_stabilizer
    stabilizer_isOpen_of_isIntegral w.residueEmbedding.injective
    (fun _ ↦ w.place.isOpen_stabilizer_residueField _) fun d x ↦
      w.residueEmbedding_galoisResidueHomAux d x

/-- The residue embedding intertwines `galoisResidueHom` with the action on the residue field of the
place. -/
@[simp]
theorem residueEmbedding_galoisResidueHom (d : w.place.decompositionSubgroup K)
    (x : SeparableClosure (ResidueField O)) :
    w.residueEmbedding (w.galoisResidueHom d x) = d • w.residueEmbedding x :=
  w.residueEmbedding_galoisResidueHomAux d x

/-- **The residue map of Galois groups is surjective.** -/
theorem galoisResidueHom_surjective : Function.Surjective w.galoisResidueHom := by
  intro g
  let _ := w.algebraResidueField
  have hk := fun a : O ↦ w.residueEmbedding_algebraMap_residue a
  have := w.place.normal_residueField w.comap_place hk
  obtain ⟨τ, hτ⟩ := w.residueEmbeddingₐ.restrictNormalHom_surjective g
  obtain ⟨d, hd⟩ := w.place.exists_decompositionSubgroup_smul_eq w.comap_place hk τ
  refine ⟨d, AlgEquiv.ext fun x ↦ w.residueEmbedding.injective ?_⟩
  rw [residueEmbedding_galoisResidueHom, hd, ← hτ]
  have h := w.residueEmbeddingₐ.restrictNormalHom_commutes τ x
  rw [residueEmbeddingₐ_apply, residueEmbeddingₐ_apply] at h
  exact h.symm

/-- An element of the decomposition group fixing the image of the residue embedding fixes the whole
residue field of the place, which is purely inseparable over that image. -/
private theorem smul_eq_self_of_forall_smul_residueEmbedding {d : w.place.decompositionSubgroup K}
    (hd : ∀ x, d • w.residueEmbedding x = w.residueEmbedding x) (x : ResidueField w.place) :
    d • x = x := by
  let _ := w.algebraResidueField
  have := w.place.normal_residueField w.comap_place
    fun a : O ↦ w.residueEmbedding_algebraMap_residue a
  let _ : Algebra (SeparableClosure (ResidueField O)) (ResidueField w.place) :=
    w.residueEmbedding.toAlgebra
  have : IsScalarTower (ResidueField O) (SeparableClosure (ResidueField O))
    (ResidueField w.place) := .of_algebraMap_eq w.algebraMap_algebraResidueField
  have : Algebra.IsAlgebraic (SeparableClosure (ResidueField O)) (ResidueField w.place) :=
    Algebra.IsAlgebraic.tower_top (K := ResidueField O) _
  let f : ResidueField w.place →ₐ[SeparableClosure (ResidueField O)] ResidueField w.place :=
    { MulSemiringAction.toRingHom _ _ d with commutes' := hd }
  -- by construction, `f` is the action of `d`
  exact DFunLike.congr_fun (Subsingleton.elim f (AlgHom.id _ _)) x

/-- **The kernel of the residue map of Galois groups is the inertia group.** -/
@[simp]
theorem galoisResidueHom_eq_one_iff {d : w.place.decompositionSubgroup K} :
    w.galoisResidueHom d = 1 ↔ d ∈ w.place.inertiaSubgroup K := by
  rw [mem_inertiaSubgroup_iff]
  constructor
  · intro h x
    rw [ResidueField.residue_smul]
    refine w.smul_eq_self_of_forall_smul_residueEmbedding (fun y ↦ ?_) _
    rw [← residueEmbedding_galoisResidueHom, h, AlgEquiv.one_apply]
  · refine fun h ↦ AlgEquiv.ext fun x ↦ w.residueEmbedding.injective ?_
    obtain ⟨a, ha⟩ := residue_surjective (w.residueEmbedding x)
    rw [residueEmbedding_galoisResidueHom, AlgEquiv.one_apply, ← ha, ← ResidueField.residue_smul, h]

/-- **The absolute Galois group of the residue field** is the quotient of the decomposition group of
the place by its inertia group. -/
noncomputable def galoisResidueEquiv :
    w.place.decompositionSubgroup K ⧸ w.place.inertiaSubgroup K ≃ₜ*
      AbsoluteGaloisGroup (ResidueField O) :=
  have : T2Space (AbsoluteGaloisGroup (ResidueField O)) := krullTopology_t2
  ((ContinuousMulEquiv.refl _).quotientCongr _ _ ((Subgroup.map_id _).trans
    (Subgroup.ext fun _ ↦ w.galoisResidueHom_eq_one_iff.symm))).trans
  (w.galoisResidueHom.quotientKerEquivOfSurjective w.galoisResidueHom_surjective)

/-- `galoisResidueEquiv` is induced by `galoisResidueHom`. -/
@[simp]
theorem galoisResidueEquiv_mk (d : w.place.decompositionSubgroup K) :
    w.galoisResidueEquiv d = w.galoisResidueHom d := by
  have : T2Space (AbsoluteGaloisGroup (ResidueField O)) := krullTopology_t2
  rw [galoisResidueEquiv, ContinuousMulEquiv.trans_apply]
  exact (congrArg _ (ContinuousMulEquiv.quotientCongr_mk _ _ _ _ d)).trans
    (ContinuousMonoidHom.quotientKerEquivOfSurjective_apply_mk _ _ _)

/-- The inverse of `galoisResidueEquiv` sends the image of `d` under `galoisResidueHom` to the class
of `d`. -/
@[simp]
theorem galoisResidueEquiv_symm_galoisResidueHom (d : w.place.decompositionSubgroup K) :
    w.galoisResidueEquiv.symm (w.galoisResidueHom d) = d := by
  rw [← galoisResidueEquiv_mk, ContinuousMulEquiv.symm_apply_apply]

end SepPlace

end ValuationSubring
