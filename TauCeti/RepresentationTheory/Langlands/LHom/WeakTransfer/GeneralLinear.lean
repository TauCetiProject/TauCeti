/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakTransfer.Basic
import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.Global
import TauCeti.RepresentationTheory.Langlands.LHom.Unramified

/-!
# Weak transfer between general linear groups

Let `F` be the fraction field of a Dedekind domain with finite residue fields, for example a number
field. The Satake parameters of a representation of `GL_n(𝔸ᶠ)` form a system of local classes for
the trivial action on `GL_n(ℂ)`: the class at `v` is the class of `(t, Fr_v)`, where `t` is a Satake
parameter at `v`. This file shows that weak transfer of these systems along an L-homomorphism `φ` is
the relation of weak lifts `TauCeti.Langlands.LHom.IsWeakLift`, together with the condition that `φ`
is unramified at almost all places. Over a number field, for the Galois form of the L-group, this
condition always holds.

## Main definitions

* `TauCeti.Langlands.satakeClasses`: the system of local classes of a representation of `GL_n(𝔸ᶠ)`.

## Main results

* `TauCeti.Langlands.LHom.isWeakTransfer_satakeClasses_iff`: weak transfer is weak lift along an
  L-homomorphism that is unramified at almost all places.
* `TauCeti.Langlands.LHom.isWeakTransfer_satakeClasses_iff_isWeakLift_frobeniusSet`: the Galois form
  over a number field.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §15.
-/

public section

noncomputable section

open CategoryTheory Filter IsDedekindDomain Matrix NumberField SemidirectProduct WithConv
open TauCeti.CommHopfAlgCat (pointsAction_one)
open TauCeti.GaloisRep
open TauCeti.GeneralLinear (coordinateHopfAlgebra pointsMulEquiv)

namespace TauCeti.Langlands

open LGroup (LocalClasses)

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] {V V' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] {n m : ℕ} {W : Type*} [Group W] [TopologicalSpace W]
  {Wl : HeightOneSpectrum O → Type*} [∀ v, Group (Wl v)] [∀ v, TopologicalSpace (Wl v)]
  (ι : ∀ v, Wl v →ₜ* W) (I : ∀ v, Subgroup (Wl v)) [∀ v, (I v).Normal] (Fr : ∀ v, Wl v ⧸ I v)

/-- **The system of local classes of a representation of `GL_n(𝔸ᶠ)`**: at the place `v` it consists
of the classes of `(t, Fr v)`, where `t` is a Satake parameter at `v`. There is at most one such
class. -/
def satakeClasses (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V)
    (v : HeightOneSpectrum O) :
    LocalClasses (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (ι v : Wl v →* W) (I v) ℂ :=
  fun _ ↦ {x | ∃ t, π.HasSatakeParameterAt v t ∧ x = .mk ⟨(pointsMulEquiv n).symm t, Fr v⟩}

variable {ι I Fr} {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'} {v : HeightOneSpectrum O}

/-- The definition of the system of classes. -/
theorem mem_satakeClasses_iff {h} {x} :
    x ∈ satakeClasses ι I Fr π v h ↔
      ∃ t, π.HasSatakeParameterAt v t ∧ x = .mk ⟨(pointsMulEquiv n).symm t, Fr v⟩ :=
  .rfl

/-- The class of `(g, Fr v)` belongs to `π` exactly if the matrix of `g` is a Satake parameter. The
element is written as a product, which is the simp normal form of a pair. -/
@[simp]
theorem mk_mem_satakeClasses_iff {h} {g : WithConv (coordinateHopfAlgebra ℂ n →ₐ[ℂ] ℂ)} :
    InlConjClasses.mk (inl g * inr (Fr v)) ∈ satakeClasses ι I Fr π v h ↔
      π.HasSatakeParameterAt v (pointsMulEquiv n g) := by
  rw [← mk_eq_inl_mul_inr]
  refine ⟨fun ⟨t, ht, hx⟩ ↦ ht.congr_isConj ?_, fun hg ↦ ⟨_, hg, by simp⟩⟩
  rw [InlConjClasses.mk_eq_mk_iff_isConj (by simp [pointsAction_one])] at hx
  simpa using ((pointsMulEquiv n).toMonoidHom.map_isConj hx).symm

/-- A representation has classes at `v` exactly if it has a Satake parameter at `v`. -/
@[simp]
theorem satakeClasses_nonempty_iff {h} :
    (satakeClasses ι I Fr π v h).Nonempty ↔ ∃ t, π.HasSatakeParameterAt v t :=
  ⟨fun ⟨_, t, ht, _⟩ ↦ ⟨t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨_, t, ht, rfl⟩⟩

/-- **A representation has at most one class at each place.** -/
theorem subsingleton_satakeClasses {h} : (satakeClasses ι I Fr π v h).Subsingleton := by
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
  rw [InlConjClasses.mk_eq_mk_iff_isConj (by simp [pointsAction_one])]
  exact (pointsMulEquiv n).symm.toMonoidHom.map_isConj (ht.isConj ht')

namespace LHom

variable {φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n))
  (1 : W →* Aut (coordinateHopfAlgebra ℂ m))}

/-- **Weak transfer between general linear groups is weak lift**: the system of `P` is a weak
transfer of the system of `π` along `φ` exactly if `φ` is unramified at almost all places and `P` is
a weak lift of `π` along `φ`, where the Frobenius elements at `v` are the images in `W` of the
elements of the class `Fr v`. -/
theorem isWeakTransfer_satakeClasses_iff :
    φ.IsWeakTransfer ι I (satakeClasses ι I Fr π) (satakeClasses ι I Fr P) ↔
      (∀ᶠ v in cofinite, I v ≤ (φ.comap (ι v)).cocycle.ker) ∧
        φ.IsWeakLift (fun v ↦ ι v '' {w | (w : Wl v ⧸ I v) = Fr v}) π P := by
  rw [isWeakLift_iff_forall, ← eventually_and, ← eventually_and, isWeakTransfer_iff]
  refine eventually_congr (.of_forall fun v ↦ ?_)
  have hone (k : ℕ) :
      I v ≤ ((1 : W →* Aut (coordinateHopfAlgebra ℂ k)).comp (ι v : Wl v →* W)).ker :=
    fun w _ ↦ by simp
  rw [isLocalTransfer_iff (hone n) (hone m), ← exists_prop]
  refine exists_congr fun h ↦ and_congr satakeClasses_nonempty_iff ?_
  -- Over a lift `w` of `Fr v`, the map on classes is given by the matrix part of `φ`.
  have key (t : GL (Fin n) ℂ) {w : Wl v} (hw : (w : Wl v ⧸ I v) = Fr v) :
      (φ.atPlace (hone n) (hone m) h).mapConjClass
          (.mk ⟨(pointsMulEquiv n).symm t, Fr v⟩) ∈ satakeClasses ι I Fr P v (hone m) ↔
        P.HasSatakeParameterAt v (φ.generalLinearHom (t, ι v w)) := by
    rw [← hw, mapConjClass_mk, pointHom_atPlace_mk, hw, mk_eq_inl_mul_inr,
      mk_mem_satakeClasses_iff, generalLinearHom_apply, pointHom_left, map_mul]
  refine ⟨?_, ?_⟩
  · rintro hm t ht _ ⟨w, hw, rfl⟩
    exact (key t hw).1 (hm ⟨t, ht, rfl⟩)
  · rintro hP _ ⟨t, ht, rfl⟩
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (Fr v)
    exact (key t hw).2 (hP t ht _ ⟨w, hw, rfl⟩)

/-- **The Galois form over a number field.** For each finite place `v` choose a prime `Q v` above
`v` of the ring of all algebraic integers, and an arithmetic Frobenius element `Fr v` at `Q v` in
the decomposition group. For these decomposition groups, their inertia subgroups and the classes of
`Fr v`, weak transfer of the systems of `π` and `P` is weak lift for the sets of all arithmetic
Frobenius elements above `v`. In particular it does not depend on the choices, and there is no
condition of ramification on `φ`. -/
theorem isWeakTransfer_satakeClasses_iff_isWeakLift_frobeniusSet {F : Type*} [Field F]
    [NumberField F] {φ : LHom (1 : Field.absoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ n))
      (1 : Field.absoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ m))}
    {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) V}
    {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing (𝓞 F) F)) V'}
    {Q : ∀ v : HeightOneSpectrum (𝓞 F),
      v.asIdeal.primesOver (integralClosure (𝓞 F) (AlgebraicClosure F))}
    {Fr : ∀ v, decompositionGroup F (Q v).val}
    (hFr : ∀ v, IsArithFrobAtIntegralPrime (Fr v : Field.absoluteGaloisGroup F) (Q v).val) :
    φ.IsWeakTransfer (fun v ↦ ⟨(decompositionGroup F (Q v).val).subtype, continuous_subtypeVal⟩)
        (fun v ↦ (inertiaGroup F (Q v).val).subgroupOf (decompositionGroup F (Q v).val))
        (satakeClasses _ _ (fun v ↦ (Fr v : _ ⧸ _)) π)
        (satakeClasses _ _ (fun v ↦ (Fr v : _ ⧸ _)) P) ↔
      φ.IsWeakLift (fun v ↦ frobeniusSet {v}) π P := by
  have hQ (v) : (Q v).val.under (𝓞 F) = v.asIdeal := (Ideal.over_def (Q v).val v.asIdeal).symm
  rw [isWeakTransfer_satakeClasses_iff, and_iff_right]
  · refine ⟨fun h ↦ h.of_isConj (.of_forall fun v w' hw' ↦ ?_),
      fun h ↦ h.of_isConj (.of_forall fun v w' hw' ↦ ?_)⟩
    · obtain ⟨_, rfl, Q', _, hQ', hw'⟩ := mem_frobeniusSet.1 hw'
      obtain ⟨τ, hτ⟩ := exists_smul_eq_of_under_eq Q' (Q _).val (hQ'.trans (hQ _).symm)
      have hw := hτ ▸ hw'.conj τ
      exact ⟨_, ⟨⟨_, hw.mem_stabilizer⟩, (hFr _).quotientMk_eq_iff.2 hw, rfl⟩,
        (isConj_iff.2 ⟨τ, rfl⟩ : IsConj w' _).symm⟩
    · obtain ⟨w, hw, rfl⟩ := hw'
      have := v.isMaximal
      exact ⟨w, mem_frobeniusSet.2 ⟨v, rfl, (Q v).val, inferInstance, hQ v,
        (hFr v).quotientMk_eq_iff.1 hw⟩, .refl _⟩
  · filter_upwards [LGroup.eventually_isUnramifiedOn_inertiaGroup φ.rightHom_comp_pointHom
      (φ.pointHom.continuous_toFun.comp SemidirectProduct.continuous_inr).continuousAt
      (by simp)] with v hv w hw
    rw [CrossedCocycle.mem_ker, comap_cocycle_apply]
    exact CrossedCocycle.mem_ker.1 <|
      φ.isUnramifiedOn_pointHom_iff.1 (hv (Q v).val inferInstance (hQ v)) hw

end LHom

end TauCeti.Langlands
