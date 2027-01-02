/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.AtPlace
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.FiniteAdeleRing
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Semisimple

/-!
# Satake parameters as local classes

Let `F` be the fraction field of a Dedekind domain with finite residue fields, for example a number
field. The L-group of `GL_n` is given by the trivial action of a group `W` on `GL_n(ℂ)`. Let
`ι : W' → W` be a homomorphism, `I` a normal subgroup of `W'` and `Fr` an element of `W' ⧸ I`, for
example the local Weil map at a finite place `v`, the inertia group and the class of the Frobenius
elements. This file attaches to a representation of `GL_n(𝔸ᶠ)` its set of local classes at `v`
(`TauCeti.Langlands.LGroup.LocalClasses`): it consists of the class of `(t, Fr)`, where `t` is a
Satake parameter at `v`, and it is empty if there is none.

## Main definitions

* `TauCeti.Langlands.satakeClasses`: the local classes at `v` of a representation of `GL_n(𝔸ᶠ)`.

## Main results

* `TauCeti.Langlands.mk_mem_satakeClasses_iff`: the class of `(g, Fr)` belongs to the set
  exactly if `g` is a Satake parameter at `v`.
* `TauCeti.Langlands.subsingleton_satakeClasses`: there is at most one class.
* `TauCeti.Langlands.isSemisimple_of_mem_satakeClasses`: the classes are semisimple.
* `TauCeti.Langlands.conj_satakeClasses`: the set does not depend on the choice of `ι` in its
  conjugacy class.
* `TauCeti.Langlands.comap_satakeClasses`: the set is compatible with pull-back, for example from
  the Galois group to the Weil group.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§6 and 8.
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain Matrix SemidirectProduct WithConv
open TauCeti.CommHopfAlgCat (pointsAction_one)
open TauCeti.GeneralLinear (coordinateHopfAlgebra pointsMulEquiv pointsMulEquiv_apply)

namespace TauCeti.Langlands

open LGroup (LocalClasses)

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
  {W W' : Type*} [Group W] [Group W'] (ι ι' : W' →* W) (I : Subgroup W') [I.Normal] (Fr : W' ⧸ I)

/-- **The local classes at `v` of a representation of `GL_n(𝔸ᶠ)`**: the classes of `(t, Fr)`, where
`t` is a Satake parameter at `v`. There is at most one such class. -/
def satakeClasses (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V)
    (v : HeightOneSpectrum O) :
    LocalClasses (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) ι I ℂ :=
  fun _ ↦ {x | ∃ t, π.HasSatakeParameterAt v t ∧ x = .mk ⟨(pointsMulEquiv n).symm t, Fr⟩}

variable {ι ι' I Fr} {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V}
  {v : HeightOneSpectrum O}

/-- The definition of the set of classes. -/
theorem mem_satakeClasses_iff {h} {x} :
    x ∈ satakeClasses ι I Fr π v h ↔
      ∃ t, π.HasSatakeParameterAt v t ∧ x = .mk ⟨(pointsMulEquiv n).symm t, Fr⟩ :=
  .rfl

/-- The class of `(g, Fr)` belongs to `π` exactly if the matrix of `g` is a Satake parameter. The
element is written as a product, which is the simp normal form of a pair. -/
@[simp]
theorem mk_mem_satakeClasses_iff {h} {g : WithConv (coordinateHopfAlgebra ℂ n →ₐ[ℂ] ℂ)} :
    InlConjClasses.mk (inl g * inr Fr) ∈ satakeClasses ι I Fr π v h ↔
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

/-- **A representation has at most one class at `v`.** -/
theorem subsingleton_satakeClasses {h} : (satakeClasses ι I Fr π v h).Subsingleton := by
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
  rw [InlConjClasses.mk_eq_mk_iff_isConj (by simp [pointsAction_one])]
  exact (pointsMulEquiv n).symm.toMonoidHom.map_isConj (ht.isConj ht')

/-- The classes at `v` are semisimple. -/
theorem isSemisimple_of_mem_satakeClasses {h}
    {x : LGroup.ConjClass (LGroup.unramifiedAction (1 : W →* Aut _) ι I h) ℂ}
    (hx : x ∈ satakeClasses ι I Fr π v h) : x.IsSemisimple := by
  obtain ⟨t, ht, rfl⟩ := hx
  rw [LGroup.ConjClass.isSemisimple_mk, LGroup.isSemisimple_iff_of_map_right_eq_one (by simp),
    GeneralLinear.isSemisimplePoint_iff_isSemisimple_toLin', ← pointsMulEquiv_apply,
    MulEquiv.apply_symm_apply, toLin'_apply']
  exact ht.isSemisimple

variable (ι I Fr v) in
/-- Isomorphic representations have the same classes at `v`. -/
theorem _root_.Representation.Equiv.satakeClasses_eq {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {π' : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V'} (e : π.Equiv π') :
    satakeClasses ι I Fr π v = satakeClasses ι I Fr π' v := by
  ext h x
  simp only [mem_satakeClasses_iff, e.hasSatakeParameterAt_iff]

/-- The classes at `v` do not depend on the choice of `ι` in its conjugacy class: the transport of
the classes for `ι` to a conjugate `ι'` consists of the classes for `ι'`. -/
@[simp]
theorem conj_satakeClasses {u : W} (hι : ∀ w, ι' w = u * ι w * u⁻¹) :
    (satakeClasses ι I Fr π v).conj hι = satakeClasses ι' I Fr π v := by
  ext h x
  induction x using InlConjClasses.ind with | h x =>
  obtain ⟨a, q⟩ := x
  simp [mem_satakeClasses_iff, InlConjClasses.mk_eq_mk_iff, SemidirectProduct.ext_iff,
    pointsAction_one]

/-- The classes at `v` are compatible with pull-back: the transport of the classes for `ι' = κ ∘ ι`
along the pull-back by `κ` consists of the classes for `ι`. -/
@[simp]
theorem comap_satakeClasses {Q : Type*} [Group Q] {κ : W →* Q} {ι' : W' →* Q}
    (hι : ∀ w, ι' w = κ (ι w)) :
    (satakeClasses ι' I Fr π v).comap hι = satakeClasses ι I Fr π v := by
  ext h x
  induction x using InlConjClasses.ind with | h x =>
  -- The trivial action of `Q` pulls back to the trivial action of `W` only by definition, so the
  -- lemma is given as a term.
  refine (LocalClasses.mem_comap_iff ..).trans ?_
  rw [LGroup.ConjClass.unramifiedComapEquiv_symm_mk, mem_satakeClasses_iff, mem_satakeClasses_iff]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  simp [InlConjClasses.mk_eq_mk_iff, SemidirectProduct.ext_iff, pointsAction_one]

end TauCeti.Langlands
