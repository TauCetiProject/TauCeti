/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.TorusEmbedding
public import TauCeti.RepresentationTheory.Langlands.LGroup.ConjClass
public import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.AtPlace
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Chevalley.Basic

/-!
# Satake parameters of a Chevalley group as local classes

Let `D` be a Chevalley datum with group scheme `𝒢`, and let `R` be a discrete valuation ring with
fraction field `K`. A root model of the dual of the root datum of `D`, for a split maximal torus
`T'` of an affine group `G'`, makes `G'` a dual group of `𝒢`: it identifies the cocharacters of the
torus of `𝒢` with the characters of `T'`. So a Satake parameter of a representation of `𝒢(K)` is a
point of `T'`.

As `𝒢` is split, its L-group is given by the trivial action of a group `W` on `G'`. Let `ι : W' → W`
be a homomorphism, `I` a normal subgroup of `W'` and `Fr` an element of `W' ⧸ I`, for example the
local Weil map at a finite place, the inertia group and the class of the Frobenius elements. This
file attaches to a representation of `𝒢(K)` its set of local classes
(`TauCeti.Langlands.LGroup.LocalClasses`): it consists of the classes of `(z, Fr)`, where `z` is a
Satake parameter of the representation.

Parameters in one orbit of the Weyl group give the same class. It is not proved here that a
representation has at most one class. This would follow from the Satake isomorphism. For `GL_n` it
is known, see `TauCeti/RepresentationTheory/Langlands/SatakeParameter/LocalClasses.lean`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.satakeClasses`: the local classes of a representation of
  `𝒢(K)`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.mk_torusPoints_eq_of_weylGroup`: parameters in one orbit of the
  Weyl group give the same class.
* `TauCeti.DynkinType.ChevalleyDatum.isSemisimple_of_mem_satakeClasses`: the classes are semisimple.
* `TauCeti.DynkinType.ChevalleyDatum.conj_satakeClasses`: the set does not depend on the choice of
  `ι` in its conjugacy class.
* `TauCeti.DynkinType.ChevalleyDatum.comap_satakeClasses`: the set is compatible with pull-back, for
  example from the Galois group to the Weil group.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§6, 7 and 8.
-/

public section

noncomputable section

open CategoryTheory Multiplicative Representation SemidirectProduct
open TauCeti.CommHopfAlgCat (pointsAction_one)
open TauCeti.Langlands TauCeti.Langlands.LGroup

namespace TauCeti.DynkinType.ChevalleyDatum

universe u

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht}
  (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K]
  {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Module.Projective k (Bialgebra.CotangentSpace k H)] {d : ℕ}
  {T : SplitMaximalTorus k H d} {B : HopfIdeal k H} (M : T.RootModel B D.rootDatumBase.flip)
  {A : Type*} [CommRing A] [Algebra k A] (r : Aˣ)
  {V V' : Type*} [AddCommMonoid V] [Module A V] [AddCommMonoid V'] [Module A V']
  {W W' : Type*} [Group W] [Group W'] (ι ι' : W' →* W) (I : Subgroup W') [I.Normal] (Fr : W' ⧸ I)

/-- **The local classes of a representation of a Chevalley group**: the classes of `(z, Fr)`, where
`z` is a Satake parameter, as a point of the maximal torus of the dual group. The unit `r` of the
coefficients is the chosen square root of the residue cardinality. -/
def satakeClasses (ρ : Representation A (D.points K) V) :
    LocalClasses (1 : W →* Aut H) ι I A :=
  fun _ ↦ {x | ∃ z, D.HasSatakeParameter R r z ρ ∧ x = .mk ⟨M.torusPoints z, Fr⟩}

variable {R M r ι ι' I Fr} {ρ : Representation A (D.points K) V}
  {ρ' : Representation A (D.points K) V'}

/-- The definition of the set of classes. -/
theorem mem_satakeClasses_iff {h} {x} :
    x ∈ D.satakeClasses R M r ι I Fr ρ h ↔
      ∃ z, D.HasSatakeParameter R r z ρ ∧ x = .mk ⟨M.torusPoints z, Fr⟩ :=
  .rfl

/-- A Satake parameter `z` gives the class of `(z, Fr)`. -/
theorem HasSatakeParameter.mk_mem_satakeClasses {z} (hz : D.HasSatakeParameter R r z ρ) {h} :
    InlConjClasses.mk ⟨M.torusPoints z, Fr⟩ ∈ D.satakeClasses R M r ι I Fr ρ h :=
  ⟨z, hz, rfl⟩

/-- A representation has classes exactly if it has a Satake parameter. -/
@[simp]
theorem satakeClasses_nonempty_iff {h} :
    (D.satakeClasses R M r ι I Fr ρ h).Nonempty ↔ ∃ z, D.HasSatakeParameter R r z ρ :=
  ⟨fun ⟨_, z, hz, _⟩ ↦ ⟨z, hz⟩, fun ⟨_, hz⟩ ↦ ⟨_, hz.mk_mem_satakeClasses⟩⟩

/-- The classes lie over `Fr`. -/
theorem right_of_mem_satakeClasses {h} {x} (hx : x ∈ D.satakeClasses R M r ι I Fr ρ h) :
    x.right = Fr := by
  obtain ⟨z, -, rfl⟩ := hx
  exact InlConjClasses.right_mk _

/-- Isomorphic representations have the same classes. -/
theorem satakeClasses_congr (e : ρ.Equiv ρ') :
    D.satakeClasses R M r ι I Fr ρ = D.satakeClasses R M r ι I Fr ρ' := by
  ext h x
  simp only [mem_satakeClasses_iff, hasSatakeParameter_congr e]

variable (M) in
/-- **The class of a Satake parameter depends only on its orbit under the Weyl group**: the points
`z` and `y ↦ z (w • y)` of the dual torus give the same class. -/
theorem mk_torusPoints_eq_of_weylGroup (w : D.rootDatum.flip.weylGroup)
    {z z' : Multiplicative (Module.Dual ℤ D.weightLattice) →* Aˣ}
    (hz : ∀ y, z' (ofAdd y) = z (ofAdd (w • y))) (h : I ≤ ((1 : W →* Aut H).comp ι).ker) :
    (.mk ⟨M.torusPoints z', Fr⟩ : ConjClass (unramifiedAction 1 ι I h) A) =
      .mk ⟨M.torusPoints z, Fr⟩ := by
  rw [InlConjClasses.mk_eq_mk_iff_isConj (by simp [pointsAction_one])]
  exact (M.isConj_torusPoints_of_weylGroup w hz).symm

/-- The classes do not depend on the choice of `ι` in its conjugacy class: the transport of the
classes for `ι` to a conjugate `ι'` consists of the classes for `ι'`. -/
@[simp]
theorem conj_satakeClasses {u : W} (hι : ∀ w, ι' w = u * ι w * u⁻¹) :
    (D.satakeClasses R M r ι I Fr ρ).conj hι = D.satakeClasses R M r ι' I Fr ρ := by
  ext h x
  induction x using InlConjClasses.ind with | h x =>
  obtain ⟨a, q⟩ := x
  simp [mem_satakeClasses_iff, InlConjClasses.mk_eq_mk_iff, SemidirectProduct.ext_iff,
    pointsAction_one]

/-- The classes are compatible with pull-back: the transport of the classes for `ι' = κ ∘ ι` along
the pull-back by `κ` consists of the classes for `ι`. -/
@[simp]
theorem comap_satakeClasses {Q : Type*} [Group Q] {κ : W →* Q} {ι' : W' →* Q}
    (hι : ∀ w, ι' w = κ (ι w)) :
    (D.satakeClasses R M r ι' I Fr ρ).comap hι = D.satakeClasses R M r ι I Fr ρ := by
  ext h x
  induction x using InlConjClasses.ind with | h x =>
  -- The trivial action of `Q` pulls back to the trivial action of `W` only by definition, so the
  -- lemma is given as a term.
  refine (LocalClasses.mem_comap_iff ..).trans ?_
  rw [ConjClass.unramifiedComapEquiv_symm_mk, mem_satakeClasses_iff, mem_satakeClasses_iff]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  simp [InlConjClasses.mk_eq_mk_iff, SemidirectProduct.ext_iff, pointsAction_one]

section Semisimple

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {d : ℕ}
  {T : SplitMaximalTorus k H d} {B : HopfIdeal k H} {M : T.RootModel B D.rootDatumBase.flip}
  {E : Type u} [Field E] [Algebra k E] {r : Eˣ} {V : Type*} [AddCommMonoid V] [Module E V]
  {ρ : Representation E (D.points K) V}

/-- **The classes of a representation are semisimple**, for coefficients in a field. -/
theorem isSemisimple_of_mem_satakeClasses {h} {x}
    (hx : x ∈ D.satakeClasses R M r ι I Fr ρ h) : ConjClass.IsSemisimple x := by
  obtain ⟨z, -, rfl⟩ := hx
  rw [ConjClass.isSemisimple_mk, SplitMaximalTorus.RootModel.torusPoints_eq_mapDomain,
    isSemisimple_mk_mapDomain_iff (f := .id _) (by simp)]
  simp

end Semisimple

end TauCeti.DynkinType.ChevalleyDatum
