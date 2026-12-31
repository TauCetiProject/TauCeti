/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.CompleteEnvelope
public import TauCeti.RingTheory.Prismatic.Hom
public import TauCeti.RingTheory.Prismatic.Orientation
import TauCeti.Algebra.Algebra.ULift
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Prismatic.ULift

/-!
# General prismatic envelopes

Let `B` be a `δ`-ring and `J` an ideal of `B`. An *envelope* of `(B, J)` is a prism `(C, K)` with a
`δ`-map `B → C` carrying `J` into `K` that is universal for `δ`-maps from `B` to prisms `(T, L)`
carrying `J` into `L` (`TauCeti.Prism.IsEnvelope`). Neither prism is assumed to be bounded, and
nothing is asserted about flatness of `C`.

The extension `C → T` is a `δ`-map. It need not carry `K` into `L`: for this one needs
`p ∈ J + φ(J) B`, which holds if `J` contains a distinguished element and gives `K = J C`
(`TauCeti.Prism.IsEnvelope.ideal_eq_map_algebraMap`). Under this hypothesis the extension is a map
of prisms `(C, K) → (T, L)`.

In the applications `B` is a `δ`-algebra over an orientable prism `(A, (d))` and `J` contains `d`.
Every prism `(T, L)` to which `(B, J)` maps is then a prism over `(A, (d))`, and `L = d T` by
rigidity. Such envelopes always exist (`TauCeti.Prism.IsOrientable.exists_isEnvelope`): no
completeness, finite generation or regularity of `J` is needed. The base prism enters only through
the distinguished element `d ∈ J`, so existence is proved for every ideal `J` of a `δ`-ring that
contains a distinguished element (`TauCeti.Prism.isEnvelope_envelope`).

A prism `(T, (d))` is a `δ`-ring that is derived `(p, d)`-complete and has no `d`-torsion, with `d`
distinguished, so the envelope is the universal `δ`-algebra `TauCeti.CompleteEnvelope` for these
conditions and the divisibility of `J` by `d`.

## Main definitions

* `TauCeti.Prism.IsEnvelope J Q`: the prism `Q` is an envelope of the pair `(B, J)`.
* `TauCeti.Prism.IsEnvelope.lift`, `TauCeti.Prism.IsEnvelope.homEquiv`: if `p ∈ J + φ(J) B`, the
  mapping property as a bijection between maps of prisms out of the envelope and `δ`-maps out of `B`
  that carry `J` into the ideal of the target.
* `TauCeti.Prism.IsEnvelope.algHomEquiv`: the mapping property for `δ`-algebras over a prism
  `(A, I)`, if `J` contains `I B`.
* `TauCeti.Prism.IsEnvelope.map`: the map of prisms between envelopes induced by a map of pairs
  `(B, J) → (B', J')`, if `p ∈ J + φ(J) B`.
* `TauCeti.Prism.IsEnvelope.algEquiv`: the isomorphism between two envelopes of `(B, J)`.
* `TauCeti.Prism.envelope`: the envelope of `(B, J)` for a distinguished element `d ∈ J`; up to
  canonical isomorphism it does not depend on `d` (`TauCeti.Prism.envelopeEquiv`).

## Main results

* `TauCeti.Prism.isEnvelope_envelope`, `TauCeti.Prism.IsOrientable.exists_isEnvelope`: existence.
* `TauCeti.Prism.isEnvelope_self`: a prism `(B, J)` is an envelope of the pair `(B, J)`.
* `TauCeti.Prism.IsEnvelope.ideal_eq_map_algebraMap`: if `p ∈ J + φ(J) B`, for example if `J`
  contains a distinguished element, the ideal of an envelope `(C, K)` of `(B, J)` is `J C`.
* `TauCeti.Prism.IsEnvelope.of_max`: an envelope for targets in a universe is an envelope for
  targets in every smaller universe.
* `TauCeti.Prism.IsEnvelope.subsingleton_of_top`: an envelope of `(B, B)` is the zero ring.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Definition 3.2 and Lemma 3.5.
* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037v3, Propositions 3.1 and 3.2.
-/

public section

open TauCeti.DeltaRing

namespace TauCeti

universe u v v' v'' w w'

namespace Prism

variable {p : ℕ} [Fact p.Prime]

/-- Let `J` be an ideal of a `δ`-ring `B`. A prism `(C, K)` on a `δ`-algebra `C` over `B` is an
**envelope** of `(B, J)` if `J` is carried into `K` and every `δ`-map `f` from `B` to a prism
`(T, L)` with `f(J) ⊆ L` extends uniquely to a `δ`-map `C → T`. The target rings range over a fixed
universe `w`. No boundedness or flatness is required of either prism. -/
structure IsEnvelope {B : Type u} {C : Type v} [CommRing B] [DeltaRing p B] [CommRing C]
    [DeltaRing p C] [Algebra B C] (J : Ideal B) (Q : Prism p C) : Prop where
  /-- The structure map is a `δ`-map. -/
  isDeltaMap : IsDeltaMap p (algebraMap B C)
  /-- The structure map carries `J` into the ideal of the prism. -/
  map_le : J.map (algebraMap B C) ≤ Q.ideal
  /-- Maps to prisms carrying `J` into the ideal extend uniquely. -/
  existsUnique {T : Type w} [CommRing T] [DeltaRing p T] (R : Prism p T) {f : B →+* T}
    (hf : IsDeltaMap p f) (hJ : J.map f ≤ R.ideal) :
    ∃! g : C →+* T, IsDeltaMap p g ∧ g.comp (algebraMap B C) = f

/-- A prism is an envelope of itself: `(B, J)` has the universal property for the pair of `B` and
its ideal. -/
theorem isEnvelope_self {B : Type*} [CommRing B] [DeltaRing p B] (Q : Prism p B) :
    IsEnvelope.{_, _, w} Q.ideal Q where
  isDeltaMap := isDeltaMap_id p B
  map_le := (Ideal.map_id _).le
  existsUnique _ f hf _ := ⟨f, ⟨hf, RingHom.comp_id f⟩, fun _ hg ↦ hg.2⟩

namespace IsEnvelope

/-- An envelope for targets in the universe `max w w'` is an envelope for targets in the smaller
universe `w`. -/
theorem of_max {B : Type u} {C : Type v} [CommRing B] [CommRing C] [DeltaRing p B] [DeltaRing p C]
    [Algebra B C] {J : Ideal B} {Q : Prism p C} (h : IsEnvelope.{u, v, max w w'} J Q) :
    IsEnvelope.{u, v, w} J Q where
  isDeltaMap := h.isDeltaMap
  map_le := h.map_le
  existsUnique {T} _ _ R f hf hfJ := by
    have hup : IsDeltaMap p (algebraMap T (ULift.{w'} T)) := isDeltaMap_algebraMap_uLift
    obtain ⟨g, ⟨hg, hgf⟩, huniq⟩ := h.existsUnique (Prism.ulift.{w'} R) (hup.comp hf) (by
      rw [← Ideal.map_map, ulift_ideal]
      exact Ideal.map_mono hfJ)
    refine ⟨_, ⟨isDeltaMap_uLift_ringEquiv.comp hg, ?_⟩, fun g' ⟨hg', hgf'⟩ ↦ ?_⟩
    · rw [RingHom.comp_assoc, hgf, ← RingHom.comp_assoc, ULift.ringEquiv_comp_algebraMap,
        Algebra.algebraMap_self, RingHom.id_comp]
    · rw [← huniq _ ⟨hup.comp hg', by rw [RingHom.comp_assoc, hgf']⟩, ← RingHom.comp_assoc,
        ULift.ringEquiv_comp_algebraMap, Algebra.algebraMap_self, RingHom.id_comp]

section Lift

variable {B : Type u} {C : Type v} {T : Type w} [CommRing B] [CommRing C] [CommRing T]
  [DeltaRing p B] [DeltaRing p C] [DeltaRing p T] [Algebra B C] {J : Ideal B} {Q : Prism p C}
  {R : Prism p T}

/-- If `p ∈ J + φ(J) B`, the ideal of an envelope `(C, K)` of `(B, J)` is `J C`. -/
theorem ideal_eq_map_algebraMap (h : IsEnvelope.{u, v, w} J Q)
    (hJ : (p : B) ∈ J ⊔ J.map (frobenius p B)) : Q.ideal = J.map (algebraMap B C) :=
  (map_eq_ideal_of_natCast_mem_sup hJ Q h.isDeltaMap h.map_le).symm

/-- Two maps of prisms out of an envelope agree if they agree on `B`. -/
theorem hom_ext (h : IsEnvelope.{u, v, w} J Q) {g g' : Hom Q R}
    (hg : g.toRingHom.comp (algebraMap B C) = g'.toRingHom.comp (algebraMap B C)) : g = g' := by
  refine Hom.ext ((h.existsUnique R (g'.isDeltaMap.comp h.isDeltaMap) ?_).unique
    ⟨g.isDeltaMap, hg⟩ ⟨g'.isDeltaMap, rfl⟩)
  rw [← Ideal.map_map]
  exact (Ideal.map_mono h.map_le).trans g'.map_ideal_le

variable (h : IsEnvelope.{u, v, w} J Q) (hJ : (p : B) ∈ J ⊔ J.map (frobenius p B))

/-- If `p ∈ J + φ(J) B`, the map of prisms from an envelope of `(B, J)` to a prism `(T, L)` that
extends a `δ`-map `f : B → T` with `f(J) ⊆ L`. Without the hypothesis on `J` there is still a unique
`δ`-map `C → T` extending `f` (`TauCeti.Prism.IsEnvelope.existsUnique`), but it need not carry the
ideal of the envelope into `L`. -/
noncomputable def lift (f : B →+* T) (hf : IsDeltaMap p f) (hfJ : J.map f ≤ R.ideal) : Hom Q R where
  toRingHom := (h.existsUnique R hf hfJ).choose
  isDeltaMap := (h.existsUnique R hf hfJ).choose_spec.1.1
  map_ideal_le := by
    rwa [h.ideal_eq_map_algebraMap hJ, Ideal.map_map, (h.existsUnique R hf hfJ).choose_spec.1.2]

/-- The map given by the universal property extends `f`. -/
@[simp]
theorem lift_comp_algebraMap (f : B →+* T) (hf : IsDeltaMap p f) (hfJ : J.map f ≤ R.ideal) :
    (h.lift hJ f hf hfJ).toRingHom.comp (algebraMap B C) = f :=
  (h.existsUnique R hf hfJ).choose_spec.1.2

/-- The map given by the universal property extends `f`, elementwise. -/
@[simp]
theorem lift_algebraMap (f : B →+* T) (hf : IsDeltaMap p f) (hfJ : J.map f ≤ R.ideal) (b : B) :
    h.lift hJ f hf hfJ (algebraMap B C b) = f b :=
  RingHom.congr_fun (h.lift_comp_algebraMap hJ f hf hfJ) b

/-- The map given by the universal property is the only one extending `f`. -/
theorem eq_lift {f : B →+* T} (hf : IsDeltaMap p f) (hfJ : J.map f ≤ R.ideal) {g : Hom Q R}
    (hg : g.toRingHom.comp (algebraMap B C) = f) : g = h.lift hJ f hf hfJ :=
  h.hom_ext (hg.trans (h.lift_comp_algebraMap hJ f hf hfJ).symm)

variable (R) in
/-- **The mapping property of an envelope for maps of prisms**: if `p ∈ J + φ(J) B`, restriction
along `B → C` is a bijection from the maps of prisms `(C, K) → (T, L)` to the `δ`-maps `f : B → T`
with `f(J) ⊆ L`. -/
noncomputable def homEquiv :
    Hom Q R ≃ {f : B →+* T // IsDeltaMap p f ∧ J.map f ≤ R.ideal} where
  toFun g := ⟨g.toRingHom.comp (algebraMap B C), g.isDeltaMap.comp h.isDeltaMap, by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono h.map_le).trans g.map_ideal_le⟩
  invFun f := h.lift hJ f.val f.property.1 f.property.2
  left_inv g := (h.eq_lift hJ _ _ rfl).symm
  right_inv f := Subtype.ext (h.lift_comp_algebraMap hJ _ _ _)

@[simp]
theorem coe_homEquiv_apply (g : Hom Q R) :
    (h.homEquiv R hJ g : B →+* T) = g.toRingHom.comp (algebraMap B C) :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply (f : {f : B →+* T // IsDeltaMap p f ∧ J.map f ≤ R.ideal}) :
    (h.homEquiv R hJ).symm f = h.lift hJ f.val f.property.1 f.property.2 :=
  (rfl)

end Lift

section OverPrism

variable {A : Type*} {B : Type u} {C : Type v} {T : Type w} [CommRing A] [CommRing B] [CommRing C]
  [CommRing T] [DeltaRing p B] [DeltaRing p C] [DeltaRing p T] [Algebra A B] [Algebra B C]
  [Algebra A C] [IsScalarTower A B C] [Algebra A T] {J : Ideal B} {Q : Prism p C} {R : Prism p T}

/-- The extension of a map of `δ`-algebras over `A` to an envelope, as a map of algebras
over `A`. -/
private noncomputable def liftAlgHom (h : IsEnvelope.{u, v, w} J Q)
    (hJ : (p : B) ∈ J ⊔ J.map (frobenius p B)) (f : B →ₐ[A] T) (hf : IsDeltaMap p (f : B →+* T))
    (hfJ : J.map (f : B →+* T) ≤ R.ideal) : C →ₐ[A] T :=
  { (h.lift hJ (f : B →+* T) hf hfJ).toRingHom with
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply A B C]
      exact (RingHom.congr_fun (h.lift_comp_algebraMap hJ _ hf hfJ) _).trans (f.commutes a) }

private theorem isDeltaMap_liftAlgHom (h : IsEnvelope.{u, v, w} J Q)
    (hJ : (p : B) ∈ J ⊔ J.map (frobenius p B)) (f : B →ₐ[A] T) (hf : IsDeltaMap p (f : B →+* T))
    (hfJ : J.map (f : B →+* T) ≤ R.ideal) :
    IsDeltaMap p (h.liftAlgHom hJ f hf hfJ : C →+* T) :=
  (h.lift hJ (f : B →+* T) hf hfJ).isDeltaMap

private theorem liftAlgHom_comp_algebraMap (h : IsEnvelope.{u, v, w} J Q)
    (hJ : (p : B) ∈ J ⊔ J.map (frobenius p B)) (f : B →ₐ[A] T) (hf : IsDeltaMap p (f : B →+* T))
    (hfJ : J.map (f : B →+* T) ≤ R.ideal) :
    (h.liftAlgHom hJ f hf hfJ : C →+* T).comp (algebraMap B C) = f :=
  h.lift_comp_algebraMap hJ (f : B →+* T) hf hfJ

variable [DeltaRing p A] {P : Prism p A}

/-- A map of algebras over `A` from an envelope of `(B, J)` to a prism over `(A, I)` carries `J`
into the ideal of the target, if `J` contains `I B`. -/
private theorem map_comp_algebraMap_le (h : IsEnvelope.{u, v, w} J Q)
    (hB : IsDeltaMap p (algebraMap A B)) (hIJ : P.ideal.map (algebraMap A B) ≤ J)
    (hR : P.ideal.map (algebraMap A T) ≤ R.ideal) (g : C →ₐ[A] T) :
    J.map ((g : C →+* T).comp (algebraMap B C)) ≤ R.ideal := by
  have hQ : P.ideal.map (algebraMap A C) = Q.ideal := by
    rw [IsScalarTower.algebraMap_eq A B C]
    refine map_ideal_eq P Q (h.isDeltaMap.comp hB) ?_
    rw [← Ideal.map_map]
    exact (Ideal.map_mono hIJ).trans h.map_le
  calc J.map ((g : C →+* T).comp (algebraMap B C))
      = (J.map (algebraMap B C)).map (g : C →+* T) := (Ideal.map_map _ _).symm
    _ ≤ (P.ideal.map (algebraMap A C)).map (g : C →+* T) :=
      Ideal.map_mono (h.map_le.trans hQ.ge)
    _ = P.ideal.map (algebraMap A T) := Ideal.map_map_algebraMap g P.ideal
    _ ≤ R.ideal := hR

/-- **The mapping property of an envelope over a prism** `(A, I)`: if `B` is a `δ`-algebra over `A`
and `J` contains `I B`, restriction along `B → C` is a bijection from the maps of `δ`-algebras
`C → T` over `A` to the maps of `δ`-algebras `f : B → T` over `A` with `f(J) ⊆ L`, for every prism
`(T, L)` over `(A, I)`. By `TauCeti.Prism.map_ideal_eq`, `L = I T`. -/
noncomputable def algHomEquiv (h : IsEnvelope.{u, v, w} J Q)
    (hB : IsDeltaMap p (algebraMap A B)) (hIJ : P.ideal.map (algebraMap A B) ≤ J)
    (hR : P.ideal.map (algebraMap A T) ≤ R.ideal) :
    {g : C →ₐ[A] T // IsDeltaMap p (g : C →+* T)} ≃
      {f : B →ₐ[A] T // IsDeltaMap p (f : B →+* T) ∧ J.map (f : B →+* T) ≤ R.ideal} where
  toFun g := ⟨g.val.comp (IsScalarTower.toAlgHom A B C), g.property.comp h.isDeltaMap,
    h.map_comp_algebraMap_le hB hIJ hR g.val⟩
  invFun f := ⟨h.liftAlgHom (P.natCast_mem_sup_of_map_le hB hIJ) f.val f.property.1 f.property.2,
    h.isDeltaMap_liftAlgHom _ f.val f.property.1 f.property.2⟩
  left_inv g := Subtype.ext <| AlgHom.toRingHom_injective <|
    have hg := g.property.comp h.isDeltaMap
    have hgJ := h.map_comp_algebraMap_le hB hIJ hR g.val
    have hJ := P.natCast_mem_sup_of_map_le hB hIJ
    (h.existsUnique R hg hgJ).unique
      ⟨h.isDeltaMap_liftAlgHom hJ (g.val.comp (IsScalarTower.toAlgHom A B C)) hg hgJ,
        h.liftAlgHom_comp_algebraMap hJ (g.val.comp (IsScalarTower.toAlgHom A B C)) hg hgJ⟩
      ⟨g.property, rfl⟩
  right_inv f := Subtype.ext <| AlgHom.toRingHom_injective <|
    h.liftAlgHom_comp_algebraMap (P.natCast_mem_sup_of_map_le hB hIJ) f.val f.property.1
      f.property.2

@[simp]
theorem coe_algHomEquiv_apply (h : IsEnvelope.{u, v, w} J Q)
    (hB : IsDeltaMap p (algebraMap A B)) (hIJ : P.ideal.map (algebraMap A B) ≤ J)
    (hR : P.ideal.map (algebraMap A T) ≤ R.ideal)
    (g : {g : C →ₐ[A] T // IsDeltaMap p (g : C →+* T)}) :
    (h.algHomEquiv hB hIJ hR g : B →ₐ[A] T) = g.val.comp (IsScalarTower.toAlgHom A B C) :=
  (rfl)

/-- The inverse of `TauCeti.Prism.IsEnvelope.algHomEquiv` sends `f` to an extension of `f`. -/
@[simp]
theorem algHomEquiv_symm_apply_algebraMap (h : IsEnvelope.{u, v, w} J Q)
    (hB : IsDeltaMap p (algebraMap A B)) (hIJ : P.ideal.map (algebraMap A B) ≤ J)
    (hR : P.ideal.map (algebraMap A T) ≤ R.ideal)
    (f : {f : B →ₐ[A] T // IsDeltaMap p (f : B →+* T) ∧ J.map (f : B →+* T) ≤ R.ideal}) (b : B) :
    ((h.algHomEquiv hB hIJ hR).symm f).val (algebraMap B C b) = f.val b := by
  have hf := congrArg Subtype.val ((h.algHomEquiv hB hIJ hR).apply_symm_apply f)
  rw [coe_algHomEquiv_apply] at hf
  exact DFunLike.congr_fun hf b

end OverPrism

section Map

variable {B B' B'' : Type*} {C : Type v} {C' : Type v'} {C'' : Type v''} [CommRing B]
  [CommRing B'] [CommRing B''] [CommRing C] [CommRing C'] [CommRing C''] [DeltaRing p B]
  [DeltaRing p B'] [DeltaRing p B'']
  [DeltaRing p C] [DeltaRing p C'] [DeltaRing p C''] [Algebra B C] [Algebra B' C']
  [Algebra B'' C''] {J : Ideal B} {J' : Ideal B'} {J'' : Ideal B''} {Q : Prism p C}
  {Q' : Prism p C'} {Q'' : Prism p C''}

section

variable (h : IsEnvelope.{_, v, v'} J Q) (hJ : (p : B) ∈ J ⊔ J.map (frobenius p B))
  (h' : IsEnvelope.{_, v', w} J' Q')

/-- **Functoriality of envelopes**: if `p ∈ J + φ(J) B`, the map of prisms from an envelope of
`(B, J)` to an envelope of `(B', J')` induced by a `δ`-map `f : B → B'` with `f(J) ⊆ J'`. -/
noncomputable def map (f : B →+* B') (hf : IsDeltaMap p f) (hfJ : J.map f ≤ J') : Hom Q Q' :=
  h.lift hJ ((algebraMap B' C').comp f) (h'.isDeltaMap.comp hf) <| by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono hfJ).trans h'.map_le

/-- The induced map of envelopes extends `f`. -/
@[simp]
theorem map_comp_algebraMap (f : B →+* B') (hf : IsDeltaMap p f) (hfJ : J.map f ≤ J') :
    (h.map hJ h' f hf hfJ).toRingHom.comp (algebraMap B C) = (algebraMap B' C').comp f :=
  h.lift_comp_algebraMap hJ _ _ _

/-- The induced map of envelopes extends `f`, elementwise. -/
@[simp]
theorem map_algebraMap (f : B →+* B') (hf : IsDeltaMap p f) (hfJ : J.map f ≤ J') (b : B) :
    h.map hJ h' f hf hfJ (algebraMap B C b) = algebraMap B' C' (f b) :=
  RingHom.congr_fun (h.map_comp_algebraMap hJ h' f hf hfJ) b

end

/-- The identity induces the identity. -/
@[simp]
theorem map_id (h : IsEnvelope.{_, v, v} J Q) (hJ : (p : B) ∈ J ⊔ J.map (frobenius p B)) :
    h.map hJ h (RingHom.id B) (isDeltaMap_id p B) (Ideal.map_id J).le = Hom.id Q :=
  h.hom_ext (by rw [map_comp_algebraMap, RingHom.comp_id, Hom.id_toRingHom, RingHom.id_comp])

/-- The map induced by a composite is the composite of the induced maps. The hypotheses `h` and `k`
say that `(C, K)` is an envelope for targets in the universes of `C'` and of `C''`. -/
theorem map_comp (h : IsEnvelope.{_, v, v'} J Q) (k : IsEnvelope.{_, v, v''} J Q)
    (hJ : (p : B) ∈ J ⊔ J.map (frobenius p B)) (h' : IsEnvelope.{_, v', v''} J' Q')
    (h'' : IsEnvelope.{_, v'', w} J'' Q'')
    {f : B →+* B'} (hf : IsDeltaMap p f) (hfJ : J.map f ≤ J') {g : B' →+* B''}
    (hg : IsDeltaMap p g) (hgJ : J'.map g ≤ J'') :
    (h'.map (sup_le_sup hfJ (Ideal.map_mono hfJ) (hf.natCast_mem_map_sup hJ)) h'' g hg
        hgJ).comp (h.map hJ h' f hf hfJ) =
      k.map hJ h'' (g.comp f) (hg.comp hf)
        (by rw [← Ideal.map_map]; exact (Ideal.map_mono hfJ).trans hgJ) :=
  k.hom_ext (by
    rw [Hom.comp_toRingHom, RingHom.comp_assoc, map_comp_algebraMap, ← RingHom.comp_assoc,
      map_comp_algebraMap, map_comp_algebraMap, RingHom.comp_assoc])

variable [Algebra B C']

/-- The `δ`-map over `B` between two envelopes of `(B, J)`. -/
private noncomputable def toAlgHom (h : IsEnvelope.{_, v, v'} J Q)
    (h' : IsEnvelope.{_, v', w} J Q') : C →ₐ[B] C' :=
  { (h.existsUnique Q' h'.isDeltaMap h'.map_le).choose with
    commutes' := RingHom.congr_fun
      (h.existsUnique Q' h'.isDeltaMap h'.map_le).choose_spec.1.2 }

private theorem isDeltaMap_toAlgHom (h : IsEnvelope.{_, v, v'} J Q)
    (h' : IsEnvelope.{_, v', w} J Q') : IsDeltaMap p (h.toAlgHom h' : C →+* C') :=
  (h.existsUnique Q' h'.isDeltaMap h'.map_le).choose_spec.1.1

variable (h : IsEnvelope.{_, v, max v v'} J Q) (h' : IsEnvelope.{_, v', max v v'} J Q')

private theorem toAlgHom_comp_toAlgHom :
    (h'.of_max.{_, v', v, v'}.toAlgHom h).comp (h.of_max.{_, v, v', v}.toAlgHom h') =
      AlgHom.id B C :=
  AlgHom.toRingHom_injective <|
    (h.of_max.{_, v, v, v'}.existsUnique Q h.isDeltaMap h.map_le).unique
      ⟨(h'.of_max.{_, v', v, v'}.isDeltaMap_toAlgHom h).comp
        (h.of_max.{_, v, v', v}.isDeltaMap_toAlgHom h'), AlgHom.comp_algebraMap _⟩
      ⟨isDeltaMap_id p C, RingHom.id_comp _⟩

/-- **Uniqueness of envelopes**: the isomorphism over `B` between two envelopes of `(B, J)`. The
envelopes may lie in different universes `v` and `v'`; each is required to be universal for targets
in `max v v'`. It is not enough that each is universal for targets in the universe of the other: for
a perfect field `k` of characteristic `p` that embeds in no ring of the universe `v`, both `ℤ_p` and
`ℤ_p × W(k)`, with the ideals generated by `p`, are envelopes of `(ℤ_p, (p))` for targets in `v`. -/
noncomputable def algEquiv : C ≃ₐ[B] C' :=
  .ofAlgHom (h.of_max.{_, v, v', v}.toAlgHom h') (h'.of_max.{_, v', v, v'}.toAlgHom h)
    (h'.toAlgHom_comp_toAlgHom h) (h.toAlgHom_comp_toAlgHom h')

private theorem coe_algEquiv :
    (h.algEquiv h' : C →+* C') = (h.of_max.{_, v, v', v}.toAlgHom h' : C →+* C') :=
  RingHom.ext <| AlgEquiv.ofAlgHom_apply _ _ _ _

/-- The isomorphism between two envelopes is a `δ`-map. -/
theorem isDeltaMap_algEquiv : IsDeltaMap p (h.algEquiv h' : C →+* C') := by
  rw [coe_algEquiv]
  exact h.of_max.{_, v, v', v}.isDeltaMap_toAlgHom h'

/-- The inverse of the isomorphism between two envelopes is the isomorphism in the other
direction. -/
@[simp]
theorem algEquiv_symm : (h.algEquiv h').symm = h'.algEquiv h :=
  AlgEquiv.ofAlgHom_symm _ _ _ _

/-- If `p ∈ J + φ(J) B`, the isomorphism between two envelopes of `(B, J)` identifies their
ideals. -/
theorem ideal_map_algEquiv (hJ : (p : B) ∈ J ⊔ J.map (frobenius p B)) :
    Q.ideal.map (h.algEquiv h' : C →+* C') = Q'.ideal := by
  rw [h.ideal_eq_map_algebraMap hJ, h'.ideal_eq_map_algebraMap hJ]
  exact Ideal.map_map_algebraMap (h.algEquiv h') J

end Map

/-- An envelope of `(B, B)` is the zero ring: the ideal of a prism lies in the Jacobson radical. -/
theorem subsingleton_of_top {B : Type u} {C : Type v} [CommRing B] [CommRing C] [DeltaRing p B]
    [DeltaRing p C] [Algebra B C] {Q : Prism p C} (h : IsEnvelope.{u, v, w} (⊤ : Ideal B) Q) :
    Subsingleton C := by
  have : Subsingleton (C ⧸ Q.ideal) := Ideal.Quotient.subsingleton_iff.2 <| top_le_iff.1 <| by
    simpa only [Ideal.map_top] using h.map_le
  exact Ideal.subsingleton_of_le_jacobson Q.ideal_le_jacobson

end IsEnvelope

section Existence

variable {B : Type u} [CommRing B] [DeltaRing p B] {d : B} (hd : IsDistinguished p d) (J : Ideal B)

variable (p d) in
/-- The underlying ring of the envelope of `(B, J)`, for a distinguished element `d` of `J`: the
universal `δ`-algebra over `B` that is derived `(p, d)`-complete, has no `d`-torsion, and in which
`d` divides every element of `J`. -/
abbrev Envelope : Type u :=
  CompleteEnvelope p (Ideal.span {(p : B)} ⊔ Ideal.span {d}) d J

/-- **The general envelope** of a pair `(B, J)`, for a distinguished element `d` of `J`: the prism
`(C, (d))` on `TauCeti.Prism.Envelope p d J`. See `TauCeti.Prism.isEnvelope_envelope`. -/
noncomputable def envelope : Prism p (Envelope p d J) :=
  ofIsDistinguished (d := algebraMap B (Envelope p d J) d)
    (isLeftRegular_iff_isRegular.1 (isLeftRegular_iff_right_eq_zero_of_mul.2 fun _ hx ↦
      CompleteEnvelope.eq_zero_of_algebraMap_mul_eq_zero hx))
    (hd.map CompleteEnvelope.isDeltaMap_algebraMap) (by
      have h := (isDerivedComplete_span_natCast_sup_map_iff (S := Envelope p d J)
        (M' := Envelope p d J) (I := Ideal.span {d}) p).2 CompleteEnvelope.isDerivedComplete
      rwa [Ideal.map_span, Set.image_singleton] at h)

/-- The ideal of the general envelope is generated by `d`. -/
@[simp]
theorem envelope_ideal :
    (envelope hd J).ideal = Ideal.span {algebraMap B (Envelope p d J) d} :=
  ofIsDistinguished_ideal _ _ _

variable {J}

/-- **Existence of general envelopes.** Let `J` be an ideal of a `δ`-ring `B` containing a
distinguished element `d`. Then `(B, J)` has an envelope, for targets in every universe. Nothing
else is required of `B`, `J` or the target prisms. -/
theorem isEnvelope_envelope (hdJ : d ∈ J) : IsEnvelope.{u, u, w} J (envelope hd J) where
  isDeltaMap := CompleteEnvelope.isDeltaMap_algebraMap
  map_le := Ideal.map_le_iff_le_comap.2 fun _ hj ↦ by
    rw [Ideal.mem_comap, envelope_ideal, Ideal.mem_span_singleton]
    exact CompleteEnvelope.algebraMap_dvd hj
  existsUnique {T} _ _ R f hf hfJ := by
    let _ : Algebra B T := f.toAlgebra
    -- By rigidity the ideal of the target is `(f d)`.
    have hdR : (Ideal.span {d}).map f = R.ideal :=
      map_eq_ideal_of_natCast_mem_sup
        (hd.natCast_mem_sup_map_frobenius (Ideal.mem_span_singleton_self d)) R hf
        ((Ideal.map_mono ((Ideal.span_singleton_le_iff_mem J).2 hdJ)).trans hfJ)
    have hT : IsDerivedComplete (Ideal.span {(p : B)} ⊔ Ideal.span {d}) T := by
      rw [← isDerivedComplete_span_natCast_sup_map_iff (S := T), RingHom.algebraMap_toAlgebra, hdR]
      exact R.isDerivedComplete
    rw [Ideal.map_span, Set.image_singleton] at hdR
    have hreg (x : T) (hx : f d * x = 0) : x = 0 :=
      (Orientation.isRegular ⟨f d, hdR.symm⟩).left (hx.trans (mul_zero _).symm)
    have hdiv (j : B) (hj : j ∈ J) : f d ∣ f j :=
      Ideal.mem_span_singleton.1 (hdR ▸ hfJ (Ideal.mem_map_of_mem f hj))
    refine ⟨CompleteEnvelope.lift hT hreg hdiv hf,
      ⟨CompleteEnvelope.isDeltaMap_lift hT hreg hdiv hf, AlgHom.comp_algebraMap _⟩, ?_⟩
    rintro g ⟨hg, hgf⟩
    exact congrArg AlgHom.toRingHom (CompleteEnvelope.algHom_ext
      (fun _ hk ↦ (hT.bijective hk).injective) hreg
      (g := { g with commutes' := RingHom.congr_fun hgf }) hg
      (CompleteEnvelope.isDeltaMap_lift hT hreg hdiv hf))

/-- **Independence of the generator.** The envelopes of `(B, J)` constructed from two distinguished
elements of `J` are canonically isomorphic. The isomorphism is a `δ`-map
(`TauCeti.Prism.isDeltaMap_envelopeEquiv`) and identifies the ideals of the two envelopes
(`TauCeti.Prism.ideal_map_envelopeEquiv`). -/
noncomputable def envelopeEquiv {d' : B} (hd' : IsDistinguished p d') (hdJ : d ∈ J)
    (hdJ' : d' ∈ J) : Envelope p d J ≃ₐ[B] Envelope p d' J :=
  (isEnvelope_envelope hd hdJ).algEquiv (isEnvelope_envelope hd' hdJ')

/-- The inverse of the isomorphism between the envelopes for two distinguished elements of `J` is
the isomorphism with the two elements exchanged. -/
@[simp]
theorem envelopeEquiv_symm {d' : B} (hd' : IsDistinguished p d') (hdJ : d ∈ J) (hdJ' : d' ∈ J) :
    (envelopeEquiv hd hd' hdJ hdJ').symm = envelopeEquiv hd' hd hdJ' hdJ :=
  (isEnvelope_envelope hd hdJ).algEquiv_symm (isEnvelope_envelope hd' hdJ')

/-- The isomorphism between the envelopes for two distinguished elements of `J` is a `δ`-map. -/
theorem isDeltaMap_envelopeEquiv {d' : B} (hd' : IsDistinguished p d') (hdJ : d ∈ J)
    (hdJ' : d' ∈ J) :
    IsDeltaMap p (envelopeEquiv hd hd' hdJ hdJ' : Envelope p d J →+* Envelope p d' J) :=
  (isEnvelope_envelope hd hdJ).isDeltaMap_algEquiv (isEnvelope_envelope hd' hdJ')

/-- The isomorphism between the envelopes for two distinguished elements of `J` carries the ideal
of the first envelope onto the ideal of the second. -/
theorem ideal_map_envelopeEquiv {d' : B} (hd' : IsDistinguished p d') (hdJ : d ∈ J)
    (hdJ' : d' ∈ J) :
    (envelope hd J).ideal.map
        (envelopeEquiv hd hd' hdJ hdJ' : Envelope p d J →+* Envelope p d' J) =
      (envelope hd' J).ideal :=
  (isEnvelope_envelope hd hdJ).ideal_map_algEquiv (isEnvelope_envelope hd' hdJ')
    (hd.natCast_mem_sup_map_frobenius hdJ)

/-- **General envelopes over an orientable prism.** Let `(A, I)` be an orientable prism, `B` a
`δ`-algebra over `A` and `J` an ideal of `B` containing `I B`. Then `(B, J)` has an envelope, and
its ideal is the extension of `I`. The prism `(A, I)` need not be bounded. -/
theorem IsOrientable.exists_isEnvelope {A : Type*} [CommRing A] [DeltaRing p A] {P : Prism p A}
    (hP : P.IsOrientable) [Algebra A B] (hB : IsDeltaMap p (algebraMap A B))
    (hIJ : P.ideal.map (algebraMap A B) ≤ J) :
    ∃ (C : Type u) (_ : CommRing C) (_ : DeltaRing p C) (_ : Algebra B C) (Q : Prism p C),
      IsEnvelope.{u, u, w} J Q ∧
        Q.ideal = P.ideal.map ((algebraMap B C).comp (algebraMap A B)) := by
  obtain ⟨d⟩ := hP.nonempty_orientation
  have h := isEnvelope_envelope.{u, w} (d.isDistinguished.map hB)
    (hIJ (Ideal.mem_map_of_mem _ d.gen_mem))
  exact ⟨_, _, _, _, _, h, by rw [envelope_ideal, d.ideal_eq, Ideal.map_span, Set.image_singleton,
    RingHom.comp_apply]⟩

end Existence

end Prism

end TauCeti
