/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct.InlConjClasses
public import TauCeti.RepresentationTheory.Langlands.LGroup.BaseChange

/-!
# Conjugacy classes in the L-group

Let a group `W` act on an affine group `G`. Elements of the L-group `G(K) ⋊ W` are usually
considered up to conjugation by `G(K)`, not by the whole L-group. This file defines the set of these
classes and the semisimple classes among them. The component in `W` of a class is
`SemidirectProduct.InlConjClasses.right`, and the classes over a fixed `w` are the twisted conjugacy
classes in `G(K)` of the automorphism given by `w`
(`SemidirectProduct.InlConjClasses.twistedConjClassesEquiv`).

Let `G` be the complex dual group of an unramified reductive group over a nonarchimedean local
field, and let `W` be the quotient of the Weil group by the inertia group. The parameter of a
spherical representation is a semisimple class over a Frobenius element of `W`. Semisimplicity of
such a class can be tested on a lift to the Weil group. This is the case `φ = 𝟙 H` of
`TauCeti.Langlands.LGroup.ConjClass.isSemisimple_map_iff_of_surjective`.

The homomorphisms of L-groups given by equivariant homomorphisms of affine groups, by restriction
along `W → W'`, by change of coefficients and by base change map `G(K)` to the points of the affine
group of the target. So they induce maps on classes, by `SemidirectProduct.InlConjClasses.map`. This
file shows that these maps preserve semisimple classes if `K` is perfect and, for base change, also
`k` is perfect and `G` is of finite type. For equivariant homomorphisms and restriction along
`f : W → W'`, the automorphism by which `f w` acts on the target must have order nonzero in `K`,
where `w` is the component of the class. This is automatic in characteristic zero.

## Main definitions

* `TauCeti.Langlands.LGroup.ConjClass σ K`: the classes of the L-group under conjugation by `G(K)`.
* `TauCeti.Langlands.LGroup.ConjClass.congr`: isomorphic actions have the same classes.
* `TauCeti.Langlands.LGroup.ConjClass.IsSemisimple`: semisimple classes.

## Main results

* `TauCeti.Langlands.LGroup.ConjClass.IsSemisimple.map`,
  `TauCeti.Langlands.LGroup.ConjClass.IsSemisimple.mapValue` and
  `TauCeti.Langlands.LGroup.ConjClass.IsSemisimple.baseChange`: the induced maps preserve semisimple
  classes, under the conditions above.
* `TauCeti.Langlands.LGroup.ConjClass.isSemisimple_map_iff_of_surjective`: under the same conditions
  closed immersions and restriction along `W → W'` detect semisimple classes.
* `TauCeti.Langlands.LGroup.ConjClass.isSemisimple_congr_iff`: isomorphic actions have the same
  semisimple classes.

## References

* A. Borel, *Automorphic L-functions*, §§6 and 8.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup

universe u

/-- **Conjugacy classes in the L-group** `G(K) ⋊ W` under conjugation by `G(K)`. -/
abbrev ConjClass {k : Type*} [CommRing k] {H : _root_.CommHopfAlgCat k} {W : Type*} [Group W]
    (σ : W →* Aut H) (K : Type*) [CommRing K] [Algebra k K] : Type _ :=
  InlConjClasses (pointsAction σ K)

namespace ConjClass

section Congr

variable {k : Type u} [CommRing k] {H H' : _root_.CommHopfAlgCat.{u} k} {W W' : Type*} [Group W]
  [Group W'] {σ : W →* Aut H} {σ' : W' →* Aut H'} (e : H ≅ H') (f : W ≃* W')
  (h : ∀ w, (σ w).asIso.hom ≫ e.hom = e.hom ≫ (σ' (f w)).asIso.hom)
  (K : Type*) [CommRing K] [Algebra k K]

/-- **Isomorphic actions have the same conjugacy classes.** This is the bijection of conjugacy
classes induced by the isomorphism `TauCeti.Langlands.LGroup.congr` of L-groups. -/
noncomputable def congr : ConjClass σ K ≃ ConjClass σ' K :=
  InlConjClasses.congr (LGroup.congr e f h K) (fun _ ↦ by simp) fun _ ↦ by simp

@[simp]
theorem congr_mk (x : LGroup σ K) :
    ConjClass.congr e f h K (.mk x) = .mk (LGroup.congr e f h K x) :=
  InlConjClasses.congr_mk ..

/-- The bijection of conjugacy classes is the map on classes induced by the homomorphism of L-groups
for the inverse of `e` and `f`. So `TauCeti.Langlands.LGroup.ConjClass.IsSemisimple.map` and
`TauCeti.Langlands.LGroup.ConjClass.isSemisimple_map_iff_of_surjective` apply to it. -/
theorem congr_apply (c : ConjClass σ K) :
    ConjClass.congr e f h K c = InlConjClasses.map
      (LGroup.map e.inv f (fun w ↦ by exact (CommSq.mk (h w).symm).horiz_inv.w.symm) K)
      (fun _ ↦ by simp) c := by
  induction c using InlConjClasses.ind with | h x =>
  rw [InlConjClasses.map_mk, ← LGroup.congr_apply, congr_mk]

@[simp]
theorem right_congr (c : ConjClass σ K) : (ConjClass.congr e f h K c).right = f c.right := by
  induction c using InlConjClasses.ind with | h x => simp

@[simp]
theorem congr_symm_mk (x : LGroup σ' K) :
    (ConjClass.congr e f h K).symm (.mk x) = .mk ((LGroup.congr e f h K).symm x) :=
  InlConjClasses.congr_symm_mk ..

@[simp]
theorem right_congr_symm (c : ConjClass σ' K) :
    ((ConjClass.congr e f h K).symm c).right = f.symm c.right := by
  induction c using InlConjClasses.ind with | h x => simp

/-- The inverse of the bijection is the bijection for the inverses. This is not a simp lemma,
because it would prevent the cancellation of the bijection with its inverse. -/
theorem congr_symm : (ConjClass.congr e f h K).symm = ConjClass.congr e.symm f.symm (fun w ↦ by
    simpa using (CommSq.mk (h (f.symm w)).symm).horiz_inv.w.symm) K :=
  Equiv.ext fun c ↦ by
    induction c using InlConjClasses.ind with
    | h x => rw [congr_symm_mk, congr_mk, LGroup.congr_symm]

/-- The identities of `G` and `W` induce the identity on conjugacy classes. -/
@[simp]
theorem congr_refl :
    ConjClass.congr (Iso.refl H) (.refl W) (fun _ ↦ by simp) K = .refl (ConjClass σ K) :=
  Equiv.ext fun c ↦ by
    induction c using InlConjClasses.ind with
    | h x => rw [congr_mk, LGroup.congr_refl, MulEquiv.refl_apply, Equiv.refl_apply]

/-- The bijection of conjugacy classes induced by a composite is the composite of the induced
bijections. -/
@[simp]
theorem congr_trans {H'' : _root_.CommHopfAlgCat.{u} k} {W'' : Type*} [Group W'']
    {σ'' : W'' →* Aut H''} (e' : H' ≅ H'') (f' : W' ≃* W'')
    (h' : ∀ w, (σ' w).asIso.hom ≫ e'.hom = e'.hom ≫ (σ'' (f' w)).asIso.hom) :
    (ConjClass.congr e f h K).trans (ConjClass.congr e' f' h' K) =
      ConjClass.congr (e ≪≫ e') (f.trans f') (fun w ↦ by simp [reassoc_of% (h w), h']) K :=
  Equiv.ext fun c ↦ by
    induction c using InlConjClasses.ind with
    | h x => rw [Equiv.trans_apply, congr_mk, congr_mk, congr_mk, ← LGroup.congr_trans e f h K,
        MulEquiv.trans_apply]

end Congr

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type*} [Group W]
  {σ : W →* Aut H} [Finite σ.range] {K : Type u} [Field K] [Algebra k K]

/-- A conjugacy class in the L-group is **semisimple** if its elements are. -/
def IsSemisimple : ConjClass σ K → Prop :=
  InlConjClasses.lift LGroup.IsSemisimple fun _ _ ↦ propext (isSemisimple_conj_iff ..)

@[simp]
theorem isSemisimple_mk {x : LGroup σ K} :
    ConjClass.IsSemisimple (.mk x) ↔ LGroup.IsSemisimple x :=
  (InlConjClasses.lift_mk ..).to_iff

/-- If a class over `w` is semisimple, then `w` acts on `G` with order nonzero in `K`. -/
theorem IsSemisimple.natCast_orderOf_apply_right_ne_zero {c : ConjClass σ K}
    (hc : c.IsSemisimple) : (orderOf (σ c.right) : K) ≠ 0 := by
  induction c using InlConjClasses.ind with | h x =>
  rw [InlConjClasses.right_mk]
  exact (isSemisimple_mk.mp hc).natCast_orderOf_apply_right_ne_zero

section Map

variable [PerfectField K] {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W']
  {σ' : W' →* Aut H'} [Finite σ'.range] {φ : H' ⟶ H} {f : W →* W'}
  (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)

/-- **Homomorphisms of L-groups preserve semisimple classes**, if `K` is perfect. The order of the
automorphism by which `f w` acts on the target is assumed to be nonzero in `K`, where `w` is the
component of the class. This is automatic in characteristic zero. -/
theorem IsSemisimple.map {c : ConjClass σ K} (hc : c.IsSemisimple)
    (hσ' : (orderOf (σ' (f c.right)) : K) ≠ 0) :
    ConjClass.IsSemisimple (InlConjClasses.map (LGroup.map φ f h K) (fun _ ↦ by simp) c) := by
  induction c using InlConjClasses.ind with | h x =>
  rw [InlConjClasses.right_mk] at hσ'
  rw [InlConjClasses.map_mk, isSemisimple_mk]
  exact (isSemisimple_mk.mp hc).map h hσ'

/-- **Closed immersions detect semisimple classes**, if `K` is perfect and the automorphism by which
`f w` acts on the target has order nonzero in `K`, where `w` is the component of the class. For the
identity of `G` this says that a class is semisimple exactly when its image under restriction along
`f : W → W'` is, for example under passage to a quotient of `W` through which the action factors. -/
theorem isSemisimple_map_iff_of_surjective (hφ : Function.Surjective φ.hom) {c : ConjClass σ K}
    (hσ' : (orderOf (σ' (f c.right)) : K) ≠ 0) :
    ConjClass.IsSemisimple (InlConjClasses.map (LGroup.map φ f h K) (fun _ ↦ by simp) c) ↔
      c.IsSemisimple := by
  induction c using InlConjClasses.ind with | h x =>
  rw [InlConjClasses.right_mk] at hσ'
  rw [InlConjClasses.map_mk, isSemisimple_mk, isSemisimple_mk,
    LGroup.isSemisimple_map_iff_of_surjective h hφ hσ']

end Map

/-- **Isomorphic actions have the same semisimple classes**, if the field `K` is perfect. -/
@[simp]
theorem isSemisimple_congr_iff [PerfectField K] {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*}
    [Group W'] {σ' : W' →* Aut H'} [Finite σ'.range] (e : H ≅ H') (f : W ≃* W')
    (h : ∀ w, (σ w).asIso.hom ≫ e.hom = e.hom ≫ (σ' (f w)).asIso.hom) {c : ConjClass σ K} :
    (ConjClass.congr e f h K c).IsSemisimple ↔ c.IsSemisimple := by
  have hσ : orderOf (σ' (f c.right)) = orderOf (σ c.right) := by
    rw [← e.conjAut.orderOf_eq]
    congr 1
    ext : 2
    simpa [Iso.conj_apply_asHom] using (Iso.eq_inv_comp e).2 (h c.right).symm
  have key (hn : (orderOf (σ' (f c.right)) : K) ≠ 0) :
      (ConjClass.congr e f h K c).IsSemisimple ↔ c.IsSemisimple := by
    rw [congr_apply]
    exact isSemisimple_map_iff_of_surjective (f := (f : W →* W')) _ (fun x ↦ ⟨e.hom.hom x,
      DFunLike.congr_fun (congrArg _root_.CommHopfAlgCat.Hom.hom e.hom_inv_id) x⟩) hn
  -- Each side implies that the order of the automorphism by which `w` acts is nonzero in `K`.
  refine ⟨fun hc ↦ (key ?_).1 hc, fun hc ↦ (key ?_).2 hc⟩
  · simpa using hc.natCast_orderOf_apply_right_ne_zero
  · simpa [hσ] using hc.natCast_orderOf_apply_right_ne_zero

/-- **Change of coefficients preserves semisimple classes**, if the field `K` is perfect. -/
theorem IsSemisimple.mapValue [PerfectField K] {L : Type u} [Field L] [Algebra k L]
    {c : ConjClass σ K} (hc : c.IsSemisimple) (f : K →ₐ[k] L) :
    ConjClass.IsSemisimple (InlConjClasses.map (LGroup.mapValue σ f) (fun _ ↦ by simp) c) := by
  induction c using InlConjClasses.ind with | h x =>
  rw [InlConjClasses.map_mk, isSemisimple_mk]
  exact (isSemisimple_mk.mp hc).mapValue f

/-- **Base change preserves semisimple classes**, if `G` is of finite type and the fields `k` and
`K` are perfect. -/
theorem IsSemisimple.baseChange [Algebra.FiniteType k H] [PerfectField k] [PerfectField K]
    {c : ConjClass σ k} (hc : c.IsSemisimple) :
    ConjClass.IsSemisimple (InlConjClasses.map (LGroup.baseChange σ K)
      (fun _ ↦ by rw [baseChange_right, right_inl]) c) := by
  induction c using InlConjClasses.ind with | h x =>
  rw [InlConjClasses.map_mk, isSemisimple_mk]
  exact (isSemisimple_mk.mp hc).baseChange

end ConjClass

end TauCeti.Langlands.LGroup
