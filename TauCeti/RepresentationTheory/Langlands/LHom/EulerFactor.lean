/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.EulerFactor.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Basic
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakTransfer.Basic

/-!
# L-homomorphisms and Euler factors

Let `φ` be an L-homomorphism and `r` a representation of the L-group of its target. The Euler factor
of `r` at the image of a conjugacy class `c` under `φ` is the Euler factor of `r ∘ φ` at `c`. In the
principle of functoriality this is the identity `L(s, Π, r) = L(s, π, r ∘ φ)` between the local
L-factors of a representation `π` and its transfer `Π` at the places where both are unramified.

For general linear groups over a number field this file proves the identity for weak lifts at almost
all places (`TauCeti.Langlands.LHom.IsWeakLift.eventually_eulerPolynomial_eq`). Conversely, along an
admissible L-homomorphism `φ` to the L-group of `GL_m` the Euler factors of the standard
representation characterize weak lifts: `P` is a weak lift of `π` exactly if `L(s, P_v)` is
`L(s, π_v, φ)` at almost all places `v`
(`TauCeti.Langlands.LHom.isWeakLift_iff_eulerFactor_eq`).

## Main results

* `TauCeti.Langlands.LHom.eulerPolynomial_mapConjClass` and
  `TauCeti.Langlands.LHom.eulerFactor_mapConjClass`: Euler factors and the map on conjugacy classes
  induced by an L-homomorphism.
* `TauCeti.Langlands.LHom.IsLocalTransfer.eulerPolynomial_eq`: the local factors of a transfer of
  spherical classes at a place.
* `TauCeti.Langlands.LHom.IsWeakLift.eventually_eulerPolynomial_eq`: the local factors of a weak
  lift.
* `TauCeti.Langlands.LHom.isWeakLift_iff_eulerFactor_eq`: weak lifts are characterized by the Euler
  factors of the standard representation.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§13 and 15.1.
* J. Arthur, *The principle of functoriality*, Bull. Amer. Math. Soc. 40 (2003), §4.
-/

public section

noncomputable section

open CategoryTheory Filter IsDedekindDomain Matrix SemidirectProduct
open TauCeti.CommHopfAlgCat
open TauCeti.GeneralLinear (coordinateHopfAlgebra pointsMulEquiv)

namespace TauCeti.Langlands.LHom

open LGroup.ConjClass (eulerFactor eulerPolynomial)

universe u

section ConjClass

variable {E : Type u} [CommRing E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {τ : W →* Aut B}

/-- **Euler polynomials and L-homomorphisms**: the Euler polynomial of `r` at the image of `c` under
`φ` is the Euler polynomial of `r ∘ φ` at `c`. -/
@[simp]
theorem eulerPolynomial_mapConjClass {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (φ : LHom σ τ) (r : Representation R (LGroup τ E) V)
    (c : LGroup.ConjClass σ E) :
    eulerPolynomial r (φ.mapConjClass c) =
      eulerPolynomial (r.comp φ.pointHom.toMonoidHom) c := by
  induction c using InlConjClasses.ind with | h x => simp

/-- **Euler factors and L-homomorphisms**: `L(s, φ(c), r) = L(s, c, r ∘ φ)`. -/
@[simp]
theorem eulerFactor_mapConjClass {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (φ : LHom σ τ) (r : Representation ℂ (LGroup τ E) V) (c : LGroup.ConjClass σ E) (q : ℕ)
    (s : ℂ) :
    eulerFactor r (φ.mapConjClass c) q s =
      eulerFactor (r.comp φ.pointHom.toMonoidHom) c q s := by
  rw [LGroup.ConjClass.eulerFactor_def, LGroup.ConjClass.eulerFactor_def,
    eulerPolynomial_mapConjClass]

/-- **Transfer at a place preserves local L-factors.** Let the set `d` of local classes of the
target be a transfer along `φ` of the set `c` of local classes of the source, and let `d` have at
most one element, as for the parameters of a spherical representation. Then the Euler polynomial of
`r` at the class in `d` is the Euler polynomial of `r ∘ φ` at any class in `c`, where `φ` stands for
the L-homomorphism that it induces at the place. -/
theorem IsLocalTransfer.eulerPolynomial_eq {W' : Type*} [Group W'] [TopologicalSpace W']
    {ι : W' →ₜ* W} {I : Subgroup W'} [I.Normal] {φ : LHom σ τ}
    {c : LGroup.LocalClasses σ (ι : W' →* W) I E} {d : LGroup.LocalClasses τ (ι : W' →* W) I E}
    (h : φ.IsLocalTransfer ι I c d) {hσ : I ≤ (σ.comp (ι : W' →* W)).ker}
    {hτ : I ≤ (τ.comp (ι : W' →* W)).ker} (hd : (d hτ).Subsingleton) {x y} (hx : x ∈ c hσ)
    (hy : y ∈ d hτ) {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
    [Module.Finite R V]
    (r : Representation R (LGroup (LGroup.unramifiedAction τ (ι : W' →* W) I hτ) E) V) :
    eulerPolynomial r y = eulerPolynomial
      (r.comp (φ.atPlace hσ hτ h.le_ker_comap_cocycle).pointHom.toMonoidHom) x := by
  obtain ⟨_, _, _, _, hm⟩ := isLocalTransfer_iff_exists.1 h
  rw [hd hy (hm hx)]
  exact eulerPolynomial_mapConjClass _ r x

end ConjClass

section WeakLift

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F]
  {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {m n : ℕ}
  {W : Type*} [Group W] [TopologicalSpace W]
  {φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (1 : W →* Aut (coordinateHopfAlgebra ℂ m))}
  {Φ : HeightOneSpectrum O → Set W}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'}

/-- **The local factors of a weak lift.** Let `P` be a weak lift of `π` along `φ`, and let `r` be a
representation of the L-group of `GL_m`. At almost all places `v`, for all Satake parameters `t` of
`π` and `t'` of `P` and every Frobenius element `w` at `v`, the Euler polynomial of `r` at the class
of `(t', w)` is the Euler polynomial of `r ∘ φ` at the class of `(t, w)`. So the local L-factors
`L(s, P_v, r)` and `L(s, π_v, r ∘ φ)` agree. -/
theorem IsWeakLift.eventually_eulerPolynomial_eq (h : φ.IsWeakLift Φ π P) {R U : Type*}
    [CommRing R] [AddCommGroup U] [Module R U] [Module.Free R U] [Module.Finite R U]
    (r : Representation R (LGroup (1 : W →* Aut (coordinateHopfAlgebra ℂ m)) ℂ) U) :
    ∀ᶠ v in cofinite, ∀ t t', π.HasSatakeParameterAt v t → P.HasSatakeParameterAt v t' →
      ∀ w ∈ Φ v, eulerPolynomial r (.mk ⟨(pointsMulEquiv m).symm t', w⟩) =
        eulerPolynomial (r.comp φ.pointHom.toMonoidHom) (.mk ⟨(pointsMulEquiv n).symm t, w⟩) := by
  filter_upwards [(isWeakLift_iff_forall.1 h).2] with v h t t' ht ht' w hw
  refine .trans (congrArg _ ?_) (eulerPolynomial_mapConjClass φ r _)
  rw [mapConjClass_mk, pointHom_mk_pointsMulEquiv_symm,
    InlConjClasses.mk_eq_mk_iff_isConj (by simp [pointsAction_one])]
  exact (pointsMulEquiv m).symm.toMonoidHom.map_isConj (ht'.isConj (h t ht w hw))

/-- **Weak lifts are characterized by local L-factors.** Along an admissible L-homomorphism `φ`, the
representation `P` of `GL_m(𝔸ᶠ)` is a weak lift of `π` exactly if, at almost all places `v`, there
is a Satake parameter `t` of `π` such that, for every Frobenius element `w` at `v`, some Satake
parameter `t'` of `P` has the Euler factor `L(s, t') = L(s, t, φ)`. Here the left side is the Euler
factor of the standard representation of `GL_m` at the class of `(t', w)`, and the right side is
that of its composite with `φ` at the class of `(t, w)`. -/
theorem isWeakLift_iff_eulerFactor_eq (hφ : φ.IsAdmissible) :
    φ.IsWeakLift Φ π P ↔ ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t ∧
      ∀ w ∈ Φ v, ∃ t', P.HasSatakeParameterAt v t' ∧
        eulerFactor ((stdRep ℂ m).comp (LGroup.toGeneralLinear (R := ℂ) (W := W) (σ := 1) rfl))
            (.mk ⟨(pointsMulEquiv m).symm t', w⟩) (Ideal.absNorm v.asIdeal) =
          eulerFactor (((stdRep ℂ m).comp (LGroup.toGeneralLinear rfl)).comp
            φ.pointHom.toMonoidHom) (.mk ⟨(pointsMulEquiv n).symm t, w⟩)
              (Ideal.absNorm v.asIdeal) := by
  rw [isWeakLift_iff_charpoly_eq hφ]
  refine eventually_congr <| .of_forall fun v ↦ exists_congr fun t ↦ and_congr_right fun _ ↦
    forall₂_congr fun w _ ↦ exists_congr fun t' ↦ and_congr_right fun _ ↦ ?_
  have h := eulerPolynomial_mapConjClass φ
    ((stdRep ℂ m).comp (LGroup.toGeneralLinear (R := ℂ) (W := W) (σ := 1) rfl))
      (.mk ⟨(pointsMulEquiv n).symm t, w⟩)
  rw [mapConjClass_mk, pointHom_mk_pointsMulEquiv_symm] at h
  rw [LGroup.ConjClass.eulerFactor_eq_iff (Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top)]
  refine .trans ?_ (Eq.congr_right h)
  rw [LGroup.ConjClass.eulerPolynomial_stdRep_mk, LGroup.ConjClass.eulerPolynomial_stdRep_mk,
    charpolyRev_eq_charpolyRev_iff rfl, LGroup.toGeneralLinear_apply, LGroup.toGeneralLinear_apply,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

end WeakLift

end TauCeti.Langlands.LHom
