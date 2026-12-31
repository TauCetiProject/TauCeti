/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.Etale.Descent
public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

import TauCeti.RingTheory.Spectrum.Prime.Rank.BaseChange

/-!
# Finite étale algebras under faithfully flat base change

For a pushout square of commutative rings `S' = R' ⊗[R] S` in which `R'` is faithfully flat over
`R`, the algebra `S` is finite étale over `R` if and only if `S'` is finite étale over `R'`. One
direction is stability of finite and étale ring maps under base change; the other is their
descent along faithfully flat ring maps, `RingHom.Finite.codescendsAlong_faithfullyFlat` and
`RingHom.Etale.codescendsAlong_faithfullyFlat`. Thus finite étaleness of an algebra may be checked
after a faithfully flat extension of the base, for instance after completing a Noetherian local
ring.

Split algebras descend together with their rank: if `T ⊗[R] S ≃ₐ[T] (ι → T)` for a faithfully flat
`R`-algebra `T`, then `S` is a finite étale `R`-algebra of constant rank `Nat.card ι`. Étaleness and
finiteness descend by `Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat` and
`Module.Finite.of_finite_tensorProduct_of_faithfullyFlat`. The rank descends because every prime
of `R` lies under a prime of `T`, where the rank of `S` is that of `ι → T`. This is the converse
of `TauCeti.Algebra.exists_faithfullyFlat_etale_algEquiv_pi`, which splits a finite étale algebra
of constant rank after a faithfully flat finite étale extension.

## Main results

* `CommRingCat.finite_and_etale_iff_of_isPushout_of_faithfullyFlat`: across a pushout square in
  `CommRingCat` whose base extension is faithfully flat, a ring map is finite étale if and only if
  its base change is.
* `TauCeti.Algebra.etale_and_finite_and_rankAtStalk_eq_of_algEquiv_pi`: an algebra that becomes
  isomorphic to `ι → T` after a faithfully flat base change `R → T` is finite étale of constant
  rank `Nat.card ι`.
-/

public section

universe u

namespace CommRingCat

open CategoryTheory

/-- For a pushout square of commutative rings whose base extension `g : R ⟶ R'` is faithfully flat,
the ring map `f : R ⟶ S` is finite étale if and only if its base change `inr : R' ⟶ S'` is. -/
theorem finite_and_etale_iff_of_isPushout_of_faithfullyFlat {R S R' S' : CommRingCat.{u}}
    {f : R ⟶ S} {g : R ⟶ R'} {inl : S ⟶ S'} {inr : R' ⟶ S'} (hsq : IsPushout f g inl inr)
    (hg : g.hom.FaithfullyFlat) :
    (f.hom.Finite ∧ f.hom.Etale) ↔ (inr.hom.Finite ∧ inr.hom.Etale) := by
  algebraize [f.hom, g.hom, inl.hom, inr.hom, inr.hom.comp g.hom]
  have : IsScalarTower R S S' := .of_algebraMap_eq fun x ↦ congr($(hsq.w).hom x).symm
  have : Algebra.IsPushout R S R' S' := CommRingCat.isPushout_iff_isPushout.mp hsq
  exact ⟨fun h ↦ ⟨RingHom.finite_isStableUnderBaseChange R S R' S' h.1,
      RingHom.Etale.isStableUnderBaseChange R S R' S' h.2⟩,
    fun h ↦ ⟨RingHom.Finite.codescendsAlong_faithfullyFlat hg h.1,
      RingHom.Etale.codescendsAlong_faithfullyFlat hg h.2⟩⟩

end CommRingCat

open scoped TensorProduct

namespace TauCeti.Algebra

/-- **Faithfully flat descent of split finite étale algebras.** If `T ⊗[R] S ≃ₐ[T] (ι → T)` for a
faithfully flat `R`-algebra `T`, then `S` is a finite étale `R`-algebra of constant stalk rank
`Nat.card ι`. -/
theorem etale_and_finite_and_rankAtStalk_eq_of_algEquiv_pi {R S T : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [CommRing T] [Algebra R T] [Module.FaithfullyFlat R T] {ι : Type*}
    [Finite ι] (e : T ⊗[R] S ≃ₐ[T] (ι → T)) :
    Algebra.Etale R S ∧ Module.Finite R S ∧ Module.rankAtStalk (R := R) S = Nat.card ι := by
  have : Algebra.Etale T (T ⊗[R] S) := .of_equiv e.symm
  have : Module.Finite T (T ⊗[R] S) := .equiv e.symm.toLinearEquiv
  have : Algebra.Etale R S := .of_etale_tensorProduct_of_faithfullyFlat T
  have : Module.Finite R S := .of_finite_tensorProduct_of_faithfullyFlat T
  -- The rank may be computed after base change to `T`, where it is that of `ι → T`.
  refine ⟨inferInstance, inferInstance,
    (Module.rankAtStalk_tensorProduct_eq_iff_of_comap_surjective
      (PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := T))).mp <| funext fun q ↦ ?_⟩
  have : Nontrivial T := q.nontrivial
  have := Fintype.ofFinite ι
  rw [Module.rankAtStalk_eq_of_equiv e.toLinearEquiv, Module.rankAtStalk_eq_finrank_of_free]
  simp [Nat.card_eq_fintype_card]

end TauCeti.Algebra
