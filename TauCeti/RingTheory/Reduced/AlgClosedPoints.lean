/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Ring maps out of a reduced ring that are detected on points with algebraically closed values

A ring map `g : B →+* D` out of a reduced commutative ring `B` is injective as soon as every ring
map from `B` to an algebraically closed field factors through `g`.  The reason is that a nonzero
element of a reduced ring survives in the algebraic closure of the fraction field of the quotient
by some prime ideal.

From this we recover two isomorphisms from one: if `g ∘ f` is bijective, `B` is reduced and the
points of `B` lift along `g`, then both `f` and `g` are bijective.  This applies to a commutative
square of ring maps in which two of the maps are isomorphisms.

## Main results

* `RingHom.injective_of_forall_isAlgClosed_exists_comp_eq`: a ring map out of a reduced ring
  through which every map to an algebraically closed field factors is injective.
* `RingHom.bijective_of_bijective_comp_of_forall_isAlgClosed_exists_comp_eq`: if `g ∘ f` is
  bijective and the hypotheses above hold for `g`, then `f` and `g` are bijective.
* `RingHom.bijective_of_commSq_of_forall_isAlgClosed_exists_comp_eq`: the same for a commutative
  square whose maps `A → C` and `C → D` are bijective.

## References

L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
arXiv:2102.13459 (2021), Section VIII.3.
-/

public section

namespace RingHom

universe u

variable {A C : Type*}

/-- **A ring map out of a reduced ring through which all maps to algebraically closed fields
factor is injective.**  For a nonzero `x`, some prime ideal `p` misses `x`, and the composite of
`B → B ⧸ p` with the inclusion of the fraction field into its algebraic closure does not kill `x`;
a factorization through `g` would force `g x ≠ 0`. -/
theorem injective_of_forall_isAlgClosed_exists_comp_eq {B : Type u} {D : Type*} [CommRing B]
    [CommRing D] [IsReduced B] (g : B →+* D)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : B →+* K), ∃ ψ : D →+* K, ψ.comp g = φ) :
    Function.Injective g := by
  refine (_root_.injective_iff_map_eq_zero g).2 fun x hx => ?_
  by_contra hx0
  have hn : ¬ ∀ J : Ideal B, J.IsPrime → x ∈ J := fun h' =>
    hx0 (nilpotent_iff_mem_prime.2 h').eq_zero
  obtain ⟨p, hp'⟩ := not_forall.1 hn
  obtain ⟨hp, hxp⟩ := not_imp.1 hp'
  obtain ⟨ψ, hψ⟩ := h (AlgebraicClosure (FractionRing (B ⧸ p)))
    ((algebraMap (FractionRing (B ⧸ p)) (AlgebraicClosure (FractionRing (B ⧸ p)))).comp
      ((algebraMap (B ⧸ p) (FractionRing (B ⧸ p))).comp (Ideal.Quotient.mk p)))
  have h0 := RingHom.congr_fun hψ x
  simp only [RingHom.comp_apply, hx, map_zero] at h0
  rw [eq_comm, map_eq_zero] at h0
  exact hxp (Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.to_map_eq_zero_iff.mp h0))

/-- **Two isomorphisms from one, using one reduced ring.**  If `g ∘ f` is bijective, `B` is reduced
and every ring map from `B` to an algebraically closed field factors through `g`, then `f` and
`g` are bijective. -/
theorem bijective_of_bijective_comp_of_forall_isAlgClosed_exists_comp_eq {B : Type u} {D : Type*}
    [CommRing A] [CommRing B] [CommRing D] [IsReduced B] (f : A →+* B) (g : B →+* D)
    (hgf : Function.Bijective (g.comp f))
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : B →+* K), ∃ ψ : D →+* K, ψ.comp g = φ) :
    Function.Bijective f ∧ Function.Bijective g := by
  have hinj : Function.Injective g := injective_of_forall_isAlgClosed_exists_comp_eq g h
  have hgf' : Function.Bijective (g ∘ f) := hgf
  refine ⟨⟨hgf'.1.of_comp, fun b => ?_⟩, hinj, hgf'.2.of_comp⟩
  obtain ⟨a, ha⟩ := hgf'.2 (g b)
  exact ⟨a, hinj ha⟩

/-- **Recovering a missing isomorphism from a commutative square.**  Let `A → B → D` and
`A → C → D` be two composites of ring maps with the same value, with `A → C` and `C → D`
bijective.  If `B` is reduced and every ring map from `B` to an algebraically closed field factors
through `B → D`, then `A → B` and `B → D` are bijective. -/
theorem bijective_of_commSq_of_forall_isAlgClosed_exists_comp_eq {B : Type u} {D : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [IsReduced B]
    (f : A →+* B) (g : B →+* D) (u : A →+* C) (v : C →+* D) (hsq : g.comp f = v.comp u)
    (hu : Function.Bijective u) (hv : Function.Bijective v)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : B →+* K), ∃ ψ : D →+* K, ψ.comp g = φ) :
    Function.Bijective f ∧ Function.Bijective g :=
  bijective_of_bijective_comp_of_forall_isAlgClosed_exists_comp_eq f g
    (by rw [hsq]; exact hv.comp hu) h

end RingHom
