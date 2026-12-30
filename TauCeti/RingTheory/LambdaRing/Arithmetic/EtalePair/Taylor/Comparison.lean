/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.HabiroRing
public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Taylor.Equalizer

import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.LocalDetection
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.PrimeToP
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The Taylor equalizer without twists

The Taylor equalizer of a pair `(A, R)` of a perfectly covered `Λ`-ring and an étale algebra
(`TauCeti.EtaleLambdaPair.taylorEqualizer`) has coefficients in the Adams twists `R^(n)`, and these
are glued along Frobenius maps. In two cases the twists can be identified with a single ring.

* If `R = A`, or more generally if `A → R` is bijective, then `R^(n) = A` for every `n`, and the
  twist Frobenius is the natural map from `A` to its `p`-adic completion. The Taylor equalizer is
  the completion of `A[q]` at all cyclotomic polynomials, by Taylor expansion at the roots of unity
  (`TauCeti.EtaleLambdaPair.taylorEqualizer.cycloCompletionEquiv`). For `A = ℤ` this is Habiro's
  ring. The Adams operations of `A` need not be bijective, nor trivial.
* If `A = ℤ`, then the Adams operations of `A` are trivial and `R^(n) = R` for every `n`, but the
  Frobenius of `R^_p` remains. The Taylor equalizer is the arithmetic Habiro ring of `R`
  (`TauCeti.EtaleLambdaPair.taylorEqualizer.arithmeticHabiroRingEquiv`). For
  `R = 𝓞_K[1/Δ]` it is the Habiro ring attached to the number field `K` and to `Δ`.

## Main definitions

* `TauCeti.EtaleLambdaPair.taylorEqualizer.cycloCompletionEquiv`: the isomorphism
  `A[q]^ℕ ≃ taylorEqualizer P` of `A`-algebras, for `A → R` bijective.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.arithmeticHabiroRingEquiv`: the ring isomorphism
  `arithmeticHabiroRing R ≃ taylorEqualizer (ℤ, R)`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Corollary 2.13 and
  Remark 2.14, p. 19.
* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), Definition 1.1, p. 6.
-/

public section

noncomputable section

open CategoryTheory Ideal Polynomial

universe u

namespace TauCeti.EtaleLambdaPair.taylorEqualizer

open DeltaRing

section Untwist

variable {P : EtaleLambdaPair.{u, u}} {B : Type u} [CommRing B] (e : ∀ n : ℕ+, B ≃+* P.Twist n)

/-- The family over the Adams twists obtained from a family over a ring `B` by applying to the
coefficients of order `n` an isomorphism of `B` with `R^(n)`. -/
private def ofUntwisted : TaylorProduct B ≃+* ∀ n : ℕ+, P.TaylorFactor n :=
  RingEquiv.piCongrRight fun n ↦ PowerSeries.mapEquiv <|
    AdjoinRoot.mapRingEquiv (e n) _ _ (by rw [map_cyclotomic])

private theorem ofUntwisted_apply (g : TaylorProduct B) (n : ℕ+) :
    ofUntwisted e g n = PowerSeries.map (AdjoinRoot.map (e n : B →+* P.Twist n) _ _
      (map_cyclotomic (n : ℕ) _).symm.dvd) (g n) := by
  -- By definition, `AdjoinRoot.mapRingEquiv` is given by `AdjoinRoot.map`.
  exact PowerSeries.mapEquiv_apply _ (g n)

/-- Let `θ_p : B → B^_p` correspond to the twist Frobenius maps under isomorphisms of `B` with the
Adams twists. Then a family over `B` gives an element of the Taylor equalizer exactly when it
satisfies the gluing equations for the maps `θ_p`. -/
private theorem ofUntwisted_mem_iff
    (θ : ∀ (p : ℕ) [Fact p.Prime], B →+* AdicCompletion (span {(p : B)}) B)
    (hθ : ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (h : (n : ℕ) = p * m) (b : B),
      P.twistFrobenius p h (e n b) = ((CommRingCat.padicCompletion p).map
        (CommRingCat.ofHom (e m : B →+* P.Twist m))).hom (θ p b))
    {g : TaylorProduct B} :
    ofUntwisted e g ∈ P.taylorEqualizer ↔
      ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (h : (n : ℕ) = p * m),
        cyclotomicReexpand (AdicCompletion (span {(p : B)}) B) p h
          (TaylorProduct.map (algebraMap B _) g m) = TaylorProduct.map (θ p) g n := by
  rw [mem_taylorEqualizer_iff_cyclotomicReexpand]
  refine forall₂_congr fun p _ ↦ forall₃_congr fun m n h ↦ ?_
  let ê : AdicCompletion (span {(p : B)}) B →+* P.TwistCompletion p m :=
    ((CommRingCat.padicCompletion p).map (CommRingCat.ofHom (e m : B →+* P.Twist m))).hom
  have hê : Function.Injective ê :=
    -- By definition, `ê` is the underlying map of this isomorphism.
    ((CommRingCat.padicCompletion p).mapIso
      (e m).toCommRingCatIso).commRingCatIsoToRingEquiv.injective
  have h₁ : (algebraMap (P.Twist m) (P.TwistCompletion p m)).comp (e m : B →+* P.Twist m) =
      ê.comp (algebraMap B _) :=
    RingHom.ext fun b ↦ (CommRingCat.padicCompletion_map_algebraMap p
      (CommRingCat.ofHom (e m : B →+* P.Twist m)) b).symm
  have h₂ : (RingHomClass.toRingHom (P.twistFrobenius p h)).comp (e n : B →+* P.Twist n) =
      ê.comp (θ p) :=
    RingHom.ext fun b ↦ hθ p h b
  rw [← (PowerSeries.map_injective _ (AdjoinRoot.map_injective hê (cyclotomic.monic _ _)
    (map_cyclotomic (n : ℕ) _).symm)).eq_iff, map_cyclotomicReexpand, ofUntwisted_apply,
    ofUntwisted_apply, TaylorProduct.map_apply, TaylorProduct.map_apply]
  simp only [← RingHom.comp_apply, ← PowerSeries.map_comp, AdjoinRoot.map_comp_map, h₁, h₂]

end Untwist

section CycloCompletion

variable {P : EtaleLambdaPair.{u, u}}

/-- If `A → R` is bijective, for instance if `R = A`, then every element of the Taylor equalizer is
the family of Taylor expansions of exactly one element of the completion of `A[q]` at all cyclotomic
polynomials. -/
theorem ofCycloCompletion_bijective (hP : Function.Bijective (algebraMap P.base P.alg)) :
    Function.Bijective (ofCycloCompletion P) := by
  let e (n : ℕ+) : P.base ≃+* P.Twist n :=
    .ofBijective _ (TensorAlong.algebraMap_bijective ((P.base.adams n).hom : P.base →+* P.base) hP)
  have he_apply (n : ℕ+) (a : P.base) : e n a = algebraMap P.base (P.Twist n) a :=
    RingEquiv.ofBijective_apply _ _ a
  have he_coe (n : ℕ+) : (e n : P.base →+* P.Twist n) = algebraMap P.base (P.Twist n) :=
    RingHom.ext (he_apply n)
  have he (x : CycloCompletion P.base {n | 0 < n}) (n : ℕ+) :
      taylor n (ofCycloCompletion P x) = ofUntwisted e (fun m ↦
        CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic P.base P.base m) x) n := by
    have h := CycloCompletion.map_taylorAt_root n.pos (Algebra.ofId P.base (P.Twist n)) x
    simp only [Algebra.toRingHom_ofId] at h
    simp only [taylor_ofCycloCompletion, ofUntwisted_apply, he_coe, h]
  refine ⟨fun x y hxy ↦ CycloCompletion.eq_of_forall_taylorAt_eq fun m ↦ ?_, fun f ↦ ?_⟩
  · have key := (ofUntwisted e).injective (funext fun n ↦
      (he x n).symm.trans ((congrArg (taylor n) hxy).trans (he y n)))
    exact congrFun key m
  · obtain ⟨g, hg⟩ := (ofUntwisted e).surjective f
    have hf := f.property
    rw [← hg, ofUntwisted_mem_iff e (fun p _ ↦ algebraMap P.base _) fun p _ m n h b ↦ ?_] at hf
    · obtain ⟨x, hx⟩ := CycloCompletion.exists_forall_taylorAt_eq_iff_forall_adicCompletion.mpr
        fun p _ ↦ (CycloCompletion.exists_forall_taylorAt_eq_iff_cyclotomicReexpand p).mpr
          fun m n h ↦ hf p h
      refine ⟨x, ext fun n ↦ ?_⟩
      rw [he, funext hx, hg, taylor_apply]
    · rw [he_apply, AlgHom.commutes, CommRingCat.padicCompletion_map_algebraMap,
        IsScalarTower.algebraMap_apply P.base (P.Twist m)]
      simp only [CommRingCat.hom_ofHom, RingHom.coe_coe, he_apply]

/-- **The Taylor equalizer of the unit pair.** If `A → R` is bijective, for instance if `R = A`,
Taylor expansion at the roots of unity identifies the completion of `A[q]` at all cyclotomic
polynomials with the Taylor equalizer. -/
def cycloCompletionEquiv (hP : Function.Bijective (algebraMap P.base P.alg)) :
    CycloCompletion P.base {n | 0 < n} ≃ₐ[P.base] P.taylorEqualizer :=
  .ofBijective (ofCycloCompletion P) (ofCycloCompletion_bijective hP)

@[simp]
theorem cycloCompletionEquiv_apply (hP : Function.Bijective (algebraMap P.base P.alg))
    (x : CycloCompletion P.base {n | 0 < n}) :
    cycloCompletionEquiv hP x = ofCycloCompletion P x :=
  (rfl)

/-- The Taylor expansions of the element of the completion that corresponds to `f` are the
components of `f`. -/
@[simp]
theorem taylorAt_cycloCompletionEquiv_symm (hP : Function.Bijective (algebraMap P.base P.alg))
    (f : P.taylorEqualizer) (n : ℕ+) :
    CycloCompletion.taylorAt (S := {n | 0 < n}) n.pos _
        (aeval_root_cyclotomic P.base (P.Twist n) n) ((cycloCompletionEquiv hP).symm f) =
      taylor n f := by
  rw [← taylor_ofCycloCompletion, ← cycloCompletionEquiv_apply hP, AlgEquiv.apply_symm_apply]

end CycloCompletion

section Int

variable (R S : Type) [CommRing R] [CommRing S] [Algebra.Etale ℤ R] [Algebra.Etale ℤ S]

/-- The Adams operations of `ℤ` are trivial, so `r ↦ 1 ⊗ r` identifies `R` with its twists. -/
private def twistEquivOfInt (n : ℕ+) :
    R ≃+* Twist (of ArithmeticLambdaStructure.isPerfectlyCovered_int R) n :=
  (algFunctor.mapIso <| baseChangeIdIso (of ArithmeticLambdaStructure.isPerfectlyCovered_int R) _ <|
    ArithmeticLambdaRingCat.hom_ext (Subsingleton.elim _ _)).symm.commRingCatIsoToRingEquiv

private theorem twistEquivOfInt_apply (n : ℕ+) (r : R) :
    twistEquivOfInt R n r = TensorAlong.tmul 1 r := by
  let P := of ArithmeticLambdaStructure.isPerfectlyCovered_int R
  have h : P.base.adams n = 𝟙 P.base := ArithmeticLambdaRingCat.hom_ext (Subsingleton.elim _ _)
  -- By definition, `twistEquivOfInt R n` is the inverse of `baseChangeIdIso` on algebras.
  refine Eq.trans (?_ : _ = (P.baseChangeIdIso _ h).inv.alg r) ?_
  · rfl
  · rw [baseChangeIdIso_inv]
    exact toBaseChange_alg_apply P _ _ r

private theorem coe_twistEquivOfInt (n : ℕ+) :
    (twistEquivOfInt R n : R →+* Twist (of ArithmeticLambdaStructure.isPerfectlyCovered_int R) n) =
      TensorAlong.includeRightRingHom _ R :=
  RingHom.ext fun r ↦
    (twistEquivOfInt_apply R n r).trans (TensorAlong.includeRightRingHom_apply r).symm

/-- The Frobenius of `R^_p` over the Adams operation `ψ_p` of `ℤ` is the one over the identity. -/
private theorem completedEtaleFrobenius_of_int (p : ℕ) [Fact p.Prime] :
    ((of ArithmeticLambdaStructure.isPerfectlyCovered_int R).isFrobeniusLift_adams_base
      p).completedEtaleFrobenius R = isFrobeniusLift_id_int.completedEtaleFrobenius R :=
  IsFrobeniusLift.eq_completedEtaleFrobenius _ (Subsingleton.elim _ _)
    (IsFrobeniusLift.isFrobeniusLift_completedEtaleFrobenius R _)

private theorem twistFrobenius_twistEquivOfInt (p : ℕ) [Fact p.Prime] {m n : ℕ+}
    (h : (n : ℕ) = p * m) (r : R) :
    twistFrobenius (of ArithmeticLambdaStructure.isPerfectlyCovered_int R) p h
        (twistEquivOfInt R n r) =
      ((CommRingCat.padicCompletion p).map
        (CommRingCat.ofHom (twistEquivOfInt R m :
          R →+* Twist (of ArithmeticLambdaStructure.isPerfectlyCovered_int R) m))).hom
        (isFrobeniusLift_id_int.completedEtaleFrobenius R (algebraMap R _ r)) := by
  rw [twistEquivOfInt_apply, twistFrobenius_one_tmul]
  refine Eq.trans (congrArg _ congr($(completedEtaleFrobenius_of_int R p) (algebraMap R _ r))) ?_
  -- By definition, `completion p` is `algFunctor` followed by `CommRingCat.padicCompletion p`.
  exact congr(((CommRingCat.padicCompletion p).map (CommRingCat.ofHom $(RingHom.ext fun s ↦
    (toBaseChange_alg_apply ..).trans (twistEquivOfInt_apply R m s).symm))).hom _)

/-- **The arithmetic Habiro ring as a Taylor equalizer.** For an étale `ℤ`-algebra `R`, the
isomorphisms `R ≃ R^(n)`, `r ↦ 1 ⊗ r`, identify the arithmetic Habiro ring of `R` with the Taylor
equalizer of the pair `(ℤ, R)`. -/
def arithmeticHabiroRingEquiv : arithmeticHabiroRing R ≃+*
    taylorEqualizer (of ArithmeticLambdaStructure.isPerfectlyCovered_int R) :=
  (ofUntwisted (twistEquivOfInt R)).restrict _ _ fun f ↦ by
    rw [mem_arithmeticHabiroRing_iff, ofUntwisted_mem_iff _ (fun p _ ↦
      (isFrobeniusLift_id_int.completedEtaleFrobenius R).comp (algebraMap R _))
      (twistFrobenius_twistEquivOfInt R)]
    simp only [TaylorProduct.map_map]

private theorem coe_arithmeticHabiroRingEquiv (f : arithmeticHabiroRing R) :
    (arithmeticHabiroRingEquiv R f : ∀ n, TaylorFactor _ n) = ofUntwisted (twistEquivOfInt R) f :=
  (rfl)

/-- The component of order `n` of the image of `f` is the Taylor expansion of `f` at `ζ_n`, with
coefficients in the twist `R^(n)`. -/
@[simp]
theorem taylor_arithmeticHabiroRingEquiv (n : ℕ+) (f : arithmeticHabiroRing R) :
    taylor n (arithmeticHabiroRingEquiv R f) =
      PowerSeries.map (AdjoinRoot.map (TensorAlong.includeRightRingHom _ R) _ _
        (map_cyclotomic (n : ℕ) _).symm.dvd) (arithmeticHabiroRing.taylor n f) := by
  rw [taylor_apply, coe_arithmeticHabiroRingEquiv, ofUntwisted_apply,
    arithmeticHabiroRing.taylor_apply]
  simp only [coe_twistEquivOfInt]

/-- The identification of the arithmetic Habiro ring with the Taylor equalizer sends `q` to `q`. -/
@[simp]
theorem arithmeticHabiroRingEquiv_q : arithmeticHabiroRingEquiv R (arithmeticHabiroRing.q R) =
    q (of ArithmeticLambdaStructure.isPerfectlyCovered_int R) :=
  ext fun n ↦ by
    rw [taylor_arithmeticHabiroRingEquiv, arithmeticHabiroRing.taylor_apply,
      arithmeticHabiroRing.coe_q_apply, taylor_q, map_add, PowerSeries.map_X, PowerSeries.map_C,
      AdjoinRoot.map_root]

variable {R S} in
/-- The identification of the arithmetic Habiro ring with the Taylor equalizer is natural in the
étale `ℤ`-algebra. -/
theorem map_arithmeticHabiroRingEquiv (g : R →+* S) (f : arithmeticHabiroRing R) :
    map ((homEquivOfInt R (of ArithmeticLambdaStructure.isPerfectlyCovered_int S)).symm g)
        (arithmeticHabiroRingEquiv R f) =
      arithmeticHabiroRingEquiv S (arithmeticHabiroRing.map g f) := by
  refine ext fun n ↦ ?_
  have h : (twistMap ((homEquivOfInt R
      (of ArithmeticLambdaStructure.isPerfectlyCovered_int S)).symm g) n).comp
        (TensorAlong.includeRightRingHom _ R) =
      (TensorAlong.includeRightRingHom _ S).comp g :=
    RingHom.ext fun r ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, TensorAlong.includeRightRingHom_apply,
        TensorAlong.includeRightRingHom_apply]
      refine (twistMap_tmul (P := of ArithmeticLambdaStructure.isPerfectlyCovered_int R)
        _ n 1 r).trans ?_
      rw [map_one, homEquivOfInt_symm_apply_alg]
  rw [taylor_map, taylor_arithmeticHabiroRingEquiv, taylor_arithmeticHabiroRingEquiv,
    taylorFactorMap_apply, arithmeticHabiroRing.taylor_apply, arithmeticHabiroRing.taylor_apply,
    arithmeticHabiroRing.coe_map, TaylorProduct.map_apply]
  simp only [← RingHom.comp_apply, ← PowerSeries.map_comp, AdjoinRoot.map_comp_map, h]

end Int

end TauCeti.EtaleLambdaPair.taylorEqualizer
