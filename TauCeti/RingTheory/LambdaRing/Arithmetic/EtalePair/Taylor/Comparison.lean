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
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The Taylor equalizer without twists

The Taylor equalizer of a pair `(A, R)` of a perfectly covered `Λ`-ring and an étale algebra
(`TauCeti.EtaleLambdaPair.taylorEqualizer`) has coefficients in the Adams twists `R^(n)`, and these
are glued along Frobenius maps. In two cases the twists can be identified with a single ring.

* If `R = A`, or more generally if `A → R` is bijective, then `R^(n) = A` for every `n`, and the
  twist Frobenius is the identity of `A`. The Taylor equalizer is the completion of `A[q]` at all
  cyclotomic polynomials, by Taylor expansion at the roots of unity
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

/-- Successive changes of coefficients in one order compose. -/
private theorem map_map_adjoinRoot {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) (n : ℕ) (x : PowerSeries (AdjoinRoot (cyclotomic n R))) :
    PowerSeries.map (AdjoinRoot.map g _ _ (map_cyclotomic n g).symm.dvd)
        (PowerSeries.map (AdjoinRoot.map f _ _ (map_cyclotomic n f).symm.dvd) x) =
      PowerSeries.map (AdjoinRoot.map (g.comp f) _ _ (map_cyclotomic n _).symm.dvd) x := by
  ext k
  simpa using RingHom.congr_fun (AdjoinRoot.map_comp_map f g _ _ _
    (map_cyclotomic n f).symm.dvd (map_cyclotomic n g).symm.dvd) (PowerSeries.coeff k x)

/-- The map of `p`-adic completions induced by a ring homomorphism. -/
private def completionMap {B C : Type*} [CommRing B] [CommRing C] (p : ℕ) (f : B →+* C) :
    AdicCompletion (span {(p : B)}) B →+* AdicCompletion (span {(p : C)}) C :=
  RingHomClass.toRingHom
    (AdicCompletion.mapₐ f.toIntAlgHom (span_natCast_le_comap (n := p)))

private theorem completionMap_algebraMap {B C : Type*} [CommRing B] [CommRing C] (p : ℕ)
    (f : B →+* C) (b : B) :
    completionMap p f (algebraMap B _ b) = algebraMap C _ (f b) :=
  AdicCompletion.mapₐ_of _ _ b

private theorem completionMap_injective {B C : Type*} [CommRing B] [CommRing C] (p : ℕ)
    (e : B ≃+* C) : Function.Injective (completionMap p (e : B →+* C)) := by
  have he : (span {(p : B)}).map e.toIntAlgEquiv = span {(p : C)} := by simp [map_span]
  have h (x) : completionMap p (e : B →+* C) x = AdicCompletion.congrₐ e.toIntAlgEquiv he x :=
    (AdicCompletion.mapₐ_congr (f₂ := (e.toIntAlgEquiv : B →ₐ[ℤ] C)) (fun _ ↦ rfl) x).trans
      congr($(AdicCompletion.toAlgHom_congrₐ e.toIntAlgEquiv he) x).symm
  exact (funext h : ⇑(completionMap p (e : B →+* C)) = _) ▸ AlgEquiv.injective _

variable {P : EtaleLambdaPair.{u, u}} {B : Type*} [CommRing B] (e : ∀ n : ℕ+, B ≃+* P.Twist n)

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
      P.twistFrobenius p h (e n b) = completionMap p (e m : B →+* P.Twist m) (θ p b))
    {g : TaylorProduct B} :
    ofUntwisted e g ∈ P.taylorEqualizer ↔
      ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (h : (n : ℕ) = p * m),
        cyclotomicReexpand (AdicCompletion (span {(p : B)}) B) p h
          (TaylorProduct.map (algebraMap B _) g m) = TaylorProduct.map (θ p) g n := by
  rw [mem_taylorEqualizer_iff_cyclotomicReexpand]
  refine forall₂_congr fun p _ ↦ forall₃_congr fun m n h ↦ ?_
  let ê : AdicCompletion (span {(p : B)}) B →+* P.TwistCompletion p m :=
    completionMap p (e m : B →+* P.Twist m)
  have hê : Function.Injective ê := completionMap_injective p (e m)
  have h₁ : (algebraMap (P.Twist m) (P.TwistCompletion p m)).comp (e m : B →+* P.Twist m) =
      ê.comp (algebraMap B _) :=
    RingHom.ext fun b ↦ (completionMap_algebraMap p _ b).symm
  have h₂ : (RingHomClass.toRingHom (P.twistFrobenius p h)).comp (e n : B →+* P.Twist n) =
      ê.comp (θ p) :=
    RingHom.ext fun b ↦ hθ p h b
  rw [← (PowerSeries.map_injective _ (AdjoinRoot.map_injective hê (cyclotomic.monic _ _)
    (map_cyclotomic (n : ℕ) _).symm)).eq_iff, map_cyclotomicReexpand, ofUntwisted_apply,
    ofUntwisted_apply, TaylorProduct.map_apply, TaylorProduct.map_apply]
  simp only [map_map_adjoinRoot, h₁, h₂]

end Untwist

section CycloCompletion

variable {P : EtaleLambdaPair.{u, u}}

/-- If `A → R` is bijective, for instance if `R = A`, then every element of the Taylor equalizer is
the family of Taylor expansions of exactly one element of the completion of `A[q]` at all cyclotomic
polynomials. -/
theorem ofCycloCompletion_bijective (hP : Function.Bijective (algebraMap P.base P.alg)) :
    Function.Bijective (ofCycloCompletion P) := by
  have : Module.IsTorsionFree ℤ P.base :=
    Module.isTorsionFree_int_iff_hasUniqueDiv.mpr P.isPerfectlyCovered.hasUniqueDiv
  let e (n : ℕ+) : P.base ≃+* P.Twist n :=
    .ofBijective _ (TensorAlong.algebraMap_bijective ((P.base.adams n).hom : P.base →+* P.base) hP)
  have he (x : CycloCompletion P.base {n | 0 < n}) (n : ℕ+) :
      component n (ofCycloCompletion P x) = ofUntwisted e (fun m ↦
        CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic P.base P.base m) x) n := by
    rw [component_ofCycloCompletion, ofUntwisted_apply]
    exact (CycloCompletion.map_taylorAt_root n.pos (Algebra.ofId P.base (P.Twist n)) x).symm
  refine ⟨fun x y hxy ↦ CycloCompletion.eq_of_forall_taylorAt_eq fun m ↦ ?_, fun f ↦ ?_⟩
  · have key := (ofUntwisted e).injective (funext fun n ↦
      (he x n).symm.trans ((congrArg (component n) hxy).trans (he y n)))
    exact congrFun key m
  · obtain ⟨g, hg⟩ := (ofUntwisted e).surjective f
    have hf := f.property
    rw [← hg, ofUntwisted_mem_iff e (fun p _ ↦ algebraMap P.base _) fun p _ m n h b ↦ ?_] at hf
    · obtain ⟨x, hx⟩ := CycloCompletion.exists_forall_taylorAt_eq_iff_forall_adicCompletion.mpr
        fun p _ ↦ mem_padicHabiroRing_id_iff_exists_taylorAt.mp <|
          mem_padicHabiroRing_iff.mpr fun m n h ↦ by
            simpa only [TaylorProduct.map_id, RingHom.id_apply] using hf p h
      refine ⟨x, ext fun n ↦ ?_⟩
      rw [he, funext hx, hg, component_apply]
    · refine ((P.twistFrobenius p h).commutes b).trans ?_
      rw [completionMap_algebraMap, IsScalarTower.algebraMap_apply P.base (P.Twist m)]
      -- By definition, the isomorphism of `A` with `R^(m)` is the structure map of `R^(m)`.
      rfl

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

end CycloCompletion

section Int

variable (R S : Type) [CommRing R] [CommRing S] [Algebra.Etale ℤ R] [Algebra.Etale ℤ S]

/-- The Adams operations of `ℤ` are trivial, so `r ↦ 1 ⊗ r` identifies `R` with its twists. -/
private def twistEquivOfInt (n : ℕ+) :
    R ≃+* Twist (of ArithmeticLambdaStructure.isPerfectlyCovered_int R) n :=
  .ofBijective (TensorAlong.includeRightRingHom _ R) <|
    TensorAlong.includeRightRingHom_bijective R <| by
      rw [Subsingleton.elim (((of ArithmeticLambdaStructure.isPerfectlyCovered_int R).base.adams
        n).hom : ℤ →+* ℤ) (RingHom.id ℤ)]
      exact Function.bijective_id

private theorem coe_twistEquivOfInt (n : ℕ+) :
    (twistEquivOfInt R n : R →+* Twist (of ArithmeticLambdaStructure.isPerfectlyCovered_int R) n) =
      TensorAlong.includeRightRingHom _ R :=
  (rfl)

private theorem twistEquivOfInt_apply (n : ℕ+) (r : R) :
    twistEquivOfInt R n r = TensorAlong.tmul 1 r :=
  TensorAlong.includeRightRingHom_apply r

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
      completionMap p (twistEquivOfInt R m : R →+* _)
        (isFrobeniusLift_id_int.completedEtaleFrobenius R (algebraMap R _ r)) := by
  rw [twistEquivOfInt_apply, twistFrobenius_tmul_eq_mapₐ, map_one, one_mul]
  refine Eq.trans (congrArg _ congr($(completedEtaleFrobenius_of_int R p) (algebraMap R _ r))) ?_
  exact AdicCompletion.mapₐ_congr (fun s ↦
    (toBaseChange_alg_apply ..).trans (twistEquivOfInt_apply R m s).symm) _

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
theorem component_arithmeticHabiroRingEquiv (n : ℕ+) (f : arithmeticHabiroRing R) :
    component n (arithmeticHabiroRingEquiv R f) =
      PowerSeries.map (AdjoinRoot.map (TensorAlong.includeRightRingHom _ R) _ _
        (map_cyclotomic (n : ℕ) _).symm.dvd) (arithmeticHabiroRing.taylor n f) := by
  rw [component_apply, coe_arithmeticHabiroRingEquiv, ofUntwisted_apply,
    arithmeticHabiroRing.taylor_apply]
  simp only [coe_twistEquivOfInt]

variable {R S} in
/-- The identification of the arithmetic Habiro ring with the Taylor equalizer is natural in the
étale `ℤ`-algebra. -/
theorem map_arithmeticHabiroRingEquiv (g : R →+* S) (f : arithmeticHabiroRing R) :
    map ((homEquivOfInt R (of ArithmeticLambdaStructure.isPerfectlyCovered_int S)).symm g)
        (arithmeticHabiroRingEquiv R f) =
      arithmeticHabiroRingEquiv S (arithmeticHabiroRing.map g f) := by
  refine ext fun n ↦ ?_
  let φ := (homEquivOfInt R (of ArithmeticLambdaStructure.isPerfectlyCovered_int S)).symm g
  have h : (twistMap φ n).comp (TensorAlong.includeRightRingHom _ R) =
      (TensorAlong.includeRightRingHom _ S).comp g :=
    RingHom.ext fun r ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, TensorAlong.includeRightRingHom_apply,
        TensorAlong.includeRightRingHom_apply]
      refine (twistMap_tmul φ n 1 r).trans ?_
      rw [map_one, homEquivOfInt_symm_apply_alg]
  rw [component_map, component_arithmeticHabiroRingEquiv, component_arithmeticHabiroRingEquiv,
    taylorFactorMap_apply, arithmeticHabiroRing.taylor_apply, arithmeticHabiroRing.taylor_apply,
    arithmeticHabiroRing.coe_map, TaylorProduct.map_apply, map_map_adjoinRoot, map_map_adjoinRoot]
  congr 3

end Int

end TauCeti.EtaleLambdaPair.taylorEqualizer
