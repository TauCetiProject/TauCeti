/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.Smooth.AdicCompletion
public import TauCeti.RingTheory.Unramified.AdicCompletion

import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import TauCeti.RingTheory.Etale.Lifting

/-!
# Maps from the adic completion of a formally étale algebra

Let `I` be a finitely generated ideal of `R`, let `A` be a formally étale `R`-algebra and `Â` its
completion at `I A`. For an `R`-algebra `S` complete and separated for `I S`, reduction modulo
`I S` identifies `R`-algebra maps `Â → S` with `R`-algebra maps `A → S ⧸ I S`
(`Algebra.FormallyEtale.adicCompletionHomEquiv`). Such maps exist by formal smoothness
(`Algebra.FormallySmooth.exists_adicCompletion_lift`) and are unique by formal unramifiedness
(`Algebra.FormallyUnramified.adicCompletion_algHom_ext`).

Unlike `A`, the completion `Â` is therefore determined by the reduction of `A` modulo `I`. For
instance, the étale `ℤ[t]`-algebras `ℤ[t]` and `ℤ[t, 1 / (1 - t)]` have isomorphic reductions
modulo `t` but are not isomorphic as `ℤ[t]`-algebras, while both of their `t`-adic completions are
`ℤ⟦t⟧`.

The file also shows that a formally étale map `L → L'` that induces an isomorphism `L ⧸ I ≃ L' ⧸ I'`
induces isomorphisms modulo all powers of `I` and `I'`, so that `L` and `L'` have the same
completion (`Algebra.FormallyEtale.quotientMap_pow_bijective`).

## Main definitions

* `Algebra.FormallyEtale.adicCompletionHomEquiv`: maps from the completion of a formally étale
  algebra into a complete algebra are its maps into the reduction of that algebra.

## Main results

* `Algebra.FormallyEtale.quotientMap_pow_bijective`: a formally étale map which is bijective modulo
  `I` and `I'` is bijective modulo `I ^ n` and `I' ^ n`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782, Theorem 2.9 and its
  proof, for completed étale lifts along a principal ideal.
-/

public section

namespace Algebra.FormallyEtale

variable {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S] [Algebra R S]
  [FormallyEtale R A] (I : Ideal R)

/-- For a finitely generated ideal `I` of `R`, a formally étale `R`-algebra `A` and an
`R`-algebra `S` complete and separated for `I S`, reduction modulo `I S` identifies `R`-algebra
maps from the `I`-adic completion of `A` to `S` with `R`-algebra maps `A → S ⧸ I S`. -/
noncomputable def adicCompletionHomEquiv (hI : I.FG) [IsAdicComplete (I.map (algebraMap R S)) S] :
    (AdicCompletion (I.map (algebraMap R A)) A →ₐ[R] S) ≃
      (A →ₐ[R] S ⧸ I.map (algebraMap R S)) :=
  Equiv.ofBijective (fun h ↦ (Ideal.Quotient.mkₐ R _).comp (h.comp (IsScalarTower.toAlgHom R A _)))
    ⟨fun _ _ h ↦ FormallyUnramified.adicCompletion_algHom_ext I hI fun x ↦ congr($h x),
      FormallySmooth.exists_adicCompletion_lift I⟩

/-- The bijection `adicCompletionHomEquiv` restricts a map to `A` and reduces it modulo `I S`. -/
@[simp]
theorem adicCompletionHomEquiv_apply (hI : I.FG) [IsAdicComplete (I.map (algebraMap R S)) S]
    (h : AdicCompletion (I.map (algebraMap R A)) A →ₐ[R] S) :
    adicCompletionHomEquiv I hI h =
      (Ideal.Quotient.mkₐ R _).comp (h.comp (IsScalarTower.toAlgHom R A _)) :=
  (rfl)

/-- The map out of the completion corresponding to `g : A →ₐ[R] S ⧸ I S` reduces to `g` on `A`. -/
@[simp]
theorem mk_adicCompletionHomEquiv_symm_apply (hI : I.FG)
    [IsAdicComplete (I.map (algebraMap R S)) S] (g : A →ₐ[R] S ⧸ I.map (algebraMap R S)) (x : A) :
    Ideal.Quotient.mk _ ((adicCompletionHomEquiv I hI).symm g
      (algebraMap A (AdicCompletion (I.map (algebraMap R A)) A) x)) = g x :=
  congr($((adicCompletionHomEquiv I hI).apply_symm_apply g) x)

/-- The kernel of the reduction `A ⧸ J ^ n → A ⧸ J` is nilpotent. -/
private theorem ker_factor_pow_eq_bot {A : Type*} [CommRing A] {J : Ideal A} {n : ℕ}
    (hJ : J ^ n ≤ J) : RingHom.ker (Ideal.Quotient.factor hJ) ^ n = ⊥ := by
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self]

/-- **Infinitesimal invariance of formally étale maps.** Let `L → L'` be formally étale and carry
the ideal `I` into `I'`. If the map `L ⧸ I → L' ⧸ I'` is an isomorphism, then so is
`L ⧸ I ^ n → L' ⧸ I' ^ n` for every `n`. No finiteness is required. The induced map of adic
completions is then an isomorphism by `AdicCompletion.mapₐ_bijective`. -/
theorem quotientMap_pow_bijective {L L' : Type*} [CommRing L] [CommRing L'] [Algebra L L']
    [FormallyEtale L L'] {I : Ideal L} {I' : Ideal L'} (hI : I ≤ I'.comap (algebraMap L L'))
    (h : Function.Bijective (Ideal.quotientMap I' (algebraMap L L') hI)) (n : ℕ) :
    Function.Bijective (Ideal.quotientMap (I' ^ n) (algebraMap L L')
      ((Ideal.pow_right_mono hI n).trans (Ideal.le_comap_pow _ n))) := by
  obtain rfl | hn := eq_or_ne n 0
  · have h₁ : Subsingleton (L ⧸ I ^ 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
    have h₂ : Subsingleton (L' ⧸ I' ^ 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  have hle : I ^ n ≤ I := Ideal.pow_le_self hn
  have hle' : I' ^ n ≤ I' := Ideal.pow_le_self hn
  let e : (L ⧸ I) ≃ₐ[L] L' ⧸ I' := .ofBijective (Ideal.quotientMapₐ I' (Algebra.ofId L L') hI) h
  -- The inverse: lift the reduction `L' → L' ⧸ I' ≃ L ⧸ I` to `L ⧸ I ^ n`.
  obtain ⟨g, hg, -⟩ := existsUnique_lift_of_surjective (Ideal.Quotient.factorₐ L hle)
    (Ideal.Quotient.factor_surjective hle) ⟨n, ker_factor_pow_eq_bot hle⟩
    ((e.symm : (L' ⧸ I') →ₐ[L] L ⧸ I).comp (Ideal.Quotient.mkₐ L I'))
  let φ := Ideal.quotientMapₐ (I' ^ n) (Algebra.ofId L L')
    ((Ideal.pow_right_mono hI n).trans (Ideal.le_comap_pow _ n))
  have hφg : φ.comp g = Ideal.Quotient.mkₐ L (I' ^ n) := by
    refine FormallyUnramified.ext' (Ideal.Quotient.factor hle') ⟨n, ker_factor_pow_eq_bot hle'⟩
      _ _ fun x ↦ ?_
    have hφ : (Ideal.Quotient.factorₐ L hle').comp φ =
        (e : (L ⧸ I) →ₐ[L] L' ⧸ I').comp (Ideal.Quotient.factorₐ L hle) :=
      Ideal.Quotient.algHom_ext _ (Subsingleton.elim _ _)
    exact congr($hφ (g x)).trans <| congr(e ($hg x)).trans <| e.apply_symm_apply _
  have hker₀ : ∀ x ∈ I' ^ n, g x = 0 := by
    have hle₁ : I' ≤ (RingHom.ker (Ideal.Quotient.factor hle)).comap (g : L' →+* L ⧸ I ^ n) :=
      fun x hx ↦ congr($hg x).trans <| by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hx,
          map_zero]
    intro x hx
    have := (Ideal.pow_right_mono hle₁ n).trans (Ideal.le_comap_pow _ n) hx
    rwa [ker_factor_pow_eq_bot hle] at this
  have hgφ : (Ideal.Quotient.liftₐ (I' ^ n) g hker₀).comp φ = .id L _ :=
    Ideal.Quotient.algHom_ext _ (Subsingleton.elim _ _)
  refine ⟨Function.LeftInverse.injective (g := Ideal.Quotient.liftₐ (I' ^ n) g hker₀)
    fun x ↦ congr($hgφ x), fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨g x, congr($hφg x)⟩

end Algebra.FormallyEtale
