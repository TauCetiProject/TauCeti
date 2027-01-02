/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import TauCeti.Algebra.CharP.Frobenius.Relative
public import TauCeti.RingTheory.Etale.Weakly.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Ideal.Pure
import TauCeti.RingTheory.Perfect.IsPRadical.Basic
import TauCeti.RingTheory.RootsOfUnity.Closeness
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Unramified.Differentials

/-!
# The relative Frobenius of a weakly étale algebra

Let `p` be a prime which vanishes in the commutative ring `k`. For a weakly étale `k`-algebra `A`
the relative Frobenius `k ⊗[k, Frob] A → A`, `c ⊗ a ↦ c • a ^ p`, is an isomorphism; in other words
the square formed by the Frobenius maps of `k` and `A` is a pushout. In particular a weakly étale
algebra over a perfect ring is perfect.

Conversely, a flat algebra of finite presentation whose relative Frobenius is surjective is étale:
every element of `A` is then a `k`-linear combination of `p`-th powers, whose differentials vanish.
So for such algebras the relative Frobenius detects étaleness.

The argument for the first statement: a weakly étale `p`-radical ring map is bijective if `p = 0` in
the source.

## Main results

* `Algebra.WeaklyEtale.bijective_algebraMap_of_isPRadical`: the criterion for bijectivity.
* `TauCeti.relativeFrobeniusAlgHom_bijective`: the relative Frobenius of a weakly étale algebra is
  an isomorphism.
* `TauCeti.etale_iff_relativeFrobeniusAlgHom_surjective`: a flat algebra of finite presentation is
  étale if and only if its relative Frobenius is surjective.
* `Algebra.WeaklyEtale.isPushout_frobenius`: the first statement as a pushout square.
* `Algebra.WeaklyEtale.perfectRing`: weakly étale algebras over a perfect ring in which `p = 0`
  are perfect.

## References

* [Stacks Project, Tags 092L and 0F6W](https://stacks.math.columbia.edu/tag/0F6W)
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace Algebra.WeaklyEtale

/-- A weakly étale `p`-radical ring map, for a prime `p` that is zero in the source, is
bijective. -/
theorem bijective_algebraMap_of_isPRadical {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [WeaklyEtale R S] (p : ℕ) [Fact p.Prime] (hp0 : (p : R) = 0)
    [IsPRadical (algebraMap R S) p] :
    Function.Bijective (algebraMap R S) := by
  have h0 : (p : S ⊗[R] S) = 0 := TauCeti.natCast_eq_zero_of_algebra hp0 _
  -- The kernel of the multiplication map is nil.
  have hmul : KaehlerDifferential.ideal R S ≤ nilradical (S ⊗[R] S) := by
    rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    obtain ⟨n, r, hr⟩ := IsPRadical.pow_mem (algebraMap R S) p s
    have hs : ((1 : S) ⊗ₜ[R] s) ^ p ^ n = (s ⊗ₜ[R] (1 : S)) ^ p ^ n := by
      simp only [Algebra.TensorProduct.tmul_pow, one_pow, ← hr,
        Algebra.TensorProduct.tmul_one_eq_one_tmul]
    exact ⟨p ^ n, by
      simpa only [h0, Ideal.span_singleton_zero, Ideal.zero_eq_bot, Ideal.mem_bot] using
      TauCeti.sub_pow_prime_pow_mem_span Fact.out hs⟩
  -- Hence the multiplication map is injective, so `S` is an epimorphic `R`-algebra.
  have : Algebra.IsEpi R S := by
    suffices h : Function.Injective (Algebra.TensorProduct.lmul' R (S := S)).toRingHom from ⟨h⟩
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hne
    exact RingHom.not_flat_of_surjective_of_ker_le_jacobson
      (Algebra.TensorProduct.lmul' R (S := S)).toRingHom
      (Algebra.TensorProduct.lmul'_surjective R S)
      (hmul.trans (nilradical_le_jacobson _)) hne (WeaklyEtale.flat_lmul' R S)
  -- The map is a homeomorphism on spectra, hence faithfully flat.
  have : Module.FaithfullyFlat R S := .of_comap_surjective
    (IsPRadical.isHomeomorph_comap (algebraMap R S) p).surjective
  -- A faithfully flat epimorphism is an isomorphism.
  exact ⟨FaithfulSMul.algebraMap_injective R S, fun s ↦
    (Algebra.IsEffective.of_faithfullyFlat R S s).1
      (by simp [(Algebra.isEpi_iff_forall_one_tmul_eq R S).1 inferInstance s])⟩

end Algebra.WeaklyEtale

namespace TauCeti

open TensorAlong

variable {k : Type*} [CommRing k] {p : ℕ} [Fact p.Prime] (hk : (p : k) = 0)
  (A : Type*) [CommRing A] [Algebra k A]

/-- **The relative Frobenius of a weakly étale algebra is an isomorphism.** -/
theorem relativeFrobeniusAlgHom_bijective [Algebra.WeaklyEtale k A] :
    Function.Bijective (relativeFrobeniusAlgHom hk A) := by
  let := (relativeFrobeniusAlgHom hk A).toRingHom.toAlgebra
  have : IsScalarTower k (TensorAlong (powRingHom k p hk) A) A :=
    .of_algebraMap_eq fun c ↦ by
      simp [RingHom.algebraMap_toAlgebra, Algebra.algebraMap_eq_smul_one]
  have : Algebra.WeaklyEtale (TensorAlong (powRingHom k p hk) A) A :=
    .of_restrictScalars k _ A (Algebra.WeaklyEtale.flat_lmul' k _)
  have : IsPRadical (algebraMap (TensorAlong (powRingHom k p hk) A) A) p := by
    refine ⟨fun a ↦ ⟨1, tmul 1 a, ?_⟩, fun x hx ↦ mem_pNilradical.2 ⟨1, ?_⟩⟩
    · simp [RingHom.algebraMap_toAlgebra]
    · have h : relativeFrobeniusAlgHom hk A x = 0 := by
        simpa [RingHom.algebraMap_toAlgebra] using hx
      rw [pow_one, ← one_tmul_relativeFrobeniusAlgHom, h, tmul_zero]
  simpa [RingHom.algebraMap_toAlgebra] using
    Algebra.WeaklyEtale.bijective_algebraMap_of_isPRadical (S := A) p
      (natCast_eq_zero_of_algebra hk (TensorAlong (powRingHom k p hk) A))

variable {A}

/-- An algebra whose relative Frobenius is surjective is formally unramified. -/
theorem formallyUnramified_of_relativeFrobeniusAlgHom_surjective
    (h : Function.Surjective (relativeFrobeniusAlgHom hk A)) :
    Algebra.FormallyUnramified k A := by
  refine Algebra.FormallyUnramified.iff_forall_D_eq_zero.2 fun a ↦ ?_
  obtain ⟨x, rfl⟩ := h a
  induction x using TensorAlong.inductionOn with
  | tmul c a =>
    simp [Derivation.leibniz_pow, natCast_eq_zero_of_algebra hk A, ← Nat.cast_smul_eq_nsmul A]
  | add x y hx hy => simp [hx, hy]

/-- **Étale algebras are detected by the relative Frobenius**: a flat algebra of finite presentation
over a ring in which the prime `p` vanishes is étale if and only if its relative Frobenius is
surjective, in which case it is bijective by `TauCeti.relativeFrobeniusAlgHom_bijective`. -/
theorem etale_iff_relativeFrobeniusAlgHom_surjective [Module.Flat k A]
    [Algebra.FinitePresentation k A] :
    Algebra.Etale k A ↔ Function.Surjective (relativeFrobeniusAlgHom hk A) :=
  ⟨fun _ ↦ (relativeFrobeniusAlgHom_bijective hk A).2, fun h ↦
    have := formallyUnramified_of_relativeFrobeniusAlgHom_surjective hk h
    .of_formallyUnramified_of_flat⟩

end TauCeti

namespace Algebra.WeaklyEtale

open TauCeti

/-- **The relative Frobenius of a weakly étale algebra is an isomorphism**: the square formed by
the Frobenius maps of `A` and `B` is a pushout. -/
@[stacks 0F6W]
theorem isPushout_frobenius (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [WeaklyEtale A B]
    (p : ℕ) [Fact p.Prime] [CharP A p] [CharP B p] :
    CategoryTheory.IsPushout (CommRingCat.ofHom (frobenius A p))
      (CommRingCat.ofHom (algebraMap A B))
      (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (frobenius B p)) := by
  have hA : (p : A) = 0 := CharP.cast_eq_zero A p
  have h {C : Type u} [CommRing C] (f : A →+* C) :
      CategoryTheory.IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom (algebraMap A B))
        (CommRingCat.ofHom (algebraMap C (TensorAlong f B)))
        (CommRingCat.ofHom (TensorAlong.includeRightRingHom f B)) := by
    let := f.toAlgebra
    have key : TensorAlong.includeRightRingHom f B =
        (Algebra.TensorProduct.includeRight : B →ₐ[A] C ⊗[A] B).toRingHom :=
      RingHom.ext fun x ↦ (TensorAlong.includeRightRingHom_apply x).trans (TensorAlong.tmul_def 1 x)
    rw [key]
    -- By definition, `TensorAlong f B` is `C ⊗[A] B`, with `includeLeftRingHom` as algebra map.
    exact CommRingCat.isPushout_tensorProduct A C B
  refine (h (powRingHom A p hA)).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (RingEquiv.ofBijective _ (relativeFrobeniusAlgHom_bijective hA B)).toCommRingCatIso ?_ ?_ ?_ ?_
  all_goals ext; simp [frobenius_def, Algebra.algebraMap_eq_smul_one]

/-- **A weakly étale algebra over a perfect ring in which `p = 0` is perfect.** This applies in
particular to étale algebras. -/
theorem perfectRing (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [WeaklyEtale A B]
    (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) [PerfectRing A p] : PerfectRing B p := by
  have hf : Function.Bijective (powRingHom A p hA) := by
    simpa only [← powRingHom_apply hA] using PerfectRing.bijective_frobenius (R := A) (p := p)
  refine ⟨?_⟩
  convert (relativeFrobeniusAlgHom_bijective hA B).comp (TensorAlong.includeRight_bijective hf)
  simp

end Algebra.WeaklyEtale
