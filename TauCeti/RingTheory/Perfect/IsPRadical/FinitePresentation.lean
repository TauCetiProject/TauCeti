/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.RingTheory.Extension.Presentation.Core
import TauCeti.RingTheory.Perfect.IsPRadical.Basic

/-!
# Finitely presented algebras along `p`-radical ring maps

Let `i : K →+* L` be a `p`-radical ring map (Mathlib's `IsPRadical`) of rings in which the prime `p`
vanishes. It need not be of finite type: the map from a ring to its perfection usually is not. This
file shows that nevertheless every finitely presented `L`-algebra comes from a finitely presented
`K`-algebra, up to a `p`-radical map.

For this, `i` is approximated by finitely presented `p`-radical maps: every finite subset of `L`
lies in the image of a finitely presented `K`-algebra `D` with a `p`-radical map `D → L`. If the
subset consists of `x₁, …, xₘ` and `x_k ^ p ^ N` is the image of `a_k`, one can take for `D` the
algebra `(K / p)[X₁, …, Xₘ] / (X_k ^ p ^ N - a_k)`. If the coefficients of a presentation of an
`L`-algebra `C` lie in the image of `D`, then `C` is the base change along `D → L` of a finitely
presented `D`-algebra, which maps to `C` by a `p`-radical map since such maps are stable under base
change.

## Main results

* `IsPRadical.exists_finitePresentation_subset_range`: a finite subset of the target of a
  `p`-radical map lies in the image of a finitely presented `K`-algebra with a `p`-radical map to
  `L`.
* `Algebra.Presentation.isPRadical_modelOfHasCoeffs`: descending the coefficients of a presentation
  along a `p`-radical map changes the presented algebra by a `p`-radical map.
* `IsPRadical.exists_finitePresentation_comp_eq`: a `p`-radical map followed by a finitely presented
  map to a ring in which `p = 0` can be rewritten as a finitely presented map followed by a
  `p`-radical one.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 3.10 and Proposition 3.11, for the perfections of finitely presented
  algebras to which this applies.
-/

public section

open scoped TensorProduct

namespace IsPRadical

universe u v w

variable {K : Type u} {L : Type v} [CommRing K] [CommRing L] (i : K →+* L) {p : ℕ}
  [hp : Fact p.Prime] [IsPRadical i p]

/-- **Approximation of `p`-radical maps by finitely presented ones.** Let `i : K →+* L` be
`p`-radical with `p = 0` in `L`. Every finite subset of `L` lies in the image of a finitely
presented `K`-algebra `D`, in which `p = 0`, with a `p`-radical map `D →+* L` over `K`. -/
theorem exists_finitePresentation_subset_range (hL : (p : L) = 0) {s : Set L} (hs : s.Finite) :
    ∃ (D : Type u) (_ : CommRing D) (j : K →+* D) (f : D →+* L),
      (p : D) = 0 ∧ j.FinitePresentation ∧ IsPRadical f p ∧ f.comp j = i ∧ s ⊆ Set.range f := by
  obtain ⟨m, x, -, rfl⟩ := hs.fin_param
  obtain ⟨N, a, ha⟩ := IsPRadical.pow_mem_of_finite i p x
  -- `D` is `K[X₁, …, Xₘ]` modulo `p` and the relations `X_k ^ p ^ N = a_k`.
  let I : Ideal (MvPolynomial (Fin m) K) :=
    .span (insert (p : MvPolynomial (Fin m) K) (Set.range fun k ↦ .X k ^ p ^ N - .C (a k)))
  let D := MvPolynomial (Fin m) K ⧸ I
  have hI : I.FG := Submodule.fg_span ((Set.finite_range _).insert _)
  let j : K →+* D := algebraMap K D
  have hD : (p : D) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inl rfl))
  let f : D →+* L := Ideal.Quotient.lift I (MvPolynomial.eval₂Hom i x) <| by
    refine fun P hP ↦ RingHom.mem_ker.1 (Ideal.span_le.2 ?_ hP)
    rintro _ (rfl | ⟨k, rfl⟩)
    · simp [hL]
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow]
      simp [ha]
  have hfj : f.comp j = i := RingHom.ext fun c ↦ MvPolynomial.eval₂_C ..
  refine ⟨D, inferInstance, j, f, hD, RingHom.finitePresentation_algebraMap.2 (.quotient hI),
    ?_, hfj, ?_⟩
  · have : IsPRadical (f.comp j) p := hfj ▸ ‹_›
    have : NeZero p := ⟨hp.out.ne_zero⟩
    refine .of_comp j f (Algebra.exists_algebraMap_eq_pow_of_adjoin_eq_top hD
      (s := Set.range fun k ↦ Ideal.Quotient.mkₐ K I (.X k)) ?_ ?_)
    · rw [Set.range_comp', ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top]
      exact (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective K I)
    · rintro _ ⟨k, rfl⟩
      exact ⟨N, a k, (Ideal.Quotient.eq.2 (Ideal.subset_span (Or.inr (Set.mem_range_self k)))).symm⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨Ideal.Quotient.mk I (.X k), MvPolynomial.eval₂_X ..⟩

/-- Let `K → L` be `p`-radical and let `C` be an `L`-algebra with a presentation whose coefficients
come from `K`. If the prime `p` vanishes in `C`, then the map to `C` from the `K`-algebra with the
same presentation is `p`-radical. -/
theorem _root_.Algebra.Presentation.isPRadical_modelOfHasCoeffs {K L C ι σ : Type*}
    [CommRing K] [CommRing L] [CommRing C] [Algebra K L] [Algebra L C] [Algebra K C]
    [IsScalarTower K L C] {p : ℕ} [Fact p.Prime] [IsPRadical (algebraMap K L) p]
    (P : Algebra.Presentation L C ι σ) [P.HasCoeffs K] (hC : (p : C) = 0) :
    IsPRadical ((((P.tensorModelOfHasCoeffsEquiv K).toAlgHom.restrictScalars K).comp
      Algebra.TensorProduct.includeRight : P.ModelOfHasCoeffs K →ₐ[K] C) :
        P.ModelOfHasCoeffs K →+* C) p := by
  let φ : P.ModelOfHasCoeffs K →ₐ[K] C :=
    ((P.tensorModelOfHasCoeffsEquiv K).toAlgHom.restrictScalars K).comp
      Algebra.TensorProduct.includeRight
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower K (P.ModelOfHasCoeffs K) C := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : Algebra.IsPushout K L (P.ModelOfHasCoeffs K) C :=
    ⟨.of_equiv (P.tensorModelOfHasCoeffsEquiv K).toLinearEquiv fun _ ↦ rfl⟩
  exact .of_isPushout K L hC

/-- **A `p`-radical map followed by a finitely presented map** can be rewritten as a finitely
presented map followed by a `p`-radical one, if the prime `p` vanishes in the target: for
`i : K →+* L` `p`-radical and `h : L →+* C` finitely presented with `p = 0` in `C`, there is a
finitely presented `K`-algebra `D` with a `p`-radical map `D →+* C` over `K`. -/
theorem exists_finitePresentation_comp_eq {C : Type w} [CommRing C] {h : L →+* C}
    (hh : h.FinitePresentation) (hC : (p : C) = 0) :
    ∃ (D : Type u) (_ : CommRing D) (j : K →+* D) (f : D →+* C),
      j.FinitePresentation ∧ IsPRadical f p ∧ f.comp j = h.comp i := by
  -- Replace `K → L` by its base change `R → T` to `R = K / p`; the map `h` factors through `T`.
  algebraize [i, h, h.comp i]
  let R := K ⧸ Ideal.span {(p : K)}
  let T := R ⊗[K] L
  let : Algebra L T := Algebra.TensorProduct.rightAlgebra
  have hR : (p : R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self (p : K))
  have hT : (p : T) = 0 := by rw [← map_natCast (algebraMap R T), hR, map_zero]
  have : IsPRadical (algebraMap K L) p := ‹IsPRadical i p›
  have : IsPRadical (algebraMap R T) p := .of_isPushout K L hT
  let r : L →ₐ[K] T := Algebra.TensorProduct.includeRight
  let t : T →ₐ[K] C := Algebra.TensorProduct.lift
    (Ideal.Quotient.liftₐ _ (Algebra.ofId K C) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      rw [map_mul, map_natCast, hC, zero_mul])
    (IsScalarTower.toAlgHom K L C) fun _ _ ↦ .all _ _
  have htr : (t : T →+* C).comp r = h :=
    congr(($(Algebra.TensorProduct.lift_comp_includeRight _ (IsScalarTower.toAlgHom K L C)
      fun _ _ ↦ .all _ _) : L →+* C))
  have ht : (t : T →+* C).FinitePresentation :=
    .of_comp_finiteType (r : L →+* T) (htr ▸ hh) <| .of_surjective _ <|
      Algebra.TensorProduct.includeRight_surjective _ Ideal.Quotient.mk_surjective
  -- Choose a finitely presented `R`-algebra `D` containing the coefficients of a presentation.
  let := (t : T →+* C).toAlgebra
  have : Algebra.FinitePresentation T C := ht
  let P := Algebra.Presentation.ofFinitePresentation T C
  obtain ⟨D, _, j, f, -, hj, hf, hfj, hP⟩ :=
    exists_finitePresentation_subset_range (algebraMap R T) (p := p) hT P.finite_coeffs
  algebraize [f, (algebraMap T C).comp f]
  have : P.HasCoeffs D := ⟨hP⟩
  -- Then the `D`-algebra with the same presentation maps to `C` by a `p`-radical map.
  have : IsPRadical (algebraMap D T) p := hf
  refine ⟨P.ModelOfHasCoeffs D, inferInstance,
    ((algebraMap D (P.ModelOfHasCoeffs D)).comp j).comp (algebraMap K R), _, ?_,
    P.isPRadical_modelOfHasCoeffs hC, ?_⟩
  · refine ((RingHom.finitePresentation_algebraMap.2 inferInstance).comp hj).comp ?_
    exact RingHom.finitePresentation_algebraMap.2 (.quotient (Submodule.fg_span_singleton _))
  · rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, AlgHom.comp_algebraMap]
    ext x
    calc t (f (j (algebraMap K R x))) = t (algebraMap K T x) := by
          rw [IsScalarTower.algebraMap_apply K R T, ← hfj, RingHom.comp_apply]
      _ = h (i x) := t.commutes x

end IsPRadical
