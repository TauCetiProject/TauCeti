/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.RankZero.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Comap
public import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Classification of oriented rank-zero bundles

The unique homeomorphism over the identity sends every vector to the zero of its
corresponding target fibre. It preserves orientation precisely when the positive
clopen loci agree, equivalently when the native integral degree-zero Euler classes agree.

## References

* Husemoller, *Fibre Bundles*, third edition, Chapter 3, Section 2, pp. 26–27.
* May, *A Concise Course in Algebraic Topology*, Chapter 18, pp. 137–138.

Author: jcguu95@gmail.com; aided by Muse Spark and Codex.
-/

@[expose] public section
noncomputable section

open Bundle CategoryTheory MonoidalCategory Module

namespace TauCeti

universe w

section FiberEquiv

variable {B : Type w} [TopologicalSpace B]
  (F : Type*) [TopologicalSpace F] [Subsingleton F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (F' : Type*) [TopologicalSpace F'] [Subsingleton F']
  (E' : B → Type w) [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E']

/-- The unique continuous linear equivalence between the two zero fibres. -/
def rankZeroFiberEquiv (b : B) : E b ≃L[ℝ] E' b := by
  haveI := subsingleton_fiber_of_subsingleton F E b
  haveI := subsingleton_fiber_of_subsingleton F' E' b
  exact
    { toLinearEquiv := LinearEquiv.ofSubsingleton (R := ℝ) (E b) (E' b)
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

/-- The fibre equivalence sends each vector to zero. -/
@[simp]
lemma rankZeroFiberEquiv_apply (b : B) (v : E b) :
    rankZeroFiberEquiv F E F' E' b v = 0 := rfl

/-- The inverse fibre equivalence also sends each vector to zero. -/
@[simp]
lemma rankZeroFiberEquiv_symm_apply (b : B) (v : E' b) :
    (rankZeroFiberEquiv F E F' E' b).symm v = 0 := rfl

end FiberEquiv

section Homeomorph

variable {B : Type w} [TopologicalSpace B]
  (F : Type*) [TopologicalSpace F] [Subsingleton F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (F' : Type*) [TopologicalSpace F'] [Subsingleton F']
  (E' : B → Type w) [TopologicalSpace (TotalSpace F' E')] [∀ b, Zero (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E']

/-- The total-space homeomorphism is projection followed by the target zero section. -/
def rankZeroHomeomorph : TotalSpace F E ≃ₜ TotalSpace F' E' where
  toFun := fun v ↦ zeroSection F' E' v.proj
  invFun := fun v ↦ zeroSection F E v.proj
  left_inv v := by
    rcases v with ⟨b, x⟩
    have := subsingleton_fiber_of_subsingleton F E b
    exact congrArg (TotalSpace.mk' F b) (Subsingleton.elim 0 x)
  right_inv v := by
    rcases v with ⟨b, x⟩
    have := subsingleton_fiber_of_subsingleton F' E' b
    exact congrArg (TotalSpace.mk' F' b) (Subsingleton.elim 0 x)
  continuous_toFun := by
    let h := (Equiv.ofBijective (π F' E') (bijective_proj_of_subsingleton F' E'))
      |>.toHomeomorphOfContinuousOpen (FiberBundle.continuous_proj F' E')
        (FiberBundle.isOpenMap_proj F' E')
    apply (h.symm.continuous.comp (FiberBundle.continuous_proj F E)).congr
    intro v
    apply (bijective_proj_of_subsingleton F' E').injective
    exact h.apply_symm_apply v.proj
  continuous_invFun := by
    let h := (Equiv.ofBijective (π F E) (bijective_proj_of_subsingleton F E))
      |>.toHomeomorphOfContinuousOpen (FiberBundle.continuous_proj F E)
        (FiberBundle.isOpenMap_proj F E)
    apply (h.symm.continuous.comp (FiberBundle.continuous_proj F' E')).congr
    intro v
    apply (bijective_proj_of_subsingleton F E).injective
    exact h.apply_symm_apply v.proj

/-- The forward map uses the target zero section. -/
@[simp]
lemma rankZeroHomeomorph_apply (v : TotalSpace F E) :
    rankZeroHomeomorph F E F' E' v = zeroSection F' E' v.proj := rfl

/-- The inverse map uses the source zero section. -/
@[simp]
lemma rankZeroHomeomorph_symm_apply (v : TotalSpace F' E') :
    (rankZeroHomeomorph F E F' E').symm v = zeroSection F E v.proj := rfl

/-- The homeomorphism covers the identity of the base. -/
@[simp]
lemma rankZeroHomeomorph_proj (v : TotalSpace F E) :
    (rankZeroHomeomorph F E F' E' v).proj = v.proj := rfl

/-- Any map over the identity is the canonical map, since the target fibres are points. -/
lemma eq_rankZeroHomeomorph (h : TotalSpace F E → TotalSpace F' E')
    (hh : ∀ v, (h v).proj = v.proj) : h = rankZeroHomeomorph F E F' E' := by
  funext v
  apply (bijective_proj_of_subsingleton F' E').injective
  exact hh v

/-- The canonical homeomorphism is the only homeomorphism over the identity. -/
lemma homeomorph_eq_rankZeroHomeomorph (h : TotalSpace F E ≃ₜ TotalSpace F' E')
    (hh : ∀ v, (h v).proj = v.proj) : h = rankZeroHomeomorph F E F' E' :=
  Homeomorph.ext fun v ↦ congrFun (eq_rankZeroHomeomorph F E F' E' h hh) v



end Homeomorph

section Pullback

variable {B : Type w} [TopologicalSpace B]
  (F : Type*) [TopologicalSpace F] [Subsingleton F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (F' : Type*) [TopologicalSpace F'] [Subsingleton F']
  (E' : B → Type w) [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E']

/-- The total-space comparison commutes with the native pullback lift. -/
lemma rankZeroHomeomorph_pullback {B' : Type w} [TopologicalSpace B'] (f : C(B', B))
    (v : TotalSpace F ((⇑f) *ᵖ E)) :
    rankZeroHomeomorph F E F' E' (Pullback.lift f v) =
      Pullback.lift f (rankZeroHomeomorph F ((⇑f) *ᵖ E) F' ((⇑f) *ᵖ E') v) := rfl


end Pullback

section NativeOrientation

variable {B : Type w} [TopologicalSpace B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  (F' : Type*) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [Subsingleton F']
  (E' : B → Type w) [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)]
  [FiberBundle F' E'] [VectorBundle ℝ F' E']

omit [NormedSpace ℝ F] [VectorBundle ℝ F E] [NormedSpace ℝ F'] [VectorBundle ℝ F' E'] in
/-- The total-space map is induced by the continuous linear fibre equivalences. -/
lemma rankZeroHomeomorph_mk (b : B) (v : E b) :
    rankZeroHomeomorph F E F' E' (TotalSpace.mk' F b v) =
      TotalSpace.mk' F' b (rankZeroFiberEquiv F E F' E' b v) := rfl

variable {F E F' E'} {ι : Type*} [IsEmpty ι]

namespace VectorBundleOrientation

variable (o : VectorBundleOrientation F E ι) (o' : VectorBundleOrientation F' E' ι)

/-- The canonical comparison preserves orientations exactly when their positive loci agree. -/
lemma rankZeroFiberEquiv_preserves_iff_positiveLocus :
    (∀ b, Orientation.map ι (rankZeroFiberEquiv F E F' E' b).toLinearEquiv (o b) = o' b) ↔
      {b | o b = positiveOrientation} = {b | o' b = positiveOrientation} := by
  constructor
  · intro h
    ext b
    change o b = positiveOrientation ↔ o' b = positiveOrientation
    constructor
    · intro hb
      rw [← h b, hb, Orientation.map_positiveOrientation_of_isEmpty]
    · intro hb
      apply (Orientation.map ι (rankZeroFiberEquiv F E F' E' b).toLinearEquiv).injective
      rw [h b, hb, Orientation.map_positiveOrientation_of_isEmpty]
  · intro h b
    have hb := Set.ext_iff.mp h b
    rcases o.eq_positiveOrientation_or_eq_neg b with hp | hn
    · rw [hp, Orientation.map_positiveOrientation_of_isEmpty, (hb.mp hp)]
    · have hn' : o' b = -positiveOrientation :=
        (o'.eq_positiveOrientation_or_eq_neg b).resolve_left fun hp' ↦
          Module.Ray.ne_neg_self _ ((hb.mpr hp').symm.trans hn)
      have hneg : Orientation.map ι
          (rankZeroFiberEquiv F E F' E' b).toLinearEquiv (-positiveOrientation) =
            -Orientation.map ι (rankZeroFiberEquiv F E F' E' b).toLinearEquiv
              positiveOrientation := Module.Ray.map_neg _ _
      rw [hn, hneg, Orientation.map_positiveOrientation_of_isEmpty, hn']

/-- Integral Euler classes of rank-zero bundles detect their actual positive clopen loci.
The universe lift of the integers only accommodates the universe of the base. -/
lemma rankZeroEulerClass_eq_iff_positiveLocus :
    o.rankZeroEulerClass (ULift.{w} ℤ) = o'.rankZeroEulerClass (ULift.{w} ℤ) ↔
      {b | o b = positiveOrientation} = {b | o' b = positiveOrientation} := by
  classical
  constructor
  · intro h
    ext b
    have hb := congrArg (fun u ↦ (singularCohomologyZeroEval b u).down) h
    rw [singularCohomologyZeroEval_rankZeroEulerClass,
      singularCohomologyZeroEval_rankZeroEulerClass] at hb
    by_cases hp : o b = positiveOrientation <;>
      by_cases hp' : o' b = positiveOrientation <;> simp_all
  · intro h
    apply singularCohomologyZero_ext
    intro b
    rw [singularCohomologyZeroEval_rankZeroEulerClass,
      singularCohomologyZeroEval_rankZeroEulerClass]
    exact if_congr (Set.ext_iff.mp h b) rfl rfl

/-- The unique underlying bundle comparison preserves orientation if and only if the native
integral Euler classes agree. -/
lemma rankZeroFiberEquiv_preserves_iff_eulerClass :
    (∀ b, Orientation.map ι (rankZeroFiberEquiv F E F' E' b).toLinearEquiv (o b) = o' b) ↔
      o.rankZeroEulerClass (ULift.{w} ℤ) = o'.rankZeroEulerClass (ULift.{w} ℤ) :=
  (rankZeroFiberEquiv_preserves_iff_positiveLocus o o').trans
    (rankZeroEulerClass_eq_iff_positiveLocus o o').symm

/-- An orientation-preserving comparison stays orientation-preserving after pullback. -/
lemma rankZeroFiberEquiv_preserves_pullback {B' : Type w} [TopologicalSpace B']
    (f : C(B', B))
    (h : ∀ b, Orientation.map ι (rankZeroFiberEquiv F E F' E' b).toLinearEquiv (o b) = o' b) :
    ∀ b', Orientation.map ι
      (rankZeroFiberEquiv F ((⇑f) *ᵖ E) F' ((⇑f) *ᵖ E') b').toLinearEquiv
        (o.pullback f b') = o'.pullback f b' := by
  apply (rankZeroFiberEquiv_preserves_iff_eulerClass _ _).mpr
  rw [rankZeroEulerClass_pullback, rankZeroEulerClass_pullback]
  exact congrArg (TopCat.singularCohomologyMap (TopCat.ofHom f) 0)
    ((rankZeroFiberEquiv_preserves_iff_eulerClass o o').mp h)

end VectorBundleOrientation

variable (F E F' E')


end NativeOrientation

end TauCeti
