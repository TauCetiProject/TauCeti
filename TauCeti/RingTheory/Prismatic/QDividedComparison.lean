/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCofiberSpan
public import TauCeti.RingTheory.Prismatic.NygaardImage
public import TauCeti.RingTheory.Prismatic.QDividedCompletion

/-!
# Graded comparison for the completed q-divided root algebra

The closed span of the reduced monomials of exponent below `p` is the image ring,
hence identified with the quotient by the first Nygaard step. The same calculation
in degree `n` identifies the cofiber with the closed span up to `p * (n+1)`, with
the action through Frobenius. This is the explicit algebra model of Bhatt and Scholze,
*Prisms and prismatic cohomology*, §12.2.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe u v w

namespace TauCeti.Prismatic.QDividedAlgebra

open QCrys Nygaard rootExponents

variable {A : Type u} [CommRing A] (K : Type v) [Field K] [Algebra A K]
  (q : A) (p : ℕ)

local notation "δ" => qInteger q p
local notation "B" => algebra K q (@weight p)
local notation "I" => span {(p : A), δ}
local notation "C" => AdicCompletion (Ideal.map (algebraMap A B) I) B
local notation "D" => algebraMap A C δ

/-- The closed span in the reduction of all normalized monomials of exponent below `m`. -/
@[expose] def truncatedSpan (m : ℕ) : Submodule A (C ⧸ span {D}) :=
  let π := Ideal.Quotient.mk (span {D})
  ⨅ k : ℕ, Submodule.span A ((fun i ↦ π (algebraMap B C (generator K q weight i))) ''
    {i : rootExponents p | (i : ℚ≥0) < ↑m}) ⊔ I ^ k • ⊤

variable {K q p} [FaithfulSMul A K] {φ : A ≃+* A} {f : K →+* K}
  [IsAdicComplete (span {(p : A), qInteger q p}) A]
  (hp : p.Prime) (hq : φ q = q ^ p) (hd : IsLeftRegular (qInteger q p))
  (hf : ∀ a, f (algebraMap A K a) = algebraMap A K (φ a))
  (hdiv : ∀ k : ℕ, ∃ l : ℕ, ∀ a, qInteger q p * a ∈
    span {(p : A), qInteger q p} ^ l → a ∈ span {(p : A), qInteger q p} ^ k)

local notation "Ψ" => completedFrobenius hp hq hd hf
local notation "hD" => isRegular_completed hp hq hd K
local notation "T" => truncatedSpan K q p

include hp hq hd hdiv in
/-- The cutoff defining the closed span is sharp. Reduction and adic closure do not
introduce any individual monomial of exponent at or above the cutoff. -/
theorem generator_mem_truncatedSpan_iff (m : ℕ) (i : rootExponents p) :
    Ideal.Quotient.mk (span {D}) (algebraMap B C (generator K q weight i)) ∈ T m ↔
      (i : ℚ≥0) < m := by
  have := (algebraMap A K).domain_nontrivial
  have := IsHausdorff.quotient_span_singleton_of_continuous_division hdiv
  let c := completedBasis hp hq hd K
  have h := c.mk_mem_closedSpan_iff (d := δ)
    {j : rootExponents p | (j : ℚ≥0) < m} (c.b i)
  simp only [truncatedSpan, Submodule.mem_iInf]
  simp only [c, completedBasis_b] at h
  rw [h, ← completedBasis_b hp hq hd]
  refine ⟨fun hi ↦ Classical.byContradiction fun he ↦ ?_, fun hi j hj ↦ ?_⟩
  · have h' := hi i he
    rw [AdicBasis.coord_b_self] at h'
    have hj : δ ∈ Ring.jacobson A := IsAdicComplete.le_jacobson I (subset_span (by simp))
    have ht := (eq_top_iff_one _).mpr ((span_singleton_le_iff_mem _).mpr hj
      (mem_span_singleton.mpr h'))
    rw [← jacobson_bot, jacobson_eq_top_iff] at ht
    exact bot_ne_top ht
  · rw [AdicBasis.coord_b_ne _ (show j ≠ i from fun he ↦ hj (he.symm ▸ hi))]
    exact dvd_zero _

include hp hq hd hdiv in
/-- At every step the closed span gains at least the boundary monomial. -/
theorem strictMono_truncatedSpan : StrictMono (T) := by
  intro m n hmn
  refine lt_of_le_of_ne ?_ ?_
  · unfold truncatedSpan
    refine iInf_mono fun _ ↦ sup_le_sup (Submodule.span_mono (Set.image_mono ?_)) le_rfl
    exact fun i hi ↦ lt_trans (show (i : ℚ≥0) < m from hi) (Nat.cast_lt.mpr hmn)
  intro h
  have hm := generator_mem_truncatedSpan_iff (K := K) hp hq hd hdiv m
    (m : rootExponents p)
  rw [h, generator_mem_truncatedSpan_iff hp hq hd hdiv, Subsemiring.coe_natCast] at hm
  exact lt_irrefl _ (hm.mp (by exact_mod_cast hmn))

include hdiv in
/-- The image ring, canonically isomorphic to `C / Fil¹` by
`Nygaard.quotientFilOneEquivImageRing`, is the entire first block of monomials. -/
theorem imageRing_eq_truncatedSpan :
    (↑(imageRing Ψ D) : Set (C ⧸ span {D})) = ↑(T p) := by
  have h := range_grDividedFrobenius_completed hp hq hd hf hdiv 0
  change Set.range (grDividedFrobenius Ψ hD 0) = ↑(T (p * (0 + 1))) at h
  rw [show p * (0 + 1) = p by simp] at h
  ext x
  rw [← h, SetLike.mem_coe, ← mem_dividedImage_zero (hd := hD), mem_dividedImage]

include hdiv in
/-- The truncated span at the cutoff for degree `n` is already stable for the
twisted action of the whole completed ring. -/
theorem mem_frobeniusSpan_truncatedSpan_iff (n : ℕ) (x : C ⧸ span {D}) :
    x ∈ frobeniusSpan Ψ (d := D) ↑(T (p * (n + 1))) ↔ x ∈ T (p * (n + 1)) :=
  mem_frobeniusSpan_iff Ψ hD n (range_grDividedFrobenius_completed hp hq hd hf hdiv n) x

/-- In the derived category the cofiber of the inclusion of Nygaard ideals is
the truncated span in degree zero, with scalar action through Frobenius. -/
def grCofiberTruncatedSpanIso [HasDerivedCategory.{w} (ModuleCat.{v} C)] (n : ℕ) :
    Q.obj (grCofiber Ψ (span {D}) n) ≅ (singleFunctor (ModuleCat C) 0).obj
      (ModuleCat.of C (frobeniusSpan Ψ (d := D) ↑(T (p * (n + 1))))) :=
  grCofiberSpanIso Ψ hD n (range_grDividedFrobenius_completed hp hq hd hf hdiv n)

/-- The comparison is the one induced by divided Frobenius. -/
@[reassoc]
theorem grCofiberTruncatedSpanIso_hom_subtype
    [HasDerivedCategory.{w} (ModuleCat.{v} C)] (n : ℕ) :
    let S := singleFunctor (ModuleCat C) 0
    (grCofiberTruncatedSpanIso hp hq hd hf hdiv n).hom ≫
      S.map (ModuleCat.ofHom (frobeniusSpan Ψ (d := D) ↑(T (p * (n + 1)))).subtype) =
      (grCofiberIso Ψ (span {D}) n).hom ≫ S.map (grDividedFrobeniusHom Ψ hD n) :=
  grCofiberSpanIso_hom_subtype Ψ hD n
    (range_grDividedFrobenius_completed hp hq hd hf hdiv n)

end TauCeti.Prismatic.QDividedAlgebra
