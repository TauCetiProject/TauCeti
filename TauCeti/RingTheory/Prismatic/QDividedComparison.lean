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
def truncatedSpan (m : ℕ) : Submodule A (C ⧸ span {D}) :=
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
