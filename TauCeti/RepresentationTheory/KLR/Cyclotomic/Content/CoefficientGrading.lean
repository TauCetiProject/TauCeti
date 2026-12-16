/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.CoefficientGrading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Grading

/-!
# Total gradings on fixed-content cyclotomic algebras

Over a graded coefficient ring, the fixed-content cyclotomic algebra inherits the total grading
of the all-sequence algebra. Its pieces are additive subgroups rather than submodules over the
whole coefficient ring: multiplying by a coefficient of degree `a` raises degree by `a`.
Compression to a content block preserves degrees and is surjective in each degree. When the
parameters are homogeneous over the coefficient grading (`P.IsHomogeneousOver 𝓑`), these pieces
form a grading of the block, whose homogeneous components are the ambient homogeneous components.

This applies in particular to universal filtered parameters, with their coefficients graded by
missing degree. It supplies the grading on individual cyclotomic blocks needed to compare them
with their homogeneous coefficient fibres. Over coefficients concentrated in degree zero, its
pieces are the usual pieces of the fixed-content cyclotomic algebra, viewed as additive subgroups;
for homogeneous parameters this recovers the usual grading.

## Implementation notes

The construction adapts the corner grading `IsIdempotentElem.grading` of
`TauCeti.RingTheory.Idempotents.Corner.Grading` from submodule pieces to additive-subgroup pieces,
since the total pieces here are not submodules over the coefficient ring. The compression,
degreewise surjectivity and internal decomposition arguments follow that file, and the
decomposition reuses its `IsIdempotentElem.decompose_mem_corner`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3, (3.1), and §4, for cyclotomic algebras over graded bases.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I B σ : Type*} [Fintype I] [DecidableEq I] [CommRing B] [SetLike σ B]
  {A : SymmetrizableDatum I} (P : Parameters A B) (𝓑 : ℤ → σ) (Λ : I → ℕ) {n : ℕ}

/-- The total-degree pieces in a fixed-content cyclotomic algebra are the intersections with
its ambient total-degree pieces. -/
def contentTotalGradedPiece (ν : I →₀ ℕ) (d : ℤ) :
    AddSubgroup (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) ν).Corner :=
  (totalGradedPiece P 𝓑 n Λ d).comap
    (NonUnitalSubsemiringClass.subtype
      (NonUnitalSubsemiring.corner (mkAlgHom (contentIdempotent ν)))).toAddMonoidHom

/-- The total-degree pieces of a content block are the preimages of the ambient pieces. -/
theorem contentTotalGradedPiece_def (ν : I →₀ ℕ) (d : ℤ) :
    contentTotalGradedPiece P 𝓑 Λ (n := n) ν d =
      (totalGradedPiece P 𝓑 n Λ d).comap
        (NonUnitalSubsemiringClass.subtype
          (NonUnitalSubsemiring.corner (mkAlgHom (contentIdempotent ν)))).toAddMonoidHom :=
  (rfl)

/-- Total homogeneity in a content block is total homogeneity of its ambient value. -/
@[simp]
theorem mem_contentTotalGradedPiece_iff (ν : I →₀ ℕ) (d : ℤ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) ν).Corner) :
    x ∈ contentTotalGradedPiece P 𝓑 Λ ν d ↔ x.val ∈ totalGradedPiece P 𝓑 n Λ d :=
  Iff.rfl

/-- Homogeneous coefficients act on a content block by raising total degree. -/
instance [SetLike.GradedMul 𝓑] (ν : I →₀ ℕ) :
    SetLike.GradedSMul 𝓑 (contentTotalGradedPiece P 𝓑 Λ (n := n) ν) where
  smul_mem a d b x hb hx := by
    rw [mem_contentTotalGradedPiece_iff, IsIdempotentElem.Corner.val_smul]
    exact SetLike.GradedSMul.smul_mem (A := 𝓑) (B := totalGradedPiece P 𝓑 n Λ) hb hx

/-- The content projection has total degree zero over a graded coefficient ring. -/
theorem mkAlgHom_contentIdempotent_mem_totalGradedPiece [SetLike.GradedOne 𝓑] (ν : I →₀ ℕ) :
    mkAlgHom (Λ := Λ) (contentIdempotent (P := P) (n := n) ν) ∈ totalGradedPiece P 𝓑 n Λ 0 := by
  rw [contentIdempotent_def, map_sum]
  exact sum_mem fun i _ => mkAlgHom_e_mem_totalGradedPiece i

section Multiplication

variable [SetLike.GradedMonoid 𝓑]

/-- Products of homogeneous elements in a content block add total degrees. -/
instance (ν : I →₀ ℕ) :
    SetLike.GradedMonoid (contentTotalGradedPiece P 𝓑 Λ (n := n) ν) where
  one_mem := mkAlgHom_contentIdempotent_mem_totalGradedPiece P 𝓑 Λ ν
  mul_mem _ _ _ _ hx hy := SetLike.mul_mem_graded (A := totalGradedPiece P 𝓑 n Λ) hx hy

/-- Compression onto a content block preserves total degree. -/
theorem compress_mem_contentTotalGradedPiece (ν : I →₀ ℕ) {d : ℤ}
    {x : CyclotomicQuiverHeckeAlgebra P n Λ} (hx : x ∈ totalGradedPiece P 𝓑 n Λ d) :
    (isIdempotentElem_mkAlgHom_contentIdempotent ν).compress x ∈
      contentTotalGradedPiece P 𝓑 Λ ν d := by
  rw [mem_contentTotalGradedPiece_iff, IsIdempotentElem.val_compress]
  have he := mkAlgHom_contentIdempotent_mem_totalGradedPiece P 𝓑 Λ (n := n) ν
  simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded he hx) he

/-- Projection from the all-sequence algebra onto a content block as a graded ring map. -/
def contentTotalProjection (ν : I →₀ ℕ) :
    totalGradedPiece P 𝓑 n Λ →+*ᵍ contentTotalGradedPiece P 𝓑 Λ (n := n) ν where
  __ := ((isIdempotentElem_mkAlgHom_contentIdempotent ν).compressAlgHom B
    (isMulCentral_mkAlgHom_contentIdempotent ν)).toRingHom
  map_mem hx := by
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      IsIdempotentElem.compressAlgHom_apply] using
      compress_mem_contentTotalGradedPiece P 𝓑 Λ ν hx

/-- The underlying ring map of total-graded projection is the usual central compression. -/
@[simp]
theorem contentTotalProjection_toRingHom (ν : I →₀ ℕ) :
    (contentTotalProjection P 𝓑 Λ (n := n) ν).toRingHom =
      ((isIdempotentElem_mkAlgHom_contentIdempotent ν).compressAlgHom B
        (isMulCentral_mkAlgHom_contentIdempotent ν)).toRingHom :=
  (rfl)

/-- The total-graded projection is the usual central compression. -/
@[simp]
theorem contentTotalProjection_apply (ν : I →₀ ℕ) (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    contentTotalProjection P 𝓑 Λ ν x =
      (isIdempotentElem_mkAlgHom_contentIdempotent ν).compressAlgHom B
        (isMulCentral_mkAlgHom_contentIdempotent ν) x :=
  (rfl)

/-- The ambient value of total-graded projection is multiplication by the content idempotent.
Not a simp lemma: the projection rule and `IsIdempotentElem.val_compressAlgHom` already simplify
its left-hand side. -/
theorem val_contentTotalProjection (ν : I →₀ ℕ) (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    (contentTotalProjection P 𝓑 Λ ν x).val = mkAlgHom (contentIdempotent ν) * x :=
  IsIdempotentElem.val_compressAlgHom _ _ _ _

/-- Every homogeneous element of a content block lifts to an ambient element of the same degree. -/
theorem contentTotalProjection_surjective_on_piece (ν : I →₀ ℕ) (d : ℤ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) ν).Corner)
    (hx : x ∈ contentTotalGradedPiece P 𝓑 Λ ν d) :
    ∃ y ∈ totalGradedPiece P 𝓑 n Λ d, contentTotalProjection P 𝓑 Λ ν y = x :=
  ⟨x.val, hx, by
    rw [contentTotalProjection_apply, IsIdempotentElem.compressAlgHom_apply,
      IsIdempotentElem.compress_val]⟩

/-- A homogeneous block element has an ordinary quiver Hecke representative of the same total
degree, followed by the cyclotomic quotient and content compression. -/
theorem mem_contentTotalGradedPiece_iff_exists (ν : I →₀ ℕ) (d : ℤ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) ν).Corner) :
    x ∈ contentTotalGradedPiece P 𝓑 Λ ν d ↔
      ∃ a ∈ QuiverHeckeAlgebra.totalGradedPiece P 𝓑 n d,
        contentTotalProjection P 𝓑 Λ ν (mkAlgHom a) = x := by
  constructor
  · intro hx
    obtain ⟨a, ha, hax⟩ := mem_totalGradedPiece_iff.mp
      ((mem_contentTotalGradedPiece_iff P 𝓑 Λ ν d x).mp hx)
    exact ⟨a, ha, by
      rw [hax, contentTotalProjection_apply, IsIdempotentElem.compressAlgHom_apply,
        IsIdempotentElem.compress_val]⟩
  · rintro ⟨a, ha, rfl⟩
    exact (contentTotalProjection P 𝓑 Λ ν).map_mem (mkAlgHom_mem_totalGradedPiece ha)

end Multiplication

section Decomposition

variable [AddSubmonoidClass σ B] [GradedRing 𝓑] [Fact (P.IsHomogeneousOver 𝓑)]

/-- The total-degree pieces give an internal direct sum on each cyclotomic content block. -/
theorem isInternal_contentTotalGradedPiece (ν : I →₀ ℕ) :
    DirectSum.IsInternal (contentTotalGradedPiece P 𝓑 Λ (n := n) ν) := by
  have he₀ := mkAlgHom_contentIdempotent_mem_totalGradedPiece P 𝓑 Λ (n := n) ν
  exact TauCeti.DirectSum.isInternal_comap (totalGradedPiece P 𝓑 n Λ) _
    (NonUnitalSubsemiringClass.subtype
      (NonUnitalSubsemiring.corner (mkAlgHom (contentIdempotent ν)))) Subtype.val_injective
    (fun _ _ => Iff.rfl) fun d x =>
      ⟨⟨_, (isIdempotentElem_mkAlgHom_contentIdempotent ν).decompose_mem_corner
        (totalGradedPiece P 𝓑 n Λ) he₀ d x⟩, rfl⟩

/-- A cyclotomic content block is graded by total degree for parameters homogeneous over the
coefficient grading. -/
instance (ν : I →₀ ℕ) : GradedRing (contentTotalGradedPiece P 𝓑 Λ (n := n) ν) where
  __ := (isInternal_contentTotalGradedPiece P 𝓑 Λ ν).chooseDecomposition

/-- Homogeneous components in a total-graded content block are the ambient components. -/
@[simp]
theorem val_decompose_contentTotalGradedPiece (ν : I →₀ ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) ν).Corner) (d : ℤ) :
    (DirectSum.decompose (contentTotalGradedPiece P 𝓑 Λ ν) x d :
      (isIdempotentElem_mkAlgHom_contentIdempotent ν).Corner).val =
      (DirectSum.decompose (totalGradedPiece P 𝓑 n Λ) x.val d :
        CyclotomicQuiverHeckeAlgebra P n Λ) :=
  TauCeti.DirectSum.map_decompose_restrict (totalGradedPiece P 𝓑 n Λ)
    (contentTotalGradedPiece P 𝓑 Λ ν)
    (NonUnitalSubsemiringClass.subtype
      (NonUnitalSubsemiring.corner (mkAlgHom (contentIdempotent ν)))) (fun _ _ hx => hx) d x

/-- Over a nonnegatively graded coefficient ring, the total grading on each cyclotomic content
block is bounded below. -/
theorem exists_forall_lt_contentTotalGradedPiece_eq_bot (ν : I →₀ ℕ)
    (h𝓑 : ∀ a < 0, ∀ b ∈ 𝓑 a, b = 0) :
    ∃ d₀ : ℤ, ∀ d < d₀, contentTotalGradedPiece P 𝓑 Λ (n := n) ν d = ⊥ := by
  obtain ⟨d₀, hd₀⟩ := exists_forall_lt_totalGradedPiece_eq_bot (P := P) (n := n) (Λ := Λ) h𝓑
  refine ⟨d₀, fun d hd => ?_⟩
  rw [contentTotalGradedPiece_def, hd₀ d hd]
  exact (AddMonoidHom.comap_bot _).trans
    ((AddMonoidHom.ker_eq_bot_iff _).mpr Subtype.val_injective)

end Decomposition

/-- Over coefficients concentrated in degree zero, each total block piece is the usual block
piece, viewed as an additive subgroup. -/
theorem toAddSubgroup_contentGradedPiece
    (h𝓑 : ∀ a (b : B), b ∈ 𝓑 a ↔ a = 0 ∨ b = 0) (ν : I →₀ ℕ) (d : ℤ) :
    (contentGradedPiece P Λ (n := n) ν d).toAddSubgroup =
      contentTotalGradedPiece P 𝓑 Λ ν d := by
  ext x
  rw [Submodule.mem_toAddSubgroup, mem_contentGradedPiece_iff, mem_contentTotalGradedPiece_iff]
  exact SetLike.ext_iff.mp (toAddSubgroup_gradedPiece P 𝓑 n Λ h𝓑 d) x.val

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
