/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Modules
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Quotient

/-!
# Partial cyclotomic quotients as induced modules

For a consecutive block placement `ι : Rₙ → Rₘ`, imposing the cyclotomic relations only on
that block gives the induced module `Rₘ ⊗_(Rₙ) Rₙ^Λ`. The equivalence sends `x ⊗ [z]` to
`[x * ι(z)]` and its inverse sends `[x]` to `x ⊗ 1`. It respects the ambient left action and
the right action of the smaller cyclotomic algebra. This is the quotient-to-tensor
identification used to obtain bases of the presenting modules from parabolic bases of `Rₘ`.
In particular the initial and final blocks on `n + 1` strands give the two presenting
modules of the cyclotomic induction resolution.

No basis theorem, flatness, or restriction on the parameters is required for this identification.
The tensor product is `TauCeti.BalancedExtension`, so the smaller algebra may be noncommutative.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.11).
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)
  (a n m : ℕ) (h : a + n ≤ m)

/-- The regular cyclotomic module with scalars restricted along the quotient map. -/
local instance : Module (QuiverHeckeAlgebra P n) (CyclotomicQuiverHeckeAlgebra P n Λ) :=
  Module.compHom _ (CyclotomicQuiverHeckeAlgebra.mkAlgHom (P := P) (n := n) (Λ := Λ)).toRingHom

private def quotientMap : QuiverHeckeAlgebra P n →ₗ[QuiverHeckeAlgebra P n]
    CyclotomicQuiverHeckeAlgebra P n Λ where
  toFun := CyclotomicQuiverHeckeAlgebra.mkAlgHom
  map_add' := map_add _
  map_smul' r z := (CyclotomicQuiverHeckeAlgebra.mkAlgHom (Λ := Λ)).map_mul r z

@[simp]
private theorem quotientMap_apply (z : QuiverHeckeAlgebra P n) :
    quotientMap P Λ n z = CyclotomicQuiverHeckeAlgebra.mkAlgHom z := (rfl)

private theorem quotientMap_surjective : Function.Surjective (quotientMap P Λ n) := by
  intro z
  obtain ⟨z, rfl⟩ := CyclotomicQuiverHeckeAlgebra.mkAlgHom_surjective z
  exact ⟨z, quotientMap_apply P Λ n z⟩

private theorem quotientRelations_eq :
    BalancedExtension.quotientRelations ↑(blockMap P a n m h)
        (quotientMap P Λ n).ker = blockCyclotomicRelations P Λ a n m h := by
  rw [BalancedExtension.quotientRelations_def, blockCyclotomicRelations_def]
  congr 1
  ext x
  simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker, quotientMap_apply,
    CyclotomicQuiverHeckeAlgebra.mkAlgHom_eq_zero_iff, RingHom.coe_coe]

/-- The partial cyclotomic quotient is the module induced from the regular module of the
smaller cyclotomic algebra. Scalars on that regular module act through the cyclotomic
quotient map. -/
def inducedEquiv :
    BalancedExtension
      (blockMap P a n m h : QuiverHeckeAlgebra P n →+* QuiverHeckeAlgebra P m)
      (CyclotomicQuiverHeckeAlgebra P n Λ) ≃ₗ[
      QuiverHeckeAlgebra P m] BlockCyclotomicModule P Λ a n m h :=
  (BalancedExtension.congr
    (blockMap P a n m h : QuiverHeckeAlgebra P n →+* QuiverHeckeAlgebra P m)
    ((quotientMap P Λ n).quotKerEquivOfSurjective
      (quotientMap_surjective P Λ n)).symm).trans
    ((BalancedExtension.quotientEquiv
      (blockMap P a n m h : QuiverHeckeAlgebra P n →+* QuiverHeckeAlgebra P m)
      (quotientMap P Λ n).ker).trans
      (Submodule.quotEquivOfEq _ _ (quotientRelations_eq P Λ a n m h)))

/-- On representatives, the induced-module identification is multiplication by the placed
block representative. -/
@[simp]
theorem inducedEquiv_tmul_mkAlgHom (x : QuiverHeckeAlgebra P m)
    (z : QuiverHeckeAlgebra P n) :
    inducedEquiv P Λ a n m h (BalancedExtension.tmul _ x
      (CyclotomicQuiverHeckeAlgebra.mkAlgHom z)) =
        mk P Λ a n m h (x * blockMap P a n m h z) := by
  rw [inducedEquiv, LinearEquiv.trans_apply, BalancedExtension.congr_tmul]
  have hz := (quotientMap P Λ n).quotKerEquivOfSurjective_symm_apply
    (quotientMap_surjective P Λ n) z
  rw [quotientMap_apply] at hz
  rw [hz, LinearEquiv.trans_apply, BalancedExtension.quotientEquiv_tmul]
  -- The tensor quotient uses the ring-hom view of blockMap; the partial quotient
  -- uses its algebra-hom view. Unfolding these coercions aligns the regular module actions.
  erw [Submodule.mkQ_apply]
  simp only [Equiv.refl_apply, mk_def, Submodule.mkQ_apply, RingHom.coe_coe]

/-- Every partial quotient representative corresponds to a tensor with right factor one. -/
@[simp]
theorem inducedEquiv_symm_mk (x : QuiverHeckeAlgebra P m) :
    (inducedEquiv P Λ a n m h).symm (mk P Λ a n m h x) =
      BalancedExtension.tmul _ x (1 : CyclotomicQuiverHeckeAlgebra P n Λ) := by
  apply (inducedEquiv P Λ a n m h).injective
  rw [LinearEquiv.apply_symm_apply, ← map_one CyclotomicQuiverHeckeAlgebra.mkAlgHom,
    inducedEquiv_tmul_mkAlgHom, map_one, mul_one]

/-- Right multiplication on the cyclotomic tensor factor agrees with the right action on the
partial quotient. This characterizes the bimodule compatibility of the identification. -/
theorem inducedEquiv_tmul_mul (x : QuiverHeckeAlgebra P m)
    (z w : CyclotomicQuiverHeckeAlgebra P n Λ) :
    inducedEquiv P Λ a n m h (BalancedExtension.tmul _ x (z * w)) =
      rightAction P Λ a n m h (MulOpposite.op w)
        (inducedEquiv P Λ a n m h (BalancedExtension.tmul _ x z)) := by
  obtain ⟨z, rfl⟩ := CyclotomicQuiverHeckeAlgebra.mkAlgHom_surjective z
  obtain ⟨w, rfl⟩ := CyclotomicQuiverHeckeAlgebra.mkAlgHom_surjective w
  rw [← map_mul, inducedEquiv_tmul_mkAlgHom, inducedEquiv_tmul_mkAlgHom,
    rightAction_mkAlgHom_mk]
  simp only [map_mul, mul_assoc]

end TauCeti.KLR.BlockCyclotomicModule
