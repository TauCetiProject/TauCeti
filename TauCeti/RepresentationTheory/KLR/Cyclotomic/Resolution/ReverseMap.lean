/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Modules
public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Word

/-!
# The reverse map of the cyclotomic induction resolution

On `n + 1` strands, let `K₀` be the partial cyclotomic quotient with the cyclotomic relations on
the first `n` strands, and `K₁` the one with the cyclotomic relations on the last `n` strands.
Right multiplication by the descending resolution word `g_(n-1) ⋯ g_0` descends to a map
`K₀ → K₁` of left modules over the quiver Hecke algebra on `n + 1` strands. On the summands cut
out by the idempotents `e(β, i)` of the source and `e(i, β)` of the target, it restricts to the
map `Q` of Kang–Kashiwara, Proposition 4.14.

The map is linear for the right actions of the cyclotomic algebra `R^Λₙ`, placed on the first
`n` strands of the source and on the last `n` strands of the target. It also intertwines right
multiplication by the one-strand algebra on the last strand of the source with right
multiplication on the first strand of the target; in particular it carries the extra dot of
`K₀` to the extra dot of `K₁`. Consequently it maps the right-idempotent summand of `K₀` with
colours `(ν, c)` into the summand of `K₁` with colours `(c, ν)`.

Everything holds over every commutative coefficient ring and for all parameters.

## Main definitions

* `TauCeti.KLR.BlockCyclotomicModule.resolutionIntertwinerMap`: the map `K₀ → K₁`.

## Main statements

* `TauCeti.KLR.BlockCyclotomicModule.resolutionIntertwinerMap_op_smul`: it is linear for the
  right actions of `R^Λₙ`.
* `TauCeti.KLR.BlockCyclotomicModule.resolutionIntertwinerMap_disjointBlockRight`: it
  intertwines the actions of the one-strand algebra on the extra strand.
* `TauCeti.KLR.BlockCyclotomicModule.resolutionIntertwinerMap_mk_mul_e`: it rotates the colours
  of the right sequence idempotents.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Proposition 4.13, and Proposition 4.14 for the
  construction of the map `Q`.
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n : ℕ)

/-- The reverse map `K₀ → K₁` of the cyclotomic induction resolution on `n + 1` strands: right
multiplication by the descending resolution word `g_(n-1) ⋯ g_0`, from the module with the
cyclotomic relations on the first `n` strands to the module with the cyclotomic relations on
the last `n` strands. -/
def resolutionIntertwinerMap :
    BlockCyclotomicModule P Λ 0 n (n + 1) (by omega) →ₗ[QuiverHeckeAlgebra P (n + 1)]
      BlockCyclotomicModule P Λ 1 n (n + 1) (by omega) :=
  lift P Λ 0 n (n + 1) _ ((mk P Λ 1 n (n + 1) _).comp
    (LinearMap.mulRight _ (resolutionIntertwinerWord P n (by omega)))) fun z hz ↦ by
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, blockMap_mul_resolutionIntertwinerWord]
    exact mk_eq_zero_iff P Λ 1 n (n + 1) _ _ |>.mpr
      (Submodule.smul_mem _ _ (blockMap_mem_blockCyclotomicRelations P Λ 1 n (n + 1) _ hz))

/-- The reverse map is right multiplication by the resolution word on representatives. -/
@[simp]
theorem resolutionIntertwinerMap_mk (x : QuiverHeckeAlgebra P (n + 1)) :
    resolutionIntertwinerMap P Λ n (mk P Λ 0 n (n + 1) (by omega) x) =
      mk P Λ 1 n (n + 1) (by omega) (x * resolutionIntertwinerWord P n (by omega)) :=
  by simp only [resolutionIntertwinerMap, lift_mk, LinearMap.comp_apply, LinearMap.mulRight_apply]

/-- The reverse map moves a right sequence idempotent by the inverse cyclic rotation: the colour
of the last strand of the source becomes the colour of the first strand of the target. -/
@[simp high]
theorem resolutionIntertwinerMap_mk_mul_e (x : QuiverHeckeAlgebra P (n + 1))
    (i : Fin (n + 1) → I) :
    resolutionIntertwinerMap P Λ n (mk P Λ 0 n (n + 1) (by omega) (x * e i)) =
      mk P Λ 1 n (n + 1) (by omega) (x * resolutionIntertwinerWord P n (by omega) *
        e (i ∘ ((finRotate (n + 1))⁻¹ : Equiv.Perm (Fin (n + 1))))) := by
  simp only [resolutionIntertwinerMap_mk, mul_assoc, e_mul_resolutionIntertwinerWord]

/-- The reverse map is linear for the right actions of the cyclotomic algebra `R^Λₙ`, placed on
the first `n` strands of the source and on the last `n` strands of the target. -/
@[simp↓]
theorem resolutionIntertwinerMap_op_smul (z : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (v : BlockCyclotomicModule P Λ 0 n (n + 1) (by omega)) :
    resolutionIntertwinerMap P Λ n (z • v) = z • resolutionIntertwinerMap P Λ n v := by
  obtain ⟨w, hw⟩ := CyclotomicQuiverHeckeAlgebra.mkAlgHom_surjective z.unop
  obtain ⟨x, rfl⟩ := mk_surjective P Λ 0 n (n + 1) _ v
  rw [← MulOpposite.op_unop z, ← hw]
  simp only [op_mkAlgHom_smul_mk, resolutionIntertwinerMap_mk, mul_assoc,
    blockMap_mul_resolutionIntertwinerWord]

/-- The reverse map intertwines right multiplication by `R₁` on the last strand of the source
with right multiplication by `R₁` on the first strand of the target. In particular it carries the
action of the extra dot variable on `K₀` to its action on `K₁`. -/
@[simp↓]
theorem resolutionIntertwinerMap_disjointBlockRight (z : QuiverHeckeAlgebra P 1)
    (v : BlockCyclotomicModule P Λ 0 n (n + 1) (by omega)) :
    resolutionIntertwinerMap P Λ n (disjointBlockRight P Λ 0 n (n + 1) (by omega) (b := n)
        (l := 1) (by omega) (.inl (by omega)) z v) =
      disjointBlockRight P Λ 1 n (n + 1) (by omega) (b := 0) (l := 1) (by omega)
        (.inr (by omega)) z (resolutionIntertwinerMap P Λ n v) := by
  obtain ⟨x, rfl⟩ := mk_surjective P Λ 0 n (n + 1) _ v
  simp only [disjointBlockRight_mk, resolutionIntertwinerMap_mk, mul_assoc,
    blockMap_last_mul_resolutionIntertwinerWord]

end TauCeti.KLR.BlockCyclotomicModule
