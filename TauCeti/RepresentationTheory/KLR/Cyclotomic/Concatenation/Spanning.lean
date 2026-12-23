/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.Spanning
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Basic

/-!
# Shuffle crossings span a cyclotomic quotient over the cyclotomic concatenation

Let `ι : R^Λₙ ⊗ Rₘ → R^Λₙ₊ₘ` be the concatenation of a cyclotomic quiver Hecke algebra on the
initial strands with a quiver Hecke algebra on the final strands
(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.concat`). Fix a reduced expression `û` of each
`(n, m)`-shuffle `u`, the minimal left coset representatives of `Sₙ × Sₘ` in `Sₙ₊ₘ`. Then

`R^Λₙ₊ₘ = ∑_u ψ_û ι(R^Λₙ ⊗ Rₘ)`

(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.span_psi_mul_concat_eq_top`), the image of the same
statement for quiver Hecke algebras
(`TauCeti.KLR.QuiverHeckeAlgebra.span_psi_mul_concat_eq_top`). For `m = 1` the shuffles are the
cycles `sₐ sₐ₊₁ ⋯ sₙ₋₁`, so `R^Λₙ₊₁` is generated as a right `R^Λₙ ⊗ R₁`-module by the `n + 1`
elements `ψₐ ψₐ₊₁ ⋯ ψₙ₋₁`, where `R₁ = ⊕ᵢ k[y]e(i)`. On fixed content this is the module
`R^Λ(β + αᵢ)e(β, i)` through which the induction functor `Fᵢ` between cyclotomic quotients is
defined.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n m : ℕ}

/-- **Shuffle crossings span a cyclotomic quotient over the cyclotomic concatenation.** For any
choice of reduced expressions `ω u` of the `(n, m)`-shuffles `u`, the elements `ψ_(ω u) ι(x)`,
`x ∈ R^Λₙ ⊗ Rₘ`, span `R^Λₙ₊ₘ` over the coefficient ring. -/
theorem span_psi_mul_concat_eq_top (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    Submodule.span k {z : CyclotomicQuiverHeckeAlgebra P (n + m) Λ |
      ∃ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u ∧
        ∃ x, mkAlgHom ((ω u).map psi).prod * concat P Λ n m x = z} = ⊤ := by
  have htop := congrArg (Submodule.map (mkAlgHom (P := P) (Λ := Λ)).toLinearMap)
    (QuiverHeckeAlgebra.span_psi_mul_concat_eq_top (P := P) ω hω hprod)
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr (mkAlgHom_surjective (P := P) (Λ := Λ)),
    Submodule.map_span] at htop
  refine eq_top_iff.mpr (htop.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨_, ⟨u, hu, x, rfl⟩, rfl⟩
  refine ⟨u, hu, Algebra.TensorProduct.map mkAlgHom (AlgHom.id k _) x, ?_⟩
  rw [← AlgHom.comp_apply, concat_comp_map_mkAlgHom]
  simp

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
