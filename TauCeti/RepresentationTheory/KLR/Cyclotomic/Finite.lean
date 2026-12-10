/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Basic
import TauCeti.RepresentationTheory.KLR.Cyclotomic.Integral
import TauCeti.RepresentationTheory.KLR.Spanning

/-!
# Finite generation of cyclotomic quiver Hecke algebras

The cyclotomic algebra on finitely many colours is a finite module over its coefficient
ring, for every choice of parameters. No field, domain, Noetherian, homogeneity or
filteredness assumption is needed.

Importing this module supplies `Module.Finite k (CyclotomicQuiverHeckeAlgebra P n Λ)` by
typeclass inference. Together with the generic instance `IsIdempotentElem.finite_corner`,
this also makes every idempotent corner of the cyclotomic algebra, such as each fixed-content
block, a finite module over `k`.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.finite_of_surjective_of_finite_adjoin_y`: a surjective image
  of a quiver Hecke algebra on finitely many colours is module-finite as soon as the images of
  the dots generate a module-finite subalgebra. It needs only reduced-crossing spanning, not the
  independence or faithfulness of the polynomial representation.
* The instance `Module.Finite k (CyclotomicQuiverHeckeAlgebra P n Λ)`, from dot integrality.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Lemma 4.3 and Corollary 4.4.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2, for reduced-crossing
  spanning.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

namespace QuiverHeckeAlgebra

/-- A surjective image of a quiver Hecke algebra on finitely many colours is a finite module
over the coefficient ring once the images of the dots generate a module-finite subalgebra:
reduced-crossing spanning writes it as a finite sum of two-sided translates of that
subalgebra. -/
theorem finite_of_surjective_of_finite_adjoin_y {B : Type*} [Ring B] [Algebra k B]
    (f : QuiverHeckeAlgebra P n →ₐ[k] B) (hf : Function.Surjective f)
    (hy : Module.Finite k (Algebra.adjoin k (Set.range (f ∘ y)))) :
    Module.Finite k B := by
  classical
  choose ω hω hprod using (permCoxeterSystem n).exists_isReduced
  let D := Subalgebra.toSubmodule (Algebra.adjoin k (Set.range (f ∘ y)))
  have hD : D.FG := Module.Finite.iff_fg.mp hy
  have htop : (⊤ : Submodule k B) = ⨆ (w : Equiv.Perm (Fin n)) (i : Fin n → I),
      D.map (LinearMap.mulLeftRight k (f ((ω w).map psi).prod, f (e i))) := by
    refine (eq_top_iff.mpr ?_).symm
    rw [← LinearMap.range_eq_top.mpr (show Function.Surjective f.toLinearMap from hf),
      ← Submodule.map_top, ← span_psi_mul_monomial_mul_e_eq_top (P := P) ω hω
        (fun w => (hprod w).symm), Submodule.map_span_le]
    rintro _ ⟨⟨w, d, i⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem i
      ⟨f (orderedProdEval y (monomial d (1 : k))), ?_, ?_⟩)
    · rw [AlgHom.map_orderedProdEval]
      exact (Algebra.adjoin k _).orderedProdEval_mem
        (fun r => Algebra.subset_adjoin (Set.mem_range_self (f := f ∘ y) r)) _
    · simp [map_mul]
  refine Module.Finite.of_fg_top ?_
  rw [htop]
  exact Submodule.fg_iSup _ fun w => Submodule.fg_iSup _ fun i => hD.map _

end QuiverHeckeAlgebra

namespace CyclotomicQuiverHeckeAlgebra

variable {Λ : I → ℕ}

/-- Every cyclotomic quiver Hecke algebra on finitely many colours is a finite module over
its coefficient ring, for all parameters and every dominant weight. -/
instance : Module.Finite k (CyclotomicQuiverHeckeAlgebra P n Λ) :=
  QuiverHeckeAlgebra.finite_of_surjective_of_finite_adjoin_y mkAlgHom mkAlgHom_surjective
    finite_adjoin_range_mkAlgHom_y

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
