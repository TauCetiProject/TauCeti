/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.LastStrand
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Basic

/-!
# Last-strand Mackey spanning in cyclotomic quiver Hecke algebras

For distinct last colours, the spanning by a last crossing descends to the cyclotomic
quotient. The resulting span is the generation statement for mixed cyclotomic
induction followed by restriction.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, proof of Theorem 5.1.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra (lastColourIdempotent psi)

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ}

/-- For different last colours, the cyclotomic corner is spanned by products through the last
crossing, with both coefficients placed from the cyclotomic algebra on the initial strands. -/
theorem mkAlgHom_lastColourIdempotent_mul_mul_mem_span (i j : I) (hij : i ≠ j)
    (z : CyclotomicQuiverHeckeAlgebra P (n + 2) Λ) :
    mkAlgHom (lastColourIdempotent P (n + 1) i) * z *
        mkAlgHom (lastColourIdempotent P (n + 1) j) ∈
      Submodule.span k {z | ∃ a b,
        initialBlockMap P Λ (n + 1) (n + 2) (by omega) a *
          (mkAlgHom (lastColourIdempotent P (n + 1) i) *
            mkAlgHom (psi (Fin.last n)) * mkAlgHom (lastColourIdempotent P (n + 1) j)) *
          initialBlockMap P Λ (n + 1) (n + 2) (by omega) b = z} := by
  obtain ⟨w, rfl⟩ := mkAlgHom_surjective z
  simp only [← map_mul]
  have hw := QuiverHeckeAlgebra.lastColourIdempotent_mul_mul_mem_span i j hij w
  have hm := Submodule.mem_map_of_mem (f := (mkAlgHom (Λ := Λ)).toLinearMap) hw
  rw [Submodule.map_span] at hm
  refine (Submodule.span_mono ?_) hm
  rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
  refine ⟨mkAlgHom a, mkAlgHom b, ?_⟩
  simp only [AlgHom.toLinearMap_apply, map_mul, initialBlockMap_mkAlgHom]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
