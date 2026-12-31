/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Restrict
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.DotNilpotence

/-!
# Nilpotence of fixed-content cyclotomic dots

For parameters homogeneous on the support of the content, every dot in the fixed-content
cyclotomic quotient is nilpotent.
Restricting to the support of the content and compressing the dots gives the result for
arbitrary colour types. In type A this nilpotence allows evaluation of power series in the
dots in the reverse direction of the Brundan–Kleshchev isomorphism.
-/

public section

namespace TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {ν : I →₀ ℕ}

/-- Every dot of the fixed-content cyclotomic algebra is nilpotent when the parameters are
homogeneous on the support of the content, even for an infinite colour type. -/
theorem isNilpotent_compress_mkAlgHom_y
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous)
    (r : Fin ν.degree) :
    IsNilpotent (((isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      (Λ := fun c => Λ c) (ν.subtypeDomain (· ∈ ν.support))).compress
        (mkAlgHom (y r))) : ContentCyclotomicQuiverHeckeAlgebra P Λ ν) := by
  simpa only [IsIdempotentElem.compressAlgHom_apply] using
    (isNilpotent_mkAlgHom_y_of_isHomogeneous
      hP r).map
        ((isIdempotentElem_mkAlgHom_contentIdempotent _).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent _))

end TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra
