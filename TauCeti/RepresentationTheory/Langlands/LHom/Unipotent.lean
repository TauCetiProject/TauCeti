/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Unipotent
public import TauCeti.RepresentationTheory.Langlands.LHom.ConjClass

/-!
# L-homomorphisms of unipotent cocycles

Let `W` act trivially on an affine group `G`, let `𝔾ₐ → G` be a closed immersion and let `ν` be a
continuous homomorphism from `W` to the additive group of `E`. The crossed cocycle
`TauCeti.Langlands.LGroup.unipotentCocycle` of these data gives an L-homomorphism with trivial
homomorphism of affine groups. For `G = GL₂` and the upper triangular root group its point
homomorphism is `(g, w) ↦ (!![1, ν w; 0, 1], w)`. It maps no class over `w` to a semisimple class if
`ν w ≠ 0`, so it is admissible only for `ν = 0`.

For the Weil group of a number field one can take for `ν` the logarithm of the norm. The norm of a
Frobenius element is not `1`, so no class over a Frobenius element has a semisimple image. This is
why Langlands' principle of functoriality is formulated for admissible L-homomorphisms only. For the
absolute Galois group and complex coefficients every `ν` is zero, but for `p`-adic coefficients
there is a nonzero `ν`, the logarithm of the cyclotomic character: see
`TauCeti.Langlands.LHom.exists_not_isAdmissible_padic`.

## Main results

* `TauCeti.Langlands.LHom.isSemisimple_mapConjClass_ofCocycle_unipotentCocycle_iff`: the classes
  with semisimple image are those over the `w` with `ν w = 0`.
* `TauCeti.Langlands.LHom.isAdmissible_ofCocycle_unipotentCocycle_iff`: the L-homomorphism is
  admissible exactly for `ν = 0`.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

section Unipotent

variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {τ : W →* Aut B} [Finite τ.range] (hτ : τ = 1)
  {φ : B ⟶ AdditiveGroup.coordinateHopfAlgebra E} (hφ : Function.Surjective φ.hom)
  {ν : W →* Multiplicative E} (hν : Continuous ν)

include hφ

/-- The L-homomorphism of `ν` and a closed immersion `𝔾ₐ → G` maps a class over `w` to a semisimple
class exactly when `ν w` is trivial. -/
theorem isSemisimple_mapConjClass_ofCocycle_unipotentCocycle_iff (c : LGroup.ConjClass σ E) :
    ((ofCocycle σ _ (LGroup.continuous_unipotentCocycle hτ φ hν)).mapConjClass c).IsSemisimple ↔
      ν c.right = 1 := by
  rw [mapConjClass_ofCocycle, LGroup.ConjClass.isSemisimple_mk,
    LGroup.isSemisimple_unipotentCocycle_iff hτ hφ]

/-- **The L-homomorphism of a unipotent cocycle is admissible only for trivial `ν`.** The
L-homomorphism of `ν` and a closed immersion `𝔾ₐ → G` is admissible exactly when `ν` is trivial. -/
theorem isAdmissible_ofCocycle_unipotentCocycle_iff [CharZero E] :
    (ofCocycle σ _ (LGroup.continuous_unipotentCocycle hτ φ hν)).IsAdmissible ↔ ν = 1 := by
  simp only [isAdmissible_iff, pointHom_inr, ofCocycle_cocycle,
    LGroup.isSemisimple_unipotentCocycle_iff hτ hφ, MonoidHom.ext_iff, one_apply]

end Unipotent

end TauCeti.Langlands.LHom
