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
Frobenius element is not `1`, so no class over a Frobenius element has a semisimple image
(`TauCeti.Langlands.LHom.exists_not_isAdmissible_globalWeilGroup`). This is why Langlands' principle
of functoriality is formulated for admissible L-homomorphisms only. For the absolute Galois group
and complex coefficients every `ν` is zero, but for `p`-adic coefficients there is a nonzero `ν`,
the logarithm of the cyclotomic character: see
`TauCeti.Langlands.LHom.exists_not_isAdmissible_padic`.

## Main definitions

* `TauCeti.Langlands.LHom.ofUnipotent`: the L-homomorphism of `𝔾ₐ → G` and `ν`.

## Main results

* `TauCeti.Langlands.LHom.ofUnipotent_comap`: its pull-back along `ι : W' → W` is the
  L-homomorphism of `ν ∘ ι`.
* `TauCeti.Langlands.LHom.isSemisimple_mapConjClass_ofUnipotent_iff`: the classes with semisimple
  image are those over the `w` with `ν w = 0`.
* `TauCeti.Langlands.LHom.isAdmissible_ofUnipotent_iff`: the L-homomorphism is admissible exactly
  for `ν = 0`.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
-/

public section

noncomputable section

open CategoryTheory MonoidHom SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B : _root_.CommHopfAlgCat.{u} E} {W W' : Type*} [Group W] [TopologicalSpace W] [Group W']
  [TopologicalSpace W']

section Definition

variable (σ : W →* Aut A) {τ : W →* Aut B} (hτ : τ = 1)
  (φ : B ⟶ AdditiveGroup.coordinateHopfAlgebra E) (ν : W →ₜ* Multiplicative E)

/-- **The L-homomorphism of a unipotent cocycle.** Let `W` act trivially on `G`. A homomorphism
`𝔾ₐ → G` and a continuous homomorphism `ν` from `W` to the additive group of `E` give the
L-homomorphism `(1, a)`, where `a w` is the image of `ν w` under `𝔾ₐ → G`. -/
def ofUnipotent : LHom σ τ :=
  ofCocycle σ (LGroup.unipotentCocycle hτ φ (ν : W →* Multiplicative E))
    (LGroup.continuous_unipotentCocycle hτ φ ν.continuous)

/-- The homomorphism of affine groups is trivial. -/
@[simp]
theorem ofUnipotent_hom : (ofUnipotent σ hτ φ ν).hom = CommHopfAlgCat.ofHom
    ((Bialgebra.unitBialgHom E A).comp (Bialgebra.counitBialgHom E B)) :=
  ofCocycle_hom ..

@[simp]
theorem ofUnipotent_cocycle : (ofUnipotent σ hτ φ ν).cocycle =
    LGroup.unipotentCocycle hτ φ (ν : W →* Multiplicative E) :=
  ofCocycle_cocycle ..

/-- **Pull-back** along a continuous homomorphism `ι : W' → W` replaces `ν` by `ν ∘ ι`. -/
@[simp]
theorem ofUnipotent_comap (ι : W' →ₜ* W) :
    (ofUnipotent σ hτ φ ν).comap ι = ofUnipotent (σ.comp (ι : W' →* W))
      (by rw [hτ, one_comp]) φ (ν.comp ι) :=
  LHom.ext (by rw [comap_hom, ofUnipotent_hom, ofUnipotent_hom]) <|
    CrossedCocycle.ext fun _ ↦ by simp

end Definition

section Semisimple

variable (σ : W →* Aut A) {τ : W →* Aut B} [Finite τ.range] (hτ : τ = 1)
  {φ : B ⟶ AdditiveGroup.coordinateHopfAlgebra E} (hφ : Function.Surjective φ.hom)
  (ν : W →ₜ* Multiplicative E)

include hφ

/-- The L-homomorphism of `ν` and a closed immersion `𝔾ₐ → G` maps a class over `w` to a semisimple
class exactly when `ν w` is trivial. -/
theorem isSemisimple_mapConjClass_ofUnipotent_iff (c : LGroup.ConjClass σ E) :
    ((ofUnipotent σ hτ φ ν).mapConjClass c).IsSemisimple ↔ ν c.right = 1 := by
  rw [ofUnipotent, mapConjClass_ofCocycle, LGroup.ConjClass.isSemisimple_mk,
    LGroup.isSemisimple_unipotentCocycle_iff hτ hφ, MonoidHom.coe_ofClass]

/-- **The L-homomorphism of a unipotent cocycle is admissible only for trivial `ν`.** The
L-homomorphism of `ν` and a closed immersion `𝔾ₐ → G` is admissible exactly when `ν` is trivial. -/
theorem isAdmissible_ofUnipotent_iff [CharZero E] :
    (ofUnipotent σ hτ φ ν).IsAdmissible ↔ ∀ w, ν w = 1 := by
  simp only [isAdmissible_iff, pointHom_inr, ofUnipotent_cocycle,
    LGroup.isSemisimple_unipotentCocycle_iff hτ hφ, MonoidHom.coe_ofClass]

end Semisimple

end TauCeti.Langlands.LHom
