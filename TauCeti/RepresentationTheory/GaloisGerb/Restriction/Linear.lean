/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Linear
public import TauCeti.RepresentationTheory.GaloisGerb.Restriction.Functor

/-!
# Additivity of restriction of gerb representations

Under the hypotheses of `gerbRepRestrictFunctor`, the instance
`gerbRepRestrictFunctor_additive` gives additivity and hence preservation of zero morphisms.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §2.8.
-/

public section

open CategoryTheory GroupExtension

namespace Representation.IntertwiningMap

universe v

variable {F K X Y E D : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup X] [AddCommGroup Y] [Group E] [Group D] [DecidableEq X] [DecidableEq Y]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    {T : GroupExtension (Multiplicative Y →* Kˣ) D (K ≃ₐ[F] K)}
    {ρ : Representation ℤ (K ≃ₐ[F] K) X} {τ : Representation ℤ (K ≃ₐ[F] K) Y}
    (f : Representation.IntertwiningMap τ ρ) (φ : E →* D)
    (hq : ∀ a, T.rightHom (φ a) = S.rightHom a)
    (hb : ∀ d, φ (S.inl d) = T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative))

/-- Restriction is additive because it leaves the linear maps unchanged. -/
instance gerbRepRestrictFunctor_additive : (gerbRepRestrictFunctor.{v} f φ hq hb).Additive where
  map_add := by
    intro V W u w
    -- Restriction and addition both act on the same underlying maps.
    ext
    rfl

end Representation.IntertwiningMap
