/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.CharacterModule.MulOpposite
public import TauCeti.RingTheory.GlobalDimension

import TauCeti.RingTheory.Flat.Balanced.Dual
import TauCeti.RingTheory.GlobalDimension.Noetherian

/-!
# Left and right global dimension of a Noetherian ring

`TauCeti.globalDimension A` is the left global dimension of a ring `A`, so `globalDimension Aᵐᵒᵖ`
is its right global dimension. These can differ in general, but Auslander proved that they agree
for a ring that is both left and right Noetherian. The result is what transfers a bound on the
right global dimension of an Artin algebra to the left: for instance the endomorphism algebra of
an additive generator of the finitely generated modules, whose finitely presented right modules
have projective dimension at most two.

## Main results

* `TauCeti.hasInjectiveDimensionLE_characterModule_iff`: over a left Noetherian ring, a finite
  left module has projective dimension at most `n` exactly when its character module, a right
  module, has injective dimension at most `n`.
* `TauCeti.globalDimension_le_globalDimension_mulOpposite`: over a left Noetherian ring, the left
  global dimension is at most the right global dimension.
* `TauCeti.globalDimension_le_of_forall_finitePresentation_mulOpposite`: over a left Noetherian
  ring, if every finitely presented right module has projective dimension at most `n`, then the
  left global dimension is at most `n`.
* `TauCeti.globalDimension_mulOpposite`: over a left and right Noetherian ring, the left and right
  global dimensions agree.
* `TauCeti.globalDimension_mulOpposite_of_moduleFinite`: the same for an algebra that is a finite
  module over a commutative Noetherian ring, for instance an Artin algebra.
* `TauCeti.hasProjectiveDimensionLE_mulOpposite_of_moduleFinite`: over such an algebra, a uniform
  bound on the projective dimension of left modules also bounds right modules.

## Implementation notes

Auslander compares both dimensions with the weak global dimension, defined through `Tor`, which
makes no distinction between left and right modules (`TauCeti.weakGlobalDimension_mulOpposite`).
Over a left Noetherian ring it equals the left global dimension
(`TauCeti.globalDimension_eq_weakGlobalDimension`, Auslander's theorem), and it is bounded by the
right global dimension (`TauCeti.weakGlobalDimension_le_globalDimension_mulOpposite`) and by the
flat, hence the projective, dimensions of the finitely presented right modules
(`TauCeti.weakGlobalDimension_le_tfae`). All three facts are deduced from the theory of modules
over the one-object category `SingleObj Aᵐᵒᵖ`, so the results of this file are too. Likewise the
character-module criterion combines the equality of flat and projective dimensions of finite
modules over a left Noetherian ring (`TauCeti.flatDimension_eq_projectiveDimension_of_finite`) with
the equality of the flat dimension of a module and the injective dimension of its character
module (`TauCeti.flatDimension_eq_injectiveDimension_characterModule`).

## References

* M. Auslander, *On the dimension of modules and algebras III: global dimension*, Nagoya Math. J.
  9 (1955), 67–77, §2, Theorem 4 and Corollary 5, p. 70.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §5D, (5.57)–(5.60), p. 184.
-/

public section

universe v u

open CategoryTheory

open scoped CharacterModule

namespace TauCeti

/-- Over a left Noetherian ring, the character module of a finite module `M` has injective
dimension at most `n` exactly when `M` has projective dimension at most `n`. -/
theorem hasInjectiveDimensionLE_characterModule_iff {A : Type u} [Ring A] [IsNoetherianRing A]
    [Small.{v} A] (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M] (n : ℕ) :
    HasInjectiveDimensionLE (ModuleCat.of Aᵐᵒᵖ (CharacterModule M)) n ↔
      HasProjectiveDimensionLE (ModuleCat.of A M) n := by
  rw [← injectiveDimension_le_iff, ← projectiveDimension_le_iff,
    ← flatDimension_eq_projectiveDimension_of_finite (ModuleCat.of A M),
    flatDimension_eq_injectiveDimension_characterModule]

/-- Over a left Noetherian ring, the left global dimension is at most the right global dimension. -/
theorem globalDimension_le_globalDimension_mulOpposite (A : Type u) [Ring A] [IsNoetherianRing A]
    [Small.{v} A] : globalDimension.{v} A ≤ globalDimension.{v} Aᵐᵒᵖ :=
  (globalDimension_eq_weakGlobalDimension A).trans_le
    (weakGlobalDimension_le_globalDimension_mulOpposite A)

/-- **Auslander**: over a ring that is left and right Noetherian, the left and right global
dimensions agree. Auslander, *On the dimension of modules and algebras III*, Cor. 5. -/
theorem globalDimension_mulOpposite (A : Type u) [Ring A] [IsNoetherianRing A]
    [IsNoetherianRing Aᵐᵒᵖ] [Small.{v} A] : globalDimension.{v} Aᵐᵒᵖ = globalDimension.{v} A := by
  rw [globalDimension_eq_weakGlobalDimension, globalDimension_eq_weakGlobalDimension,
    weakGlobalDimension_mulOpposite]

/-- **Auslander's bound by right modules.** Over a left Noetherian ring, if every finitely
presented right module has projective dimension at most `n`, then the left global dimension is at
most `n`. -/
theorem globalDimension_le_of_forall_finitePresentation_mulOpposite {A : Type u} [Ring A]
    [Small.{v} A] [IsNoetherianRing A] (n : ℕ)
    (h : ∀ N : ModuleCat.{v} Aᵐᵒᵖ, Module.FinitePresentation Aᵐᵒᵖ N →
      HasProjectiveDimensionLE N n) :
    globalDimension.{v} A ≤ n := by
  rw [globalDimension_eq_weakGlobalDimension]
  refine ((weakGlobalDimension_le_tfae.{v} A n).out 3 1).1 fun N hN ↦ ?_
  rw [← flatDimension_le_iff]
  exact (flatDimension_le_projectiveDimension N).trans ((projectiveDimension_le_iff N n).2 (h N hN))

/-- An algebra that is a finite module over a commutative Noetherian ring, for instance an Artin
algebra, has equal left and right global dimension. -/
theorem globalDimension_mulOpposite_of_moduleFinite (R : Type*) [CommRing R] [IsNoetherianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] [Small.{v} A] :
    globalDimension.{v} Aᵐᵒᵖ = globalDimension.{v} A :=
  have : IsNoetherianRing A := isNoetherian_of_tower R inferInstance
  have : Module.Finite R Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv R)
  have : IsNoetherianRing Aᵐᵒᵖ := isNoetherian_of_tower R inferInstance
  globalDimension_mulOpposite A

/-- Over an algebra that is a finite module over a commutative Noetherian ring, for instance an
Artin algebra, if every left module has projective dimension at most `n`, then so does every right
module. -/
theorem hasProjectiveDimensionLE_mulOpposite_of_moduleFinite (R : Type*) [CommRing R]
    [IsNoetherianRing R] {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A] [Small.{v} A]
    {n : ℕ} (h : ∀ N : ModuleCat.{v} A, HasProjectiveDimensionLE N n)
    (N : ModuleCat.{v} Aᵐᵒᵖ) : HasProjectiveDimensionLE N n := by
  have hA : globalDimension.{v} Aᵐᵒᵖ ≤ n := by
    rw [globalDimension_mulOpposite_of_moduleFinite.{v} R A]
    exact (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ n).2 h
  exact (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ n).1 hA N

end TauCeti
