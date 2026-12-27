/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.BreuilKisin.KisinMap
public import TauCeti.RingTheory.Prismatic.FCrystal.EtaleRealization.Galois

/-!
# The étale realisation of Breuil–Kisin modules

Let `k` be a perfect field of characteristic `p`, let `𝔖 = W(k)⟦u⟧` with its Frobenius `φ`, which
sends `u` to `u ^ p`, and let `E ∈ W(k)[u]` be an Eisenstein polynomial at `(p)`. The Breuil–Kisin
modules are the F-crystals over the prism `(𝔖, (E))`, with coefficients in `L = 𝔖[1/E]`. Their
étale realisation is taken along a Kisin map: for a perfect ring `R` of characteristic `p`, complete
for the `ϖ`-adic filtration of some `ϖ ∈ R`, for `σ : k →+* R`, and for a ring homomorphism
`i : R →+* C` into a field with `i ϖ ≠ 0`, the composite

`𝔖 → W(R) → W(C)`, `∑ aₙ uⁿ ↦ ∑ W(σ)(aₙ) [ϖ] ^ n`

sends `E` to a unit (`TauCeti.WittVector.isUnit_map_kisinMap`). So it extends to `𝔖[1/E]`
(`TauCeti.BreuilKisin.awayKisinMap`). The extension is compatible with the Frobenii
(`TauCeti.BreuilKisin.awayKisinMap_comp_frobenius`), and it is fixed by every endomorphism of `W(C)`
coming from a compatible action on `R` and `C` that fixes `ϖ` and the image of `k`
(`TauCeti.BreuilKisin.smul_awayKisinMap`). When `C` is algebraically closed, the étale realisation
`T(M) = (W(C) ⊗_𝔖 M)^{φ = 1}` of a Breuil–Kisin module `M` is therefore a finite free
`ℤ_[p]`-module of the rank of `M`, with an action of any such group and an equivariant isomorphism
`W(C) ⊗_{ℤ_[p]} T(M) ≅ W(C) ⊗_𝔖 M`.

The main case is that of a complete discretely valued field `K` of mixed characteristic with residue
field `k` and a uniformizer `π` with Eisenstein polynomial `E`: then `R = O_C♭` and `C = C♭` for the
completion of an algebraic closure of `K`, `ϖ = π♭` is a compatible system of `p`-power roots of
`π`, and the group is the absolute Galois group of `K_∞ = K(π^{1/p^∞})`.

## Main definitions

* `TauCeti.BreuilKisin.etaleRealization`: the étale realisation of Breuil–Kisin modules.
* `TauCeti.BreuilKisin.etaleRealizationRep`: its Galois action.

The rank, the comparison isomorphism, exactness and equivariance are the general results on
`TauCeti.Prismatic.FCrystal.OverPrism.etaleRealization` and
`TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationRep`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §2.1.
* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), §7.
-/

public section

noncomputable section

open CategoryTheory Ideal
open scoped PowerSeries

universe u

namespace TauCeti.BreuilKisin

open TauCeti.Prismatic.FCrystal

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {E : Polynomial (WittVector p k)}
  {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p] (σ : k →+* R) (ϖ : R)
  [IsAdicComplete (span {ϖ}) R] {C : Type u} [Field C] [CharP C p] (i : R →+* C)

variable {L : Type u} [CommRing L] [Algebra (WittVector p k)⟦X⟧ L]
  [IsLocalization.Away (E : (WittVector p k)⟦X⟧) L]
  (hE : E.IsEisensteinAt (span {(p : WittVector p k)})) (hϖ : i ϖ ≠ 0)

/-- **The étale realisation of Breuil–Kisin modules**, `T(M) = (W(C) ⊗_𝔖 M)^{φ = 1}`, along the
Kisin map `u ↦ [ϖ]`. -/
abbrev etaleRealization :
    OverPrism (DeltaRing.frobenius p (WittVector p k)⟦X⟧) L ⥤ ModuleCat.{u} ℤ_[p] :=
  OverPrism.etaleRealization (awayKisinMap σ ϖ i hE hϖ)
    (awayKisinMap_comp_frobenius σ ϖ i hE hϖ)

variable {G : Type*} [Monoid G] [MulSemiringAction G R] [MulSemiringAction G C]

/-- **The Galois action on the étale realisation of a Breuil–Kisin module**: a monoid with
compatible actions on `R` and `C`, that is, actions for which `i` is equivariant, which fix `ϖ` and
the image of `k` in `R`, acts on `T(M) = (W(C) ⊗_𝔖 M)^{φ = 1}` through `W(C)`.
For `ϖ = π♭` in the tilt this applies to the absolute Galois group of `K(π^{1/p^∞})`. -/
abbrev etaleRealizationRep (hi : ∀ (γ : G) (r : R), i (γ • r) = γ • i r)
    (hσ : ∀ (γ : G) (a : k), γ • σ a = σ a) (hγϖ : ∀ γ : G, γ • ϖ = ϖ)
    (M : OverPrism (DeltaRing.frobenius p (WittVector p k)⟦X⟧) L) :
    Representation ℤ_[p] G ((etaleRealization σ ϖ i hE hϖ).obj M) :=
  OverPrism.etaleRealizationRep (awayKisinMap σ ϖ i hE hϖ)
    (awayKisinMap_comp_frobenius σ ϖ i hE hϖ) (smul_awayKisinMap σ ϖ i hE hϖ hi hσ hγϖ) M

end TauCeti.BreuilKisin
